// Lean compiler output
// Module: Lake.Build.Common
// Imports: public import Lake.Build.Job.Monad public import Lake.Config.Monad public import Lake.Util.JsonObject public import Lake.Util.IO public import Lake.Build.Actions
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
extern lean_object* l_instMonadBaseIO;
lean_object* l_Lake_EStateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EStateT_instMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EStateT_instMonad___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EStateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EStateT_instFunctor___redArg(lean_object*);
lean_object* l_Lake_EStateT_instPure___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_ReaderT_read___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_instMonadWorkspaceOfMonadLakeOfFunctor___redArg(lean_object*, lean_object*);
lean_object* l_Lake_instMonadLakeOfMonadWorkspaceOfFunctor___redArg(lean_object*, lean_object*);
lean_object* l_instMonadBaseIO___aux__5___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_instMonadLiftLakeMBuildTOfPure___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EquipT_instFunctor___redArg(lean_object*);
lean_object* l_Lake_EquipT_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_JobM_runFetchM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
extern lean_object* l_System_Platform_target;
uint64_t lean_string_hash(lean_object*);
extern uint64_t l_Lake_Hash_nil;
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* l_Lake_BuildTrace_mix(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_string_compare(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_string_append(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lake_createParentDirs(lean_object*);
lean_object* l_Lake_lowerHexUInt64(uint64_t);
struct lean_results_1 l_IO_FS_writeFile(lean_object*, lean_object*);
struct lean_results_1 l_Lake_computeBinFileHash(lean_object*);
struct lean_results_1 l_Lake_computeTextFileHash(lean_object*);
lean_object* l_Lake_compileStaticLib(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lake_Artifact_trace(lean_object*);
lean_object* lean_io_metadata(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
struct lean_results_1 l_IO_FS_readFile(lean_object*);
struct lean_results_1 l_Lean_Json_parse(lean_object*);
struct lean_results_1 l_Lake_Hash_ofJsonNumber_x3f(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lake_JsonObject_getJson_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getBool_x3f(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
struct lean_results_1 l_Lake_instFromJsonLogEntry_fromJson(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lake_Hash_ofDecimal_x3f(lean_object*);
struct lean_results_1 l_Lake_Hash_fromJson_x3f(lean_object*);
lean_object* l___private_Lake_Config_Cache_0__Lake_CacheMap_insertCore(uint64_t, lean_object*, lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t l_System_FilePath_pathExists(lean_object*);
lean_object* lean_io_hard_link(lean_object*, lean_object*);
struct lean_results_1 l_IO_setAccessRights(lean_object*, lean_object*);
struct lean_results_1 l_Lake_copyFile(lean_object*, lean_object*);
lean_object* l_Lake_JsonObject_insertJson(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lake_instToJsonLogEntry_toJson(lean_object*);
uint8_t l_Lake_JobAction_merge(uint8_t, uint8_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
struct lean_results_1 l_Lake_removeFileIfExists(lean_object*);
lean_object* l_Array_shrink___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lake_ArtifactDescr_fromJson_x3f(lean_object*);
lean_object* l_Lean_Json_render(lean_object*);
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_CacheService_artifactUrl(uint64_t, lean_object*, lean_object*);
lean_object* l_Lake_downloadArtifactCore(uint64_t, lean_object*, lean_object*, lean_object*);
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
lean_object* l_Lake_BuildTrace_nil(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lake_Package_cacheScope(lean_object*);
struct lean_results_1 l___private_Lake_Config_Cache_0__Lake_Cache_writeOutputsCore(lean_object*, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_Lake_Cache_readOutputs_x3f(lean_object*, lean_object*, uint64_t, lean_object*);
uint8_t l_IO_FS_instOrdSystemTime_ord(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
struct lean_results_1 l_IO_FS_readBinFile(lean_object*);
uint64_t lean_byte_array_hash(lean_object*);
struct lean_results_1 l_Lake_writeBinFileAtomicIfNew(lean_object*, lean_object*);
lean_object* l_String_crlfToLf(lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* l_Lake_Hash_load_x3f(lean_object*);
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
lean_object* lean_io_mono_ms_now();
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_usize_sub(size_t, size_t);
uint8_t l_List_isEmpty___redArg(lean_object*);
extern lean_object* l_Lake_instDataKindFilePath;
lean_object* l_Lake_Job_collectArray___redArg(lean_object*, lean_object*);
lean_object* l_Lake_Job_mapM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_instDecidableEqHash___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
uint8_t l_instBEqOption_beq___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lake_MTime_checkUpToDate___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
extern lean_object* l_Lake_sharedLibExt;
lean_object* l_Lake_Dynlib_dir_x3f(lean_object*);
lean_object* l_Lake_compileSharedLib(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* l_instToStringString___lam__0___boxed(lean_object*);
lean_object* l_List_toString___redArg(lean_object*, lean_object*);
lean_object* l_Lake_compileO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lake_LeanInstall_ccLinkFlags(uint8_t, lean_object*);
lean_object* l_Lake_Job_async___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_System_FilePath_isDir(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 l_System_FilePath_walkDir(lean_object*, lean_object*);
lean_object* l_Functor_mapRev___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_System_FilePath_exeExtension;
lean_object* l_Lake_compileExe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_String_decidableLT___boxed(lean_object*, lean_object*);
lean_object* l_Lake_Job_bindM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lake_instDataKindDynlib;
static const lean_closure_object l_Lake_instMonadWorkspaceJobM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__0 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__0_value;
static const lean_closure_object l_Lake_instMonadWorkspaceJobM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__1 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__1_value;
static const lean_closure_object l_Lake_instMonadWorkspaceJobM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__2 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__2_value;
static const lean_closure_object l_Lake_instMonadWorkspaceJobM___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__3 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__3_value;
static const lean_closure_object l_Lake_instMonadWorkspaceJobM___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__4 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__4_value;
static const lean_closure_object l_Lake_instMonadWorkspaceJobM___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__5 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__5_value;
static const lean_closure_object l_Lake_instMonadWorkspaceJobM___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__6 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__6_value;
static const lean_ctor_object l_Lake_instMonadWorkspaceJobM___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__0_value),((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__1_value)}};
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__7 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__7_value;
static const lean_ctor_object l_Lake_instMonadWorkspaceJobM___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__7_value),((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__2_value),((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__3_value),((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__4_value),((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__5_value)}};
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__8 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__8_value;
static const lean_ctor_object l_Lake_instMonadWorkspaceJobM___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__8_value),((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__6_value)}};
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__9 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__9_value;
static const lean_closure_object l_Lake_instMonadWorkspaceJobM___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instFunctorOfMonad___redArg___lam__0, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__7_value)} };
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__10 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__10_value;
static const lean_closure_object l_Lake_instMonadWorkspaceJobM___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instFunctorOfMonad___redArg___lam__1, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__7_value)} };
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__11 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__11_value;
static const lean_ctor_object l_Lake_instMonadWorkspaceJobM___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__10_value),((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__11_value)}};
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__12 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__12_value;
static const lean_closure_object l_Lake_instMonadWorkspaceJobM___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_read___boxed, .m_arity = 4, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__9_value)} };
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__13 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__13_value;
static lean_once_cell_t l_Lake_instMonadWorkspaceJobM___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instMonadWorkspaceJobM___closed__14;
static const lean_closure_object l_Lake_instMonadWorkspaceJobM___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadBaseIO___aux__5___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__15 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__15_value;
static const lean_closure_object l_Lake_instMonadWorkspaceJobM___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_EStateT_instPure___redArg___lam__0, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__15_value)} };
static const lean_object* l_Lake_instMonadWorkspaceJobM___closed__16 = (const lean_object*)&l_Lake_instMonadWorkspaceJobM___closed__16_value;
static lean_once_cell_t l_Lake_instMonadWorkspaceJobM___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instMonadWorkspaceJobM___closed__17;
static lean_once_cell_t l_Lake_instMonadWorkspaceJobM___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instMonadWorkspaceJobM___closed__18;
LEAN_EXPORT lean_object* l_Lake_instMonadWorkspaceJobM;
static lean_once_cell_t l_Lake_platformTrace___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lake_platformTrace___closed__0;
static lean_once_cell_t l_Lake_platformTrace___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lake_platformTrace___closed__1;
static lean_once_cell_t l_Lake_platformTrace___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_platformTrace___closed__2;
static lean_once_cell_t l_Lake_platformTrace___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_platformTrace___closed__3;
static lean_once_cell_t l_Lake_platformTrace___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_platformTrace___closed__4;
LEAN_EXPORT lean_object* l_Lake_platformTrace;
LEAN_EXPORT lean_object* l_Lake_addPlatformTrace___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_addPlatformTrace___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_addPlatformTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_addPlatformTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_addLeanTrace___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_addLeanTrace___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_addLeanTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_addLeanTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_addPureTrace___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lake_addPureTrace___redArg___closed__0 = (const lean_object*)&l_Lake_addPureTrace___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_addPureTrace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_addPureTrace___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_addPureTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_addPureTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Common_0__Lake_BuildMetadata_schemaVersion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "2025-09-10"};
static const lean_object* l___private_Lake_Build_Common_0__Lake_BuildMetadata_schemaVersion___closed__0 = (const lean_object*)&l___private_Lake_Build_Common_0__Lake_BuildMetadata_schemaVersion___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_Build_Common_0__Lake_BuildMetadata_schemaVersion = (const lean_object*)&l___private_Lake_Build_Common_0__Lake_BuildMetadata_schemaVersion___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lake_BuildMetadata_toJson_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lake_BuildMetadata_toJson_spec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Prod_toJson___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__0(lean_object*);
static const lean_string_object l_Lake_BuildMetadata_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "schemaVersion"};
static const lean_object* l_Lake_BuildMetadata_toJson___closed__0 = (const lean_object*)&l_Lake_BuildMetadata_toJson___closed__0_value;
static const lean_ctor_object l_Lake_BuildMetadata_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Build_Common_0__Lake_BuildMetadata_schemaVersion___closed__0_value)}};
static const lean_object* l_Lake_BuildMetadata_toJson___closed__1 = (const lean_object*)&l_Lake_BuildMetadata_toJson___closed__1_value;
static lean_once_cell_t l_Lake_BuildMetadata_toJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_BuildMetadata_toJson___closed__2;
static const lean_string_object l_Lake_BuildMetadata_toJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "depHash"};
static const lean_object* l_Lake_BuildMetadata_toJson___closed__3 = (const lean_object*)&l_Lake_BuildMetadata_toJson___closed__3_value;
static const lean_string_object l_Lake_BuildMetadata_toJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "inputs"};
static const lean_object* l_Lake_BuildMetadata_toJson___closed__4 = (const lean_object*)&l_Lake_BuildMetadata_toJson___closed__4_value;
static const lean_string_object l_Lake_BuildMetadata_toJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "outputs"};
static const lean_object* l_Lake_BuildMetadata_toJson___closed__5 = (const lean_object*)&l_Lake_BuildMetadata_toJson___closed__5_value;
static const lean_string_object l_Lake_BuildMetadata_toJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "log"};
static const lean_object* l_Lake_BuildMetadata_toJson___closed__6 = (const lean_object*)&l_Lake_BuildMetadata_toJson___closed__6_value;
static const lean_string_object l_Lake_BuildMetadata_toJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "synthetic"};
static const lean_object* l_Lake_BuildMetadata_toJson___closed__7 = (const lean_object*)&l_Lake_BuildMetadata_toJson___closed__7_value;
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_toJson(lean_object*);
static const lean_closure_object l_Lake_instToJsonBuildMetadata___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_BuildMetadata_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instToJsonBuildMetadata___closed__0 = (const lean_object*)&l_Lake_instToJsonBuildMetadata___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instToJsonBuildMetadata = (const lean_object*)&l_Lake_instToJsonBuildMetadata___closed__0_value;
static const lean_array_object l_Lake_BuildMetadata_ofStub___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_BuildMetadata_ofStub___closed__0 = (const lean_object*)&l_Lake_BuildMetadata_ofStub___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_ofStub(uint64_t);
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_ofStub___boxed(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__0___boxed(lean_object*);
static const lean_string_object l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "expected pair, got '"};
static const lean_object* l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7___closed__0 = (const lean_object*)&l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7___closed__0_value;
static const lean_string_object l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7___closed__1 = (const lean_object*)&l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__8(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5___boxed(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1_spec__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2_spec__3___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2_spec__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2_spec__3___boxed(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2___boxed(lean_object*);
static const lean_string_object l_Lake_BuildMetadata_fromJsonObject_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "synthetic: "};
static const lean_object* l_Lake_BuildMetadata_fromJsonObject_x3f___closed__0 = (const lean_object*)&l_Lake_BuildMetadata_fromJsonObject_x3f___closed__0_value;
static const lean_array_object l_Lake_BuildMetadata_fromJsonObject_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_BuildMetadata_fromJsonObject_x3f___closed__1 = (const lean_object*)&l_Lake_BuildMetadata_fromJsonObject_x3f___closed__1_value;
static const lean_string_object l_Lake_BuildMetadata_fromJsonObject_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "log: "};
static const lean_object* l_Lake_BuildMetadata_fromJsonObject_x3f___closed__2 = (const lean_object*)&l_Lake_BuildMetadata_fromJsonObject_x3f___closed__2_value;
static const lean_string_object l_Lake_BuildMetadata_fromJsonObject_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "outputs: "};
static const lean_object* l_Lake_BuildMetadata_fromJsonObject_x3f___closed__3 = (const lean_object*)&l_Lake_BuildMetadata_fromJsonObject_x3f___closed__3_value;
static const lean_array_object l_Lake_BuildMetadata_fromJsonObject_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_BuildMetadata_fromJsonObject_x3f___closed__4 = (const lean_object*)&l_Lake_BuildMetadata_fromJsonObject_x3f___closed__4_value;
static const lean_string_object l_Lake_BuildMetadata_fromJsonObject_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "inputs: "};
static const lean_object* l_Lake_BuildMetadata_fromJsonObject_x3f___closed__5 = (const lean_object*)&l_Lake_BuildMetadata_fromJsonObject_x3f___closed__5_value;
static const lean_string_object l_Lake_BuildMetadata_fromJsonObject_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "property not found: depHash"};
static const lean_object* l_Lake_BuildMetadata_fromJsonObject_x3f___closed__6 = (const lean_object*)&l_Lake_BuildMetadata_fromJsonObject_x3f___closed__6_value;
static const lean_ctor_object l_Lake_BuildMetadata_fromJsonObject_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_BuildMetadata_fromJsonObject_x3f___closed__6_value)}};
static const lean_object* l_Lake_BuildMetadata_fromJsonObject_x3f___closed__7 = (const lean_object*)&l_Lake_BuildMetadata_fromJsonObject_x3f___closed__7_value;
static const lean_string_object l_Lake_BuildMetadata_fromJsonObject_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "depHash: "};
static const lean_object* l_Lake_BuildMetadata_fromJsonObject_x3f___closed__8 = (const lean_object*)&l_Lake_BuildMetadata_fromJsonObject_x3f___closed__8_value;
static const lean_string_object l_Lake_BuildMetadata_fromJsonObject_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "invalid trace: expected string 'depHash' of decimal digits"};
static const lean_object* l_Lake_BuildMetadata_fromJsonObject_x3f___closed__9 = (const lean_object*)&l_Lake_BuildMetadata_fromJsonObject_x3f___closed__9_value;
static const lean_ctor_object l_Lake_BuildMetadata_fromJsonObject_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_BuildMetadata_fromJsonObject_x3f___closed__9_value)}};
static const lean_object* l_Lake_BuildMetadata_fromJsonObject_x3f___closed__10 = (const lean_object*)&l_Lake_BuildMetadata_fromJsonObject_x3f___closed__10_value;
LEAN_EXPORT struct lean_results_1 l_Lake_BuildMetadata_fromJsonObject_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_fromJsonObject_x3f___boxed(lean_object*);
static const lean_string_object l_Lake_BuildMetadata_fromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "invalid trace stub: "};
static const lean_object* l_Lake_BuildMetadata_fromJson_x3f___closed__0 = (const lean_object*)&l_Lake_BuildMetadata_fromJson_x3f___closed__0_value;
static const lean_string_object l_Lake_BuildMetadata_fromJson_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "unknown trace format: "};
static const lean_object* l_Lake_BuildMetadata_fromJson_x3f___closed__1 = (const lean_object*)&l_Lake_BuildMetadata_fromJson_x3f___closed__1_value;
static const lean_string_object l_Lake_BuildMetadata_fromJson_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "invalid trace: "};
static const lean_object* l_Lake_BuildMetadata_fromJson_x3f___closed__2 = (const lean_object*)&l_Lake_BuildMetadata_fromJson_x3f___closed__2_value;
static const lean_string_object l_Lake_BuildMetadata_fromJson_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "unknown trace format: expected JSON number or object"};
static const lean_object* l_Lake_BuildMetadata_fromJson_x3f___closed__3 = (const lean_object*)&l_Lake_BuildMetadata_fromJson_x3f___closed__3_value;
static const lean_ctor_object l_Lake_BuildMetadata_fromJson_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_BuildMetadata_fromJson_x3f___closed__3_value)}};
static const lean_object* l_Lake_BuildMetadata_fromJson_x3f___closed__4 = (const lean_object*)&l_Lake_BuildMetadata_fromJson_x3f___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lake_BuildMetadata_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lake_instFromJsonBuildMetadata___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_BuildMetadata_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instFromJsonBuildMetadata___closed__0 = (const lean_object*)&l_Lake_instFromJsonBuildMetadata___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instFromJsonBuildMetadata = (const lean_object*)&l_Lake_instFromJsonBuildMetadata___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_BuildMetadata_parse(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_parse___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_ofFetch(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_ofFetch___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Lake_Build_Common_0__Lake_serializeInputs_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR___at___00__private_Lake_Build_Common_0__Lake_serializeInputs_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_serializeInputs(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Lake_Build_Common_0__Lake_serializeInputs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_ofBuild___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_ofBuild(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_missing_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_missing_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_invalid_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_invalid_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_ok_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_ok_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_readTraceFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = ": read failed: "};
static const lean_object* l_Lake_readTraceFile___closed__0 = (const lean_object*)&l_Lake_readTraceFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_readTraceFile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_readTraceFile___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_BuildMetadata_writeFile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_writeFile___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_writeFetchTrace(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_writeFetchTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_writeBuildTrace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_writeBuildTrace___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_writeBuildTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_writeBuildTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_outOfDate_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_outOfDate_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_outOfDate_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_outOfDate_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_mtimeUpToDate_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_mtimeUpToDate_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_mtimeUpToDate_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_mtimeUpToDate_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_hashUpToDate_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_hashUpToDate_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_hashUpToDate_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_hashUpToDate_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_OutputStatus_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_instDecidableEqOutputStatus(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_instDecidableEqOutputStatus___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_OutputStatus_ofHashCheck(uint8_t);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ofHashCheck___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_OutputStatus_ofMTimeCheck(uint8_t);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ofMTimeCheck___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_OutputStatus_isUpToDate(uint8_t);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_isUpToDate___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_OutputStatus_isCacheable(uint8_t);
LEAN_EXPORT lean_object* l_Lake_OutputStatus_isCacheable___boxed(lean_object*);
static lean_once_cell_t l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_checkHashUpToDate___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_checkHashUpToDate___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_checkHashUpToDate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_checkHashUpToDate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayCachedIfUpToDate___redArg(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayCachedIfUpToDate___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayCachedIfUpToDate(uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayCachedIfUpToDate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayOrFetchIfUpToDate___redArg(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayOrFetchIfUpToDate___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayOrFetchIfUpToDate(uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayOrFetchIfUpToDate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instToOutputJsonPUnit___lam__0(lean_object*);
static const lean_closure_object l_Lake_instToOutputJsonPUnit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instToOutputJsonPUnit___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instToOutputJsonPUnit___closed__0 = (const lean_object*)&l_Lake_instToOutputJsonPUnit___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instToOutputJsonPUnit = (const lean_object*)&l_Lake_instToOutputJsonPUnit___closed__0_value;
static const lean_string_object l_Lake_instToOutputJsonArtifact___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lake_instToOutputJsonArtifact___lam__0___closed__0 = (const lean_object*)&l_Lake_instToOutputJsonArtifact___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_instToOutputJsonArtifact___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instToOutputJsonArtifact___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_instToOutputJsonArtifact___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instToOutputJsonArtifact___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instToOutputJsonArtifact___closed__0 = (const lean_object*)&l_Lake_instToOutputJsonArtifact___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instToOutputJsonArtifact = (const lean_object*)&l_Lake_instToOutputJsonArtifact___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_buildAction___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_buildAction___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "target is out-of-date and needs to be rebuilt"};
static const lean_object* l_Lake_buildAction___redArg___closed__0 = (const lean_object*)&l_Lake_buildAction___redArg___closed__0_value;
static const lean_ctor_object l_Lake_buildAction___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_buildAction___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_buildAction___redArg___closed__1 = (const lean_object*)&l_Lake_buildAction___redArg___closed__1_value;
static const lean_string_object l_Lake_buildAction___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "nobuild"};
static const lean_object* l_Lake_buildAction___redArg___closed__2 = (const lean_object*)&l_Lake_buildAction___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_buildAction___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_writeFileHash___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ".hash"};
static const lean_object* l_Lake_writeFileHash___closed__0 = (const lean_object*)&l_Lake_writeFileHash___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_writeFileHash(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Lake_writeFileHash___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_cacheFileHash(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lake_cacheFileHash___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_cacheFileHashIfExists(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lake_cacheFileHashIfExists___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_clearFileHash(lean_object*);
LEAN_EXPORT lean_object* l_Lake_clearFileHash___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_fetchFileHash___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_fetchFileHash___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_fetchFileHash(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_fetchFileHash___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_fetchFileTrace___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_fetchFileTrace___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_fetchFileTrace(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_fetchFileTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00Lake_buildFileUnlessUpToDate_x27_spec__1___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00Lake_buildFileUnlessUpToDate_x27_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00Lake_buildFileUnlessUpToDate_x27_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00Lake_buildFileUnlessUpToDate_x27_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_buildFileUnlessUpToDate_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = ".trace"};
static const lean_object* l_Lake_buildFileUnlessUpToDate_x27___closed__0 = (const lean_object*)&l_Lake_buildFileUnlessUpToDate_x27___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_buildFileUnlessUpToDate_x27(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildFileUnlessUpToDate_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Cache_saveArtifact___lam__0(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Cache_saveArtifact___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Cache_saveArtifact___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "failed to cache artifact: "};
static const lean_object* l_Lake_Cache_saveArtifact___closed__0 = (const lean_object*)&l_Lake_Cache_saveArtifact___closed__0_value;
static const lean_string_object l_Lake_Cache_saveArtifact___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "artifacts"};
static const lean_object* l_Lake_Cache_saveArtifact___closed__1 = (const lean_object*)&l_Lake_Cache_saveArtifact___closed__1_value;
static const lean_ctor_object l_Lake_Cache_saveArtifact___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_Cache_saveArtifact___closed__2 = (const lean_object*)&l_Lake_Cache_saveArtifact___closed__2_value;
static const lean_ctor_object l_Lake_Cache_saveArtifact___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Cache_saveArtifact___closed__2_value),((lean_object*)&l_Lake_Cache_saveArtifact___closed__2_value),((lean_object*)&l_Lake_Cache_saveArtifact___closed__2_value)}};
static const lean_object* l_Lake_Cache_saveArtifact___closed__3 = (const lean_object*)&l_Lake_Cache_saveArtifact___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Cache_saveArtifact(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_Cache_saveArtifact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_cacheArtifact___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_cacheArtifact___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_cacheArtifact___redArg___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_cacheArtifact___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_cacheArtifact___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_cacheArtifact___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_cacheArtifact___redArg___closed__0 = (const lean_object*)&l_Lake_cacheArtifact___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_cacheArtifact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_cacheArtifact___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_cacheArtifact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_cacheArtifact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "\n- "};
static const lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___closed__0_value;
static const lean_string_object l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "input '"};
static const lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___closed__1 = (const lean_object*)&l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___closed__1_value;
static const lean_string_object l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "' found in package artifact cache, but some output(s) have issues:"};
static const lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___closed__2 = (const lean_object*)&l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg(lean_object*, uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f(lean_object*, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_getArtifactsUsingTrace_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "could not write outputs to cache: "};
static const lean_object* l_Lake_getArtifactsUsingTrace_x3f___redArg___closed__0 = (const lean_object*)&l_Lake_getArtifactsUsingTrace_x3f___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___redArg(lean_object*, uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f(lean_object*, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getArtifacts_x3f___redArg(lean_object*, uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getArtifacts_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getArtifacts_x3f(lean_object*, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getArtifacts_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_resolveArtifact___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_resolveArtifact___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_resolveArtifact___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_resolveArtifact___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_resolveArtifact___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "<nil>"};
static const lean_object* l_Lake_resolveArtifact___lam__2___closed__0 = (const lean_object*)&l_Lake_resolveArtifact___lam__2___closed__0_value;
static lean_once_cell_t l_Lake_resolveArtifact___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_resolveArtifact___lam__2___closed__1;
static const lean_string_object l_Lake_resolveArtifact___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "download succeeded, but artifact failed to resolve: "};
static const lean_object* l_Lake_resolveArtifact___lam__2___closed__2 = (const lean_object*)&l_Lake_resolveArtifact___lam__2___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_resolveArtifact___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_resolveArtifact___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_resolveArtifact_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_resolveArtifact_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_resolveArtifact_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_resolveArtifact_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_resolveArtifact_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_resolveArtifact___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "artifact cache service is not configured: "};
static const lean_object* l_Lake_resolveArtifact___closed__0 = (const lean_object*)&l_Lake_resolveArtifact___closed__0_value;
static const lean_string_object l_Lake_resolveArtifact___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "downloaded artifact "};
static const lean_object* l_Lake_resolveArtifact___closed__1 = (const lean_object*)&l_Lake_resolveArtifact___closed__1_value;
static const lean_string_object l_Lake_resolveArtifact___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "\n  local path: "};
static const lean_object* l_Lake_resolveArtifact___closed__2 = (const lean_object*)&l_Lake_resolveArtifact___closed__2_value;
static const lean_string_object l_Lake_resolveArtifact___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "\n  remote URL: "};
static const lean_object* l_Lake_resolveArtifact___closed__3 = (const lean_object*)&l_Lake_resolveArtifact___closed__3_value;
static const lean_string_object l_Lake_resolveArtifact___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "could not mark downloaded artifact read-only: "};
static const lean_object* l_Lake_resolveArtifact___closed__4 = (const lean_object*)&l_Lake_resolveArtifact___closed__4_value;
static const lean_string_object l_Lake_resolveArtifact___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "artifact with associated cache service but no scope"};
static const lean_object* l_Lake_resolveArtifact___closed__5 = (const lean_object*)&l_Lake_resolveArtifact___closed__5_value;
static const lean_ctor_object l_Lake_resolveArtifact___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_resolveArtifact___closed__5_value),LEAN_SCALAR_PTR_LITERAL(3, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_resolveArtifact___closed__6 = (const lean_object*)&l_Lake_resolveArtifact___closed__6_value;
static const lean_string_object l_Lake_resolveArtifact___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "artifact not found in cache:\n  "};
static const lean_object* l_Lake_resolveArtifact___closed__7 = (const lean_object*)&l_Lake_resolveArtifact___closed__7_value;
static const lean_string_object l_Lake_resolveArtifact___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "failed to retrieve artifact from cache: "};
static const lean_object* l_Lake_resolveArtifact___closed__8 = (const lean_object*)&l_Lake_resolveArtifact___closed__8_value;
LEAN_EXPORT lean_object* l_Lake_resolveArtifact(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_resolveArtifact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_resolveArtifactOutput___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "ill-formed artifact output:\n"};
static const lean_object* l_Lake_resolveArtifactOutput___closed__0 = (const lean_object*)&l_Lake_resolveArtifactOutput___closed__0_value;
static const lean_string_object l_Lake_resolveArtifactOutput___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_Lake_resolveArtifactOutput___closed__1 = (const lean_object*)&l_Lake_resolveArtifactOutput___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_resolveArtifactOutput(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_resolveArtifactOutput___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_instResolveOutputsXArtifact___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_instResolveOutputsXArtifact___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_instResolveOutputsXArtifact(uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_instResolveOutputsXArtifact___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeArtifact___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeArtifact___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeArtifact(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_computeArtifact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_restoreArtifact___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "restored artifact from cache to: "};
static const lean_object* l_Lake_restoreArtifact___closed__0 = (const lean_object*)&l_Lake_restoreArtifact___closed__0_value;
static const lean_string_object l_Lake_restoreArtifact___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "found artifact in cache: "};
static const lean_object* l_Lake_restoreArtifact___closed__1 = (const lean_object*)&l_Lake_restoreArtifact___closed__1_value;
static const lean_string_object l_Lake_restoreArtifact___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "could not hard link artifact, copying from cache instead; error: "};
static const lean_object* l_Lake_restoreArtifact___closed__2 = (const lean_object*)&l_Lake_restoreArtifact___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_restoreArtifact(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_restoreArtifact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Internal_getOutputsRef_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Internal_getOutputsRef_x3f___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Internal_getOutputsRef_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Internal_getOutputsRef_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild_spec__0___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "failed to retrieve artifact modification time: "};
static const lean_object* l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime___redArg___closed__0 = (const lean_object*)&l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Functor_mapRev___at___00Lake_buildArtifactUnlessUpToDate_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Functor_mapRev___at___00Lake_buildArtifactUnlessUpToDate_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Functor_mapRev___at___00Lake_buildArtifactUnlessUpToDate_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Functor_mapRev___at___00Lake_buildArtifactUnlessUpToDate_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__1(uint8_t, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__2_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__2(uint8_t, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__2(lean_object*, uint8_t, uint64_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__3(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, uint64_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__3___boxed(lean_object**);
static const lean_closure_object l_Lake_buildArtifactUnlessUpToDate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_buildArtifactUnlessUpToDate___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_buildArtifactUnlessUpToDate___closed__0 = (const lean_object*)&l_Lake_buildArtifactUnlessUpToDate___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_buildFileAfterDep___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "art"};
static const lean_object* l_Lake_buildFileAfterDep___redArg___lam__0___closed__0 = (const lean_object*)&l_Lake_buildFileAfterDep___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_buildFileAfterDep___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildFileAfterDep___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildFileAfterDep___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildFileAfterDep___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildFileAfterDep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildFileAfterDep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_BuildTrace_compute___at___00Lake_inputBinFile_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_compute___at___00Lake_inputBinFile_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputBinFile___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputBinFile___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_inputBinFile___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_inputBinFile___redArg___closed__0 = (const lean_object*)&l_Lake_inputBinFile___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_inputBinFile___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputBinFile___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputBinFile(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputBinFile___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_BuildTrace_compute___at___00Lake_inputTextFile_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_compute___at___00Lake_inputTextFile_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputTextFile___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputTextFile___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputTextFile___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputTextFile___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputTextFile(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputTextFile___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputFile___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputFile___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputFile(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputFile___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_inputDir___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputDir___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_inputDir_spec__0(uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_inputDir_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputDir___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputDir___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_inputDir_spec__1___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_inputDir_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_inputDir_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_inputDir_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_inputDir___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_inputDir___lam__2___closed__0 = (const lean_object*)&l_Lake_inputDir___lam__2___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_inputDir___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputDir___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_inputDir___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_decidableLT___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_inputDir___closed__0 = (const lean_object*)&l_Lake_inputDir___closed__0_value;
static const lean_closure_object l_Lake_inputDir___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_inputDir___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_inputDir___closed__1 = (const lean_object*)&l_Lake_inputDir___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_inputDir(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_inputDir___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_inputDir_spec__1(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_inputDir_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_inputDir_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_inputDir_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lake_buildO___lam__0(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildO___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildO___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildO___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_buildO___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "traceArgs: "};
static const lean_object* l_Lake_buildO___lam__2___closed__0 = (const lean_object*)&l_Lake_buildO___lam__2___closed__0_value;
static const lean_string_object l_Lake_buildO___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l_Lake_buildO___lam__2___closed__1 = (const lean_object*)&l_Lake_buildO___lam__2___closed__1_value;
static const lean_string_object l_Lake_buildO___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "o"};
static const lean_object* l_Lake_buildO___lam__2___closed__2 = (const lean_object*)&l_Lake_buildO___lam__2___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_buildO___lam__2___boxed__const__1;
LEAN_EXPORT lean_object* l_Lake_buildO___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildO___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_buildO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_buildO___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_buildO___closed__0 = (const lean_object*)&l_Lake_buildO___closed__0_value;
static const lean_closure_object l_Lake_buildO___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instToStringString___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_buildO___closed__1 = (const lean_object*)&l_Lake_buildO___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_buildO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Internal_buildLeanO___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-I"};
static const lean_object* l_Lake_Internal_buildLeanO___lam__0___closed__0 = (const lean_object*)&l_Lake_Internal_buildLeanO___lam__0___closed__0_value;
static lean_once_cell_t l_Lake_Internal_buildLeanO___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Internal_buildLeanO___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lake_Internal_buildLeanO___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Internal_buildLeanO___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_foldl___at___00List_toString___at___00Lake_Internal_buildLeanO_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_List_foldl___at___00List_toString___at___00Lake_Internal_buildLeanO_spec__0_spec__0___closed__0 = (const lean_object*)&l_List_foldl___at___00List_toString___at___00Lake_Internal_buildLeanO_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lake_Internal_buildLeanO_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lake_Internal_buildLeanO_spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___closed__0 = (const lean_object*)&l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___closed__0_value;
static const lean_string_object l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___closed__1 = (const lean_object*)&l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___closed__1_value;
static const lean_string_object l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___closed__2 = (const lean_object*)&l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l_List_toString___at___00Lake_Internal_buildLeanO_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___boxed(lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Internal_buildLeanO_spec__1(lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Internal_buildLeanO_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Internal_buildLeanO___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Internal_buildLeanO___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Internal_buildLeanO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Internal_buildLeanO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildStaticLib___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildStaticLib___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_buildStaticLib___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l_Lake_buildStaticLib___lam__1___closed__0 = (const lean_object*)&l_Lake_buildStaticLib___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_buildStaticLib___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildStaticLib___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_buildStaticLib___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "objs"};
static const lean_object* l_Lake_buildStaticLib___closed__0 = (const lean_object*)&l_Lake_buildStaticLib___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_buildStaticLib(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildStaticLib___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-l"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-L"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_mkLinkObjArgs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_mkLinkObjArgs___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Build_Common_0__Lake_mkLinkOrder_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_mkLinkOrder_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00Lake_formatCycle___at___00Lake_mkLinkOrder_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "  "};
static const lean_object* l_List_mapTR_loop___at___00Lake_formatCycle___at___00Lake_mkLinkOrder_spec__0_spec__0___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00Lake_formatCycle___at___00Lake_mkLinkOrder_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lake_formatCycle___at___00Lake_mkLinkOrder_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatCycle___at___00Lake_mkLinkOrder_spec__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkLinkOrder_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkLinkOrder_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_mkLinkOrder___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_mkLinkOrder___redArg___closed__0 = (const lean_object*)&l_Lake_mkLinkOrder___redArg___closed__0_value;
static const lean_ctor_object l_Lake_mkLinkOrder___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l_Lake_mkLinkOrder___redArg___closed__0_value)}};
static const lean_object* l_Lake_mkLinkOrder___redArg___closed__1 = (const lean_object*)&l_Lake_mkLinkOrder___redArg___closed__1_value;
static const lean_string_object l_Lake_mkLinkOrder___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "library dependency cycle:\n"};
static const lean_object* l_Lake_mkLinkOrder___redArg___closed__2 = (const lean_object*)&l_Lake_mkLinkOrder___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_mkLinkOrder___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkLinkOrder___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkLinkOrder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkLinkOrder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkLinkArgs___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkLinkArgs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkLinkArgs(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkLinkArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildSharedLibSync___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildSharedLibSync___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_buildSharedLibSync___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "MACOSX_DEPLOYMENT_TARGET: "};
static const lean_object* l_Lake_buildSharedLibSync___closed__0 = (const lean_object*)&l_Lake_buildSharedLibSync___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_buildSharedLibSync(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildSharedLibSync___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildSharedLib___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildSharedLib___lam__0___boxed(lean_object**);
static const lean_string_object l_Lake_buildSharedLib___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "linkLibs"};
static const lean_object* l_Lake_buildSharedLib___lam__1___closed__0 = (const lean_object*)&l_Lake_buildSharedLib___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_buildSharedLib___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildSharedLib___lam__1___boxed(lean_object**);
static const lean_string_object l_Lake_buildSharedLib___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "linkObjs"};
static const lean_object* l_Lake_buildSharedLib___closed__0 = (const lean_object*)&l_Lake_buildSharedLib___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_buildSharedLib(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildSharedLib___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibSync___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibSync___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibSync(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibSync___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLib___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLib___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLib___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLib___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLib(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLib___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanExeSync___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanExeSync___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanExeSync(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanExeSync___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanExe___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanExe___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanExe___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanExe___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanExe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanExe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lake_instMonadWorkspaceJobM___closed__14(void){
_start:
{
lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; 
v___x_29_ = ((lean_object*)(l_Lake_instMonadWorkspaceJobM___closed__12));
v___x_30_ = ((lean_object*)(l_Lake_instMonadWorkspaceJobM___closed__13));
v___x_31_ = l_Lake_instMonadWorkspaceOfMonadLakeOfFunctor___redArg(v___x_30_, v___x_29_);
return v___x_31_;
}
}
static lean_object* _init_l_Lake_instMonadWorkspaceJobM___closed__17(void){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_35_ = ((lean_object*)(l_Lake_instMonadWorkspaceJobM___closed__12));
v___x_36_ = lean_obj_once(&l_Lake_instMonadWorkspaceJobM___closed__14, &l_Lake_instMonadWorkspaceJobM___closed__14_once, _init_l_Lake_instMonadWorkspaceJobM___closed__14);
v___x_37_ = l_Lake_instMonadLakeOfMonadWorkspaceOfFunctor___redArg(v___x_36_, v___x_35_);
return v___x_37_;
}
}
static lean_object* _init_l_Lake_instMonadWorkspaceJobM___closed__18(void){
_start:
{
lean_object* v___x_38_; lean_object* v___f_39_; lean_object* v___x_40_; 
v___x_38_ = lean_obj_once(&l_Lake_instMonadWorkspaceJobM___closed__17, &l_Lake_instMonadWorkspaceJobM___closed__17_once, _init_l_Lake_instMonadWorkspaceJobM___closed__17);
v___f_39_ = ((lean_object*)(l_Lake_instMonadWorkspaceJobM___closed__16));
v___x_40_ = lean_alloc_closure((void*)(l_Lake_instMonadLiftLakeMBuildTOfPure___redArg___lam__0), 4, 3);
lean_closure_set(v___x_40_, 0, v___f_39_);
lean_closure_set(v___x_40_, 1, lean_box(0));
lean_closure_set(v___x_40_, 2, v___x_38_);
return v___x_40_;
}
}
static lean_object* _init_l_Lake_instMonadWorkspaceJobM(void){
_start:
{
lean_object* v___x_41_; lean_object* v_toApplicative_42_; lean_object* v_toBind_43_; lean_object* v_toFunctor_44_; lean_object* v_toPure_45_; lean_object* v___f_46_; lean_object* v___f_47_; lean_object* v___f_48_; lean_object* v___f_49_; lean_object* v___x_50_; lean_object* v___f_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___f_54_; lean_object* v___f_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v_toApplicative_58_; lean_object* v_toFunctor_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___f_62_; lean_object* v___f_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v_toApplicative_66_; lean_object* v_toFunctor_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___f_71_; lean_object* v___f_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v_toApplicative_75_; lean_object* v_toFunctor_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___f_82_; lean_object* v___f_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v_toApplicative_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_104_; 
v___x_41_ = l_instMonadBaseIO;
v_toApplicative_42_ = lean_ctor_get(v___x_41_, 0);
v_toBind_43_ = lean_ctor_get(v___x_41_, 1);
v_toFunctor_44_ = lean_ctor_get(v_toApplicative_42_, 0);
v_toPure_45_ = lean_ctor_get(v_toApplicative_42_, 1);
lean_inc_n(v_toBind_43_, 3);
lean_inc_n(v_toPure_45_, 5);
v___f_46_ = lean_alloc_closure((void*)(l_Lake_EStateT_instMonad___redArg___lam__1), 7, 2);
lean_closure_set(v___f_46_, 0, v_toPure_45_);
lean_closure_set(v___f_46_, 1, v_toBind_43_);
v___f_47_ = lean_alloc_closure((void*)(l_Lake_EStateT_instMonad___redArg___lam__3), 7, 2);
lean_closure_set(v___f_47_, 0, v_toPure_45_);
lean_closure_set(v___f_47_, 1, v_toBind_43_);
lean_inc_ref(v___f_46_);
v___f_48_ = lean_alloc_closure((void*)(l_Lake_EStateT_instMonad___redArg___lam__5), 7, 2);
lean_closure_set(v___f_48_, 0, v_toPure_45_);
lean_closure_set(v___f_48_, 1, v___f_46_);
lean_inc_ref_n(v_toFunctor_44_, 2);
v___f_49_ = lean_alloc_closure((void*)(l_Lake_EStateT_instMonad___redArg___lam__9), 8, 3);
lean_closure_set(v___f_49_, 0, v_toFunctor_44_);
lean_closure_set(v___f_49_, 1, v_toPure_45_);
lean_closure_set(v___f_49_, 2, v_toBind_43_);
v___x_50_ = l_Lake_EStateT_instFunctor___redArg(v_toFunctor_44_);
v___f_51_ = lean_alloc_closure((void*)(l_Lake_EStateT_instPure___redArg___lam__0), 4, 1);
lean_closure_set(v___f_51_, 0, v_toPure_45_);
lean_inc_ref_n(v___x_50_, 2);
v___x_52_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_52_, 0, v___x_50_);
lean_ctor_set(v___x_52_, 1, v___f_51_);
lean_ctor_set(v___x_52_, 2, v___f_49_);
lean_ctor_set(v___x_52_, 3, v___f_48_);
lean_ctor_set(v___x_52_, 4, v___f_47_);
v___x_53_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_53_, 0, v___x_52_);
lean_ctor_set(v___x_53_, 1, v___f_46_);
v___f_54_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_54_, 0, v___x_50_);
v___f_55_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_55_, 0, v___x_50_);
v___x_56_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_56_, 0, v___f_54_);
lean_ctor_set(v___x_56_, 1, v___f_55_);
v___x_57_ = l_ReaderT_instMonad___redArg(v___x_53_);
v_toApplicative_58_ = lean_ctor_get(v___x_57_, 0);
v_toFunctor_59_ = lean_ctor_get(v_toApplicative_58_, 0);
v___x_60_ = lean_obj_once(&l_Lake_instMonadWorkspaceJobM___closed__18, &l_Lake_instMonadWorkspaceJobM___closed__18_once, _init_l_Lake_instMonadWorkspaceJobM___closed__18);
lean_inc_ref(v___x_56_);
v___x_61_ = l_Lake_instMonadWorkspaceOfMonadLakeOfFunctor___redArg(v___x_60_, v___x_56_);
lean_inc_ref_n(v_toFunctor_59_, 2);
v___f_62_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_62_, 0, v_toFunctor_59_);
v___f_63_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_63_, 0, v_toFunctor_59_);
v___x_64_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_64_, 0, v___f_62_);
lean_ctor_set(v___x_64_, 1, v___f_63_);
v___x_65_ = l_ReaderT_instMonad___redArg(v___x_57_);
v_toApplicative_66_ = lean_ctor_get(v___x_65_, 0);
v_toFunctor_67_ = lean_ctor_get(v_toApplicative_66_, 0);
v___x_68_ = l_Lake_instMonadLakeOfMonadWorkspaceOfFunctor___redArg(v___x_61_, v___x_56_);
v___x_69_ = lean_alloc_closure((void*)(l_ReaderT_instMonadLift___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___x_69_, 0, lean_box(0));
lean_closure_set(v___x_69_, 1, v___x_68_);
lean_inc_ref(v___x_64_);
v___x_70_ = l_Lake_instMonadWorkspaceOfMonadLakeOfFunctor___redArg(v___x_69_, v___x_64_);
lean_inc_ref_n(v_toFunctor_67_, 2);
v___f_71_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_71_, 0, v_toFunctor_67_);
v___f_72_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_72_, 0, v_toFunctor_67_);
v___x_73_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_73_, 0, v___f_71_);
lean_ctor_set(v___x_73_, 1, v___f_72_);
v___x_74_ = l_ReaderT_instMonad___redArg(v___x_65_);
v_toApplicative_75_ = lean_ctor_get(v___x_74_, 0);
v_toFunctor_76_ = lean_ctor_get(v_toApplicative_75_, 0);
v___x_77_ = l_Lake_instMonadLakeOfMonadWorkspaceOfFunctor___redArg(v___x_70_, v___x_64_);
v___x_78_ = lean_alloc_closure((void*)(l_ReaderT_instMonadLift___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___x_78_, 0, lean_box(0));
lean_closure_set(v___x_78_, 1, v___x_77_);
lean_inc_ref(v___x_73_);
v___x_79_ = l_Lake_instMonadWorkspaceOfMonadLakeOfFunctor___redArg(v___x_78_, v___x_73_);
v___x_80_ = l_Lake_instMonadLakeOfMonadWorkspaceOfFunctor___redArg(v___x_79_, v___x_73_);
v___x_81_ = lean_alloc_closure((void*)(l_ReaderT_instMonadLift___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___x_81_, 0, lean_box(0));
lean_closure_set(v___x_81_, 1, v___x_80_);
lean_inc_ref_n(v_toFunctor_76_, 2);
v___f_82_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_82_, 0, v_toFunctor_76_);
v___f_83_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_83_, 0, v_toFunctor_76_);
v___x_84_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_84_, 0, v___f_82_);
lean_ctor_set(v___x_84_, 1, v___f_83_);
lean_inc_ref_n(v___x_84_, 2);
v___x_85_ = l_Lake_instMonadWorkspaceOfMonadLakeOfFunctor___redArg(v___x_81_, v___x_84_);
v___x_86_ = l_Lake_EquipT_instFunctor___redArg(v___x_84_);
v_toApplicative_87_ = lean_ctor_get(v___x_74_, 0);
v_isSharedCheck_104_ = !lean_is_exclusive(v___x_74_);
if (v_isSharedCheck_104_ == 0)
{
lean_object* v_unused_105_; 
v_unused_105_ = lean_ctor_get(v___x_74_, 1);
lean_dec(v_unused_105_);
v___x_89_ = v___x_74_;
v_isShared_90_ = v_isSharedCheck_104_;
goto v_resetjp_88_;
}
else
{
lean_inc(v_toApplicative_87_);
lean_dec(v___x_74_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_104_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
lean_object* v_toFunctor_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___f_97_; lean_object* v___f_98_; lean_object* v___x_100_; 
v_toFunctor_91_ = lean_ctor_get(v_toApplicative_87_, 0);
lean_inc_ref_n(v_toFunctor_91_, 2);
lean_dec_ref(v_toApplicative_87_);
v___x_92_ = l_Lake_instMonadLakeOfMonadWorkspaceOfFunctor___redArg(v___x_85_, v___x_84_);
v___x_93_ = lean_alloc_closure((void*)(l_Lake_EquipT_lift___boxed), 5, 4);
lean_closure_set(v___x_93_, 0, lean_box(0));
lean_closure_set(v___x_93_, 1, lean_box(0));
lean_closure_set(v___x_93_, 2, lean_box(0));
lean_closure_set(v___x_93_, 3, v___x_92_);
lean_inc_ref(v___x_86_);
v___x_94_ = l_Lake_instMonadWorkspaceOfMonadLakeOfFunctor___redArg(v___x_93_, v___x_86_);
v___x_95_ = l_Lake_instMonadLakeOfMonadWorkspaceOfFunctor___redArg(v___x_94_, v___x_86_);
v___x_96_ = lean_alloc_closure((void*)(l_Lake_JobM_runFetchM___boxed), 9, 2);
lean_closure_set(v___x_96_, 0, lean_box(0));
lean_closure_set(v___x_96_, 1, v___x_95_);
v___f_97_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_97_, 0, v_toFunctor_91_);
v___f_98_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_98_, 0, v_toFunctor_91_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 1, v___f_98_);
lean_ctor_set(v___x_89_, 0, v___f_97_);
v___x_100_ = v___x_89_;
goto v_reusejp_99_;
}
else
{
lean_object* v_reuseFailAlloc_103_; 
v_reuseFailAlloc_103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_103_, 0, v___f_97_);
lean_ctor_set(v_reuseFailAlloc_103_, 1, v___f_98_);
v___x_100_ = v_reuseFailAlloc_103_;
goto v_reusejp_99_;
}
v_reusejp_99_:
{
lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_101_ = l_Lake_EquipT_instFunctor___redArg(v___x_100_);
v___x_102_ = l_Lake_instMonadWorkspaceOfMonadLakeOfFunctor___redArg(v___x_96_, v___x_101_);
return v___x_102_;
}
}
}
}
static uint64_t _init_l_Lake_platformTrace___closed__0(void){
_start:
{
lean_object* v___x_106_; uint64_t v___x_107_; 
v___x_106_ = l_System_Platform_target;
v___x_107_ = lean_string_hash(v___x_106_);
return v___x_107_;
}
}
static uint64_t _init_l_Lake_platformTrace___closed__1(void){
_start:
{
uint64_t v___x_108_; uint64_t v___x_109_; uint64_t v___x_110_; 
v___x_108_ = lean_uint64_once(&l_Lake_platformTrace___closed__0, &l_Lake_platformTrace___closed__0_once, _init_l_Lake_platformTrace___closed__0);
v___x_109_ = l_Lake_Hash_nil;
v___x_110_ = lean_uint64_mix_hash(v___x_109_, v___x_108_);
return v___x_110_;
}
}
static lean_object* _init_l_Lake_platformTrace___closed__2(void){
_start:
{
lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_111_ = lean_unsigned_to_nat(0u);
v___x_112_ = lean_nat_to_int(v___x_111_);
return v___x_112_;
}
}
static lean_object* _init_l_Lake_platformTrace___closed__3(void){
_start:
{
uint32_t v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_113_ = 0;
v___x_114_ = lean_obj_once(&l_Lake_platformTrace___closed__2, &l_Lake_platformTrace___closed__2_once, _init_l_Lake_platformTrace___closed__2);
v___x_115_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_115_, 0, v___x_114_);
lean_ctor_set_uint32(v___x_115_, sizeof(void*)*1, v___x_113_);
return v___x_115_;
}
}
static lean_object* _init_l_Lake_platformTrace___closed__4(void){
_start:
{
lean_object* v___x_116_; uint64_t v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_116_ = lean_obj_once(&l_Lake_platformTrace___closed__3, &l_Lake_platformTrace___closed__3_once, _init_l_Lake_platformTrace___closed__3);
v___x_117_ = lean_uint64_once(&l_Lake_platformTrace___closed__1, &l_Lake_platformTrace___closed__1_once, _init_l_Lake_platformTrace___closed__1);
v___x_118_ = lean_box(0);
v___x_119_ = l_System_Platform_target;
v___x_120_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_120_, 0, v___x_119_);
lean_ctor_set(v___x_120_, 1, v___x_118_);
lean_ctor_set(v___x_120_, 2, v___x_116_);
lean_ctor_set_uint64(v___x_120_, sizeof(void*)*3, v___x_117_);
return v___x_120_;
}
}
static lean_object* _init_l_Lake_platformTrace(void){
_start:
{
lean_object* v___x_121_; 
v___x_121_ = lean_obj_once(&l_Lake_platformTrace___closed__4, &l_Lake_platformTrace___closed__4_once, _init_l_Lake_platformTrace___closed__4);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_Lake_addPlatformTrace___redArg(lean_object* v_a_122_){
_start:
{
lean_object* v_log_124_; uint8_t v_action_125_; uint8_t v_wantsRebuild_126_; uint8_t v_canceled_127_; lean_object* v_trace_128_; lean_object* v_buildTime_129_; lean_object* v___x_131_; uint8_t v_isShared_132_; uint8_t v_isSharedCheck_140_; 
v_log_124_ = lean_ctor_get(v_a_122_, 0);
v_action_125_ = lean_ctor_get_uint8(v_a_122_, sizeof(void*)*3);
v_wantsRebuild_126_ = lean_ctor_get_uint8(v_a_122_, sizeof(void*)*3 + 1);
v_canceled_127_ = lean_ctor_get_uint8(v_a_122_, sizeof(void*)*3 + 2);
v_trace_128_ = lean_ctor_get(v_a_122_, 1);
v_buildTime_129_ = lean_ctor_get(v_a_122_, 2);
v_isSharedCheck_140_ = !lean_is_exclusive(v_a_122_);
if (v_isSharedCheck_140_ == 0)
{
v___x_131_ = v_a_122_;
v_isShared_132_ = v_isSharedCheck_140_;
goto v_resetjp_130_;
}
else
{
lean_inc(v_buildTime_129_);
lean_inc(v_trace_128_);
lean_inc(v_log_124_);
lean_dec(v_a_122_);
v___x_131_ = lean_box(0);
v_isShared_132_ = v_isSharedCheck_140_;
goto v_resetjp_130_;
}
v_resetjp_130_:
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_137_; 
v___x_133_ = l_Lake_platformTrace;
v___x_134_ = lean_box(0);
v___x_135_ = l_Lake_BuildTrace_mix(v_trace_128_, v___x_133_);
if (v_isShared_132_ == 0)
{
lean_ctor_set(v___x_131_, 1, v___x_135_);
v___x_137_ = v___x_131_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_log_124_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v___x_135_);
lean_ctor_set(v_reuseFailAlloc_139_, 2, v_buildTime_129_);
lean_ctor_set_uint8(v_reuseFailAlloc_139_, sizeof(void*)*3, v_action_125_);
lean_ctor_set_uint8(v_reuseFailAlloc_139_, sizeof(void*)*3 + 1, v_wantsRebuild_126_);
lean_ctor_set_uint8(v_reuseFailAlloc_139_, sizeof(void*)*3 + 2, v_canceled_127_);
v___x_137_ = v_reuseFailAlloc_139_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
lean_object* v___x_138_; 
v___x_138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_138_, 0, v___x_134_);
lean_ctor_set(v___x_138_, 1, v___x_137_);
return v___x_138_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_addPlatformTrace___redArg___boxed(lean_object* v_a_141_, lean_object* v_a_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l_Lake_addPlatformTrace___redArg(v_a_141_);
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l_Lake_addPlatformTrace(lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_){
_start:
{
lean_object* v_log_151_; uint8_t v_action_152_; uint8_t v_wantsRebuild_153_; uint8_t v_canceled_154_; lean_object* v_trace_155_; lean_object* v_buildTime_156_; lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_167_; 
v_log_151_ = lean_ctor_get(v_a_149_, 0);
v_action_152_ = lean_ctor_get_uint8(v_a_149_, sizeof(void*)*3);
v_wantsRebuild_153_ = lean_ctor_get_uint8(v_a_149_, sizeof(void*)*3 + 1);
v_canceled_154_ = lean_ctor_get_uint8(v_a_149_, sizeof(void*)*3 + 2);
v_trace_155_ = lean_ctor_get(v_a_149_, 1);
v_buildTime_156_ = lean_ctor_get(v_a_149_, 2);
v_isSharedCheck_167_ = !lean_is_exclusive(v_a_149_);
if (v_isSharedCheck_167_ == 0)
{
v___x_158_ = v_a_149_;
v_isShared_159_ = v_isSharedCheck_167_;
goto v_resetjp_157_;
}
else
{
lean_inc(v_buildTime_156_);
lean_inc(v_trace_155_);
lean_inc(v_log_151_);
lean_dec(v_a_149_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_167_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_164_; 
v___x_160_ = l_Lake_platformTrace;
v___x_161_ = lean_box(0);
v___x_162_ = l_Lake_BuildTrace_mix(v_trace_155_, v___x_160_);
if (v_isShared_159_ == 0)
{
lean_ctor_set(v___x_158_, 1, v___x_162_);
v___x_164_ = v___x_158_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v_log_151_);
lean_ctor_set(v_reuseFailAlloc_166_, 1, v___x_162_);
lean_ctor_set(v_reuseFailAlloc_166_, 2, v_buildTime_156_);
lean_ctor_set_uint8(v_reuseFailAlloc_166_, sizeof(void*)*3, v_action_152_);
lean_ctor_set_uint8(v_reuseFailAlloc_166_, sizeof(void*)*3 + 1, v_wantsRebuild_153_);
lean_ctor_set_uint8(v_reuseFailAlloc_166_, sizeof(void*)*3 + 2, v_canceled_154_);
v___x_164_ = v_reuseFailAlloc_166_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
lean_object* v___x_165_; 
v___x_165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_165_, 0, v___x_161_);
lean_ctor_set(v___x_165_, 1, v___x_164_);
return v___x_165_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_addPlatformTrace___boxed(lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_){
_start:
{
lean_object* v_res_175_; 
v_res_175_ = l_Lake_addPlatformTrace(v_a_168_, v_a_169_, v_a_170_, v_a_171_, v_a_172_, v_a_173_);
lean_dec_ref(v_a_172_);
lean_dec_ref(v_a_171_);
lean_dec(v_a_170_);
lean_dec(v_a_169_);
lean_dec_ref(v_a_168_);
return v_res_175_;
}
}
LEAN_EXPORT lean_object* l_Lake_addLeanTrace___redArg(lean_object* v_a_176_, lean_object* v_a_177_){
_start:
{
lean_object* v_log_179_; uint8_t v_action_180_; uint8_t v_wantsRebuild_181_; uint8_t v_canceled_182_; lean_object* v_trace_183_; lean_object* v_buildTime_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_195_; 
v_log_179_ = lean_ctor_get(v_a_177_, 0);
v_action_180_ = lean_ctor_get_uint8(v_a_177_, sizeof(void*)*3);
v_wantsRebuild_181_ = lean_ctor_get_uint8(v_a_177_, sizeof(void*)*3 + 1);
v_canceled_182_ = lean_ctor_get_uint8(v_a_177_, sizeof(void*)*3 + 2);
v_trace_183_ = lean_ctor_get(v_a_177_, 1);
v_buildTime_184_ = lean_ctor_get(v_a_177_, 2);
v_isSharedCheck_195_ = !lean_is_exclusive(v_a_177_);
if (v_isSharedCheck_195_ == 0)
{
v___x_186_ = v_a_177_;
v_isShared_187_ = v_isSharedCheck_195_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_buildTime_184_);
lean_inc(v_trace_183_);
lean_inc(v_log_179_);
lean_dec(v_a_177_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_195_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v_leanTrace_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_192_; 
v_leanTrace_188_ = lean_ctor_get(v_a_176_, 2);
v___x_189_ = lean_box(0);
lean_inc_ref(v_leanTrace_188_);
v___x_190_ = l_Lake_BuildTrace_mix(v_trace_183_, v_leanTrace_188_);
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 1, v___x_190_);
v___x_192_ = v___x_186_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v_log_179_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v___x_190_);
lean_ctor_set(v_reuseFailAlloc_194_, 2, v_buildTime_184_);
lean_ctor_set_uint8(v_reuseFailAlloc_194_, sizeof(void*)*3, v_action_180_);
lean_ctor_set_uint8(v_reuseFailAlloc_194_, sizeof(void*)*3 + 1, v_wantsRebuild_181_);
lean_ctor_set_uint8(v_reuseFailAlloc_194_, sizeof(void*)*3 + 2, v_canceled_182_);
v___x_192_ = v_reuseFailAlloc_194_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
lean_object* v___x_193_; 
v___x_193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_193_, 0, v___x_189_);
lean_ctor_set(v___x_193_, 1, v___x_192_);
return v___x_193_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_addLeanTrace___redArg___boxed(lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_){
_start:
{
lean_object* v_res_199_; 
v_res_199_ = l_Lake_addLeanTrace___redArg(v_a_196_, v_a_197_);
lean_dec_ref(v_a_196_);
return v_res_199_;
}
}
LEAN_EXPORT lean_object* l_Lake_addLeanTrace(lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_){
_start:
{
lean_object* v_log_207_; uint8_t v_action_208_; uint8_t v_wantsRebuild_209_; uint8_t v_canceled_210_; lean_object* v_trace_211_; lean_object* v_buildTime_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_223_; 
v_log_207_ = lean_ctor_get(v_a_205_, 0);
v_action_208_ = lean_ctor_get_uint8(v_a_205_, sizeof(void*)*3);
v_wantsRebuild_209_ = lean_ctor_get_uint8(v_a_205_, sizeof(void*)*3 + 1);
v_canceled_210_ = lean_ctor_get_uint8(v_a_205_, sizeof(void*)*3 + 2);
v_trace_211_ = lean_ctor_get(v_a_205_, 1);
v_buildTime_212_ = lean_ctor_get(v_a_205_, 2);
v_isSharedCheck_223_ = !lean_is_exclusive(v_a_205_);
if (v_isSharedCheck_223_ == 0)
{
v___x_214_ = v_a_205_;
v_isShared_215_ = v_isSharedCheck_223_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_buildTime_212_);
lean_inc(v_trace_211_);
lean_inc(v_log_207_);
lean_dec(v_a_205_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_223_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
lean_object* v_leanTrace_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_220_; 
v_leanTrace_216_ = lean_ctor_get(v_a_204_, 2);
v___x_217_ = lean_box(0);
lean_inc_ref(v_leanTrace_216_);
v___x_218_ = l_Lake_BuildTrace_mix(v_trace_211_, v_leanTrace_216_);
if (v_isShared_215_ == 0)
{
lean_ctor_set(v___x_214_, 1, v___x_218_);
v___x_220_ = v___x_214_;
goto v_reusejp_219_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v_log_207_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v___x_218_);
lean_ctor_set(v_reuseFailAlloc_222_, 2, v_buildTime_212_);
lean_ctor_set_uint8(v_reuseFailAlloc_222_, sizeof(void*)*3, v_action_208_);
lean_ctor_set_uint8(v_reuseFailAlloc_222_, sizeof(void*)*3 + 1, v_wantsRebuild_209_);
lean_ctor_set_uint8(v_reuseFailAlloc_222_, sizeof(void*)*3 + 2, v_canceled_210_);
v___x_220_ = v_reuseFailAlloc_222_;
goto v_reusejp_219_;
}
v_reusejp_219_:
{
lean_object* v___x_221_; 
v___x_221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_221_, 0, v___x_217_);
lean_ctor_set(v___x_221_, 1, v___x_220_);
return v___x_221_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_addLeanTrace___boxed(lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l_Lake_addLeanTrace(v_a_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_, v_a_229_);
lean_dec_ref(v_a_228_);
lean_dec_ref(v_a_227_);
lean_dec(v_a_226_);
lean_dec(v_a_225_);
lean_dec_ref(v_a_224_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l_Lake_addPureTrace___redArg(lean_object* v_inst_233_, lean_object* v_inst_234_, lean_object* v_a_235_, lean_object* v_caption_236_, lean_object* v_a_237_){
_start:
{
lean_object* v_log_239_; uint8_t v_action_240_; uint8_t v_wantsRebuild_241_; uint8_t v_canceled_242_; lean_object* v_trace_243_; lean_object* v_buildTime_244_; lean_object* v___x_246_; uint8_t v_isShared_247_; uint8_t v_isSharedCheck_263_; 
v_log_239_ = lean_ctor_get(v_a_237_, 0);
v_action_240_ = lean_ctor_get_uint8(v_a_237_, sizeof(void*)*3);
v_wantsRebuild_241_ = lean_ctor_get_uint8(v_a_237_, sizeof(void*)*3 + 1);
v_canceled_242_ = lean_ctor_get_uint8(v_a_237_, sizeof(void*)*3 + 2);
v_trace_243_ = lean_ctor_get(v_a_237_, 1);
v_buildTime_244_ = lean_ctor_get(v_a_237_, 2);
v_isSharedCheck_263_ = !lean_is_exclusive(v_a_237_);
if (v_isSharedCheck_263_ == 0)
{
v___x_246_ = v_a_237_;
v_isShared_247_ = v_isSharedCheck_263_;
goto v_resetjp_245_;
}
else
{
lean_inc(v_buildTime_244_);
lean_inc(v_trace_243_);
lean_inc(v_log_239_);
lean_dec(v_a_237_);
v___x_246_ = lean_box(0);
v_isShared_247_ = v_isSharedCheck_263_;
goto v_resetjp_245_;
}
v_resetjp_245_:
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; uint64_t v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_260_; 
lean_inc(v_a_235_);
v___x_248_ = lean_apply_1(v_inst_234_, v_a_235_);
v___x_249_ = ((lean_object*)(l_Lake_addPureTrace___redArg___closed__0));
v___x_250_ = lean_string_append(v_caption_236_, v___x_249_);
v___x_251_ = lean_apply_1(v_inst_233_, v_a_235_);
v___x_252_ = lean_string_append(v___x_250_, v___x_251_);
lean_dec_ref(v___x_251_);
v___x_253_ = lean_box(0);
v___x_254_ = lean_obj_once(&l_Lake_platformTrace___closed__3, &l_Lake_platformTrace___closed__3_once, _init_l_Lake_platformTrace___closed__3);
v___x_255_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_255_, 0, v___x_252_);
lean_ctor_set(v___x_255_, 1, v___x_253_);
lean_ctor_set(v___x_255_, 2, v___x_254_);
v___x_256_ = lean_unbox_uint64(v___x_248_);
lean_dec_ref(v___x_248_);
lean_ctor_set_uint64(v___x_255_, sizeof(void*)*3, v___x_256_);
v___x_257_ = lean_box(0);
v___x_258_ = l_Lake_BuildTrace_mix(v_trace_243_, v___x_255_);
if (v_isShared_247_ == 0)
{
lean_ctor_set(v___x_246_, 1, v___x_258_);
v___x_260_ = v___x_246_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v_log_239_);
lean_ctor_set(v_reuseFailAlloc_262_, 1, v___x_258_);
lean_ctor_set(v_reuseFailAlloc_262_, 2, v_buildTime_244_);
lean_ctor_set_uint8(v_reuseFailAlloc_262_, sizeof(void*)*3, v_action_240_);
lean_ctor_set_uint8(v_reuseFailAlloc_262_, sizeof(void*)*3 + 1, v_wantsRebuild_241_);
lean_ctor_set_uint8(v_reuseFailAlloc_262_, sizeof(void*)*3 + 2, v_canceled_242_);
v___x_260_ = v_reuseFailAlloc_262_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
lean_object* v___x_261_; 
v___x_261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_261_, 0, v___x_257_);
lean_ctor_set(v___x_261_, 1, v___x_260_);
return v___x_261_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_addPureTrace___redArg___boxed(lean_object* v_inst_264_, lean_object* v_inst_265_, lean_object* v_a_266_, lean_object* v_caption_267_, lean_object* v_a_268_, lean_object* v_a_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l_Lake_addPureTrace___redArg(v_inst_264_, v_inst_265_, v_a_266_, v_caption_267_, v_a_268_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_Lake_addPureTrace(lean_object* v_00_u03b1_271_, lean_object* v_inst_272_, lean_object* v_inst_273_, lean_object* v_a_274_, lean_object* v_caption_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_){
_start:
{
lean_object* v_log_283_; uint8_t v_action_284_; uint8_t v_wantsRebuild_285_; uint8_t v_canceled_286_; lean_object* v_trace_287_; lean_object* v_buildTime_288_; lean_object* v___x_290_; uint8_t v_isShared_291_; uint8_t v_isSharedCheck_307_; 
v_log_283_ = lean_ctor_get(v_a_281_, 0);
v_action_284_ = lean_ctor_get_uint8(v_a_281_, sizeof(void*)*3);
v_wantsRebuild_285_ = lean_ctor_get_uint8(v_a_281_, sizeof(void*)*3 + 1);
v_canceled_286_ = lean_ctor_get_uint8(v_a_281_, sizeof(void*)*3 + 2);
v_trace_287_ = lean_ctor_get(v_a_281_, 1);
v_buildTime_288_ = lean_ctor_get(v_a_281_, 2);
v_isSharedCheck_307_ = !lean_is_exclusive(v_a_281_);
if (v_isSharedCheck_307_ == 0)
{
v___x_290_ = v_a_281_;
v_isShared_291_ = v_isSharedCheck_307_;
goto v_resetjp_289_;
}
else
{
lean_inc(v_buildTime_288_);
lean_inc(v_trace_287_);
lean_inc(v_log_283_);
lean_dec(v_a_281_);
v___x_290_ = lean_box(0);
v_isShared_291_ = v_isSharedCheck_307_;
goto v_resetjp_289_;
}
v_resetjp_289_:
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; uint64_t v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_304_; 
lean_inc(v_a_274_);
v___x_292_ = lean_apply_1(v_inst_273_, v_a_274_);
v___x_293_ = ((lean_object*)(l_Lake_addPureTrace___redArg___closed__0));
v___x_294_ = lean_string_append(v_caption_275_, v___x_293_);
v___x_295_ = lean_apply_1(v_inst_272_, v_a_274_);
v___x_296_ = lean_string_append(v___x_294_, v___x_295_);
lean_dec_ref(v___x_295_);
v___x_297_ = lean_box(0);
v___x_298_ = lean_obj_once(&l_Lake_platformTrace___closed__3, &l_Lake_platformTrace___closed__3_once, _init_l_Lake_platformTrace___closed__3);
v___x_299_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_299_, 0, v___x_296_);
lean_ctor_set(v___x_299_, 1, v___x_297_);
lean_ctor_set(v___x_299_, 2, v___x_298_);
v___x_300_ = lean_unbox_uint64(v___x_292_);
lean_dec_ref(v___x_292_);
lean_ctor_set_uint64(v___x_299_, sizeof(void*)*3, v___x_300_);
v___x_301_ = lean_box(0);
v___x_302_ = l_Lake_BuildTrace_mix(v_trace_287_, v___x_299_);
if (v_isShared_291_ == 0)
{
lean_ctor_set(v___x_290_, 1, v___x_302_);
v___x_304_ = v___x_290_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v_log_283_);
lean_ctor_set(v_reuseFailAlloc_306_, 1, v___x_302_);
lean_ctor_set(v_reuseFailAlloc_306_, 2, v_buildTime_288_);
lean_ctor_set_uint8(v_reuseFailAlloc_306_, sizeof(void*)*3, v_action_284_);
lean_ctor_set_uint8(v_reuseFailAlloc_306_, sizeof(void*)*3 + 1, v_wantsRebuild_285_);
lean_ctor_set_uint8(v_reuseFailAlloc_306_, sizeof(void*)*3 + 2, v_canceled_286_);
v___x_304_ = v_reuseFailAlloc_306_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
lean_object* v___x_305_; 
v___x_305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_301_);
lean_ctor_set(v___x_305_, 1, v___x_304_);
return v___x_305_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_addPureTrace___boxed(lean_object* v_00_u03b1_308_, lean_object* v_inst_309_, lean_object* v_inst_310_, lean_object* v_a_311_, lean_object* v_caption_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_){
_start:
{
lean_object* v_res_320_; 
v_res_320_ = l_Lake_addPureTrace(v_00_u03b1_308_, v_inst_309_, v_inst_310_, v_a_311_, v_caption_312_, v_a_313_, v_a_314_, v_a_315_, v_a_316_, v_a_317_, v_a_318_);
lean_dec_ref(v_a_317_);
lean_dec_ref(v_a_316_);
lean_dec(v_a_315_);
lean_dec(v_a_314_);
lean_dec_ref(v_a_313_);
return v_res_320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lake_BuildMetadata_toJson_spec__1(lean_object* v_x_323_){
_start:
{
if (!lean_is_scalar(v_x_323_))
{
lean_object* v_val_325_; 
v_val_325_ = lean_ctor_get(v_x_323_, 0);
lean_inc(v_val_325_);
return v_val_325_;
}
else
{
lean_object* v___x_324_; 
v___x_324_ = lean_box(0);
return v___x_324_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lake_BuildMetadata_toJson_spec__1___boxed(lean_object* v_x_326_){
_start:
{
lean_object* v_res_327_; 
v_res_327_ = l_Lean_Option_toJson___at___00Lake_BuildMetadata_toJson_spec__1(v_x_326_);
lean_dec(v_x_326_);
return v_res_327_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__2_spec__4(size_t v_sz_328_, size_t v_i_329_, lean_object* v_bs_330_){
_start:
{
uint8_t v___x_331_; 
v___x_331_ = lean_usize_dec_lt(v_i_329_, v_sz_328_);
if (v___x_331_ == 0)
{
return v_bs_330_;
}
else
{
lean_object* v_v_332_; lean_object* v___x_333_; lean_object* v_bs_x27_334_; lean_object* v___x_335_; size_t v___x_336_; size_t v___x_337_; lean_object* v___x_338_; 
v_v_332_ = lean_array_uget(v_bs_330_, v_i_329_);
v___x_333_ = lean_unsigned_to_nat(0u);
v_bs_x27_334_ = lean_array_uset(v_bs_330_, v_i_329_, v___x_333_);
v___x_335_ = l_Lake_instToJsonLogEntry_toJson(v_v_332_);
lean_dec(v_v_332_);
v___x_336_ = ((size_t)1ULL);
v___x_337_ = lean_usize_add(v_i_329_, v___x_336_);
v___x_338_ = lean_array_uset(v_bs_x27_334_, v_i_329_, v___x_335_);
v_i_329_ = v___x_337_;
v_bs_330_ = v___x_338_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__2_spec__4___boxed(lean_object* v_sz_340_, lean_object* v_i_341_, lean_object* v_bs_342_){
_start:
{
size_t v_sz_boxed_343_; size_t v_i_boxed_344_; lean_object* v_res_345_; 
v_sz_boxed_343_ = lean_unbox_usize(v_sz_340_);
lean_dec(v_sz_340_);
v_i_boxed_344_ = lean_unbox_usize(v_i_341_);
lean_dec(v_i_341_);
v_res_345_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__2_spec__4(v_sz_boxed_343_, v_i_boxed_344_, v_bs_342_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__2(lean_object* v_a_346_){
_start:
{
size_t v_sz_347_; size_t v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v_sz_347_ = lean_array_size(v_a_346_);
v___x_348_ = ((size_t)0ULL);
v___x_349_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__2_spec__4(v_sz_347_, v___x_348_, v_a_346_);
v___x_350_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_350_, 0, v___x_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Prod_toJson___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__0_spec__0(lean_object* v_x_351_){
_start:
{
lean_object* v_fst_352_; lean_object* v_snd_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; 
v_fst_352_ = lean_ctor_get(v_x_351_, 0);
lean_inc(v_fst_352_);
v_snd_353_ = lean_ctor_get(v_x_351_, 1);
lean_inc(v_snd_353_);
lean_dec_ref(v_x_351_);
v___x_354_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_354_, 0, v_fst_352_);
v___x_355_ = lean_unsigned_to_nat(2u);
v___x_356_ = lean_mk_empty_array_with_capacity(v___x_355_);
v___x_357_ = lean_array_push(v___x_356_, v___x_354_);
v___x_358_ = lean_array_push(v___x_357_, v_snd_353_);
v___x_359_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_359_, 0, v___x_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__0_spec__1(size_t v_sz_360_, size_t v_i_361_, lean_object* v_bs_362_){
_start:
{
uint8_t v___x_363_; 
v___x_363_ = lean_usize_dec_lt(v_i_361_, v_sz_360_);
if (v___x_363_ == 0)
{
return v_bs_362_;
}
else
{
lean_object* v_v_364_; lean_object* v___x_365_; lean_object* v_bs_x27_366_; lean_object* v___x_367_; size_t v___x_368_; size_t v___x_369_; lean_object* v___x_370_; 
v_v_364_ = lean_array_uget(v_bs_362_, v_i_361_);
v___x_365_ = lean_unsigned_to_nat(0u);
v_bs_x27_366_ = lean_array_uset(v_bs_362_, v_i_361_, v___x_365_);
v___x_367_ = l_Lean_Prod_toJson___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__0_spec__0(v_v_364_);
v___x_368_ = ((size_t)1ULL);
v___x_369_ = lean_usize_add(v_i_361_, v___x_368_);
v___x_370_ = lean_array_uset(v_bs_x27_366_, v_i_361_, v___x_367_);
v_i_361_ = v___x_369_;
v_bs_362_ = v___x_370_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__0_spec__1___boxed(lean_object* v_sz_372_, lean_object* v_i_373_, lean_object* v_bs_374_){
_start:
{
size_t v_sz_boxed_375_; size_t v_i_boxed_376_; lean_object* v_res_377_; 
v_sz_boxed_375_ = lean_unbox_usize(v_sz_372_);
lean_dec(v_sz_372_);
v_i_boxed_376_ = lean_unbox_usize(v_i_373_);
lean_dec(v_i_373_);
v_res_377_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__0_spec__1(v_sz_boxed_375_, v_i_boxed_376_, v_bs_374_);
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__0(lean_object* v_a_378_){
_start:
{
size_t v_sz_379_; size_t v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
v_sz_379_ = lean_array_size(v_a_378_);
v___x_380_ = ((size_t)0ULL);
v___x_381_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__0_spec__1(v_sz_379_, v___x_380_, v_a_378_);
v___x_382_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_382_, 0, v___x_381_);
return v___x_382_;
}
}
static lean_object* _init_l_Lake_BuildMetadata_toJson___closed__2(void){
_start:
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_386_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__1));
v___x_387_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__0));
v___x_388_ = lean_box(1);
v___x_389_ = l_Lake_JsonObject_insertJson(v___x_388_, v___x_387_, v___x_386_);
return v___x_389_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_toJson(lean_object* v_self_395_){
_start:
{
uint64_t v_depHash_396_; lean_object* v_inputs_397_; lean_object* v_outputs_x3f_398_; lean_object* v_log_399_; uint8_t v_synthetic_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; 
v_depHash_396_ = lean_ctor_get_uint64(v_self_395_, sizeof(void*)*3);
v_inputs_397_ = lean_ctor_get(v_self_395_, 0);
lean_inc_ref(v_inputs_397_);
v_outputs_x3f_398_ = lean_ctor_get(v_self_395_, 1);
lean_inc(v_outputs_x3f_398_);
v_log_399_ = lean_ctor_get(v_self_395_, 2);
lean_inc_ref(v_log_399_);
v_synthetic_400_ = lean_ctor_get_uint8(v_self_395_, sizeof(void*)*3 + 8);
lean_dec_ref(v_self_395_);
v___x_401_ = lean_obj_once(&l_Lake_BuildMetadata_toJson___closed__2, &l_Lake_BuildMetadata_toJson___closed__2_once, _init_l_Lake_BuildMetadata_toJson___closed__2);
v___x_402_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__3));
v___x_403_ = l_Lake_lowerHexUInt64(v_depHash_396_);
v___x_404_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_404_, 0, v___x_403_);
v___x_405_ = l_Lake_JsonObject_insertJson(v___x_401_, v___x_402_, v___x_404_);
v___x_406_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__4));
v___x_407_ = l_Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__0(v_inputs_397_);
v___x_408_ = l_Lake_JsonObject_insertJson(v___x_405_, v___x_406_, v___x_407_);
v___x_409_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__5));
v___x_410_ = l_Lean_Option_toJson___at___00Lake_BuildMetadata_toJson_spec__1(v_outputs_x3f_398_);
lean_dec(v_outputs_x3f_398_);
v___x_411_ = l_Lake_JsonObject_insertJson(v___x_408_, v___x_409_, v___x_410_);
v___x_412_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__6));
v___x_413_ = l_Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__2(v_log_399_);
v___x_414_ = l_Lake_JsonObject_insertJson(v___x_411_, v___x_412_, v___x_413_);
v___x_415_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__7));
v___x_416_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_416_, 0, v_synthetic_400_);
v___x_417_ = l_Lake_JsonObject_insertJson(v___x_414_, v___x_415_, v___x_416_);
v___x_418_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_418_, 0, v___x_417_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_ofStub(uint64_t v_hash_423_){
_start:
{
lean_object* v___x_424_; lean_object* v___x_425_; uint8_t v___x_426_; lean_object* v___x_427_; 
v___x_424_ = ((lean_object*)(l_Lake_BuildMetadata_ofStub___closed__0));
v___x_425_ = lean_box(0);
v___x_426_ = 0;
v___x_427_ = lean_alloc_ctor(0, 3, 9);
lean_ctor_set(v___x_427_, 0, v___x_424_);
lean_ctor_set(v___x_427_, 1, v___x_425_);
lean_ctor_set(v___x_427_, 2, v___x_424_);
lean_ctor_set_uint64(v___x_427_, sizeof(void*)*3, v_hash_423_);
lean_ctor_set_uint8(v___x_427_, sizeof(void*)*3 + 8, v___x_426_);
return v___x_427_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_ofStub___boxed(lean_object* v_hash_428_){
_start:
{
uint64_t v_hash_boxed_429_; lean_object* v_res_430_; 
v_hash_boxed_429_ = lean_unbox_uint64(v_hash_428_);
lean_dec_ref(v_hash_428_);
v_res_430_ = l_Lake_BuildMetadata_ofStub(v_hash_boxed_429_);
return v_res_430_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__0(lean_object* v_x_433_){
_start:
{
if (lean_obj_tag(v_x_433_) == 0)
{
lean_object* v___x_434_; 
v___x_434_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__0___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_434_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_434_);
lean_dec_ref(v___x_434_);
return _res;
}
else
{
lean_object* v___y_435_; uint8_t v___y_436_; 
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v_x_433_);
v___y_435_ = _res.v0;
v___y_436_ = _res.v1;
}
if (v___y_436_ == 0)
{
uint8_t v_tag_437_; 
v_tag_437_ = 0;
struct lean_results_1 _res = {v___y_435_, v_tag_437_};
return _res;
}
else
{
lean_object* v___x_438_; uint8_t v_tag_439_; 
v___x_438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_438_, 0, v___y_435_);
v_tag_439_ = 1;
struct lean_results_1 _res = {v___x_438_, v_tag_439_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__0___boxed(lean_object* v_x_440_){
_start:
{
lean_object* v_res_441_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__0(v_x_440_);
v_res_441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_441_, 0, _res.v0);
}
lean_dec(v_x_440_);
return v_res_441_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7(lean_object* v_x_444_){
_start:
{
lean_object* v_j_446_; 
if (lean_obj_tag(v_x_444_) == 4)
{
lean_object* v_elems_454_; lean_object* v___x_455_; lean_object* v___x_456_; uint8_t v___x_457_; 
v_elems_454_ = lean_ctor_get(v_x_444_, 0);
v___x_455_ = lean_array_get_size(v_elems_454_);
v___x_456_ = lean_unsigned_to_nat(2u);
v___x_457_ = lean_nat_dec_eq(v___x_455_, v___x_456_);
if (v___x_457_ == 0)
{
v_j_446_ = v_x_444_;
goto v___jp_445_;
}
else
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___y_460_; uint8_t v___y_461_; 
lean_inc_ref(v_elems_454_);
lean_dec_ref_known(v_x_444_, 1);
v___x_458_ = lean_unsigned_to_nat(0u);
v___x_459_ = lean_array_fget_borrowed(v_elems_454_, v___x_458_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_459_);
v___y_460_ = _res.v0;
v___y_461_ = _res.v1;
}
if (v___y_461_ == 0)
{
uint8_t v_tag_462_; 
lean_dec_ref(v_elems_454_);
v_tag_462_ = 0;
struct lean_results_1 _res = {v___y_460_, v_tag_462_};
return _res;
}
else
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; uint8_t v_tag_466_; 
v___x_463_ = lean_unsigned_to_nat(1u);
v___x_464_ = lean_array_fget(v_elems_454_, v___x_463_);
lean_dec_ref(v_elems_454_);
v___x_465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_465_, 0, v___y_460_);
lean_ctor_set(v___x_465_, 1, v___x_464_);
v_tag_466_ = 1;
struct lean_results_1 _res = {v___x_465_, v_tag_466_};
return _res;
}
}
}
else
{
v_j_446_ = v_x_444_;
goto v___jp_445_;
}
v___jp_445_:
{
lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; uint8_t v_tag_453_; 
v___x_447_ = ((lean_object*)(l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7___closed__0));
v___x_448_ = lean_unsigned_to_nat(80u);
v___x_449_ = l_Lean_Json_pretty(v_j_446_, v___x_448_);
v___x_450_ = lean_string_append(v___x_447_, v___x_449_);
lean_dec_ref(v___x_449_);
v___x_451_ = ((lean_object*)(l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7___closed__1));
v___x_452_ = lean_string_append(v___x_450_, v___x_451_);
v_tag_453_ = 0;
struct lean_results_1 _res = {v___x_452_, v_tag_453_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7___boxed(lean_object* v_x_467_){
_start:
{
lean_object* v_res_468_; 
{
struct lean_results_1 _res = l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7(v_x_467_);
v_res_468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_468_, 0, _res.v0);
}
return v_res_468_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__8(size_t v_sz_469_, size_t v_i_470_, lean_object* v_bs_471_){
_start:
{
uint8_t v___x_472_; 
v___x_472_ = lean_usize_dec_lt(v_i_470_, v_sz_469_);
if (v___x_472_ == 0)
{
uint8_t v_tag_473_; 
v_tag_473_ = 1;
struct lean_results_1 _res = {v_bs_471_, v_tag_473_};
return _res;
}
else
{
lean_object* v_v_474_; lean_object* v___y_475_; uint8_t v___y_476_; 
v_v_474_ = lean_array_uget_borrowed(v_bs_471_, v_i_470_);
lean_inc(v_v_474_);
{
struct lean_results_1 _res = l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7(v_v_474_);
v___y_475_ = _res.v0;
v___y_476_ = _res.v1;
}
if (v___y_476_ == 0)
{
uint8_t v_tag_477_; 
lean_dec_ref(v_bs_471_);
v_tag_477_ = 0;
struct lean_results_1 _res = {v___y_475_, v_tag_477_};
return _res;
}
else
{
lean_object* v___x_478_; lean_object* v_bs_x27_479_; size_t v___x_480_; size_t v___x_481_; lean_object* v___x_482_; 
v___x_478_ = lean_unsigned_to_nat(0u);
v_bs_x27_479_ = lean_array_uset(v_bs_471_, v_i_470_, v___x_478_);
v___x_480_ = ((size_t)1ULL);
v___x_481_ = lean_usize_add(v_i_470_, v___x_480_);
v___x_482_ = lean_array_uset(v_bs_x27_479_, v_i_470_, v___y_475_);
v_i_470_ = v___x_481_;
v_bs_471_ = v___x_482_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__8___boxed(lean_object* v_sz_485_, lean_object* v_i_486_, lean_object* v_bs_487_){
_start:
{
size_t v_sz_boxed_488_; size_t v_i_boxed_489_; lean_object* v_res_490_; 
v_sz_boxed_488_ = lean_unbox_usize(v_sz_485_);
lean_dec(v_sz_485_);
v_i_boxed_489_ = lean_unbox_usize(v_i_486_);
lean_dec(v_i_486_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__8(v_sz_boxed_488_, v_i_boxed_489_, v_bs_487_);
v_res_490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_490_, 0, _res.v0);
}
return v_res_490_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5(lean_object* v_x_492_){
_start:
{
if (lean_obj_tag(v_x_492_) == 4)
{
lean_object* v_elems_493_; size_t v_sz_494_; size_t v___x_495_; 
v_elems_493_ = lean_ctor_get(v_x_492_, 0);
lean_inc_ref(v_elems_493_);
lean_dec_ref_known(v_x_492_, 1);
v_sz_494_ = lean_array_size(v_elems_493_);
v___x_495_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__8(v_sz_494_, v___x_495_, v_elems_493_);
}
else
{
lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; uint8_t v_tag_504_; 
v___x_498_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5___closed__0));
v___x_499_ = lean_unsigned_to_nat(80u);
v___x_500_ = l_Lean_Json_pretty(v_x_492_, v___x_499_);
v___x_501_ = lean_string_append(v___x_498_, v___x_500_);
lean_dec_ref(v___x_500_);
v___x_502_ = ((lean_object*)(l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7___closed__1));
v___x_503_ = lean_string_append(v___x_501_, v___x_502_);
v_tag_504_ = 0;
struct lean_results_1 _res = {v___x_503_, v_tag_504_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5___boxed(lean_object* v_x_505_){
_start:
{
lean_object* v_res_506_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5(v_x_505_);
v_res_506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_506_, 0, _res.v0);
}
return v_res_506_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3(lean_object* v_x_509_){
_start:
{
if (lean_obj_tag(v_x_509_) == 0)
{
lean_object* v___x_510_; 
v___x_510_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_510_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_510_);
lean_dec_ref(v___x_510_);
return _res;
}
else
{
lean_object* v___y_511_; uint8_t v___y_512_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5(v_x_509_);
v___y_511_ = _res.v0;
v___y_512_ = _res.v1;
}
if (v___y_512_ == 0)
{
uint8_t v_tag_513_; 
v_tag_513_ = 0;
struct lean_results_1 _res = {v___y_511_, v_tag_513_};
return _res;
}
else
{
lean_object* v___x_514_; uint8_t v_tag_515_; 
v___x_514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_514_, 0, v___y_511_);
v_tag_515_ = 1;
struct lean_results_1 _res = {v___x_514_, v_tag_515_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3___boxed(lean_object* v_x_516_){
_start:
{
lean_object* v_res_517_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3(v_x_516_);
v_res_517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_517_, 0, _res.v0);
}
return v_res_517_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1_spec__1_spec__2(size_t v_sz_518_, size_t v_i_519_, lean_object* v_bs_520_){
_start:
{
uint8_t v___x_521_; 
v___x_521_ = lean_usize_dec_lt(v_i_519_, v_sz_518_);
if (v___x_521_ == 0)
{
uint8_t v_tag_522_; 
v_tag_522_ = 1;
struct lean_results_1 _res = {v_bs_520_, v_tag_522_};
return _res;
}
else
{
lean_object* v_v_523_; lean_object* v___y_524_; uint8_t v___y_525_; 
v_v_523_ = lean_array_uget_borrowed(v_bs_520_, v_i_519_);
{
struct lean_results_1 _res = l_Lake_instFromJsonLogEntry_fromJson(v_v_523_);
v___y_524_ = _res.v0;
v___y_525_ = _res.v1;
}
if (v___y_525_ == 0)
{
uint8_t v_tag_526_; 
lean_dec_ref(v_bs_520_);
v_tag_526_ = 0;
struct lean_results_1 _res = {v___y_524_, v_tag_526_};
return _res;
}
else
{
lean_object* v___x_527_; lean_object* v_bs_x27_528_; size_t v___x_529_; size_t v___x_530_; lean_object* v___x_531_; 
v___x_527_ = lean_unsigned_to_nat(0u);
v_bs_x27_528_ = lean_array_uset(v_bs_520_, v_i_519_, v___x_527_);
v___x_529_ = ((size_t)1ULL);
v___x_530_ = lean_usize_add(v_i_519_, v___x_529_);
v___x_531_ = lean_array_uset(v_bs_x27_528_, v_i_519_, v___y_524_);
v_i_519_ = v___x_530_;
v_bs_520_ = v___x_531_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1_spec__1_spec__2___boxed(lean_object* v_sz_534_, lean_object* v_i_535_, lean_object* v_bs_536_){
_start:
{
size_t v_sz_boxed_537_; size_t v_i_boxed_538_; lean_object* v_res_539_; 
v_sz_boxed_537_ = lean_unbox_usize(v_sz_534_);
lean_dec(v_sz_534_);
v_i_boxed_538_ = lean_unbox_usize(v_i_535_);
lean_dec(v_i_535_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1_spec__1_spec__2(v_sz_boxed_537_, v_i_boxed_538_, v_bs_536_);
v_res_539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_539_, 0, _res.v0);
}
return v_res_539_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1_spec__1(lean_object* v_x_540_){
_start:
{
if (lean_obj_tag(v_x_540_) == 4)
{
lean_object* v_elems_541_; size_t v_sz_542_; size_t v___x_543_; 
v_elems_541_ = lean_ctor_get(v_x_540_, 0);
lean_inc_ref(v_elems_541_);
lean_dec_ref_known(v_x_540_, 1);
v_sz_542_ = lean_array_size(v_elems_541_);
v___x_543_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1_spec__1_spec__2(v_sz_542_, v___x_543_, v_elems_541_);
}
else
{
lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; uint8_t v_tag_552_; 
v___x_546_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5___closed__0));
v___x_547_ = lean_unsigned_to_nat(80u);
v___x_548_ = l_Lean_Json_pretty(v_x_540_, v___x_547_);
v___x_549_ = lean_string_append(v___x_546_, v___x_548_);
lean_dec_ref(v___x_548_);
v___x_550_ = ((lean_object*)(l_Lean_Prod_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3_spec__5_spec__7___closed__1));
v___x_551_ = lean_string_append(v___x_549_, v___x_550_);
v_tag_552_ = 0;
struct lean_results_1 _res = {v___x_551_, v_tag_552_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1_spec__1___boxed(lean_object* v_x_553_){
_start:
{
lean_object* v_res_554_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1_spec__1(v_x_553_);
v_res_554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_554_, 0, _res.v0);
}
return v_res_554_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1(lean_object* v_x_557_){
_start:
{
if (lean_obj_tag(v_x_557_) == 0)
{
lean_object* v___x_558_; 
v___x_558_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_558_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_558_);
lean_dec_ref(v___x_558_);
return _res;
}
else
{
lean_object* v___y_559_; uint8_t v___y_560_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1_spec__1(v_x_557_);
v___y_559_ = _res.v0;
v___y_560_ = _res.v1;
}
if (v___y_560_ == 0)
{
uint8_t v_tag_561_; 
v_tag_561_ = 0;
struct lean_results_1 _res = {v___y_559_, v_tag_561_};
return _res;
}
else
{
lean_object* v___x_562_; uint8_t v_tag_563_; 
v___x_562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_562_, 0, v___y_559_);
v_tag_563_ = 1;
struct lean_results_1 _res = {v___x_562_, v_tag_563_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1___boxed(lean_object* v_x_564_){
_start:
{
lean_object* v_res_565_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1(v_x_564_);
v_res_565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_565_, 0, _res.v0);
}
return v_res_565_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2_spec__3(lean_object* v_x_568_){
_start:
{
if (lean_obj_tag(v_x_568_) == 0)
{
lean_object* v___x_569_; 
v___x_569_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2_spec__3___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_569_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_569_);
lean_dec_ref(v___x_569_);
return _res;
}
else
{
lean_object* v___x_570_; uint8_t v_tag_571_; 
v___x_570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_570_, 0, v_x_568_);
v_tag_571_ = 1;
struct lean_results_1 _res = {v___x_570_, v_tag_571_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2_spec__3___boxed(lean_object* v_x_572_){
_start:
{
lean_object* v_res_573_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2_spec__3(v_x_572_);
v_res_573_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_573_, 0, _res.v0);
}
return v_res_573_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2(lean_object* v_x_576_){
_start:
{
if (lean_obj_tag(v_x_576_) == 0)
{
lean_object* v___x_577_; 
v___x_577_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_577_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_577_);
lean_dec_ref(v___x_577_);
return _res;
}
else
{
lean_object* v___y_578_; uint8_t v___y_579_; lean_object* v___x_580_; uint8_t v_tag_581_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2_spec__3(v_x_576_);
v___y_578_ = _res.v0;
v___y_579_ = _res.v1;
}
v___x_580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_580_, 0, v___y_578_);
v_tag_581_ = 1;
struct lean_results_1 _res = {v___x_580_, v_tag_581_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2___boxed(lean_object* v_x_582_){
_start:
{
lean_object* v_res_583_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2(v_x_582_);
v_res_583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_583_, 0, _res.v0);
}
return v_res_583_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_BuildMetadata_fromJsonObject_x3f(lean_object* v_obj_599_){
_start:
{
lean_object* v___y_601_; lean_object* v___y_602_; uint64_t v___y_603_; lean_object* v___y_604_; uint8_t v_a_605_; lean_object* v___y_609_; uint64_t v___y_610_; lean_object* v___y_611_; lean_object* v___y_612_; lean_object* v___y_615_; uint64_t v___y_616_; lean_object* v___y_617_; lean_object* v_a_618_; lean_object* v___y_630_; uint64_t v___y_631_; lean_object* v___y_632_; lean_object* v___y_635_; uint64_t v___y_636_; lean_object* v_a_637_; lean_object* v___y_648_; uint64_t v___y_649_; uint64_t v___y_652_; lean_object* v_a_653_; uint64_t v___y_664_; uint64_t v_depHash_667_; lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_677_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__0));
v___x_678_ = l_Lake_JsonObject_getJson_x3f(v_obj_599_, v___x_677_);
if (!lean_is_scalar(v___x_678_))
{
lean_object* v___x_692_; lean_object* v___x_693_; 
lean_dec_ref_known(v___x_678_, 1);
v___x_692_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__3));
v___x_693_ = l_Lake_JsonObject_getJson_x3f(v_obj_599_, v___x_692_);
if (!lean_is_scalar(v___x_693_))
{
lean_object* v_val_695_; lean_object* v___y_696_; uint8_t v___y_697_; 
v_val_695_ = lean_ctor_get(v___x_693_, 0);
lean_inc(v_val_695_);
lean_dec_ref_known(v___x_693_, 1);
{
struct lean_results_1 _res = l_Lake_Hash_fromJson_x3f(v_val_695_);
v___y_696_ = _res.v0;
v___y_697_ = _res.v1;
}
lean_dec(v_val_695_);
if (v___y_697_ == 0)
{
lean_object* v___x_698_; lean_object* v___x_699_; uint8_t v_tag_700_; 
v___x_698_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__8));
v___x_699_ = lean_string_append(v___x_698_, v___y_696_);
lean_dec(v___y_696_);
v_tag_700_ = 0;
struct lean_results_1 _res = {v___x_699_, v_tag_700_};
return _res;
}
else
{
uint64_t v___x_701_; 
v___x_701_ = lean_unbox_uint64(v___y_696_);
lean_dec(v___y_696_);
v_depHash_667_ = v___x_701_;
goto v___jp_666_;
}
}
else
{
lean_object* v___x_694_; 
v___x_694_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__7));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_694_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_694_);
lean_dec_ref(v___x_694_);
return _res;
}
}
else
{
lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_679_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__3));
v___x_680_ = l_Lake_JsonObject_getJson_x3f(v_obj_599_, v___x_679_);
if (!lean_is_scalar(v___x_680_))
{
lean_object* v_val_682_; lean_object* v___y_683_; uint8_t v___y_684_; 
v_val_682_ = lean_ctor_get(v___x_680_, 0);
lean_inc(v_val_682_);
lean_dec_ref_known(v___x_680_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_val_682_);
v___y_683_ = _res.v0;
v___y_684_ = _res.v1;
}
lean_dec(v_val_682_);
if (v___y_684_ == 0)
{
lean_object* v___x_685_; lean_object* v___x_686_; uint8_t v_tag_687_; 
v___x_685_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__8));
v___x_686_ = lean_string_append(v___x_685_, v___y_683_);
lean_dec(v___y_683_);
v_tag_687_ = 0;
struct lean_results_1 _res = {v___x_686_, v_tag_687_};
return _res;
}
else
{
lean_object* v___x_688_; 
v___x_688_ = l_Lake_Hash_ofDecimal_x3f(v___y_683_);
if (!lean_is_scalar(v___x_688_))
{
lean_object* v_val_690_; uint64_t v___x_691_; 
v_val_690_ = lean_ctor_get(v___x_688_, 0);
lean_inc(v_val_690_);
lean_dec_ref_known(v___x_688_, 1);
v___x_691_ = lean_unbox_uint64(v_val_690_);
lean_dec(v_val_690_);
v_depHash_667_ = v___x_691_;
goto v___jp_666_;
}
else
{
lean_object* v___x_689_; 
v___x_689_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__10));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_689_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_689_);
lean_dec_ref(v___x_689_);
return _res;
}
}
}
else
{
lean_object* v___x_681_; 
v___x_681_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__7));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_681_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_681_);
lean_dec_ref(v___x_681_);
return _res;
}
}
v___jp_600_:
{
lean_object* v___x_606_; uint8_t v_tag_607_; 
v___x_606_ = lean_alloc_ctor(0, 3, 9);
lean_ctor_set(v___x_606_, 0, v___y_601_);
lean_ctor_set(v___x_606_, 1, v___y_604_);
lean_ctor_set(v___x_606_, 2, v___y_602_);
lean_ctor_set_uint64(v___x_606_, sizeof(void*)*3, v___y_603_);
lean_ctor_set_uint8(v___x_606_, sizeof(void*)*3 + 8, v_a_605_);
v_tag_607_ = 1;
struct lean_results_1 _res = {v___x_606_, v_tag_607_};
return _res;
}
v___jp_608_:
{
uint8_t v___x_613_; 
v___x_613_ = 0;
v___y_601_ = v___y_609_;
v___y_602_ = v___y_611_;
v___y_603_ = v___y_610_;
v___y_604_ = v___y_612_;
v_a_605_ = v___x_613_;
goto v___jp_600_;
}
v___jp_614_:
{
lean_object* v___x_619_; lean_object* v___x_620_; 
v___x_619_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__7));
v___x_620_ = l_Lake_JsonObject_getJson_x3f(v_obj_599_, v___x_619_);
if (!lean_is_scalar(v___x_620_))
{
lean_object* v_val_621_; lean_object* v___y_622_; uint8_t v___y_623_; 
v_val_621_ = lean_ctor_get(v___x_620_, 0);
lean_inc(v_val_621_);
lean_dec_ref_known(v___x_620_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__0(v_val_621_);
v___y_622_ = _res.v0;
v___y_623_ = _res.v1;
}
lean_dec(v_val_621_);
if (v___y_623_ == 0)
{
lean_object* v___x_624_; lean_object* v___x_625_; uint8_t v_tag_626_; 
lean_dec_ref(v_a_618_);
lean_dec(v___y_617_);
lean_dec_ref(v___y_615_);
v___x_624_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__0));
v___x_625_ = lean_string_append(v___x_624_, v___y_622_);
lean_dec(v___y_622_);
v_tag_626_ = 0;
struct lean_results_1 _res = {v___x_625_, v_tag_626_};
return _res;
}
else
{
if (!lean_is_scalar(v___y_622_))
{
lean_object* v_val_627_; uint8_t v___x_628_; 
v_val_627_ = lean_ctor_get(v___y_622_, 0);
lean_inc(v_val_627_);
lean_dec_ref_known(v___y_622_, 1);
v___x_628_ = lean_unbox(v_val_627_);
lean_dec(v_val_627_);
v___y_601_ = v___y_615_;
v___y_602_ = v_a_618_;
v___y_603_ = v___y_616_;
v___y_604_ = v___y_617_;
v_a_605_ = v___x_628_;
goto v___jp_600_;
}
else
{
v___y_609_ = v___y_615_;
v___y_610_ = v___y_616_;
v___y_611_ = v_a_618_;
v___y_612_ = v___y_617_;
goto v___jp_608_;
}
}
}
else
{
v___y_609_ = v___y_615_;
v___y_610_ = v___y_616_;
v___y_611_ = v_a_618_;
v___y_612_ = v___y_617_;
goto v___jp_608_;
}
}
v___jp_629_:
{
lean_object* v___x_633_; 
v___x_633_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__1));
v___y_615_ = v___y_630_;
v___y_616_ = v___y_631_;
v___y_617_ = v___y_632_;
v_a_618_ = v___x_633_;
goto v___jp_614_;
}
v___jp_634_:
{
lean_object* v___x_638_; lean_object* v___x_639_; 
v___x_638_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__6));
v___x_639_ = l_Lake_JsonObject_getJson_x3f(v_obj_599_, v___x_638_);
if (!lean_is_scalar(v___x_639_))
{
lean_object* v_val_640_; lean_object* v___y_641_; uint8_t v___y_642_; 
v_val_640_ = lean_ctor_get(v___x_639_, 0);
lean_inc(v_val_640_);
lean_dec_ref_known(v___x_639_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__1(v_val_640_);
v___y_641_ = _res.v0;
v___y_642_ = _res.v1;
}
if (v___y_642_ == 0)
{
lean_object* v___x_643_; lean_object* v___x_644_; uint8_t v_tag_645_; 
lean_dec(v_a_637_);
lean_dec_ref(v___y_635_);
v___x_643_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__2));
v___x_644_ = lean_string_append(v___x_643_, v___y_641_);
lean_dec(v___y_641_);
v_tag_645_ = 0;
struct lean_results_1 _res = {v___x_644_, v_tag_645_};
return _res;
}
else
{
if (!lean_is_scalar(v___y_641_))
{
lean_object* v_val_646_; 
v_val_646_ = lean_ctor_get(v___y_641_, 0);
lean_inc(v_val_646_);
lean_dec_ref_known(v___y_641_, 1);
v___y_615_ = v___y_635_;
v___y_616_ = v___y_636_;
v___y_617_ = v_a_637_;
v_a_618_ = v_val_646_;
goto v___jp_614_;
}
else
{
v___y_630_ = v___y_635_;
v___y_631_ = v___y_636_;
v___y_632_ = v_a_637_;
goto v___jp_629_;
}
}
}
else
{
v___y_630_ = v___y_635_;
v___y_631_ = v___y_636_;
v___y_632_ = v_a_637_;
goto v___jp_629_;
}
}
v___jp_647_:
{
lean_object* v___x_650_; 
v___x_650_ = lean_box(0);
v___y_635_ = v___y_648_;
v___y_636_ = v___y_649_;
v_a_637_ = v___x_650_;
goto v___jp_634_;
}
v___jp_651_:
{
lean_object* v___x_654_; lean_object* v___x_655_; 
v___x_654_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__5));
v___x_655_ = l_Lake_JsonObject_getJson_x3f(v_obj_599_, v___x_654_);
if (!lean_is_scalar(v___x_655_))
{
lean_object* v_val_656_; lean_object* v___y_657_; uint8_t v___y_658_; 
v_val_656_ = lean_ctor_get(v___x_655_, 0);
lean_inc(v_val_656_);
lean_dec_ref_known(v___x_655_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__2(v_val_656_);
v___y_657_ = _res.v0;
v___y_658_ = _res.v1;
}
if (v___y_658_ == 0)
{
lean_object* v___x_659_; lean_object* v___x_660_; uint8_t v_tag_661_; 
lean_dec_ref(v_a_653_);
v___x_659_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__3));
v___x_660_ = lean_string_append(v___x_659_, v___y_657_);
lean_dec(v___y_657_);
v_tag_661_ = 0;
struct lean_results_1 _res = {v___x_660_, v_tag_661_};
return _res;
}
else
{
if (!lean_is_scalar(v___y_657_))
{
lean_object* v_val_662_; 
v_val_662_ = lean_ctor_get(v___y_657_, 0);
lean_inc(v_val_662_);
lean_dec_ref_known(v___y_657_, 1);
v___y_635_ = v_a_653_;
v___y_636_ = v___y_652_;
v_a_637_ = v_val_662_;
goto v___jp_634_;
}
else
{
v___y_648_ = v_a_653_;
v___y_649_ = v___y_652_;
goto v___jp_647_;
}
}
}
else
{
v___y_648_ = v_a_653_;
v___y_649_ = v___y_652_;
goto v___jp_647_;
}
}
v___jp_663_:
{
lean_object* v___x_665_; 
v___x_665_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__4));
v___y_652_ = v___y_664_;
v_a_653_ = v___x_665_;
goto v___jp_651_;
}
v___jp_666_:
{
lean_object* v___x_668_; lean_object* v___x_669_; 
v___x_668_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__4));
v___x_669_ = l_Lake_JsonObject_getJson_x3f(v_obj_599_, v___x_668_);
if (!lean_is_scalar(v___x_669_))
{
lean_object* v_val_670_; lean_object* v___y_671_; uint8_t v___y_672_; 
v_val_670_ = lean_ctor_get(v___x_669_, 0);
lean_inc(v_val_670_);
lean_dec_ref_known(v___x_669_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_BuildMetadata_fromJsonObject_x3f_spec__3(v_val_670_);
v___y_671_ = _res.v0;
v___y_672_ = _res.v1;
}
if (v___y_672_ == 0)
{
lean_object* v___x_673_; lean_object* v___x_674_; uint8_t v_tag_675_; 
v___x_673_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__5));
v___x_674_ = lean_string_append(v___x_673_, v___y_671_);
lean_dec(v___y_671_);
v_tag_675_ = 0;
struct lean_results_1 _res = {v___x_674_, v_tag_675_};
return _res;
}
else
{
if (!lean_is_scalar(v___y_671_))
{
lean_object* v_val_676_; 
v_val_676_ = lean_ctor_get(v___y_671_, 0);
lean_inc(v_val_676_);
lean_dec_ref_known(v___y_671_, 1);
v___y_652_ = v_depHash_667_;
v_a_653_ = v_val_676_;
goto v___jp_651_;
}
else
{
v___y_664_ = v_depHash_667_;
goto v___jp_663_;
}
}
}
else
{
v___y_664_ = v_depHash_667_;
goto v___jp_663_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_fromJsonObject_x3f___boxed(lean_object* v_obj_702_){
_start:
{
lean_object* v_res_703_; 
{
struct lean_results_1 _res = l_Lake_BuildMetadata_fromJsonObject_x3f(v_obj_702_);
v_res_703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_703_, 0, _res.v0);
}
lean_dec(v_obj_702_);
return v_res_703_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_BuildMetadata_fromJson_x3f(lean_object* v_json_710_){
_start:
{
switch(lean_obj_tag(v_json_710_))
{
case 2:
{
lean_object* v_n_711_; lean_object* v___y_712_; uint8_t v___y_713_; 
v_n_711_ = lean_ctor_get(v_json_710_, 0);
{
struct lean_results_1 _res = l_Lake_Hash_ofJsonNumber_x3f(v_n_711_);
v___y_712_ = _res.v0;
v___y_713_ = _res.v1;
}
if (v___y_713_ == 0)
{
lean_object* v___x_714_; lean_object* v___x_715_; uint8_t v_tag_716_; 
v___x_714_ = ((lean_object*)(l_Lake_BuildMetadata_fromJson_x3f___closed__0));
v___x_715_ = lean_string_append(v___x_714_, v___y_712_);
lean_dec(v___y_712_);
v_tag_716_ = 0;
struct lean_results_1 _res = {v___x_715_, v_tag_716_};
return _res;
}
else
{
uint64_t v___x_717_; lean_object* v___x_718_; uint8_t v_tag_719_; 
v___x_717_ = lean_unbox_uint64(v___y_712_);
lean_dec(v___y_712_);
v___x_718_ = l_Lake_BuildMetadata_ofStub(v___x_717_);
v_tag_719_ = 1;
struct lean_results_1 _res = {v___x_718_, v_tag_719_};
return _res;
}
}
case 5:
{
lean_object* v_kvPairs_720_; lean_object* v___y_721_; uint8_t v___y_722_; 
v_kvPairs_720_ = lean_ctor_get(v_json_710_, 0);
{
struct lean_results_1 _res = l_Lake_BuildMetadata_fromJsonObject_x3f(v_kvPairs_720_);
v___y_721_ = _res.v0;
v___y_722_ = _res.v1;
}
if (v___y_722_ == 0)
{
lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_727_ = ((lean_object*)(l_Lake_BuildMetadata_toJson___closed__0));
v___x_728_ = l_Lake_JsonObject_getJson_x3f(v_kvPairs_720_, v___x_727_);
if (lean_obj_tag(v___x_728_) == 1)
{
lean_object* v_val_729_; 
v_val_729_ = lean_ctor_get(v___x_728_, 0);
lean_inc(v_val_729_);
lean_dec_ref_known(v___x_728_, 1);
if (lean_obj_tag(v_val_729_) == 3)
{
lean_object* v_s_730_; lean_object* v___x_731_; uint8_t v___x_732_; 
v_s_730_ = lean_ctor_get(v_val_729_, 0);
lean_inc_ref(v_s_730_);
lean_dec_ref_known(v_val_729_, 1);
v___x_731_ = ((lean_object*)(l___private_Lake_Build_Common_0__Lake_BuildMetadata_schemaVersion___closed__0));
v___x_732_ = lean_string_dec_eq(v_s_730_, v___x_731_);
lean_dec_ref(v_s_730_);
if (v___x_732_ == 0)
{
goto v___jp_723_;
}
else
{
lean_object* v___x_733_; lean_object* v___x_734_; uint8_t v_tag_735_; 
v___x_733_ = ((lean_object*)(l_Lake_BuildMetadata_fromJson_x3f___closed__2));
v___x_734_ = lean_string_append(v___x_733_, v___y_721_);
lean_dec(v___y_721_);
v_tag_735_ = 0;
struct lean_results_1 _res = {v___x_734_, v_tag_735_};
return _res;
}
}
else
{
lean_dec(v_val_729_);
goto v___jp_723_;
}
}
else
{
lean_dec(v___x_728_);
goto v___jp_723_;
}
v___jp_723_:
{
lean_object* v___x_724_; lean_object* v___x_725_; uint8_t v_tag_726_; 
v___x_724_ = ((lean_object*)(l_Lake_BuildMetadata_fromJson_x3f___closed__1));
v___x_725_ = lean_string_append(v___x_724_, v___y_721_);
lean_dec(v___y_721_);
v_tag_726_ = 0;
struct lean_results_1 _res = {v___x_725_, v_tag_726_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_721_, v___y_722_};
return _res;
}
}
default: 
{
lean_object* v___x_736_; 
v___x_736_ = ((lean_object*)(l_Lake_BuildMetadata_fromJson_x3f___closed__4));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_736_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_736_);
lean_dec_ref(v___x_736_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_fromJson_x3f___boxed(lean_object* v_json_737_){
_start:
{
lean_object* v_res_738_; 
{
struct lean_results_1 _res = l_Lake_BuildMetadata_fromJson_x3f(v_json_737_);
v_res_738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_738_, 0, _res.v0);
}
lean_dec(v_json_737_);
return v_res_738_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_BuildMetadata_parse(lean_object* v_contents_741_){
_start:
{
lean_object* v___y_742_; uint8_t v___y_743_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v_contents_741_);
v___y_742_ = _res.v0;
v___y_743_ = _res.v1;
}
if (v___y_743_ == 0)
{
uint8_t v_tag_744_; 
v_tag_744_ = 0;
struct lean_results_1 _res = {v___y_742_, v_tag_744_};
return _res;
}
else
{
lean_object* v___y_745_; uint8_t v___y_746_; 
{
struct lean_results_1 _res = l_Lake_BuildMetadata_fromJson_x3f(v___y_742_);
v___y_745_ = _res.v0;
v___y_746_ = _res.v1;
}
lean_dec(v___y_742_);
struct lean_results_1 _res = {v___y_745_, v___y_746_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_parse___boxed(lean_object* v_contents_747_){
_start:
{
lean_object* v_res_748_; 
{
struct lean_results_1 _res = l_Lake_BuildMetadata_parse(v_contents_747_);
v_res_748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_748_, 0, _res.v0);
}
return v_res_748_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_ofFetch(uint64_t v_inputHash_749_, lean_object* v_outputs_750_){
_start:
{
lean_object* v___x_751_; lean_object* v___x_752_; uint8_t v___x_753_; lean_object* v___x_754_; 
v___x_751_ = ((lean_object*)(l_Lake_BuildMetadata_ofStub___closed__0));
v___x_752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_752_, 0, v_outputs_750_);
v___x_753_ = 1;
v___x_754_ = lean_alloc_ctor(0, 3, 9);
lean_ctor_set(v___x_754_, 0, v___x_751_);
lean_ctor_set(v___x_754_, 1, v___x_752_);
lean_ctor_set(v___x_754_, 2, v___x_751_);
lean_ctor_set_uint64(v___x_754_, sizeof(void*)*3, v_inputHash_749_);
lean_ctor_set_uint8(v___x_754_, sizeof(void*)*3 + 8, v___x_753_);
return v___x_754_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_ofFetch___boxed(lean_object* v_inputHash_755_, lean_object* v_outputs_756_){
_start:
{
uint64_t v_inputHash_boxed_757_; lean_object* v_res_758_; 
v_inputHash_boxed_757_ = lean_unbox_uint64(v_inputHash_755_);
lean_dec_ref(v_inputHash_755_);
v_res_758_ = l_Lake_BuildMetadata_ofFetch(v_inputHash_boxed_757_, v_outputs_756_);
return v_res_758_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Lake_Build_Common_0__Lake_serializeInputs_spec__0_spec__0(lean_object* v_as_759_, size_t v_i_760_, size_t v_stop_761_, lean_object* v_b_762_){
_start:
{
uint8_t v___x_763_; 
v___x_763_ = lean_usize_dec_eq(v_i_760_, v_stop_761_);
if (v___x_763_ == 0)
{
size_t v___x_764_; size_t v___x_765_; lean_object* v___x_766_; lean_object* v_caption_767_; lean_object* v_inputs_768_; uint64_t v_hash_769_; lean_object* v___y_771_; uint8_t v___x_775_; 
v___x_764_ = ((size_t)1ULL);
v___x_765_ = lean_usize_sub(v_i_760_, v___x_764_);
v___x_766_ = lean_array_uget_borrowed(v_as_759_, v___x_765_);
v_caption_767_ = lean_ctor_get(v___x_766_, 0);
v_inputs_768_ = lean_ctor_get(v___x_766_, 1);
v_hash_769_ = lean_ctor_get_uint64(v___x_766_, sizeof(void*)*3);
v___x_775_ = l_List_isEmpty___redArg(v_inputs_768_);
if (v___x_775_ == 0)
{
lean_object* v___x_776_; lean_object* v___x_777_; 
lean_inc(v_inputs_768_);
v___x_776_ = l___private_Lake_Build_Common_0__Lake_serializeInputs(v_inputs_768_);
v___x_777_ = l_Lean_Array_toJson___at___00Lake_BuildMetadata_toJson_spec__0(v___x_776_);
v___y_771_ = v___x_777_;
goto v___jp_770_;
}
else
{
lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_778_ = l_Lake_lowerHexUInt64(v_hash_769_);
v___x_779_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
v___y_771_ = v___x_779_;
goto v___jp_770_;
}
v___jp_770_:
{
lean_object* v___x_772_; lean_object* v___x_773_; 
lean_inc_ref(v_caption_767_);
v___x_772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_772_, 0, v_caption_767_);
lean_ctor_set(v___x_772_, 1, v___y_771_);
v___x_773_ = lean_array_push(v_b_762_, v___x_772_);
v_i_760_ = v___x_765_;
v_b_762_ = v___x_773_;
goto _start;
}
}
else
{
return v_b_762_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00__private_Lake_Build_Common_0__Lake_serializeInputs_spec__0(lean_object* v_init_780_, lean_object* v_l_781_){
_start:
{
lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; uint8_t v___x_785_; 
v___x_782_ = lean_array_mk(v_l_781_);
v___x_783_ = lean_array_get_size(v___x_782_);
v___x_784_ = lean_unsigned_to_nat(0u);
v___x_785_ = lean_nat_dec_lt(v___x_784_, v___x_783_);
if (v___x_785_ == 0)
{
lean_dec_ref(v___x_782_);
return v_init_780_;
}
else
{
size_t v___x_786_; size_t v___x_787_; lean_object* v___x_788_; 
v___x_786_ = lean_usize_of_nat(v___x_783_);
v___x_787_ = ((size_t)0ULL);
v___x_788_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Lake_Build_Common_0__Lake_serializeInputs_spec__0_spec__0(v___x_782_, v___x_786_, v___x_787_, v_init_780_);
lean_dec_ref(v___x_782_);
return v___x_788_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_serializeInputs(lean_object* v_inputs_789_){
_start:
{
lean_object* v___x_790_; lean_object* v___x_791_; 
v___x_790_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__4));
v___x_791_ = l_List_foldrTR___at___00__private_Lake_Build_Common_0__Lake_serializeInputs_spec__0(v___x_790_, v_inputs_789_);
return v___x_791_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Lake_Build_Common_0__Lake_serializeInputs_spec__0_spec__0___boxed(lean_object* v_as_792_, lean_object* v_i_793_, lean_object* v_stop_794_, lean_object* v_b_795_){
_start:
{
size_t v_i_boxed_796_; size_t v_stop_boxed_797_; lean_object* v_res_798_; 
v_i_boxed_796_ = lean_unbox_usize(v_i_793_);
lean_dec(v_i_793_);
v_stop_boxed_797_ = lean_unbox_usize(v_stop_794_);
lean_dec(v_stop_794_);
v_res_798_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Lake_Build_Common_0__Lake_serializeInputs_spec__0_spec__0(v_as_792_, v_i_boxed_796_, v_stop_boxed_797_, v_b_795_);
lean_dec_ref(v_as_792_);
return v_res_798_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(lean_object* v_depTrace_799_, lean_object* v_outputs_800_, lean_object* v_log_801_){
_start:
{
lean_object* v_inputs_802_; uint64_t v_hash_803_; lean_object* v___x_804_; lean_object* v___x_805_; uint8_t v___x_806_; lean_object* v___x_807_; 
v_inputs_802_ = lean_ctor_get(v_depTrace_799_, 1);
lean_inc(v_inputs_802_);
v_hash_803_ = lean_ctor_get_uint64(v_depTrace_799_, sizeof(void*)*3);
lean_dec_ref(v_depTrace_799_);
v___x_804_ = l___private_Lake_Build_Common_0__Lake_serializeInputs(v_inputs_802_);
v___x_805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_805_, 0, v_outputs_800_);
v___x_806_ = 0;
v___x_807_ = lean_alloc_ctor(0, 3, 9);
lean_ctor_set(v___x_807_, 0, v___x_804_);
lean_ctor_set(v___x_807_, 1, v___x_805_);
lean_ctor_set(v___x_807_, 2, v_log_801_);
lean_ctor_set_uint64(v___x_807_, sizeof(void*)*3, v_hash_803_);
lean_ctor_set_uint8(v___x_807_, sizeof(void*)*3 + 8, v___x_806_);
return v___x_807_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_ofBuild___redArg(lean_object* v_inst_808_, lean_object* v_depTrace_809_, lean_object* v_outputs_810_, lean_object* v_log_811_){
_start:
{
lean_object* v___x_812_; lean_object* v___x_813_; 
v___x_812_ = lean_apply_1(v_inst_808_, v_outputs_810_);
v___x_813_ = l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(v_depTrace_809_, v___x_812_, v_log_811_);
return v___x_813_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_ofBuild(lean_object* v_00_u03b1_814_, lean_object* v_inst_815_, lean_object* v_depTrace_816_, lean_object* v_outputs_817_, lean_object* v_log_818_){
_start:
{
lean_object* v___x_819_; lean_object* v___x_820_; 
v___x_819_ = lean_apply_1(v_inst_815_, v_outputs_817_);
v___x_820_ = l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(v_depTrace_816_, v___x_819_, v_log_818_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_ctorIdx___impl(lean_object* v_x_821_){
_start:
{
lean_object* v___x_822_; 
v___x_822_ = lean_obj_tag_nat(v_x_821_);
return v___x_822_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_ctorIdx___impl___boxed(lean_object* v_x_823_){
_start:
{
lean_object* v_res_824_; 
v_res_824_ = l_Lake_SavedTrace_ctorIdx___impl(v_x_823_);
lean_dec(v_x_823_);
return v_res_824_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_ctorElim___redArg(lean_object* v_t_825_, lean_object* v_k_826_){
_start:
{
if (lean_obj_tag(v_t_825_) == 2)
{
lean_object* v_data_827_; lean_object* v___x_828_; 
v_data_827_ = lean_ctor_get(v_t_825_, 0);
lean_inc_ref(v_data_827_);
lean_dec_ref_known(v_t_825_, 1);
v___x_828_ = lean_apply_1(v_k_826_, v_data_827_);
return v___x_828_;
}
else
{
lean_dec(v_t_825_);
return v_k_826_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_ctorElim(lean_object* v_motive_829_, lean_object* v_ctorIdx_830_, lean_object* v_t_831_, lean_object* v_h_832_, lean_object* v_k_833_){
_start:
{
lean_object* v___x_834_; 
v___x_834_ = l_Lake_SavedTrace_ctorElim___redArg(v_t_831_, v_k_833_);
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_ctorElim___boxed(lean_object* v_motive_835_, lean_object* v_ctorIdx_836_, lean_object* v_t_837_, lean_object* v_h_838_, lean_object* v_k_839_){
_start:
{
lean_object* v_res_840_; 
v_res_840_ = l_Lake_SavedTrace_ctorElim(v_motive_835_, v_ctorIdx_836_, v_t_837_, v_h_838_, v_k_839_);
lean_dec(v_ctorIdx_836_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_missing_elim___redArg(lean_object* v_t_841_, lean_object* v_missing_842_){
_start:
{
lean_object* v___x_843_; 
v___x_843_ = l_Lake_SavedTrace_ctorElim___redArg(v_t_841_, v_missing_842_);
return v___x_843_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_missing_elim(lean_object* v_motive_844_, lean_object* v_t_845_, lean_object* v_h_846_, lean_object* v_missing_847_){
_start:
{
lean_object* v___x_848_; 
v___x_848_ = l_Lake_SavedTrace_ctorElim___redArg(v_t_845_, v_missing_847_);
return v___x_848_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_invalid_elim___redArg(lean_object* v_t_849_, lean_object* v_invalid_850_){
_start:
{
lean_object* v___x_851_; 
v___x_851_ = l_Lake_SavedTrace_ctorElim___redArg(v_t_849_, v_invalid_850_);
return v___x_851_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_invalid_elim(lean_object* v_motive_852_, lean_object* v_t_853_, lean_object* v_h_854_, lean_object* v_invalid_855_){
_start:
{
lean_object* v___x_856_; 
v___x_856_ = l_Lake_SavedTrace_ctorElim___redArg(v_t_853_, v_invalid_855_);
return v___x_856_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_ok_elim___redArg(lean_object* v_t_857_, lean_object* v_ok_858_){
_start:
{
lean_object* v___x_859_; 
v___x_859_ = l_Lake_SavedTrace_ctorElim___redArg(v_t_857_, v_ok_858_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_ok_elim(lean_object* v_motive_860_, lean_object* v_t_861_, lean_object* v_h_862_, lean_object* v_ok_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l_Lake_SavedTrace_ctorElim___redArg(v_t_861_, v_ok_863_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l_Lake_readTraceFile(lean_object* v_path_866_, lean_object* v_a_867_){
_start:
{
lean_object* v___y_869_; uint8_t v___y_870_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_path_866_);
v___y_869_ = _res.v0;
v___y_870_ = _res.v1;
}
if (v___y_870_ == 0)
{
lean_object* v_a_872_; lean_object* v___y_881_; uint8_t v___y_882_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v___y_869_);
v___y_881_ = _res.v0;
v___y_882_ = _res.v1;
}
if (v___y_882_ == 0)
{
v_a_872_ = v___y_881_;
goto v___jp_871_;
}
else
{
lean_object* v___y_883_; uint8_t v___y_884_; 
{
struct lean_results_1 _res = l_Lake_BuildMetadata_fromJson_x3f(v___y_881_);
v___y_883_ = _res.v0;
v___y_884_ = _res.v1;
}
lean_dec(v___y_881_);
if (v___y_884_ == 0)
{
v_a_872_ = v___y_883_;
goto v___jp_871_;
}
else
{
lean_object* v___x_885_; lean_object* v___x_886_; 
lean_dec_ref(v_path_866_);
v___x_885_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_885_, 0, v___y_883_);
v___x_886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_886_, 0, v___x_885_);
lean_ctor_set(v___x_886_, 1, v_a_867_);
return v___x_886_;
}
}
v___jp_871_:
{
lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; uint8_t v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; 
v___x_873_ = ((lean_object*)(l_Lake_addPureTrace___redArg___closed__0));
v___x_874_ = lean_string_append(v_path_866_, v___x_873_);
v___x_875_ = lean_string_append(v___x_874_, v_a_872_);
lean_dec_ref(v_a_872_);
v___x_876_ = 2;
v___x_877_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_877_, 0, v___x_875_);
lean_ctor_set_uint8(v___x_877_, sizeof(void*)*1, v___x_876_);
v___x_878_ = lean_array_push(v_a_867_, v___x_877_);
v___x_879_ = lean_box(1);
v___x_880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_880_, 0, v___x_879_);
lean_ctor_set(v___x_880_, 1, v___x_878_);
return v___x_880_;
}
}
else
{
if (lean_obj_tag(v___y_869_) == 11)
{
lean_object* v___x_887_; lean_object* v___x_888_; 
lean_dec_ref_known(v___y_869_, 2);
lean_dec_ref(v_path_866_);
v___x_887_ = lean_box(0);
v___x_888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_888_, 0, v___x_887_);
lean_ctor_set(v___x_888_, 1, v_a_867_);
return v___x_888_;
}
else
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; uint8_t v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
v___x_889_ = ((lean_object*)(l_Lake_readTraceFile___closed__0));
v___x_890_ = lean_string_append(v_path_866_, v___x_889_);
v___x_891_ = lean_io_error_to_string(v___y_869_);
v___x_892_ = lean_string_append(v___x_890_, v___x_891_);
lean_dec_ref(v___x_891_);
v___x_893_ = 3;
v___x_894_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_894_, 0, v___x_892_);
lean_ctor_set_uint8(v___x_894_, sizeof(void*)*1, v___x_893_);
v___x_895_ = lean_array_get_size(v_a_867_);
v___x_896_ = lean_array_push(v_a_867_, v___x_894_);
v___x_897_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_897_, 0, v___x_895_);
lean_ctor_set(v___x_897_, 1, v___x_896_);
return v___x_897_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_readTraceFile___boxed(lean_object* v_path_898_, lean_object* v_a_899_, lean_object* v_a_900_){
_start:
{
lean_object* v_res_901_; 
v_res_901_ = l_Lake_readTraceFile(v_path_898_, v_a_899_);
return v_res_901_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_BuildMetadata_writeFile(lean_object* v_path_902_, lean_object* v_data_903_){
_start:
{
lean_object* v___y_905_; uint8_t v___y_906_; 
lean_inc_ref(v_path_902_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_path_902_);
v___y_905_ = _res.v0;
v___y_906_ = _res.v1;
}
if (v___y_906_ == 0)
{
lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___y_910_; uint8_t v___y_911_; 
lean_dec(v___y_905_);
v___x_907_ = l_Lake_BuildMetadata_toJson(v_data_903_);
v___x_908_ = lean_unsigned_to_nat(80u);
v___x_909_ = l_Lean_Json_pretty(v___x_907_, v___x_908_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_path_902_, v___x_909_);
v___y_910_ = _res.v0;
v___y_911_ = _res.v1;
}
lean_dec_ref(v___x_909_);
lean_dec_ref(v_path_902_);
struct lean_results_1 _res = {v___y_910_, v___y_911_};
return _res;
}
else
{
lean_dec_ref(v_data_903_);
lean_dec_ref(v_path_902_);
struct lean_results_1 _res = {v___y_905_, v___y_906_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildMetadata_writeFile___boxed(lean_object* v_path_912_, lean_object* v_data_913_, lean_object* v_a_914_){
_start:
{
lean_object* v_res_915_; 
{
struct lean_results_1 _res = l_Lake_BuildMetadata_writeFile(v_path_912_, v_data_913_);
v_res_915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_915_, 0, _res.v0);
}
return v_res_915_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_writeFetchTrace(lean_object* v_path_916_, uint64_t v_inputHash_917_, lean_object* v_outputs_918_){
_start:
{
lean_object* v___x_920_; 
v___x_920_ = l_Lake_BuildMetadata_ofFetch(v_inputHash_917_, v_outputs_918_);
return l_Lake_BuildMetadata_writeFile(v_path_916_, v___x_920_);
}
}
LEAN_EXPORT lean_object* l_Lake_writeFetchTrace___boxed(lean_object* v_path_923_, lean_object* v_inputHash_924_, lean_object* v_outputs_925_, lean_object* v_a_926_){
_start:
{
uint64_t v_inputHash_boxed_927_; lean_object* v_res_928_; 
v_inputHash_boxed_927_ = lean_unbox_uint64(v_inputHash_924_);
lean_dec_ref(v_inputHash_924_);
{
struct lean_results_1 _res = l_Lake_writeFetchTrace(v_path_923_, v_inputHash_boxed_927_, v_outputs_925_);
v_res_928_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_928_, 0, _res.v0);
}
return v_res_928_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_writeBuildTrace___redArg(lean_object* v_inst_929_, lean_object* v_path_930_, lean_object* v_depTrace_931_, lean_object* v_outputs_932_, lean_object* v_log_933_){
_start:
{
lean_object* v___x_935_; lean_object* v___x_936_; 
v___x_935_ = lean_apply_1(v_inst_929_, v_outputs_932_);
v___x_936_ = l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(v_depTrace_931_, v___x_935_, v_log_933_);
return l_Lake_BuildMetadata_writeFile(v_path_930_, v___x_936_);
}
}
LEAN_EXPORT lean_object* l_Lake_writeBuildTrace___redArg___boxed(lean_object* v_inst_939_, lean_object* v_path_940_, lean_object* v_depTrace_941_, lean_object* v_outputs_942_, lean_object* v_log_943_, lean_object* v_a_944_){
_start:
{
lean_object* v_res_945_; 
{
struct lean_results_1 _res = l_Lake_writeBuildTrace___redArg(v_inst_939_, v_path_940_, v_depTrace_941_, v_outputs_942_, v_log_943_);
v_res_945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_945_, 0, _res.v0);
}
return v_res_945_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_writeBuildTrace(lean_object* v_00_u03b1_946_, lean_object* v_inst_947_, lean_object* v_path_948_, lean_object* v_depTrace_949_, lean_object* v_outputs_950_, lean_object* v_log_951_){
_start:
{
lean_object* v___x_953_; lean_object* v___x_954_; 
v___x_953_ = lean_apply_1(v_inst_947_, v_outputs_950_);
v___x_954_ = l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(v_depTrace_949_, v___x_953_, v_log_951_);
return l_Lake_BuildMetadata_writeFile(v_path_948_, v___x_954_);
}
}
LEAN_EXPORT lean_object* l_Lake_writeBuildTrace___boxed(lean_object* v_00_u03b1_957_, lean_object* v_inst_958_, lean_object* v_path_959_, lean_object* v_depTrace_960_, lean_object* v_outputs_961_, lean_object* v_log_962_, lean_object* v_a_963_){
_start:
{
lean_object* v_res_964_; 
{
struct lean_results_1 _res = l_Lake_writeBuildTrace(v_00_u03b1_957_, v_inst_958_, v_path_959_, v_depTrace_960_, v_outputs_961_, v_log_962_);
v_res_964_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_964_, 0, _res.v0);
}
return v_res_964_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ctorIdx___impl(uint8_t v_x_965_){
_start:
{
lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_966_ = lean_box(v_x_965_);
v___x_967_ = lean_obj_tag_nat(v___x_966_);
lean_dec(v___x_966_);
return v___x_967_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ctorIdx___impl___boxed(lean_object* v_x_968_){
_start:
{
uint8_t v_x_4__boxed_969_; lean_object* v_res_970_; 
v_x_4__boxed_969_ = lean_unbox(v_x_968_);
v_res_970_ = l_Lake_OutputStatus_ctorIdx___impl(v_x_4__boxed_969_);
return v_res_970_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ctorElim___redArg(lean_object* v_k_971_){
_start:
{
lean_inc(v_k_971_);
return v_k_971_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ctorElim___redArg___boxed(lean_object* v_k_972_){
_start:
{
lean_object* v_res_973_; 
v_res_973_ = l_Lake_OutputStatus_ctorElim___redArg(v_k_972_);
lean_dec(v_k_972_);
return v_res_973_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ctorElim(lean_object* v_motive_974_, lean_object* v_ctorIdx_975_, uint8_t v_t_976_, lean_object* v_h_977_, lean_object* v_k_978_){
_start:
{
lean_inc(v_k_978_);
return v_k_978_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ctorElim___boxed(lean_object* v_motive_979_, lean_object* v_ctorIdx_980_, lean_object* v_t_981_, lean_object* v_h_982_, lean_object* v_k_983_){
_start:
{
uint8_t v_t_boxed_984_; lean_object* v_res_985_; 
v_t_boxed_984_ = lean_unbox(v_t_981_);
v_res_985_ = l_Lake_OutputStatus_ctorElim(v_motive_979_, v_ctorIdx_980_, v_t_boxed_984_, v_h_982_, v_k_983_);
lean_dec(v_k_983_);
lean_dec(v_ctorIdx_980_);
return v_res_985_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_outOfDate_elim___redArg(lean_object* v_outOfDate_986_){
_start:
{
lean_inc(v_outOfDate_986_);
return v_outOfDate_986_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_outOfDate_elim___redArg___boxed(lean_object* v_outOfDate_987_){
_start:
{
lean_object* v_res_988_; 
v_res_988_ = l_Lake_OutputStatus_outOfDate_elim___redArg(v_outOfDate_987_);
lean_dec(v_outOfDate_987_);
return v_res_988_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_outOfDate_elim(lean_object* v_motive_989_, uint8_t v_t_990_, lean_object* v_h_991_, lean_object* v_outOfDate_992_){
_start:
{
lean_inc(v_outOfDate_992_);
return v_outOfDate_992_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_outOfDate_elim___boxed(lean_object* v_motive_993_, lean_object* v_t_994_, lean_object* v_h_995_, lean_object* v_outOfDate_996_){
_start:
{
uint8_t v_t_boxed_997_; lean_object* v_res_998_; 
v_t_boxed_997_ = lean_unbox(v_t_994_);
v_res_998_ = l_Lake_OutputStatus_outOfDate_elim(v_motive_993_, v_t_boxed_997_, v_h_995_, v_outOfDate_996_);
lean_dec(v_outOfDate_996_);
return v_res_998_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_mtimeUpToDate_elim___redArg(lean_object* v_mtimeUpToDate_999_){
_start:
{
lean_inc(v_mtimeUpToDate_999_);
return v_mtimeUpToDate_999_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_mtimeUpToDate_elim___redArg___boxed(lean_object* v_mtimeUpToDate_1000_){
_start:
{
lean_object* v_res_1001_; 
v_res_1001_ = l_Lake_OutputStatus_mtimeUpToDate_elim___redArg(v_mtimeUpToDate_1000_);
lean_dec(v_mtimeUpToDate_1000_);
return v_res_1001_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_mtimeUpToDate_elim(lean_object* v_motive_1002_, uint8_t v_t_1003_, lean_object* v_h_1004_, lean_object* v_mtimeUpToDate_1005_){
_start:
{
lean_inc(v_mtimeUpToDate_1005_);
return v_mtimeUpToDate_1005_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_mtimeUpToDate_elim___boxed(lean_object* v_motive_1006_, lean_object* v_t_1007_, lean_object* v_h_1008_, lean_object* v_mtimeUpToDate_1009_){
_start:
{
uint8_t v_t_boxed_1010_; lean_object* v_res_1011_; 
v_t_boxed_1010_ = lean_unbox(v_t_1007_);
v_res_1011_ = l_Lake_OutputStatus_mtimeUpToDate_elim(v_motive_1006_, v_t_boxed_1010_, v_h_1008_, v_mtimeUpToDate_1009_);
lean_dec(v_mtimeUpToDate_1009_);
return v_res_1011_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_hashUpToDate_elim___redArg(lean_object* v_hashUpToDate_1012_){
_start:
{
lean_inc(v_hashUpToDate_1012_);
return v_hashUpToDate_1012_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_hashUpToDate_elim___redArg___boxed(lean_object* v_hashUpToDate_1013_){
_start:
{
lean_object* v_res_1014_; 
v_res_1014_ = l_Lake_OutputStatus_hashUpToDate_elim___redArg(v_hashUpToDate_1013_);
lean_dec(v_hashUpToDate_1013_);
return v_res_1014_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_hashUpToDate_elim(lean_object* v_motive_1015_, uint8_t v_t_1016_, lean_object* v_h_1017_, lean_object* v_hashUpToDate_1018_){
_start:
{
lean_inc(v_hashUpToDate_1018_);
return v_hashUpToDate_1018_;
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_hashUpToDate_elim___boxed(lean_object* v_motive_1019_, lean_object* v_t_1020_, lean_object* v_h_1021_, lean_object* v_hashUpToDate_1022_){
_start:
{
uint8_t v_t_boxed_1023_; lean_object* v_res_1024_; 
v_t_boxed_1023_ = lean_unbox(v_t_1020_);
v_res_1024_ = l_Lake_OutputStatus_hashUpToDate_elim(v_motive_1019_, v_t_boxed_1023_, v_h_1021_, v_hashUpToDate_1022_);
lean_dec(v_hashUpToDate_1022_);
return v_res_1024_;
}
}
LEAN_EXPORT uint8_t l_Lake_OutputStatus_ofNat(lean_object* v_n_1025_){
_start:
{
lean_object* v___x_1026_; uint8_t v___x_1027_; 
v___x_1026_ = lean_unsigned_to_nat(0u);
v___x_1027_ = lean_nat_dec_le(v_n_1025_, v___x_1026_);
if (v___x_1027_ == 0)
{
lean_object* v___x_1028_; uint8_t v___x_1029_; 
v___x_1028_ = lean_unsigned_to_nat(1u);
v___x_1029_ = lean_nat_dec_le(v_n_1025_, v___x_1028_);
if (v___x_1029_ == 0)
{
uint8_t v___x_1030_; 
v___x_1030_ = 2;
return v___x_1030_;
}
else
{
uint8_t v___x_1031_; 
v___x_1031_ = 1;
return v___x_1031_;
}
}
else
{
uint8_t v___x_1032_; 
v___x_1032_ = 0;
return v___x_1032_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ofNat___boxed(lean_object* v_n_1033_){
_start:
{
uint8_t v_res_1034_; lean_object* v_r_1035_; 
v_res_1034_ = l_Lake_OutputStatus_ofNat(v_n_1033_);
lean_dec(v_n_1033_);
v_r_1035_ = lean_box(v_res_1034_);
return v_r_1035_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqOutputStatus(uint8_t v_x_1036_, uint8_t v_y_1037_){
_start:
{
lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; uint8_t v___x_1042_; 
v___x_1038_ = lean_box(v_x_1036_);
v___x_1039_ = lean_obj_tag_nat(v___x_1038_);
lean_dec(v___x_1038_);
v___x_1040_ = lean_box(v_y_1037_);
v___x_1041_ = lean_obj_tag_nat(v___x_1040_);
lean_dec(v___x_1040_);
v___x_1042_ = lean_nat_dec_eq(v___x_1039_, v___x_1041_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqOutputStatus___boxed(lean_object* v_x_1043_, lean_object* v_y_1044_){
_start:
{
uint8_t v_x_23__boxed_1045_; uint8_t v_y_24__boxed_1046_; uint8_t v_res_1047_; lean_object* v_r_1048_; 
v_x_23__boxed_1045_ = lean_unbox(v_x_1043_);
v_y_24__boxed_1046_ = lean_unbox(v_y_1044_);
v_res_1047_ = l_Lake_instDecidableEqOutputStatus(v_x_23__boxed_1045_, v_y_24__boxed_1046_);
v_r_1048_ = lean_box(v_res_1047_);
return v_r_1048_;
}
}
LEAN_EXPORT uint8_t l_Lake_OutputStatus_ofHashCheck(uint8_t v_upToDate_1049_){
_start:
{
if (v_upToDate_1049_ == 0)
{
uint8_t v___x_1050_; 
v___x_1050_ = 0;
return v___x_1050_;
}
else
{
uint8_t v___x_1051_; 
v___x_1051_ = 2;
return v___x_1051_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ofHashCheck___boxed(lean_object* v_upToDate_1052_){
_start:
{
uint8_t v_upToDate_boxed_1053_; uint8_t v_res_1054_; lean_object* v_r_1055_; 
v_upToDate_boxed_1053_ = lean_unbox(v_upToDate_1052_);
v_res_1054_ = l_Lake_OutputStatus_ofHashCheck(v_upToDate_boxed_1053_);
v_r_1055_ = lean_box(v_res_1054_);
return v_r_1055_;
}
}
LEAN_EXPORT uint8_t l_Lake_OutputStatus_ofMTimeCheck(uint8_t v_upToDate_1056_){
_start:
{
if (v_upToDate_1056_ == 0)
{
uint8_t v___x_1057_; 
v___x_1057_ = 0;
return v___x_1057_;
}
else
{
uint8_t v___x_1058_; 
v___x_1058_ = 1;
return v___x_1058_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_ofMTimeCheck___boxed(lean_object* v_upToDate_1059_){
_start:
{
uint8_t v_upToDate_boxed_1060_; uint8_t v_res_1061_; lean_object* v_r_1062_; 
v_upToDate_boxed_1060_ = lean_unbox(v_upToDate_1059_);
v_res_1061_ = l_Lake_OutputStatus_ofMTimeCheck(v_upToDate_boxed_1060_);
v_r_1062_ = lean_box(v_res_1061_);
return v_r_1062_;
}
}
LEAN_EXPORT uint8_t l_Lake_OutputStatus_isUpToDate(uint8_t v_status_1063_){
_start:
{
lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; uint8_t v___x_1067_; 
v___x_1064_ = lean_box(v_status_1063_);
v___x_1065_ = lean_obj_tag_nat(v___x_1064_);
lean_dec(v___x_1064_);
v___x_1066_ = lean_unsigned_to_nat(0u);
v___x_1067_ = lean_nat_dec_eq(v___x_1065_, v___x_1066_);
if (v___x_1067_ == 0)
{
uint8_t v___x_1068_; 
v___x_1068_ = 1;
return v___x_1068_;
}
else
{
uint8_t v___x_1069_; 
v___x_1069_ = 0;
return v___x_1069_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_isUpToDate___boxed(lean_object* v_status_1070_){
_start:
{
uint8_t v_status_boxed_1071_; uint8_t v_res_1072_; lean_object* v_r_1073_; 
v_status_boxed_1071_ = lean_unbox(v_status_1070_);
v_res_1072_ = l_Lake_OutputStatus_isUpToDate(v_status_boxed_1071_);
v_r_1073_ = lean_box(v_res_1072_);
return v_r_1073_;
}
}
LEAN_EXPORT uint8_t l_Lake_OutputStatus_isCacheable(uint8_t v_status_1074_){
_start:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; uint8_t v___x_1078_; 
v___x_1075_ = lean_box(v_status_1074_);
v___x_1076_ = lean_obj_tag_nat(v___x_1075_);
lean_dec(v___x_1075_);
v___x_1077_ = lean_unsigned_to_nat(1u);
v___x_1078_ = lean_nat_dec_eq(v___x_1076_, v___x_1077_);
if (v___x_1078_ == 0)
{
uint8_t v___x_1079_; 
v___x_1079_ = 1;
return v___x_1079_;
}
else
{
uint8_t v___x_1080_; 
v___x_1080_ = 0;
return v___x_1080_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_OutputStatus_isCacheable___boxed(lean_object* v_status_1081_){
_start:
{
uint8_t v_status_boxed_1082_; uint8_t v_res_1083_; lean_object* v_r_1084_; 
v_status_boxed_1082_ = lean_unbox(v_status_1081_);
v_res_1083_ = l_Lake_OutputStatus_isCacheable(v_status_boxed_1082_);
v_r_1084_ = lean_box(v_res_1083_);
return v_r_1084_;
}
}
static lean_object* _init_l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg___closed__0(void){
_start:
{
lean_object* v___x_1085_; lean_object* v___f_1086_; 
v___x_1085_ = lean_alloc_closure((void*)(l_Lake_instDecidableEqHash___boxed), 2, 0);
v___f_1086_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1086_, 0, v___x_1085_);
return v___f_1086_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg(lean_object* v_inst_1087_, lean_object* v_inst_1088_, lean_object* v_info_1089_, lean_object* v_depTrace_1090_, lean_object* v_depHash_1091_, lean_object* v_oldTrace_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_){
_start:
{
uint64_t v_hash_1096_; lean_object* v___f_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; uint8_t v___x_1100_; 
v_hash_1096_ = lean_ctor_get_uint64(v_depTrace_1090_, sizeof(void*)*3);
v___f_1097_ = lean_obj_once(&l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg___closed__0, &l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg___closed__0_once, _init_l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg___closed__0);
v___x_1098_ = lean_box_uint64(v_hash_1096_);
v___x_1099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1098_);
v___x_1100_ = l_instBEqOption_beq___redArg(v___f_1097_, v___x_1099_, v_depHash_1091_);
if (v___x_1100_ == 0)
{
lean_object* v_toBuildConfig_1101_; uint8_t v_oldMode_1102_; 
lean_dec_ref(v_inst_1087_);
v_toBuildConfig_1101_ = lean_ctor_get(v_a_1093_, 0);
v_oldMode_1102_ = lean_ctor_get_uint8(v_toBuildConfig_1101_, sizeof(void*)*6);
if (v_oldMode_1102_ == 0)
{
uint8_t v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; 
lean_dec(v_info_1089_);
lean_dec_ref(v_inst_1088_);
v___x_1103_ = 0;
v___x_1104_ = lean_box(v___x_1103_);
v___x_1105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1105_, 0, v___x_1104_);
lean_ctor_set(v___x_1105_, 1, v_a_1094_);
return v___x_1105_;
}
else
{
uint8_t v___x_1106_; 
v___x_1106_ = l_Lake_MTime_checkUpToDate___redArg(v_inst_1088_, v_info_1089_, v_oldTrace_1092_);
if (v___x_1106_ == 0)
{
uint8_t v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v___x_1107_ = 0;
v___x_1108_ = lean_box(v___x_1107_);
v___x_1109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1109_, 0, v___x_1108_);
lean_ctor_set(v___x_1109_, 1, v_a_1094_);
return v___x_1109_;
}
else
{
uint8_t v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; 
v___x_1110_ = 1;
v___x_1111_ = lean_box(v___x_1110_);
v___x_1112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1112_, 0, v___x_1111_);
lean_ctor_set(v___x_1112_, 1, v_a_1094_);
return v___x_1112_;
}
}
}
else
{
lean_object* v___x_1113_; uint8_t v___x_1114_; 
lean_dec_ref(v_inst_1088_);
v___x_1113_ = lean_apply_2(v_inst_1087_, v_info_1089_, lean_box(0));
v___x_1114_ = lean_unbox(v___x_1113_);
if (v___x_1114_ == 0)
{
uint8_t v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; 
v___x_1115_ = 0;
v___x_1116_ = lean_box(v___x_1115_);
v___x_1117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1117_, 0, v___x_1116_);
lean_ctor_set(v___x_1117_, 1, v_a_1094_);
return v___x_1117_;
}
else
{
uint8_t v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1118_ = 2;
v___x_1119_ = lean_box(v___x_1118_);
v___x_1120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1120_, 0, v___x_1119_);
lean_ctor_set(v___x_1120_, 1, v_a_1094_);
return v___x_1120_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg___boxed(lean_object* v_inst_1121_, lean_object* v_inst_1122_, lean_object* v_info_1123_, lean_object* v_depTrace_1124_, lean_object* v_depHash_1125_, lean_object* v_oldTrace_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_){
_start:
{
lean_object* v_res_1130_; 
v_res_1130_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg(v_inst_1121_, v_inst_1122_, v_info_1123_, v_depTrace_1124_, v_depHash_1125_, v_oldTrace_1126_, v_a_1127_, v_a_1128_);
lean_dec_ref(v_a_1127_);
lean_dec_ref(v_oldTrace_1126_);
lean_dec_ref(v_depTrace_1124_);
return v_res_1130_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27(lean_object* v_00_u03b9_1131_, lean_object* v_inst_1132_, lean_object* v_inst_1133_, lean_object* v_info_1134_, lean_object* v_depTrace_1135_, lean_object* v_depHash_1136_, lean_object* v_oldTrace_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_){
_start:
{
lean_object* v___x_1145_; 
v___x_1145_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg(v_inst_1132_, v_inst_1133_, v_info_1134_, v_depTrace_1135_, v_depHash_1136_, v_oldTrace_1137_, v_a_1142_, v_a_1143_);
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___boxed(lean_object* v_00_u03b9_1146_, lean_object* v_inst_1147_, lean_object* v_inst_1148_, lean_object* v_info_1149_, lean_object* v_depTrace_1150_, lean_object* v_depHash_1151_, lean_object* v_oldTrace_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_){
_start:
{
lean_object* v_res_1160_; 
v_res_1160_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27(v_00_u03b9_1146_, v_inst_1147_, v_inst_1148_, v_info_1149_, v_depTrace_1150_, v_depHash_1151_, v_oldTrace_1152_, v_a_1153_, v_a_1154_, v_a_1155_, v_a_1156_, v_a_1157_, v_a_1158_);
lean_dec_ref(v_a_1157_);
lean_dec_ref(v_a_1156_);
lean_dec(v_a_1155_);
lean_dec(v_a_1154_);
lean_dec_ref(v_a_1153_);
lean_dec_ref(v_oldTrace_1152_);
lean_dec_ref(v_depTrace_1150_);
return v_res_1160_;
}
}
LEAN_EXPORT lean_object* l_Lake_checkHashUpToDate___redArg(lean_object* v_inst_1161_, lean_object* v_inst_1162_, lean_object* v_info_1163_, lean_object* v_depTrace_1164_, lean_object* v_depHash_1165_, lean_object* v_oldTrace_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_){
_start:
{
lean_object* v___x_1170_; lean_object* v_a_1171_; lean_object* v_a_1172_; lean_object* v___x_1174_; uint8_t v_isShared_1175_; uint8_t v_isSharedCheck_1189_; 
v___x_1170_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg(v_inst_1161_, v_inst_1162_, v_info_1163_, v_depTrace_1164_, v_depHash_1165_, v_oldTrace_1166_, v_a_1167_, v_a_1168_);
v_a_1171_ = lean_ctor_get(v___x_1170_, 0);
v_a_1172_ = lean_ctor_get(v___x_1170_, 1);
v_isSharedCheck_1189_ = !lean_is_exclusive(v___x_1170_);
if (v_isSharedCheck_1189_ == 0)
{
v___x_1174_ = v___x_1170_;
v_isShared_1175_ = v_isSharedCheck_1189_;
goto v_resetjp_1173_;
}
else
{
lean_inc(v_a_1172_);
lean_inc(v_a_1171_);
lean_dec(v___x_1170_);
v___x_1174_ = lean_box(0);
v_isShared_1175_ = v_isSharedCheck_1189_;
goto v_resetjp_1173_;
}
v_resetjp_1173_:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; uint8_t v___x_1178_; 
v___x_1176_ = lean_obj_tag_nat(v_a_1171_);
lean_dec(v_a_1171_);
v___x_1177_ = lean_unsigned_to_nat(0u);
v___x_1178_ = lean_nat_dec_eq(v___x_1176_, v___x_1177_);
if (v___x_1178_ == 0)
{
uint8_t v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1182_; 
v___x_1179_ = 1;
v___x_1180_ = lean_box(v___x_1179_);
if (v_isShared_1175_ == 0)
{
lean_ctor_set(v___x_1174_, 0, v___x_1180_);
v___x_1182_ = v___x_1174_;
goto v_reusejp_1181_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v___x_1180_);
lean_ctor_set(v_reuseFailAlloc_1183_, 1, v_a_1172_);
v___x_1182_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1181_;
}
v_reusejp_1181_:
{
return v___x_1182_;
}
}
else
{
uint8_t v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1187_; 
v___x_1184_ = 0;
v___x_1185_ = lean_box(v___x_1184_);
if (v_isShared_1175_ == 0)
{
lean_ctor_set(v___x_1174_, 0, v___x_1185_);
v___x_1187_ = v___x_1174_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v___x_1185_);
lean_ctor_set(v_reuseFailAlloc_1188_, 1, v_a_1172_);
v___x_1187_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
return v___x_1187_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_checkHashUpToDate___redArg___boxed(lean_object* v_inst_1190_, lean_object* v_inst_1191_, lean_object* v_info_1192_, lean_object* v_depTrace_1193_, lean_object* v_depHash_1194_, lean_object* v_oldTrace_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_){
_start:
{
lean_object* v_res_1199_; 
v_res_1199_ = l_Lake_checkHashUpToDate___redArg(v_inst_1190_, v_inst_1191_, v_info_1192_, v_depTrace_1193_, v_depHash_1194_, v_oldTrace_1195_, v_a_1196_, v_a_1197_);
lean_dec_ref(v_a_1196_);
lean_dec_ref(v_oldTrace_1195_);
lean_dec_ref(v_depTrace_1193_);
return v_res_1199_;
}
}
LEAN_EXPORT lean_object* l_Lake_checkHashUpToDate(lean_object* v_00_u03b9_1200_, lean_object* v_inst_1201_, lean_object* v_inst_1202_, lean_object* v_info_1203_, lean_object* v_depTrace_1204_, lean_object* v_depHash_1205_, lean_object* v_oldTrace_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_){
_start:
{
lean_object* v___x_1214_; lean_object* v_a_1215_; lean_object* v_a_1216_; lean_object* v___x_1218_; uint8_t v_isShared_1219_; uint8_t v_isSharedCheck_1233_; 
v___x_1214_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg(v_inst_1201_, v_inst_1202_, v_info_1203_, v_depTrace_1204_, v_depHash_1205_, v_oldTrace_1206_, v_a_1211_, v_a_1212_);
v_a_1215_ = lean_ctor_get(v___x_1214_, 0);
v_a_1216_ = lean_ctor_get(v___x_1214_, 1);
v_isSharedCheck_1233_ = !lean_is_exclusive(v___x_1214_);
if (v_isSharedCheck_1233_ == 0)
{
v___x_1218_ = v___x_1214_;
v_isShared_1219_ = v_isSharedCheck_1233_;
goto v_resetjp_1217_;
}
else
{
lean_inc(v_a_1216_);
lean_inc(v_a_1215_);
lean_dec(v___x_1214_);
v___x_1218_ = lean_box(0);
v_isShared_1219_ = v_isSharedCheck_1233_;
goto v_resetjp_1217_;
}
v_resetjp_1217_:
{
lean_object* v___x_1220_; lean_object* v___x_1221_; uint8_t v___x_1222_; 
v___x_1220_ = lean_obj_tag_nat(v_a_1215_);
lean_dec(v_a_1215_);
v___x_1221_ = lean_unsigned_to_nat(0u);
v___x_1222_ = lean_nat_dec_eq(v___x_1220_, v___x_1221_);
if (v___x_1222_ == 0)
{
uint8_t v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1226_; 
v___x_1223_ = 1;
v___x_1224_ = lean_box(v___x_1223_);
if (v_isShared_1219_ == 0)
{
lean_ctor_set(v___x_1218_, 0, v___x_1224_);
v___x_1226_ = v___x_1218_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1227_; 
v_reuseFailAlloc_1227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1227_, 0, v___x_1224_);
lean_ctor_set(v_reuseFailAlloc_1227_, 1, v_a_1216_);
v___x_1226_ = v_reuseFailAlloc_1227_;
goto v_reusejp_1225_;
}
v_reusejp_1225_:
{
return v___x_1226_;
}
}
else
{
uint8_t v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1231_; 
v___x_1228_ = 0;
v___x_1229_ = lean_box(v___x_1228_);
if (v_isShared_1219_ == 0)
{
lean_ctor_set(v___x_1218_, 0, v___x_1229_);
v___x_1231_ = v___x_1218_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v___x_1229_);
lean_ctor_set(v_reuseFailAlloc_1232_, 1, v_a_1216_);
v___x_1231_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
return v___x_1231_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_checkHashUpToDate___boxed(lean_object* v_00_u03b9_1234_, lean_object* v_inst_1235_, lean_object* v_inst_1236_, lean_object* v_info_1237_, lean_object* v_depTrace_1238_, lean_object* v_depHash_1239_, lean_object* v_oldTrace_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_){
_start:
{
lean_object* v_res_1248_; 
v_res_1248_ = l_Lake_checkHashUpToDate(v_00_u03b9_1234_, v_inst_1235_, v_inst_1236_, v_info_1237_, v_depTrace_1238_, v_depHash_1239_, v_oldTrace_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_);
lean_dec_ref(v_a_1245_);
lean_dec_ref(v_a_1244_);
lean_dec(v_a_1243_);
lean_dec(v_a_1242_);
lean_dec_ref(v_a_1241_);
lean_dec_ref(v_oldTrace_1240_);
lean_dec_ref(v_depTrace_1238_);
return v_res_1248_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay_spec__0___redArg(lean_object* v_as_1249_, size_t v_i_1250_, size_t v_stop_1251_, lean_object* v_b_1252_, lean_object* v___y_1253_){
_start:
{
uint8_t v___x_1255_; 
v___x_1255_ = lean_usize_dec_eq(v_i_1250_, v_stop_1251_);
if (v___x_1255_ == 0)
{
lean_object* v_log_1256_; uint8_t v_action_1257_; uint8_t v_wantsRebuild_1258_; uint8_t v_canceled_1259_; lean_object* v_trace_1260_; lean_object* v_buildTime_1261_; lean_object* v___x_1263_; uint8_t v_isShared_1264_; uint8_t v_isSharedCheck_1274_; 
v_log_1256_ = lean_ctor_get(v___y_1253_, 0);
v_action_1257_ = lean_ctor_get_uint8(v___y_1253_, sizeof(void*)*3);
v_wantsRebuild_1258_ = lean_ctor_get_uint8(v___y_1253_, sizeof(void*)*3 + 1);
v_canceled_1259_ = lean_ctor_get_uint8(v___y_1253_, sizeof(void*)*3 + 2);
v_trace_1260_ = lean_ctor_get(v___y_1253_, 1);
v_buildTime_1261_ = lean_ctor_get(v___y_1253_, 2);
v_isSharedCheck_1274_ = !lean_is_exclusive(v___y_1253_);
if (v_isSharedCheck_1274_ == 0)
{
v___x_1263_ = v___y_1253_;
v_isShared_1264_ = v_isSharedCheck_1274_;
goto v_resetjp_1262_;
}
else
{
lean_inc(v_buildTime_1261_);
lean_inc(v_trace_1260_);
lean_inc(v_log_1256_);
lean_dec(v___y_1253_);
v___x_1263_ = lean_box(0);
v_isShared_1264_ = v_isSharedCheck_1274_;
goto v_resetjp_1262_;
}
v_resetjp_1262_:
{
lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1269_; 
v___x_1265_ = lean_array_uget_borrowed(v_as_1249_, v_i_1250_);
v___x_1266_ = lean_box(0);
lean_inc(v___x_1265_);
v___x_1267_ = lean_array_push(v_log_1256_, v___x_1265_);
if (v_isShared_1264_ == 0)
{
lean_ctor_set(v___x_1263_, 0, v___x_1267_);
v___x_1269_ = v___x_1263_;
goto v_reusejp_1268_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v___x_1267_);
lean_ctor_set(v_reuseFailAlloc_1273_, 1, v_trace_1260_);
lean_ctor_set(v_reuseFailAlloc_1273_, 2, v_buildTime_1261_);
lean_ctor_set_uint8(v_reuseFailAlloc_1273_, sizeof(void*)*3, v_action_1257_);
lean_ctor_set_uint8(v_reuseFailAlloc_1273_, sizeof(void*)*3 + 1, v_wantsRebuild_1258_);
lean_ctor_set_uint8(v_reuseFailAlloc_1273_, sizeof(void*)*3 + 2, v_canceled_1259_);
v___x_1269_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1268_;
}
v_reusejp_1268_:
{
size_t v___x_1270_; size_t v___x_1271_; 
v___x_1270_ = ((size_t)1ULL);
v___x_1271_ = lean_usize_add(v_i_1250_, v___x_1270_);
v_i_1250_ = v___x_1271_;
v_b_1252_ = v___x_1266_;
v___y_1253_ = v___x_1269_;
goto _start;
}
}
}
else
{
lean_object* v___x_1275_; 
v___x_1275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1275_, 0, v_b_1252_);
lean_ctor_set(v___x_1275_, 1, v___y_1253_);
return v___x_1275_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay_spec__0___redArg___boxed(lean_object* v_as_1276_, lean_object* v_i_1277_, lean_object* v_stop_1278_, lean_object* v_b_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_){
_start:
{
size_t v_i_boxed_1282_; size_t v_stop_boxed_1283_; lean_object* v_res_1284_; 
v_i_boxed_1282_ = lean_unbox_usize(v_i_1277_);
lean_dec(v_i_1277_);
v_stop_boxed_1283_ = lean_unbox_usize(v_stop_1278_);
lean_dec(v_stop_1278_);
v_res_1284_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay_spec__0___redArg(v_as_1276_, v_i_boxed_1282_, v_stop_boxed_1283_, v_b_1279_, v___y_1280_);
lean_dec_ref(v_as_1276_);
return v_res_1284_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay(lean_object* v_log_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_){
_start:
{
lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; uint8_t v___x_1296_; 
v___x_1293_ = lean_unsigned_to_nat(0u);
v___x_1294_ = lean_array_get_size(v_log_1285_);
v___x_1295_ = lean_box(0);
v___x_1296_ = lean_nat_dec_lt(v___x_1293_, v___x_1294_);
if (v___x_1296_ == 0)
{
lean_object* v___x_1297_; 
v___x_1297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1295_);
lean_ctor_set(v___x_1297_, 1, v_a_1291_);
return v___x_1297_;
}
else
{
size_t v___x_1298_; size_t v___x_1299_; lean_object* v___x_1300_; 
v___x_1298_ = ((size_t)0ULL);
v___x_1299_ = lean_usize_of_nat(v___x_1294_);
v___x_1300_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay_spec__0___redArg(v_log_1285_, v___x_1298_, v___x_1299_, v___x_1295_, v_a_1291_);
return v___x_1300_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay___boxed(lean_object* v_log_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_){
_start:
{
lean_object* v_res_1309_; 
v_res_1309_ = l___private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay(v_log_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_);
lean_dec_ref(v_a_1306_);
lean_dec_ref(v_a_1305_);
lean_dec(v_a_1304_);
lean_dec(v_a_1303_);
lean_dec_ref(v_a_1302_);
lean_dec_ref(v_log_1301_);
return v_res_1309_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay_spec__0(lean_object* v_as_1310_, size_t v_i_1311_, size_t v_stop_1312_, lean_object* v_b_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_){
_start:
{
lean_object* v___x_1321_; 
v___x_1321_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay_spec__0___redArg(v_as_1310_, v_i_1311_, v_stop_1312_, v_b_1313_, v___y_1319_);
return v___x_1321_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay_spec__0___boxed(lean_object* v_as_1322_, lean_object* v_i_1323_, lean_object* v_stop_1324_, lean_object* v_b_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_){
_start:
{
size_t v_i_boxed_1333_; size_t v_stop_boxed_1334_; lean_object* v_res_1335_; 
v_i_boxed_1333_ = lean_unbox_usize(v_i_1323_);
lean_dec(v_i_1323_);
v_stop_boxed_1334_ = lean_unbox_usize(v_stop_1324_);
lean_dec(v_stop_1324_);
v_res_1335_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay_spec__0(v_as_1322_, v_i_boxed_1333_, v_stop_boxed_1334_, v_b_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
lean_dec_ref(v___y_1330_);
lean_dec_ref(v___y_1329_);
lean_dec(v___y_1328_);
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
lean_dec_ref(v_as_1322_);
return v_res_1335_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___redArg(lean_object* v_inst_1336_, lean_object* v_inst_1337_, lean_object* v_info_1338_, lean_object* v_depTrace_1339_, lean_object* v_savedTrace_1340_, lean_object* v_oldTrace_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_){
_start:
{
if (lean_obj_tag(v_savedTrace_1340_) == 2)
{
lean_object* v_data_1349_; lean_object* v___x_1351_; uint8_t v_isShared_1352_; uint8_t v_isSharedCheck_1400_; 
v_data_1349_ = lean_ctor_get(v_savedTrace_1340_, 0);
v_isSharedCheck_1400_ = !lean_is_exclusive(v_savedTrace_1340_);
if (v_isSharedCheck_1400_ == 0)
{
v___x_1351_ = v_savedTrace_1340_;
v_isShared_1352_ = v_isSharedCheck_1400_;
goto v_resetjp_1350_;
}
else
{
lean_inc(v_data_1349_);
lean_dec(v_savedTrace_1340_);
v___x_1351_ = lean_box(0);
v_isShared_1352_ = v_isSharedCheck_1400_;
goto v_resetjp_1350_;
}
v_resetjp_1350_:
{
uint64_t v_depHash_1353_; lean_object* v_log_1354_; lean_object* v___x_1355_; lean_object* v___x_1357_; 
v_depHash_1353_ = lean_ctor_get_uint64(v_data_1349_, sizeof(void*)*3);
v_log_1354_ = lean_ctor_get(v_data_1349_, 2);
lean_inc_ref(v_log_1354_);
lean_dec_ref(v_data_1349_);
v___x_1355_ = lean_box_uint64(v_depHash_1353_);
if (v_isShared_1352_ == 0)
{
lean_ctor_set_tag(v___x_1351_, 1);
lean_ctor_set(v___x_1351_, 0, v___x_1355_);
v___x_1357_ = v___x_1351_;
goto v_reusejp_1356_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v___x_1355_);
v___x_1357_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1356_;
}
v_reusejp_1356_:
{
lean_object* v___x_1358_; lean_object* v_a_1359_; lean_object* v_a_1360_; lean_object* v___x_1362_; uint8_t v_isShared_1363_; uint8_t v_isSharedCheck_1398_; 
v___x_1358_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___redArg(v_inst_1336_, v_inst_1337_, v_info_1338_, v_depTrace_1339_, v___x_1357_, v_oldTrace_1341_, v_a_1346_, v_a_1347_);
v_a_1359_ = lean_ctor_get(v___x_1358_, 0);
v_a_1360_ = lean_ctor_get(v___x_1358_, 1);
v_isSharedCheck_1398_ = !lean_is_exclusive(v___x_1358_);
if (v_isSharedCheck_1398_ == 0)
{
v___x_1362_ = v___x_1358_;
v_isShared_1363_ = v_isSharedCheck_1398_;
goto v_resetjp_1361_;
}
else
{
lean_inc(v_a_1360_);
lean_inc(v_a_1359_);
lean_dec(v___x_1358_);
v___x_1362_ = lean_box(0);
v_isShared_1363_ = v_isSharedCheck_1398_;
goto v_resetjp_1361_;
}
v_resetjp_1361_:
{
lean_object* v___y_1365_; lean_object* v___x_1369_; lean_object* v___x_1370_; uint8_t v___x_1371_; 
v___x_1369_ = lean_obj_tag_nat(v_a_1359_);
v___x_1370_ = lean_unsigned_to_nat(0u);
v___x_1371_ = lean_nat_dec_eq(v___x_1369_, v___x_1370_);
if (v___x_1371_ == 0)
{
lean_object* v_log_1372_; uint8_t v_action_1373_; uint8_t v_wantsRebuild_1374_; uint8_t v_canceled_1375_; lean_object* v_trace_1376_; lean_object* v_buildTime_1377_; lean_object* v___x_1379_; uint8_t v_isShared_1380_; uint8_t v_isSharedCheck_1397_; 
v_log_1372_ = lean_ctor_get(v_a_1360_, 0);
v_action_1373_ = lean_ctor_get_uint8(v_a_1360_, sizeof(void*)*3);
v_wantsRebuild_1374_ = lean_ctor_get_uint8(v_a_1360_, sizeof(void*)*3 + 1);
v_canceled_1375_ = lean_ctor_get_uint8(v_a_1360_, sizeof(void*)*3 + 2);
v_trace_1376_ = lean_ctor_get(v_a_1360_, 1);
v_buildTime_1377_ = lean_ctor_get(v_a_1360_, 2);
v_isSharedCheck_1397_ = !lean_is_exclusive(v_a_1360_);
if (v_isSharedCheck_1397_ == 0)
{
v___x_1379_ = v_a_1360_;
v_isShared_1380_ = v_isSharedCheck_1397_;
goto v_resetjp_1378_;
}
else
{
lean_inc(v_buildTime_1377_);
lean_inc(v_trace_1376_);
lean_inc(v_log_1372_);
lean_dec(v_a_1360_);
v___x_1379_ = lean_box(0);
v_isShared_1380_ = v_isSharedCheck_1397_;
goto v_resetjp_1378_;
}
v_resetjp_1378_:
{
uint8_t v___x_1381_; uint8_t v___x_1382_; lean_object* v___x_1384_; 
v___x_1381_ = 2;
v___x_1382_ = l_Lake_JobAction_merge(v_action_1373_, v___x_1381_);
if (v_isShared_1380_ == 0)
{
v___x_1384_ = v___x_1379_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1396_; 
v_reuseFailAlloc_1396_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1396_, 0, v_log_1372_);
lean_ctor_set(v_reuseFailAlloc_1396_, 1, v_trace_1376_);
lean_ctor_set(v_reuseFailAlloc_1396_, 2, v_buildTime_1377_);
lean_ctor_set_uint8(v_reuseFailAlloc_1396_, sizeof(void*)*3 + 1, v_wantsRebuild_1374_);
lean_ctor_set_uint8(v_reuseFailAlloc_1396_, sizeof(void*)*3 + 2, v_canceled_1375_);
v___x_1384_ = v_reuseFailAlloc_1396_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
lean_object* v___x_1385_; 
lean_ctor_set_uint8(v___x_1384_, sizeof(void*)*3, v___x_1382_);
v___x_1385_ = l___private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay(v_log_1354_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v___x_1384_);
lean_dec_ref(v_log_1354_);
if (lean_ptr_tag(v___x_1385_) == 0)
{
lean_object* v_a_1386_; 
v_a_1386_ = lean_ctor_get(v___x_1385_, 1);
lean_inc(v_a_1386_);
lean_dec_ref_known(v___x_1385_, 2);
v___y_1365_ = v_a_1386_;
goto v___jp_1364_;
}
else
{
lean_object* v_a_1387_; lean_object* v_a_1388_; lean_object* v___x_1390_; uint8_t v_isShared_1391_; uint8_t v_isSharedCheck_1395_; 
lean_del_object(v___x_1362_);
lean_dec(v_a_1359_);
v_a_1387_ = lean_ctor_get(v___x_1385_, 0);
v_a_1388_ = lean_ctor_get(v___x_1385_, 1);
v_isSharedCheck_1395_ = !lean_is_exclusive(v___x_1385_);
if (v_isSharedCheck_1395_ == 0)
{
v___x_1390_ = v___x_1385_;
v_isShared_1391_ = v_isSharedCheck_1395_;
goto v_resetjp_1389_;
}
else
{
lean_inc(v_a_1388_);
lean_inc(v_a_1387_);
lean_dec(v___x_1385_);
v___x_1390_ = lean_box(0);
v_isShared_1391_ = v_isSharedCheck_1395_;
goto v_resetjp_1389_;
}
v_resetjp_1389_:
{
lean_object* v___x_1393_; 
if (v_isShared_1391_ == 0)
{
v___x_1393_ = v___x_1390_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1394_; 
v_reuseFailAlloc_1394_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1394_, 0, v_a_1387_);
lean_ctor_set(v_reuseFailAlloc_1394_, 1, v_a_1388_);
v___x_1393_ = v_reuseFailAlloc_1394_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
return v___x_1393_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_log_1354_);
v___y_1365_ = v_a_1360_;
goto v___jp_1364_;
}
v___jp_1364_:
{
lean_object* v___x_1367_; 
if (v_isShared_1363_ == 0)
{
lean_ctor_set(v___x_1362_, 1, v___y_1365_);
v___x_1367_ = v___x_1362_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v_a_1359_);
lean_ctor_set(v_reuseFailAlloc_1368_, 1, v___y_1365_);
v___x_1367_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
return v___x_1367_;
}
}
}
}
}
}
else
{
lean_object* v_toBuildConfig_1401_; uint8_t v_oldMode_1402_; 
lean_dec(v_savedTrace_1340_);
lean_dec_ref(v_inst_1336_);
v_toBuildConfig_1401_ = lean_ctor_get(v_a_1346_, 0);
v_oldMode_1402_ = lean_ctor_get_uint8(v_toBuildConfig_1401_, sizeof(void*)*6);
if (v_oldMode_1402_ == 0)
{
uint8_t v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; 
lean_dec(v_info_1338_);
lean_dec_ref(v_inst_1337_);
v___x_1403_ = 0;
v___x_1404_ = lean_box(v___x_1403_);
v___x_1405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1405_, 0, v___x_1404_);
lean_ctor_set(v___x_1405_, 1, v_a_1347_);
return v___x_1405_;
}
else
{
uint8_t v___x_1406_; 
v___x_1406_ = l_Lake_MTime_checkUpToDate___redArg(v_inst_1337_, v_info_1338_, v_oldTrace_1341_);
if (v___x_1406_ == 0)
{
uint8_t v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; 
v___x_1407_ = 0;
v___x_1408_ = lean_box(v___x_1407_);
v___x_1409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1409_, 0, v___x_1408_);
lean_ctor_set(v___x_1409_, 1, v_a_1347_);
return v___x_1409_;
}
else
{
uint8_t v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; 
v___x_1410_ = 1;
v___x_1411_ = lean_box(v___x_1410_);
v___x_1412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1412_, 0, v___x_1411_);
lean_ctor_set(v___x_1412_, 1, v_a_1347_);
return v___x_1412_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___redArg___boxed(lean_object* v_inst_1413_, lean_object* v_inst_1414_, lean_object* v_info_1415_, lean_object* v_depTrace_1416_, lean_object* v_savedTrace_1417_, lean_object* v_oldTrace_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_, lean_object* v_a_1422_, lean_object* v_a_1423_, lean_object* v_a_1424_, lean_object* v_a_1425_){
_start:
{
lean_object* v_res_1426_; 
v_res_1426_ = l_Lake_SavedTrace_replayIfUpToDate_x27___redArg(v_inst_1413_, v_inst_1414_, v_info_1415_, v_depTrace_1416_, v_savedTrace_1417_, v_oldTrace_1418_, v_a_1419_, v_a_1420_, v_a_1421_, v_a_1422_, v_a_1423_, v_a_1424_);
lean_dec_ref(v_a_1423_);
lean_dec_ref(v_a_1422_);
lean_dec(v_a_1421_);
lean_dec(v_a_1420_);
lean_dec_ref(v_a_1419_);
lean_dec_ref(v_oldTrace_1418_);
lean_dec_ref(v_depTrace_1416_);
return v_res_1426_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27(lean_object* v_00_u03b9_1427_, lean_object* v_inst_1428_, lean_object* v_inst_1429_, lean_object* v_info_1430_, lean_object* v_depTrace_1431_, lean_object* v_savedTrace_1432_, lean_object* v_oldTrace_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_){
_start:
{
lean_object* v___x_1441_; 
v___x_1441_ = l_Lake_SavedTrace_replayIfUpToDate_x27___redArg(v_inst_1428_, v_inst_1429_, v_info_1430_, v_depTrace_1431_, v_savedTrace_1432_, v_oldTrace_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_, v_a_1439_);
return v___x_1441_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___boxed(lean_object* v_00_u03b9_1442_, lean_object* v_inst_1443_, lean_object* v_inst_1444_, lean_object* v_info_1445_, lean_object* v_depTrace_1446_, lean_object* v_savedTrace_1447_, lean_object* v_oldTrace_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_){
_start:
{
lean_object* v_res_1456_; 
v_res_1456_ = l_Lake_SavedTrace_replayIfUpToDate_x27(v_00_u03b9_1442_, v_inst_1443_, v_inst_1444_, v_info_1445_, v_depTrace_1446_, v_savedTrace_1447_, v_oldTrace_1448_, v_a_1449_, v_a_1450_, v_a_1451_, v_a_1452_, v_a_1453_, v_a_1454_);
lean_dec_ref(v_a_1453_);
lean_dec_ref(v_a_1452_);
lean_dec(v_a_1451_);
lean_dec(v_a_1450_);
lean_dec_ref(v_a_1449_);
lean_dec_ref(v_oldTrace_1448_);
lean_dec_ref(v_depTrace_1446_);
return v_res_1456_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate___redArg(lean_object* v_inst_1457_, lean_object* v_inst_1458_, lean_object* v_info_1459_, lean_object* v_depTrace_1460_, lean_object* v_savedTrace_1461_, lean_object* v_oldTrace_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_){
_start:
{
lean_object* v___x_1470_; 
v___x_1470_ = l_Lake_SavedTrace_replayIfUpToDate_x27___redArg(v_inst_1457_, v_inst_1458_, v_info_1459_, v_depTrace_1460_, v_savedTrace_1461_, v_oldTrace_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_, v_a_1468_);
if (lean_ptr_tag(v___x_1470_) == 0)
{
lean_object* v_a_1471_; lean_object* v_a_1472_; lean_object* v___x_1474_; uint8_t v_isShared_1475_; uint8_t v_isSharedCheck_1489_; 
v_a_1471_ = lean_ctor_get(v___x_1470_, 0);
v_a_1472_ = lean_ctor_get(v___x_1470_, 1);
v_isSharedCheck_1489_ = !lean_is_exclusive(v___x_1470_);
if (v_isSharedCheck_1489_ == 0)
{
v___x_1474_ = v___x_1470_;
v_isShared_1475_ = v_isSharedCheck_1489_;
goto v_resetjp_1473_;
}
else
{
lean_inc(v_a_1472_);
lean_inc(v_a_1471_);
lean_dec(v___x_1470_);
v___x_1474_ = lean_box(0);
v_isShared_1475_ = v_isSharedCheck_1489_;
goto v_resetjp_1473_;
}
v_resetjp_1473_:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; uint8_t v___x_1478_; 
v___x_1476_ = lean_obj_tag_nat(v_a_1471_);
lean_dec(v_a_1471_);
v___x_1477_ = lean_unsigned_to_nat(0u);
v___x_1478_ = lean_nat_dec_eq(v___x_1476_, v___x_1477_);
if (v___x_1478_ == 0)
{
uint8_t v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1482_; 
v___x_1479_ = 1;
v___x_1480_ = lean_box(v___x_1479_);
if (v_isShared_1475_ == 0)
{
lean_ctor_set(v___x_1474_, 0, v___x_1480_);
v___x_1482_ = v___x_1474_;
goto v_reusejp_1481_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v___x_1480_);
lean_ctor_set(v_reuseFailAlloc_1483_, 1, v_a_1472_);
v___x_1482_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1481_;
}
v_reusejp_1481_:
{
return v___x_1482_;
}
}
else
{
uint8_t v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1487_; 
v___x_1484_ = 0;
v___x_1485_ = lean_box(v___x_1484_);
if (v_isShared_1475_ == 0)
{
lean_ctor_set(v___x_1474_, 0, v___x_1485_);
v___x_1487_ = v___x_1474_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v___x_1485_);
lean_ctor_set(v_reuseFailAlloc_1488_, 1, v_a_1472_);
v___x_1487_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
return v___x_1487_;
}
}
}
}
else
{
lean_object* v_a_1490_; lean_object* v_a_1491_; lean_object* v___x_1493_; uint8_t v_isShared_1494_; uint8_t v_isSharedCheck_1498_; 
v_a_1490_ = lean_ctor_get(v___x_1470_, 0);
v_a_1491_ = lean_ctor_get(v___x_1470_, 1);
v_isSharedCheck_1498_ = !lean_is_exclusive(v___x_1470_);
if (v_isSharedCheck_1498_ == 0)
{
v___x_1493_ = v___x_1470_;
v_isShared_1494_ = v_isSharedCheck_1498_;
goto v_resetjp_1492_;
}
else
{
lean_inc(v_a_1491_);
lean_inc(v_a_1490_);
lean_dec(v___x_1470_);
v___x_1493_ = lean_box(0);
v_isShared_1494_ = v_isSharedCheck_1498_;
goto v_resetjp_1492_;
}
v_resetjp_1492_:
{
lean_object* v___x_1496_; 
if (v_isShared_1494_ == 0)
{
v___x_1496_ = v___x_1493_;
goto v_reusejp_1495_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v_a_1490_);
lean_ctor_set(v_reuseFailAlloc_1497_, 1, v_a_1491_);
v___x_1496_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1495_;
}
v_reusejp_1495_:
{
return v___x_1496_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate___redArg___boxed(lean_object* v_inst_1499_, lean_object* v_inst_1500_, lean_object* v_info_1501_, lean_object* v_depTrace_1502_, lean_object* v_savedTrace_1503_, lean_object* v_oldTrace_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_){
_start:
{
lean_object* v_res_1512_; 
v_res_1512_ = l_Lake_SavedTrace_replayIfUpToDate___redArg(v_inst_1499_, v_inst_1500_, v_info_1501_, v_depTrace_1502_, v_savedTrace_1503_, v_oldTrace_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_, v_a_1509_, v_a_1510_);
lean_dec_ref(v_a_1509_);
lean_dec_ref(v_a_1508_);
lean_dec(v_a_1507_);
lean_dec(v_a_1506_);
lean_dec_ref(v_a_1505_);
lean_dec_ref(v_oldTrace_1504_);
lean_dec_ref(v_depTrace_1502_);
return v_res_1512_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate(lean_object* v_00_u03b9_1513_, lean_object* v_inst_1514_, lean_object* v_inst_1515_, lean_object* v_info_1516_, lean_object* v_depTrace_1517_, lean_object* v_savedTrace_1518_, lean_object* v_oldTrace_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_){
_start:
{
lean_object* v___x_1527_; 
v___x_1527_ = l_Lake_SavedTrace_replayIfUpToDate_x27___redArg(v_inst_1514_, v_inst_1515_, v_info_1516_, v_depTrace_1517_, v_savedTrace_1518_, v_oldTrace_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_);
if (lean_ptr_tag(v___x_1527_) == 0)
{
lean_object* v_a_1528_; lean_object* v_a_1529_; lean_object* v___x_1531_; uint8_t v_isShared_1532_; uint8_t v_isSharedCheck_1546_; 
v_a_1528_ = lean_ctor_get(v___x_1527_, 0);
v_a_1529_ = lean_ctor_get(v___x_1527_, 1);
v_isSharedCheck_1546_ = !lean_is_exclusive(v___x_1527_);
if (v_isSharedCheck_1546_ == 0)
{
v___x_1531_ = v___x_1527_;
v_isShared_1532_ = v_isSharedCheck_1546_;
goto v_resetjp_1530_;
}
else
{
lean_inc(v_a_1529_);
lean_inc(v_a_1528_);
lean_dec(v___x_1527_);
v___x_1531_ = lean_box(0);
v_isShared_1532_ = v_isSharedCheck_1546_;
goto v_resetjp_1530_;
}
v_resetjp_1530_:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; uint8_t v___x_1535_; 
v___x_1533_ = lean_obj_tag_nat(v_a_1528_);
lean_dec(v_a_1528_);
v___x_1534_ = lean_unsigned_to_nat(0u);
v___x_1535_ = lean_nat_dec_eq(v___x_1533_, v___x_1534_);
if (v___x_1535_ == 0)
{
uint8_t v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1539_; 
v___x_1536_ = 1;
v___x_1537_ = lean_box(v___x_1536_);
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 0, v___x_1537_);
v___x_1539_ = v___x_1531_;
goto v_reusejp_1538_;
}
else
{
lean_object* v_reuseFailAlloc_1540_; 
v_reuseFailAlloc_1540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1540_, 0, v___x_1537_);
lean_ctor_set(v_reuseFailAlloc_1540_, 1, v_a_1529_);
v___x_1539_ = v_reuseFailAlloc_1540_;
goto v_reusejp_1538_;
}
v_reusejp_1538_:
{
return v___x_1539_;
}
}
else
{
uint8_t v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1544_; 
v___x_1541_ = 0;
v___x_1542_ = lean_box(v___x_1541_);
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 0, v___x_1542_);
v___x_1544_ = v___x_1531_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v___x_1542_);
lean_ctor_set(v_reuseFailAlloc_1545_, 1, v_a_1529_);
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
else
{
lean_object* v_a_1547_; lean_object* v_a_1548_; lean_object* v___x_1550_; uint8_t v_isShared_1551_; uint8_t v_isSharedCheck_1555_; 
v_a_1547_ = lean_ctor_get(v___x_1527_, 0);
v_a_1548_ = lean_ctor_get(v___x_1527_, 1);
v_isSharedCheck_1555_ = !lean_is_exclusive(v___x_1527_);
if (v_isSharedCheck_1555_ == 0)
{
v___x_1550_ = v___x_1527_;
v_isShared_1551_ = v_isSharedCheck_1555_;
goto v_resetjp_1549_;
}
else
{
lean_inc(v_a_1548_);
lean_inc(v_a_1547_);
lean_dec(v___x_1527_);
v___x_1550_ = lean_box(0);
v_isShared_1551_ = v_isSharedCheck_1555_;
goto v_resetjp_1549_;
}
v_resetjp_1549_:
{
lean_object* v___x_1553_; 
if (v_isShared_1551_ == 0)
{
v___x_1553_ = v___x_1550_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1554_; 
v_reuseFailAlloc_1554_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1554_, 0, v_a_1547_);
lean_ctor_set(v_reuseFailAlloc_1554_, 1, v_a_1548_);
v___x_1553_ = v_reuseFailAlloc_1554_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
return v___x_1553_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate___boxed(lean_object* v_00_u03b9_1556_, lean_object* v_inst_1557_, lean_object* v_inst_1558_, lean_object* v_info_1559_, lean_object* v_depTrace_1560_, lean_object* v_savedTrace_1561_, lean_object* v_oldTrace_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_){
_start:
{
lean_object* v_res_1570_; 
v_res_1570_ = l_Lake_SavedTrace_replayIfUpToDate(v_00_u03b9_1556_, v_inst_1557_, v_inst_1558_, v_info_1559_, v_depTrace_1560_, v_savedTrace_1561_, v_oldTrace_1562_, v_a_1563_, v_a_1564_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
lean_dec_ref(v_a_1567_);
lean_dec_ref(v_a_1566_);
lean_dec(v_a_1565_);
lean_dec(v_a_1564_);
lean_dec_ref(v_a_1563_);
lean_dec_ref(v_oldTrace_1562_);
lean_dec_ref(v_depTrace_1560_);
return v_res_1570_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayCachedIfUpToDate___redArg(uint64_t v_inputHash_1571_, lean_object* v_self_1572_, lean_object* v_a_1573_){
_start:
{
lean_object* v___y_1576_; 
if (lean_obj_tag(v_self_1572_) == 2)
{
lean_object* v_data_1595_; uint64_t v_depHash_1596_; lean_object* v_log_1597_; uint8_t v_synthetic_1598_; uint8_t v___x_1599_; lean_object* v___y_1601_; 
v_data_1595_ = lean_ctor_get(v_self_1572_, 0);
v_depHash_1596_ = lean_ctor_get_uint64(v_data_1595_, sizeof(void*)*3);
v_log_1597_ = lean_ctor_get(v_data_1595_, 2);
v_synthetic_1598_ = lean_ctor_get_uint8(v_data_1595_, sizeof(void*)*3 + 8);
v___x_1599_ = lean_uint64_dec_eq(v_depHash_1596_, v_inputHash_1571_);
if (v___x_1599_ == 0)
{
v___y_1576_ = v_a_1573_;
goto v___jp_1575_;
}
else
{
if (v_synthetic_1598_ == 0)
{
goto v___jp_1604_;
}
else
{
lean_object* v___x_1637_; lean_object* v___x_1638_; uint8_t v___x_1639_; 
v___x_1637_ = lean_array_get_size(v_log_1597_);
v___x_1638_ = lean_unsigned_to_nat(0u);
v___x_1639_ = lean_nat_dec_eq(v___x_1637_, v___x_1638_);
if (v___x_1639_ == 0)
{
goto v___jp_1604_;
}
else
{
lean_object* v_log_1640_; uint8_t v_action_1641_; uint8_t v_wantsRebuild_1642_; uint8_t v_canceled_1643_; lean_object* v_trace_1644_; lean_object* v_buildTime_1645_; lean_object* v___x_1647_; uint8_t v_isShared_1648_; uint8_t v_isSharedCheck_1654_; 
v_log_1640_ = lean_ctor_get(v_a_1573_, 0);
v_action_1641_ = lean_ctor_get_uint8(v_a_1573_, sizeof(void*)*3);
v_wantsRebuild_1642_ = lean_ctor_get_uint8(v_a_1573_, sizeof(void*)*3 + 1);
v_canceled_1643_ = lean_ctor_get_uint8(v_a_1573_, sizeof(void*)*3 + 2);
v_trace_1644_ = lean_ctor_get(v_a_1573_, 1);
v_buildTime_1645_ = lean_ctor_get(v_a_1573_, 2);
v_isSharedCheck_1654_ = !lean_is_exclusive(v_a_1573_);
if (v_isSharedCheck_1654_ == 0)
{
v___x_1647_ = v_a_1573_;
v_isShared_1648_ = v_isSharedCheck_1654_;
goto v_resetjp_1646_;
}
else
{
lean_inc(v_buildTime_1645_);
lean_inc(v_trace_1644_);
lean_inc(v_log_1640_);
lean_dec(v_a_1573_);
v___x_1647_ = lean_box(0);
v_isShared_1648_ = v_isSharedCheck_1654_;
goto v_resetjp_1646_;
}
v_resetjp_1646_:
{
uint8_t v___x_1649_; uint8_t v___x_1650_; lean_object* v___x_1652_; 
v___x_1649_ = 1;
v___x_1650_ = l_Lake_JobAction_merge(v_action_1641_, v___x_1649_);
if (v_isShared_1648_ == 0)
{
v___x_1652_ = v___x_1647_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v_log_1640_);
lean_ctor_set(v_reuseFailAlloc_1653_, 1, v_trace_1644_);
lean_ctor_set(v_reuseFailAlloc_1653_, 2, v_buildTime_1645_);
lean_ctor_set_uint8(v_reuseFailAlloc_1653_, sizeof(void*)*3 + 1, v_wantsRebuild_1642_);
lean_ctor_set_uint8(v_reuseFailAlloc_1653_, sizeof(void*)*3 + 2, v_canceled_1643_);
v___x_1652_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
lean_ctor_set_uint8(v___x_1652_, sizeof(void*)*3, v___x_1650_);
v___y_1601_ = v___x_1652_;
goto v___jp_1600_;
}
}
}
}
}
v___jp_1600_:
{
lean_object* v___x_1602_; lean_object* v___x_1603_; 
v___x_1602_ = lean_box(v___x_1599_);
v___x_1603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1603_, 0, v___x_1602_);
lean_ctor_set(v___x_1603_, 1, v___y_1601_);
return v___x_1603_;
}
v___jp_1604_:
{
lean_object* v_log_1605_; uint8_t v_action_1606_; uint8_t v_wantsRebuild_1607_; uint8_t v_canceled_1608_; lean_object* v_trace_1609_; lean_object* v_buildTime_1610_; lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1636_; 
v_log_1605_ = lean_ctor_get(v_a_1573_, 0);
v_action_1606_ = lean_ctor_get_uint8(v_a_1573_, sizeof(void*)*3);
v_wantsRebuild_1607_ = lean_ctor_get_uint8(v_a_1573_, sizeof(void*)*3 + 1);
v_canceled_1608_ = lean_ctor_get_uint8(v_a_1573_, sizeof(void*)*3 + 2);
v_trace_1609_ = lean_ctor_get(v_a_1573_, 1);
v_buildTime_1610_ = lean_ctor_get(v_a_1573_, 2);
v_isSharedCheck_1636_ = !lean_is_exclusive(v_a_1573_);
if (v_isSharedCheck_1636_ == 0)
{
v___x_1612_ = v_a_1573_;
v_isShared_1613_ = v_isSharedCheck_1636_;
goto v_resetjp_1611_;
}
else
{
lean_inc(v_buildTime_1610_);
lean_inc(v_trace_1609_);
lean_inc(v_log_1605_);
lean_dec(v_a_1573_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1636_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
uint8_t v___x_1614_; uint8_t v___x_1615_; lean_object* v___x_1617_; 
v___x_1614_ = 2;
v___x_1615_ = l_Lake_JobAction_merge(v_action_1606_, v___x_1614_);
if (v_isShared_1613_ == 0)
{
v___x_1617_ = v___x_1612_;
goto v_reusejp_1616_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v_log_1605_);
lean_ctor_set(v_reuseFailAlloc_1635_, 1, v_trace_1609_);
lean_ctor_set(v_reuseFailAlloc_1635_, 2, v_buildTime_1610_);
lean_ctor_set_uint8(v_reuseFailAlloc_1635_, sizeof(void*)*3 + 1, v_wantsRebuild_1607_);
lean_ctor_set_uint8(v_reuseFailAlloc_1635_, sizeof(void*)*3 + 2, v_canceled_1608_);
v___x_1617_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1616_;
}
v_reusejp_1616_:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; uint8_t v___x_1620_; 
lean_ctor_set_uint8(v___x_1617_, sizeof(void*)*3, v___x_1615_);
v___x_1618_ = lean_unsigned_to_nat(0u);
v___x_1619_ = lean_array_get_size(v_log_1597_);
v___x_1620_ = lean_nat_dec_lt(v___x_1618_, v___x_1619_);
if (v___x_1620_ == 0)
{
v___y_1601_ = v___x_1617_;
goto v___jp_1600_;
}
else
{
lean_object* v___x_1621_; size_t v___x_1622_; size_t v___x_1623_; lean_object* v___x_1624_; 
v___x_1621_ = lean_box(0);
v___x_1622_ = ((size_t)0ULL);
v___x_1623_ = lean_usize_of_nat(v___x_1619_);
v___x_1624_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay_spec__0___redArg(v_log_1597_, v___x_1622_, v___x_1623_, v___x_1621_, v___x_1617_);
if (lean_ptr_tag(v___x_1624_) == 0)
{
lean_object* v_a_1625_; 
v_a_1625_ = lean_ctor_get(v___x_1624_, 1);
lean_inc(v_a_1625_);
lean_dec_ref_known(v___x_1624_, 2);
v___y_1601_ = v_a_1625_;
goto v___jp_1600_;
}
else
{
lean_object* v_a_1626_; lean_object* v_a_1627_; lean_object* v___x_1629_; uint8_t v_isShared_1630_; uint8_t v_isSharedCheck_1634_; 
v_a_1626_ = lean_ctor_get(v___x_1624_, 0);
v_a_1627_ = lean_ctor_get(v___x_1624_, 1);
v_isSharedCheck_1634_ = !lean_is_exclusive(v___x_1624_);
if (v_isSharedCheck_1634_ == 0)
{
v___x_1629_ = v___x_1624_;
v_isShared_1630_ = v_isSharedCheck_1634_;
goto v_resetjp_1628_;
}
else
{
lean_inc(v_a_1627_);
lean_inc(v_a_1626_);
lean_dec(v___x_1624_);
v___x_1629_ = lean_box(0);
v_isShared_1630_ = v_isSharedCheck_1634_;
goto v_resetjp_1628_;
}
v_resetjp_1628_:
{
lean_object* v___x_1632_; 
if (v_isShared_1630_ == 0)
{
v___x_1632_ = v___x_1629_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v_a_1626_);
lean_ctor_set(v_reuseFailAlloc_1633_, 1, v_a_1627_);
v___x_1632_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
return v___x_1632_;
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
v___y_1576_ = v_a_1573_;
goto v___jp_1575_;
}
v___jp_1575_:
{
lean_object* v_log_1577_; uint8_t v_action_1578_; uint8_t v_wantsRebuild_1579_; uint8_t v_canceled_1580_; lean_object* v_trace_1581_; lean_object* v_buildTime_1582_; lean_object* v___x_1584_; uint8_t v_isShared_1585_; uint8_t v_isSharedCheck_1594_; 
v_log_1577_ = lean_ctor_get(v___y_1576_, 0);
v_action_1578_ = lean_ctor_get_uint8(v___y_1576_, sizeof(void*)*3);
v_wantsRebuild_1579_ = lean_ctor_get_uint8(v___y_1576_, sizeof(void*)*3 + 1);
v_canceled_1580_ = lean_ctor_get_uint8(v___y_1576_, sizeof(void*)*3 + 2);
v_trace_1581_ = lean_ctor_get(v___y_1576_, 1);
v_buildTime_1582_ = lean_ctor_get(v___y_1576_, 2);
v_isSharedCheck_1594_ = !lean_is_exclusive(v___y_1576_);
if (v_isSharedCheck_1594_ == 0)
{
v___x_1584_ = v___y_1576_;
v_isShared_1585_ = v_isSharedCheck_1594_;
goto v_resetjp_1583_;
}
else
{
lean_inc(v_buildTime_1582_);
lean_inc(v_trace_1581_);
lean_inc(v_log_1577_);
lean_dec(v___y_1576_);
v___x_1584_ = lean_box(0);
v_isShared_1585_ = v_isSharedCheck_1594_;
goto v_resetjp_1583_;
}
v_resetjp_1583_:
{
uint8_t v___x_1586_; uint8_t v___x_1587_; lean_object* v___x_1589_; 
v___x_1586_ = 1;
v___x_1587_ = l_Lake_JobAction_merge(v_action_1578_, v___x_1586_);
if (v_isShared_1585_ == 0)
{
v___x_1589_ = v___x_1584_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v_log_1577_);
lean_ctor_set(v_reuseFailAlloc_1593_, 1, v_trace_1581_);
lean_ctor_set(v_reuseFailAlloc_1593_, 2, v_buildTime_1582_);
lean_ctor_set_uint8(v_reuseFailAlloc_1593_, sizeof(void*)*3 + 1, v_wantsRebuild_1579_);
lean_ctor_set_uint8(v_reuseFailAlloc_1593_, sizeof(void*)*3 + 2, v_canceled_1580_);
v___x_1589_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
uint8_t v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; 
lean_ctor_set_uint8(v___x_1589_, sizeof(void*)*3, v___x_1587_);
v___x_1590_ = 0;
v___x_1591_ = lean_box(v___x_1590_);
v___x_1592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1592_, 0, v___x_1591_);
lean_ctor_set(v___x_1592_, 1, v___x_1589_);
return v___x_1592_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayCachedIfUpToDate___redArg___boxed(lean_object* v_inputHash_1655_, lean_object* v_self_1656_, lean_object* v_a_1657_, lean_object* v_a_1658_){
_start:
{
uint64_t v_inputHash_boxed_1659_; lean_object* v_res_1660_; 
v_inputHash_boxed_1659_ = lean_unbox_uint64(v_inputHash_1655_);
lean_dec_ref(v_inputHash_1655_);
v_res_1660_ = l_Lake_SavedTrace_replayCachedIfUpToDate___redArg(v_inputHash_boxed_1659_, v_self_1656_, v_a_1657_);
lean_dec(v_self_1656_);
return v_res_1660_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayCachedIfUpToDate(uint64_t v_inputHash_1661_, lean_object* v_self_1662_, lean_object* v_a_1663_, lean_object* v_a_1664_, lean_object* v_a_1665_, lean_object* v_a_1666_, lean_object* v_a_1667_, lean_object* v_a_1668_){
_start:
{
lean_object* v___x_1670_; 
v___x_1670_ = l_Lake_SavedTrace_replayCachedIfUpToDate___redArg(v_inputHash_1661_, v_self_1662_, v_a_1668_);
return v___x_1670_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayCachedIfUpToDate___boxed(lean_object* v_inputHash_1671_, lean_object* v_self_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_, lean_object* v_a_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_){
_start:
{
uint64_t v_inputHash_boxed_1680_; lean_object* v_res_1681_; 
v_inputHash_boxed_1680_ = lean_unbox_uint64(v_inputHash_1671_);
lean_dec_ref(v_inputHash_1671_);
v_res_1681_ = l_Lake_SavedTrace_replayCachedIfUpToDate(v_inputHash_boxed_1680_, v_self_1672_, v_a_1673_, v_a_1674_, v_a_1675_, v_a_1676_, v_a_1677_, v_a_1678_);
lean_dec_ref(v_a_1677_);
lean_dec_ref(v_a_1676_);
lean_dec(v_a_1675_);
lean_dec(v_a_1674_);
lean_dec_ref(v_a_1673_);
lean_dec(v_self_1672_);
return v_res_1681_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayOrFetchIfUpToDate___redArg(uint64_t v_inputHash_1682_, lean_object* v_self_1683_, lean_object* v_a_1684_){
_start:
{
lean_object* v___x_1686_; 
v___x_1686_ = l_Lake_SavedTrace_replayCachedIfUpToDate___redArg(v_inputHash_1682_, v_self_1683_, v_a_1684_);
return v___x_1686_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayOrFetchIfUpToDate___redArg___boxed(lean_object* v_inputHash_1687_, lean_object* v_self_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_){
_start:
{
uint64_t v_inputHash_boxed_1691_; lean_object* v_res_1692_; 
v_inputHash_boxed_1691_ = lean_unbox_uint64(v_inputHash_1687_);
lean_dec_ref(v_inputHash_1687_);
v_res_1692_ = l_Lake_SavedTrace_replayOrFetchIfUpToDate___redArg(v_inputHash_boxed_1691_, v_self_1688_, v_a_1689_);
lean_dec(v_self_1688_);
return v_res_1692_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayOrFetchIfUpToDate(uint64_t v_inputHash_1693_, lean_object* v_self_1694_, lean_object* v_a_1695_, lean_object* v_a_1696_, lean_object* v_a_1697_, lean_object* v_a_1698_, lean_object* v_a_1699_, lean_object* v_a_1700_){
_start:
{
lean_object* v___x_1702_; 
v___x_1702_ = l_Lake_SavedTrace_replayCachedIfUpToDate___redArg(v_inputHash_1693_, v_self_1694_, v_a_1700_);
return v___x_1702_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayOrFetchIfUpToDate___boxed(lean_object* v_inputHash_1703_, lean_object* v_self_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_){
_start:
{
uint64_t v_inputHash_boxed_1712_; lean_object* v_res_1713_; 
v_inputHash_boxed_1712_ = lean_unbox_uint64(v_inputHash_1703_);
lean_dec_ref(v_inputHash_1703_);
v_res_1713_ = l_Lake_SavedTrace_replayOrFetchIfUpToDate(v_inputHash_boxed_1712_, v_self_1704_, v_a_1705_, v_a_1706_, v_a_1707_, v_a_1708_, v_a_1709_, v_a_1710_);
lean_dec_ref(v_a_1709_);
lean_dec_ref(v_a_1708_);
lean_dec(v_a_1707_);
lean_dec(v_a_1706_);
lean_dec_ref(v_a_1705_);
lean_dec(v_self_1704_);
return v_res_1713_;
}
}
LEAN_EXPORT lean_object* l_Lake_instToOutputJsonPUnit___lam__0(lean_object* v_x_1714_){
_start:
{
lean_object* v___x_1715_; 
v___x_1715_ = lean_box(0);
return v___x_1715_;
}
}
LEAN_EXPORT lean_object* l_Lake_instToOutputJsonArtifact___lam__0(lean_object* v_x_1719_){
_start:
{
lean_object* v_descr_1720_; uint64_t v_hash_1721_; lean_object* v_ext_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; uint8_t v___x_1725_; 
v_descr_1720_ = lean_ctor_get(v_x_1719_, 0);
v_hash_1721_ = lean_ctor_get_uint64(v_descr_1720_, sizeof(void*)*1);
v_ext_1722_ = lean_ctor_get(v_descr_1720_, 0);
v___x_1723_ = lean_string_utf8_byte_size(v_ext_1722_);
v___x_1724_ = lean_unsigned_to_nat(0u);
v___x_1725_ = lean_nat_dec_eq(v___x_1723_, v___x_1724_);
if (v___x_1725_ == 0)
{
lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; 
v___x_1726_ = l_Lake_lowerHexUInt64(v_hash_1721_);
v___x_1727_ = ((lean_object*)(l_Lake_instToOutputJsonArtifact___lam__0___closed__0));
v___x_1728_ = lean_string_append(v___x_1726_, v___x_1727_);
v___x_1729_ = lean_string_append(v___x_1728_, v_ext_1722_);
v___x_1730_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1729_);
return v___x_1730_;
}
else
{
lean_object* v___x_1731_; lean_object* v___x_1732_; 
v___x_1731_ = l_Lake_lowerHexUInt64(v_hash_1721_);
v___x_1732_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1732_, 0, v___x_1731_);
return v___x_1732_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instToOutputJsonArtifact___lam__0___boxed(lean_object* v_x_1733_){
_start:
{
lean_object* v_res_1734_; 
v_res_1734_ = l_Lake_instToOutputJsonArtifact___lam__0(v_x_1733_);
lean_dec_ref(v_x_1733_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___redArg___lam__0(lean_object* v_val_1737_, lean_object* v_a_x3f_1738_, lean_object* v___y_1739_){
_start:
{
lean_object* v_log_1741_; uint8_t v_action_1742_; uint8_t v_wantsRebuild_1743_; uint8_t v_canceled_1744_; lean_object* v_trace_1745_; lean_object* v_buildTime_1746_; lean_object* v___x_1748_; uint8_t v_isShared_1749_; uint8_t v_isSharedCheck_1758_; 
v_log_1741_ = lean_ctor_get(v___y_1739_, 0);
v_action_1742_ = lean_ctor_get_uint8(v___y_1739_, sizeof(void*)*3);
v_wantsRebuild_1743_ = lean_ctor_get_uint8(v___y_1739_, sizeof(void*)*3 + 1);
v_canceled_1744_ = lean_ctor_get_uint8(v___y_1739_, sizeof(void*)*3 + 2);
v_trace_1745_ = lean_ctor_get(v___y_1739_, 1);
v_buildTime_1746_ = lean_ctor_get(v___y_1739_, 2);
v_isSharedCheck_1758_ = !lean_is_exclusive(v___y_1739_);
if (v_isSharedCheck_1758_ == 0)
{
v___x_1748_ = v___y_1739_;
v_isShared_1749_ = v_isSharedCheck_1758_;
goto v_resetjp_1747_;
}
else
{
lean_inc(v_buildTime_1746_);
lean_inc(v_trace_1745_);
lean_inc(v_log_1741_);
lean_dec(v___y_1739_);
v___x_1748_ = lean_box(0);
v_isShared_1749_ = v_isSharedCheck_1758_;
goto v_resetjp_1747_;
}
v_resetjp_1747_:
{
lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1755_; 
v___x_1750_ = lean_io_mono_ms_now();
v___x_1751_ = lean_nat_sub(v___x_1750_, v_val_1737_);
lean_dec(v___x_1750_);
v___x_1752_ = lean_box(0);
v___x_1753_ = lean_nat_add(v_buildTime_1746_, v___x_1751_);
lean_dec(v___x_1751_);
lean_dec(v_buildTime_1746_);
if (v_isShared_1749_ == 0)
{
lean_ctor_set(v___x_1748_, 2, v___x_1753_);
v___x_1755_ = v___x_1748_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1757_; 
v_reuseFailAlloc_1757_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1757_, 0, v_log_1741_);
lean_ctor_set(v_reuseFailAlloc_1757_, 1, v_trace_1745_);
lean_ctor_set(v_reuseFailAlloc_1757_, 2, v___x_1753_);
lean_ctor_set_uint8(v_reuseFailAlloc_1757_, sizeof(void*)*3, v_action_1742_);
lean_ctor_set_uint8(v_reuseFailAlloc_1757_, sizeof(void*)*3 + 1, v_wantsRebuild_1743_);
lean_ctor_set_uint8(v_reuseFailAlloc_1757_, sizeof(void*)*3 + 2, v_canceled_1744_);
v___x_1755_ = v_reuseFailAlloc_1757_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
lean_object* v___x_1756_; 
v___x_1756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1756_, 0, v___x_1752_);
lean_ctor_set(v___x_1756_, 1, v___x_1755_);
return v___x_1756_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___redArg___lam__0___boxed(lean_object* v_val_1759_, lean_object* v_a_x3f_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_){
_start:
{
lean_object* v_res_1763_; 
v_res_1763_ = l_Lake_buildAction___redArg___lam__0(v_val_1759_, v_a_x3f_1760_, v___y_1761_);
lean_dec(v_a_x3f_1760_);
lean_dec(v_val_1759_);
return v_res_1763_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___redArg(lean_object* v_inst_1769_, lean_object* v_depTrace_1770_, lean_object* v_traceFile_1771_, lean_object* v_build_1772_, uint8_t v_action_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_){
_start:
{
lean_object* v_a_1782_; lean_object* v_a_1783_; lean_object* v_log_1786_; uint8_t v_action_1787_; uint8_t v_wantsRebuild_1788_; uint8_t v_canceled_1789_; lean_object* v_trace_1790_; lean_object* v_buildTime_1791_; lean_object* v_toBuildConfig_1797_; lean_object* v_log_1798_; uint8_t v_action_1799_; uint8_t v_wantsRebuild_1800_; uint8_t v_canceled_1801_; lean_object* v_trace_1802_; lean_object* v_buildTime_1803_; lean_object* v___x_1805_; uint8_t v_isShared_1806_; uint8_t v_isSharedCheck_1907_; 
v_toBuildConfig_1797_ = lean_ctor_get(v_a_1778_, 0);
v_log_1798_ = lean_ctor_get(v_a_1779_, 0);
v_action_1799_ = lean_ctor_get_uint8(v_a_1779_, sizeof(void*)*3);
v_wantsRebuild_1800_ = lean_ctor_get_uint8(v_a_1779_, sizeof(void*)*3 + 1);
v_canceled_1801_ = lean_ctor_get_uint8(v_a_1779_, sizeof(void*)*3 + 2);
v_trace_1802_ = lean_ctor_get(v_a_1779_, 1);
v_buildTime_1803_ = lean_ctor_get(v_a_1779_, 2);
v_isSharedCheck_1907_ = !lean_is_exclusive(v_a_1779_);
if (v_isSharedCheck_1907_ == 0)
{
v___x_1805_ = v_a_1779_;
v_isShared_1806_ = v_isSharedCheck_1907_;
goto v_resetjp_1804_;
}
else
{
lean_inc(v_buildTime_1803_);
lean_inc(v_trace_1802_);
lean_inc(v_log_1798_);
lean_dec(v_a_1779_);
v___x_1805_ = lean_box(0);
v_isShared_1806_ = v_isSharedCheck_1907_;
goto v_resetjp_1804_;
}
v___jp_1781_:
{
lean_object* v___x_1784_; 
v___x_1784_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1784_, 0, v_a_1782_);
lean_ctor_set(v___x_1784_, 1, v_a_1783_);
return v___x_1784_;
}
v___jp_1785_:
{
lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; 
v___x_1792_ = ((lean_object*)(l_Lake_buildAction___redArg___closed__1));
v___x_1793_ = lean_array_get_size(v_log_1786_);
v___x_1794_ = lean_array_push(v_log_1786_, v___x_1792_);
v___x_1795_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_1795_, 0, v___x_1794_);
lean_ctor_set(v___x_1795_, 1, v_trace_1790_);
lean_ctor_set(v___x_1795_, 2, v_buildTime_1791_);
lean_ctor_set_uint8(v___x_1795_, sizeof(void*)*3, v_action_1787_);
lean_ctor_set_uint8(v___x_1795_, sizeof(void*)*3 + 1, v_wantsRebuild_1788_);
lean_ctor_set_uint8(v___x_1795_, sizeof(void*)*3 + 2, v_canceled_1789_);
v___x_1796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1796_, 0, v___x_1793_);
lean_ctor_set(v___x_1796_, 1, v___x_1795_);
return v___x_1796_;
}
v_resetjp_1804_:
{
uint8_t v_noBuild_1807_; uint8_t v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; 
v_noBuild_1807_ = lean_ctor_get_uint8(v_toBuildConfig_1797_, sizeof(void*)*6 + 2);
v___x_1808_ = l_Lake_JobAction_merge(v_action_1799_, v_action_1773_);
v___x_1809_ = ((lean_object*)(l_Lake_buildAction___redArg___closed__2));
lean_inc_ref(v_traceFile_1771_);
v___x_1810_ = l_System_FilePath_addExtension(v_traceFile_1771_, v___x_1809_);
if (v_noBuild_1807_ == 0)
{
lean_object* v___y_1811_; uint8_t v___y_1812_; 
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v_traceFile_1771_);
v___y_1811_ = _res.v0;
v___y_1812_ = _res.v1;
}
if (v___y_1812_ == 0)
{
lean_object* v___x_1813_; lean_object* v_a_1815_; lean_object* v_a_1816_; lean_object* v___x_1821_; 
lean_dec(v___y_1811_);
v___x_1813_ = lean_io_mono_ms_now();
lean_inc_ref(v_log_1798_);
if (v_isShared_1806_ == 0)
{
v___x_1821_ = v___x_1805_;
goto v_reusejp_1820_;
}
else
{
lean_object* v_reuseFailAlloc_1882_; 
v_reuseFailAlloc_1882_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1882_, 0, v_log_1798_);
lean_ctor_set(v_reuseFailAlloc_1882_, 1, v_trace_1802_);
lean_ctor_set(v_reuseFailAlloc_1882_, 2, v_buildTime_1803_);
lean_ctor_set_uint8(v_reuseFailAlloc_1882_, sizeof(void*)*3 + 1, v_wantsRebuild_1800_);
lean_ctor_set_uint8(v_reuseFailAlloc_1882_, sizeof(void*)*3 + 2, v_canceled_1801_);
v___x_1821_ = v_reuseFailAlloc_1882_;
goto v_reusejp_1820_;
}
v___jp_1814_:
{
lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v_a_1819_; 
v___x_1817_ = lean_box(0);
v___x_1818_ = l_Lake_buildAction___redArg___lam__0(v___x_1813_, v___x_1817_, v_a_1816_);
lean_dec(v___x_1813_);
v_a_1819_ = lean_ctor_get(v___x_1818_, 1);
lean_inc(v_a_1819_);
lean_dec_ref(v___x_1818_);
v_a_1782_ = v_a_1815_;
v_a_1783_ = v_a_1819_;
goto v___jp_1781_;
}
v_reusejp_1820_:
{
lean_object* v___x_1822_; lean_object* v___x_1823_; 
lean_ctor_set_uint8(v___x_1821_, sizeof(void*)*3, v___x_1808_);
v___x_1822_ = lean_array_get_size(v_log_1798_);
lean_dec_ref(v_log_1798_);
lean_inc_ref(v_a_1778_);
lean_inc_ref(v_a_1777_);
lean_inc(v_a_1776_);
lean_inc(v_a_1775_);
v___x_1823_ = lean_apply_7(v_build_1772_, v_a_1774_, v_a_1775_, v_a_1776_, v_a_1777_, v_a_1778_, v___x_1821_, lean_box(0));
if (lean_ptr_tag(v___x_1823_) == 0)
{
lean_object* v_a_1824_; lean_object* v_a_1825_; lean_object* v_log_1826_; uint8_t v_action_1827_; uint8_t v_wantsRebuild_1828_; uint8_t v_canceled_1829_; lean_object* v_trace_1830_; lean_object* v_buildTime_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___y_1836_; uint8_t v___y_1837_; 
v_a_1824_ = lean_ctor_get(v___x_1823_, 1);
lean_inc(v_a_1824_);
v_a_1825_ = lean_ctor_get(v___x_1823_, 0);
lean_inc_n(v_a_1825_, 2);
lean_dec_ref_known(v___x_1823_, 2);
v_log_1826_ = lean_ctor_get(v_a_1824_, 0);
v_action_1827_ = lean_ctor_get_uint8(v_a_1824_, sizeof(void*)*3);
v_wantsRebuild_1828_ = lean_ctor_get_uint8(v_a_1824_, sizeof(void*)*3 + 1);
v_canceled_1829_ = lean_ctor_get_uint8(v_a_1824_, sizeof(void*)*3 + 2);
v_trace_1830_ = lean_ctor_get(v_a_1824_, 1);
v_buildTime_1831_ = lean_ctor_get(v_a_1824_, 2);
v___x_1832_ = lean_array_get_size(v_log_1826_);
v___x_1833_ = l_Array_extract___redArg(v_log_1826_, v___x_1822_, v___x_1832_);
v___x_1834_ = lean_apply_1(v_inst_1769_, v_a_1825_);
v___x_1835_ = l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(v_depTrace_1770_, v___x_1834_, v___x_1833_);
{
struct lean_results_1 _res = l_Lake_BuildMetadata_writeFile(v_traceFile_1771_, v___x_1835_);
v___y_1836_ = _res.v0;
v___y_1837_ = _res.v1;
}
if (v___y_1837_ == 0)
{
lean_object* v___y_1838_; uint8_t v___y_1839_; 
lean_dec(v___y_1836_);
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v___x_1810_);
v___y_1838_ = _res.v0;
v___y_1839_ = _res.v1;
}
lean_dec_ref(v___x_1810_);
if (v___y_1839_ == 0)
{
lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v_a_1843_; lean_object* v___x_1845_; uint8_t v_isShared_1846_; uint8_t v_isSharedCheck_1850_; 
lean_dec(v___y_1838_);
lean_inc(v_a_1825_);
v___x_1840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1840_, 0, v_a_1825_);
v___x_1841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1841_, 0, v___x_1840_);
v___x_1842_ = l_Lake_buildAction___redArg___lam__0(v___x_1813_, v___x_1841_, v_a_1824_);
lean_dec_ref_known(v___x_1841_, 1);
lean_dec(v___x_1813_);
v_a_1843_ = lean_ctor_get(v___x_1842_, 1);
v_isSharedCheck_1850_ = !lean_is_exclusive(v___x_1842_);
if (v_isSharedCheck_1850_ == 0)
{
lean_object* v_unused_1851_; 
v_unused_1851_ = lean_ctor_get(v___x_1842_, 0);
lean_dec(v_unused_1851_);
v___x_1845_ = v___x_1842_;
v_isShared_1846_ = v_isSharedCheck_1850_;
goto v_resetjp_1844_;
}
else
{
lean_inc(v_a_1843_);
lean_dec(v___x_1842_);
v___x_1845_ = lean_box(0);
v_isShared_1846_ = v_isSharedCheck_1850_;
goto v_resetjp_1844_;
}
v_resetjp_1844_:
{
lean_object* v___x_1848_; 
if (v_isShared_1846_ == 0)
{
lean_ctor_set(v___x_1845_, 0, v_a_1825_);
v___x_1848_ = v___x_1845_;
goto v_reusejp_1847_;
}
else
{
lean_object* v_reuseFailAlloc_1849_; 
v_reuseFailAlloc_1849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1849_, 0, v_a_1825_);
lean_ctor_set(v_reuseFailAlloc_1849_, 1, v_a_1843_);
v___x_1848_ = v_reuseFailAlloc_1849_;
goto v_reusejp_1847_;
}
v_reusejp_1847_:
{
return v___x_1848_;
}
}
}
else
{
lean_object* v___x_1853_; uint8_t v_isShared_1854_; uint8_t v_isSharedCheck_1862_; 
lean_inc(v_buildTime_1831_);
lean_inc_ref(v_trace_1830_);
lean_inc_ref(v_log_1826_);
lean_dec(v_a_1825_);
v_isSharedCheck_1862_ = !lean_is_exclusive(v_a_1824_);
if (v_isSharedCheck_1862_ == 0)
{
lean_object* v_unused_1863_; lean_object* v_unused_1864_; lean_object* v_unused_1865_; 
v_unused_1863_ = lean_ctor_get(v_a_1824_, 2);
lean_dec(v_unused_1863_);
v_unused_1864_ = lean_ctor_get(v_a_1824_, 1);
lean_dec(v_unused_1864_);
v_unused_1865_ = lean_ctor_get(v_a_1824_, 0);
lean_dec(v_unused_1865_);
v___x_1853_ = v_a_1824_;
v_isShared_1854_ = v_isSharedCheck_1862_;
goto v_resetjp_1852_;
}
else
{
lean_dec(v_a_1824_);
v___x_1853_ = lean_box(0);
v_isShared_1854_ = v_isSharedCheck_1862_;
goto v_resetjp_1852_;
}
v_resetjp_1852_:
{
lean_object* v___x_1855_; uint8_t v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1860_; 
v___x_1855_ = lean_io_error_to_string(v___y_1838_);
v___x_1856_ = 3;
v___x_1857_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1857_, 0, v___x_1855_);
lean_ctor_set_uint8(v___x_1857_, sizeof(void*)*1, v___x_1856_);
v___x_1858_ = lean_array_push(v_log_1826_, v___x_1857_);
if (v_isShared_1854_ == 0)
{
lean_ctor_set(v___x_1853_, 0, v___x_1858_);
v___x_1860_ = v___x_1853_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v___x_1858_);
lean_ctor_set(v_reuseFailAlloc_1861_, 1, v_trace_1830_);
lean_ctor_set(v_reuseFailAlloc_1861_, 2, v_buildTime_1831_);
lean_ctor_set_uint8(v_reuseFailAlloc_1861_, sizeof(void*)*3, v_action_1827_);
lean_ctor_set_uint8(v_reuseFailAlloc_1861_, sizeof(void*)*3 + 1, v_wantsRebuild_1828_);
lean_ctor_set_uint8(v_reuseFailAlloc_1861_, sizeof(void*)*3 + 2, v_canceled_1829_);
v___x_1860_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
v_a_1815_ = v___x_1832_;
v_a_1816_ = v___x_1860_;
goto v___jp_1814_;
}
}
}
}
else
{
lean_object* v___x_1867_; uint8_t v_isShared_1868_; uint8_t v_isSharedCheck_1876_; 
lean_inc(v_buildTime_1831_);
lean_inc_ref(v_trace_1830_);
lean_inc_ref(v_log_1826_);
lean_dec(v_a_1825_);
lean_dec_ref(v___x_1810_);
v_isSharedCheck_1876_ = !lean_is_exclusive(v_a_1824_);
if (v_isSharedCheck_1876_ == 0)
{
lean_object* v_unused_1877_; lean_object* v_unused_1878_; lean_object* v_unused_1879_; 
v_unused_1877_ = lean_ctor_get(v_a_1824_, 2);
lean_dec(v_unused_1877_);
v_unused_1878_ = lean_ctor_get(v_a_1824_, 1);
lean_dec(v_unused_1878_);
v_unused_1879_ = lean_ctor_get(v_a_1824_, 0);
lean_dec(v_unused_1879_);
v___x_1867_ = v_a_1824_;
v_isShared_1868_ = v_isSharedCheck_1876_;
goto v_resetjp_1866_;
}
else
{
lean_dec(v_a_1824_);
v___x_1867_ = lean_box(0);
v_isShared_1868_ = v_isSharedCheck_1876_;
goto v_resetjp_1866_;
}
v_resetjp_1866_:
{
lean_object* v___x_1869_; uint8_t v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1874_; 
v___x_1869_ = lean_io_error_to_string(v___y_1836_);
v___x_1870_ = 3;
v___x_1871_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1871_, 0, v___x_1869_);
lean_ctor_set_uint8(v___x_1871_, sizeof(void*)*1, v___x_1870_);
v___x_1872_ = lean_array_push(v_log_1826_, v___x_1871_);
if (v_isShared_1868_ == 0)
{
lean_ctor_set(v___x_1867_, 0, v___x_1872_);
v___x_1874_ = v___x_1867_;
goto v_reusejp_1873_;
}
else
{
lean_object* v_reuseFailAlloc_1875_; 
v_reuseFailAlloc_1875_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1875_, 0, v___x_1872_);
lean_ctor_set(v_reuseFailAlloc_1875_, 1, v_trace_1830_);
lean_ctor_set(v_reuseFailAlloc_1875_, 2, v_buildTime_1831_);
lean_ctor_set_uint8(v_reuseFailAlloc_1875_, sizeof(void*)*3, v_action_1827_);
lean_ctor_set_uint8(v_reuseFailAlloc_1875_, sizeof(void*)*3 + 1, v_wantsRebuild_1828_);
lean_ctor_set_uint8(v_reuseFailAlloc_1875_, sizeof(void*)*3 + 2, v_canceled_1829_);
v___x_1874_ = v_reuseFailAlloc_1875_;
goto v_reusejp_1873_;
}
v_reusejp_1873_:
{
v_a_1815_ = v___x_1832_;
v_a_1816_ = v___x_1874_;
goto v___jp_1814_;
}
}
}
}
else
{
lean_object* v_a_1880_; lean_object* v_a_1881_; 
lean_dec_ref(v___x_1810_);
lean_dec_ref(v_traceFile_1771_);
lean_dec_ref(v_depTrace_1770_);
lean_dec_ref(v_inst_1769_);
v_a_1880_ = lean_ctor_get(v___x_1823_, 0);
lean_inc(v_a_1880_);
v_a_1881_ = lean_ctor_get(v___x_1823_, 1);
lean_inc(v_a_1881_);
lean_dec_ref_known(v___x_1823_, 2);
v_a_1815_ = v_a_1880_;
v_a_1816_ = v_a_1881_;
goto v___jp_1814_;
}
}
}
else
{
lean_object* v___x_1883_; uint8_t v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1889_; 
lean_dec_ref(v___x_1810_);
lean_dec_ref(v_a_1774_);
lean_dec_ref(v_build_1772_);
lean_dec_ref(v_traceFile_1771_);
lean_dec_ref(v_depTrace_1770_);
lean_dec_ref(v_inst_1769_);
v___x_1883_ = lean_io_error_to_string(v___y_1811_);
v___x_1884_ = 3;
v___x_1885_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1885_, 0, v___x_1883_);
lean_ctor_set_uint8(v___x_1885_, sizeof(void*)*1, v___x_1884_);
v___x_1886_ = lean_array_get_size(v_log_1798_);
v___x_1887_ = lean_array_push(v_log_1798_, v___x_1885_);
if (v_isShared_1806_ == 0)
{
lean_ctor_set(v___x_1805_, 0, v___x_1887_);
v___x_1889_ = v___x_1805_;
goto v_reusejp_1888_;
}
else
{
lean_object* v_reuseFailAlloc_1891_; 
v_reuseFailAlloc_1891_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1891_, 0, v___x_1887_);
lean_ctor_set(v_reuseFailAlloc_1891_, 1, v_trace_1802_);
lean_ctor_set(v_reuseFailAlloc_1891_, 2, v_buildTime_1803_);
lean_ctor_set_uint8(v_reuseFailAlloc_1891_, sizeof(void*)*3 + 1, v_wantsRebuild_1800_);
lean_ctor_set_uint8(v_reuseFailAlloc_1891_, sizeof(void*)*3 + 2, v_canceled_1801_);
v___x_1889_ = v_reuseFailAlloc_1891_;
goto v_reusejp_1888_;
}
v_reusejp_1888_:
{
lean_object* v___x_1890_; 
lean_ctor_set_uint8(v___x_1889_, sizeof(void*)*3, v___x_1808_);
v___x_1890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1890_, 0, v___x_1886_);
lean_ctor_set(v___x_1890_, 1, v___x_1889_);
return v___x_1890_;
}
}
}
else
{
uint8_t v___x_1892_; 
lean_dec_ref(v_a_1774_);
lean_dec_ref(v_build_1772_);
lean_dec_ref(v_inst_1769_);
v___x_1892_ = l_System_FilePath_pathExists(v_traceFile_1771_);
lean_dec_ref(v_traceFile_1771_);
if (v___x_1892_ == 0)
{
lean_dec_ref(v___x_1810_);
lean_del_object(v___x_1805_);
lean_dec_ref(v_depTrace_1770_);
v_log_1786_ = v_log_1798_;
v_action_1787_ = v___x_1808_;
v_wantsRebuild_1788_ = v_noBuild_1807_;
v_canceled_1789_ = v_canceled_1801_;
v_trace_1790_ = v_trace_1802_;
v_buildTime_1791_ = v_buildTime_1803_;
goto v___jp_1785_;
}
else
{
lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___y_1896_; uint8_t v___y_1897_; 
v___x_1893_ = lean_box(0);
v___x_1894_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__1));
v___x_1895_ = l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(v_depTrace_1770_, v___x_1893_, v___x_1894_);
{
struct lean_results_1 _res = l_Lake_BuildMetadata_writeFile(v___x_1810_, v___x_1895_);
v___y_1896_ = _res.v0;
v___y_1897_ = _res.v1;
}
if (v___y_1897_ == 0)
{
lean_dec(v___y_1896_);
lean_del_object(v___x_1805_);
v_log_1786_ = v_log_1798_;
v_action_1787_ = v___x_1808_;
v_wantsRebuild_1788_ = v_noBuild_1807_;
v_canceled_1789_ = v_canceled_1801_;
v_trace_1790_ = v_trace_1802_;
v_buildTime_1791_ = v_buildTime_1803_;
goto v___jp_1785_;
}
else
{
lean_object* v___x_1898_; uint8_t v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1904_; 
v___x_1898_ = lean_io_error_to_string(v___y_1896_);
v___x_1899_ = 3;
v___x_1900_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1900_, 0, v___x_1898_);
lean_ctor_set_uint8(v___x_1900_, sizeof(void*)*1, v___x_1899_);
v___x_1901_ = lean_array_get_size(v_log_1798_);
v___x_1902_ = lean_array_push(v_log_1798_, v___x_1900_);
if (v_isShared_1806_ == 0)
{
lean_ctor_set(v___x_1805_, 0, v___x_1902_);
v___x_1904_ = v___x_1805_;
goto v_reusejp_1903_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v___x_1902_);
lean_ctor_set(v_reuseFailAlloc_1906_, 1, v_trace_1802_);
lean_ctor_set(v_reuseFailAlloc_1906_, 2, v_buildTime_1803_);
lean_ctor_set_uint8(v_reuseFailAlloc_1906_, sizeof(void*)*3 + 2, v_canceled_1801_);
v___x_1904_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1903_;
}
v_reusejp_1903_:
{
lean_object* v___x_1905_; 
lean_ctor_set_uint8(v___x_1904_, sizeof(void*)*3, v___x_1808_);
lean_ctor_set_uint8(v___x_1904_, sizeof(void*)*3 + 1, v_noBuild_1807_);
v___x_1905_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1905_, 0, v___x_1901_);
lean_ctor_set(v___x_1905_, 1, v___x_1904_);
return v___x_1905_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___redArg___boxed(lean_object* v_inst_1908_, lean_object* v_depTrace_1909_, lean_object* v_traceFile_1910_, lean_object* v_build_1911_, lean_object* v_action_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_){
_start:
{
uint8_t v_action_boxed_1920_; lean_object* v_res_1921_; 
v_action_boxed_1920_ = lean_unbox(v_action_1912_);
v_res_1921_ = l_Lake_buildAction___redArg(v_inst_1908_, v_depTrace_1909_, v_traceFile_1910_, v_build_1911_, v_action_boxed_1920_, v_a_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_);
lean_dec_ref(v_a_1917_);
lean_dec_ref(v_a_1916_);
lean_dec(v_a_1915_);
lean_dec(v_a_1914_);
return v_res_1921_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction(lean_object* v_00_u03b1_1922_, lean_object* v_inst_1923_, lean_object* v_depTrace_1924_, lean_object* v_traceFile_1925_, lean_object* v_build_1926_, uint8_t v_action_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_, lean_object* v_a_1932_, lean_object* v_a_1933_){
_start:
{
lean_object* v___x_1935_; 
v___x_1935_ = l_Lake_buildAction___redArg(v_inst_1923_, v_depTrace_1924_, v_traceFile_1925_, v_build_1926_, v_action_1927_, v_a_1928_, v_a_1929_, v_a_1930_, v_a_1931_, v_a_1932_, v_a_1933_);
return v___x_1935_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___boxed(lean_object* v_00_u03b1_1936_, lean_object* v_inst_1937_, lean_object* v_depTrace_1938_, lean_object* v_traceFile_1939_, lean_object* v_build_1940_, lean_object* v_action_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_){
_start:
{
uint8_t v_action_boxed_1949_; lean_object* v_res_1950_; 
v_action_boxed_1949_ = lean_unbox(v_action_1941_);
v_res_1950_ = l_Lake_buildAction(v_00_u03b1_1936_, v_inst_1937_, v_depTrace_1938_, v_traceFile_1939_, v_build_1940_, v_action_boxed_1949_, v_a_1942_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_, v_a_1947_);
lean_dec_ref(v_a_1946_);
lean_dec_ref(v_a_1945_);
lean_dec(v_a_1944_);
lean_dec(v_a_1943_);
return v_res_1950_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate_x3f___redArg(lean_object* v_inst_1951_, lean_object* v_inst_1952_, lean_object* v_info_1953_, lean_object* v_depTrace_1954_, lean_object* v_traceFile_1955_, lean_object* v_build_1956_, uint8_t v_action_1957_, lean_object* v_oldTrace_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_){
_start:
{
lean_object* v_log_1966_; uint8_t v_action_1967_; uint8_t v_wantsRebuild_1968_; uint8_t v_canceled_1969_; lean_object* v_trace_1970_; lean_object* v_buildTime_1971_; lean_object* v___x_1973_; uint8_t v_isShared_1974_; uint8_t v_isSharedCheck_2039_; 
v_log_1966_ = lean_ctor_get(v_a_1964_, 0);
v_action_1967_ = lean_ctor_get_uint8(v_a_1964_, sizeof(void*)*3);
v_wantsRebuild_1968_ = lean_ctor_get_uint8(v_a_1964_, sizeof(void*)*3 + 1);
v_canceled_1969_ = lean_ctor_get_uint8(v_a_1964_, sizeof(void*)*3 + 2);
v_trace_1970_ = lean_ctor_get(v_a_1964_, 1);
v_buildTime_1971_ = lean_ctor_get(v_a_1964_, 2);
v_isSharedCheck_2039_ = !lean_is_exclusive(v_a_1964_);
if (v_isSharedCheck_2039_ == 0)
{
v___x_1973_ = v_a_1964_;
v_isShared_1974_ = v_isSharedCheck_2039_;
goto v_resetjp_1972_;
}
else
{
lean_inc(v_buildTime_1971_);
lean_inc(v_trace_1970_);
lean_inc(v_log_1966_);
lean_dec(v_a_1964_);
v___x_1973_ = lean_box(0);
v_isShared_1974_ = v_isSharedCheck_2039_;
goto v_resetjp_1972_;
}
v_resetjp_1972_:
{
lean_object* v___f_1975_; lean_object* v___x_1976_; 
v___f_1975_ = ((lean_object*)(l_Lake_instToOutputJsonPUnit___closed__0));
lean_inc_ref(v_traceFile_1955_);
v___x_1976_ = l_Lake_readTraceFile(v_traceFile_1955_, v_log_1966_);
if (lean_ptr_tag(v___x_1976_) == 0)
{
lean_object* v_a_1977_; lean_object* v_a_1978_; lean_object* v___x_1980_; 
v_a_1977_ = lean_ctor_get(v___x_1976_, 0);
lean_inc(v_a_1977_);
v_a_1978_ = lean_ctor_get(v___x_1976_, 1);
lean_inc(v_a_1978_);
lean_dec_ref_known(v___x_1976_, 2);
if (v_isShared_1974_ == 0)
{
lean_ctor_set(v___x_1973_, 0, v_a_1978_);
v___x_1980_ = v___x_1973_;
goto v_reusejp_1979_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v_a_1978_);
lean_ctor_set(v_reuseFailAlloc_2026_, 1, v_trace_1970_);
lean_ctor_set(v_reuseFailAlloc_2026_, 2, v_buildTime_1971_);
lean_ctor_set_uint8(v_reuseFailAlloc_2026_, sizeof(void*)*3, v_action_1967_);
lean_ctor_set_uint8(v_reuseFailAlloc_2026_, sizeof(void*)*3 + 1, v_wantsRebuild_1968_);
lean_ctor_set_uint8(v_reuseFailAlloc_2026_, sizeof(void*)*3 + 2, v_canceled_1969_);
v___x_1980_ = v_reuseFailAlloc_2026_;
goto v_reusejp_1979_;
}
v_reusejp_1979_:
{
lean_object* v___x_1981_; 
v___x_1981_ = l_Lake_SavedTrace_replayIfUpToDate_x27___redArg(v_inst_1951_, v_inst_1952_, v_info_1953_, v_depTrace_1954_, v_a_1977_, v_oldTrace_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v___x_1980_);
if (lean_ptr_tag(v___x_1981_) == 0)
{
lean_object* v_a_1982_; lean_object* v_a_1983_; lean_object* v___x_1985_; uint8_t v_isShared_1986_; uint8_t v_isSharedCheck_2016_; 
v_a_1982_ = lean_ctor_get(v___x_1981_, 0);
v_a_1983_ = lean_ctor_get(v___x_1981_, 1);
v_isSharedCheck_2016_ = !lean_is_exclusive(v___x_1981_);
if (v_isSharedCheck_2016_ == 0)
{
v___x_1985_ = v___x_1981_;
v_isShared_1986_ = v_isSharedCheck_2016_;
goto v_resetjp_1984_;
}
else
{
lean_inc(v_a_1983_);
lean_inc(v_a_1982_);
lean_dec(v___x_1981_);
v___x_1985_ = lean_box(0);
v_isShared_1986_ = v_isSharedCheck_2016_;
goto v_resetjp_1984_;
}
v_resetjp_1984_:
{
lean_object* v___x_1987_; lean_object* v___x_1988_; uint8_t v___x_1989_; 
v___x_1987_ = lean_obj_tag_nat(v_a_1982_);
lean_dec(v_a_1982_);
v___x_1988_ = lean_unsigned_to_nat(0u);
v___x_1989_ = lean_nat_dec_eq(v___x_1987_, v___x_1988_);
if (v___x_1989_ == 0)
{
uint8_t v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1993_; 
lean_dec_ref(v_a_1959_);
lean_dec_ref(v_build_1956_);
lean_dec_ref(v_traceFile_1955_);
lean_dec_ref(v_depTrace_1954_);
v___x_1990_ = 1;
v___x_1991_ = lean_box(v___x_1990_);
if (v_isShared_1986_ == 0)
{
lean_ctor_set(v___x_1985_, 0, v___x_1991_);
v___x_1993_ = v___x_1985_;
goto v_reusejp_1992_;
}
else
{
lean_object* v_reuseFailAlloc_1994_; 
v_reuseFailAlloc_1994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1994_, 0, v___x_1991_);
lean_ctor_set(v_reuseFailAlloc_1994_, 1, v_a_1983_);
v___x_1993_ = v_reuseFailAlloc_1994_;
goto v_reusejp_1992_;
}
v_reusejp_1992_:
{
return v___x_1993_;
}
}
else
{
uint8_t v___x_1995_; lean_object* v___x_1996_; 
lean_del_object(v___x_1985_);
v___x_1995_ = 0;
v___x_1996_ = l_Lake_buildAction___redArg(v___f_1975_, v_depTrace_1954_, v_traceFile_1955_, v_build_1956_, v_action_1957_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1983_);
if (lean_ptr_tag(v___x_1996_) == 0)
{
lean_object* v_a_1997_; lean_object* v___x_1999_; uint8_t v_isShared_2000_; uint8_t v_isSharedCheck_2005_; 
v_a_1997_ = lean_ctor_get(v___x_1996_, 1);
v_isSharedCheck_2005_ = !lean_is_exclusive(v___x_1996_);
if (v_isSharedCheck_2005_ == 0)
{
lean_object* v_unused_2006_; 
v_unused_2006_ = lean_ctor_get(v___x_1996_, 0);
lean_dec(v_unused_2006_);
v___x_1999_ = v___x_1996_;
v_isShared_2000_ = v_isSharedCheck_2005_;
goto v_resetjp_1998_;
}
else
{
lean_inc(v_a_1997_);
lean_dec(v___x_1996_);
v___x_1999_ = lean_box(0);
v_isShared_2000_ = v_isSharedCheck_2005_;
goto v_resetjp_1998_;
}
v_resetjp_1998_:
{
lean_object* v___x_2001_; lean_object* v___x_2003_; 
v___x_2001_ = lean_box(v___x_1995_);
if (v_isShared_2000_ == 0)
{
lean_ctor_set(v___x_1999_, 0, v___x_2001_);
v___x_2003_ = v___x_1999_;
goto v_reusejp_2002_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v___x_2001_);
lean_ctor_set(v_reuseFailAlloc_2004_, 1, v_a_1997_);
v___x_2003_ = v_reuseFailAlloc_2004_;
goto v_reusejp_2002_;
}
v_reusejp_2002_:
{
return v___x_2003_;
}
}
}
else
{
lean_object* v_a_2007_; lean_object* v_a_2008_; lean_object* v___x_2010_; uint8_t v_isShared_2011_; uint8_t v_isSharedCheck_2015_; 
v_a_2007_ = lean_ctor_get(v___x_1996_, 0);
v_a_2008_ = lean_ctor_get(v___x_1996_, 1);
v_isSharedCheck_2015_ = !lean_is_exclusive(v___x_1996_);
if (v_isSharedCheck_2015_ == 0)
{
v___x_2010_ = v___x_1996_;
v_isShared_2011_ = v_isSharedCheck_2015_;
goto v_resetjp_2009_;
}
else
{
lean_inc(v_a_2008_);
lean_inc(v_a_2007_);
lean_dec(v___x_1996_);
v___x_2010_ = lean_box(0);
v_isShared_2011_ = v_isSharedCheck_2015_;
goto v_resetjp_2009_;
}
v_resetjp_2009_:
{
lean_object* v___x_2013_; 
if (v_isShared_2011_ == 0)
{
v___x_2013_ = v___x_2010_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v_a_2007_);
lean_ctor_set(v_reuseFailAlloc_2014_, 1, v_a_2008_);
v___x_2013_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
return v___x_2013_;
}
}
}
}
}
}
else
{
lean_object* v_a_2017_; lean_object* v_a_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2025_; 
lean_dec_ref(v_a_1959_);
lean_dec_ref(v_build_1956_);
lean_dec_ref(v_traceFile_1955_);
lean_dec_ref(v_depTrace_1954_);
v_a_2017_ = lean_ctor_get(v___x_1981_, 0);
v_a_2018_ = lean_ctor_get(v___x_1981_, 1);
v_isSharedCheck_2025_ = !lean_is_exclusive(v___x_1981_);
if (v_isSharedCheck_2025_ == 0)
{
v___x_2020_ = v___x_1981_;
v_isShared_2021_ = v_isSharedCheck_2025_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_a_2018_);
lean_inc(v_a_2017_);
lean_dec(v___x_1981_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2025_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v___x_2023_; 
if (v_isShared_2021_ == 0)
{
v___x_2023_ = v___x_2020_;
goto v_reusejp_2022_;
}
else
{
lean_object* v_reuseFailAlloc_2024_; 
v_reuseFailAlloc_2024_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2024_, 0, v_a_2017_);
lean_ctor_set(v_reuseFailAlloc_2024_, 1, v_a_2018_);
v___x_2023_ = v_reuseFailAlloc_2024_;
goto v_reusejp_2022_;
}
v_reusejp_2022_:
{
return v___x_2023_;
}
}
}
}
}
else
{
lean_object* v_a_2027_; lean_object* v_a_2028_; lean_object* v___x_2030_; uint8_t v_isShared_2031_; uint8_t v_isSharedCheck_2038_; 
lean_dec_ref(v_a_1959_);
lean_dec_ref(v_build_1956_);
lean_dec_ref(v_traceFile_1955_);
lean_dec_ref(v_depTrace_1954_);
lean_dec(v_info_1953_);
lean_dec_ref(v_inst_1952_);
lean_dec_ref(v_inst_1951_);
v_a_2027_ = lean_ctor_get(v___x_1976_, 0);
v_a_2028_ = lean_ctor_get(v___x_1976_, 1);
v_isSharedCheck_2038_ = !lean_is_exclusive(v___x_1976_);
if (v_isSharedCheck_2038_ == 0)
{
v___x_2030_ = v___x_1976_;
v_isShared_2031_ = v_isSharedCheck_2038_;
goto v_resetjp_2029_;
}
else
{
lean_inc(v_a_2028_);
lean_inc(v_a_2027_);
lean_dec(v___x_1976_);
v___x_2030_ = lean_box(0);
v_isShared_2031_ = v_isSharedCheck_2038_;
goto v_resetjp_2029_;
}
v_resetjp_2029_:
{
lean_object* v___x_2033_; 
if (v_isShared_1974_ == 0)
{
lean_ctor_set(v___x_1973_, 0, v_a_2028_);
v___x_2033_ = v___x_1973_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2037_; 
v_reuseFailAlloc_2037_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2037_, 0, v_a_2028_);
lean_ctor_set(v_reuseFailAlloc_2037_, 1, v_trace_1970_);
lean_ctor_set(v_reuseFailAlloc_2037_, 2, v_buildTime_1971_);
lean_ctor_set_uint8(v_reuseFailAlloc_2037_, sizeof(void*)*3, v_action_1967_);
lean_ctor_set_uint8(v_reuseFailAlloc_2037_, sizeof(void*)*3 + 1, v_wantsRebuild_1968_);
lean_ctor_set_uint8(v_reuseFailAlloc_2037_, sizeof(void*)*3 + 2, v_canceled_1969_);
v___x_2033_ = v_reuseFailAlloc_2037_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
lean_object* v___x_2035_; 
if (v_isShared_2031_ == 0)
{
lean_ctor_set(v___x_2030_, 1, v___x_2033_);
v___x_2035_ = v___x_2030_;
goto v_reusejp_2034_;
}
else
{
lean_object* v_reuseFailAlloc_2036_; 
v_reuseFailAlloc_2036_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2036_, 0, v_a_2027_);
lean_ctor_set(v_reuseFailAlloc_2036_, 1, v___x_2033_);
v___x_2035_ = v_reuseFailAlloc_2036_;
goto v_reusejp_2034_;
}
v_reusejp_2034_:
{
return v___x_2035_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate_x3f___redArg___boxed(lean_object* v_inst_2040_, lean_object* v_inst_2041_, lean_object* v_info_2042_, lean_object* v_depTrace_2043_, lean_object* v_traceFile_2044_, lean_object* v_build_2045_, lean_object* v_action_2046_, lean_object* v_oldTrace_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_, lean_object* v_a_2050_, lean_object* v_a_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_){
_start:
{
uint8_t v_action_boxed_2055_; lean_object* v_res_2056_; 
v_action_boxed_2055_ = lean_unbox(v_action_2046_);
v_res_2056_ = l_Lake_buildUnlessUpToDate_x3f___redArg(v_inst_2040_, v_inst_2041_, v_info_2042_, v_depTrace_2043_, v_traceFile_2044_, v_build_2045_, v_action_boxed_2055_, v_oldTrace_2047_, v_a_2048_, v_a_2049_, v_a_2050_, v_a_2051_, v_a_2052_, v_a_2053_);
lean_dec_ref(v_a_2052_);
lean_dec_ref(v_a_2051_);
lean_dec(v_a_2050_);
lean_dec(v_a_2049_);
lean_dec_ref(v_oldTrace_2047_);
return v_res_2056_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate_x3f(lean_object* v_00_u03b9_2057_, lean_object* v_inst_2058_, lean_object* v_inst_2059_, lean_object* v_info_2060_, lean_object* v_depTrace_2061_, lean_object* v_traceFile_2062_, lean_object* v_build_2063_, uint8_t v_action_2064_, lean_object* v_oldTrace_2065_, lean_object* v_a_2066_, lean_object* v_a_2067_, lean_object* v_a_2068_, lean_object* v_a_2069_, lean_object* v_a_2070_, lean_object* v_a_2071_){
_start:
{
lean_object* v_log_2073_; uint8_t v_action_2074_; uint8_t v_wantsRebuild_2075_; uint8_t v_canceled_2076_; lean_object* v_trace_2077_; lean_object* v_buildTime_2078_; lean_object* v___x_2080_; uint8_t v_isShared_2081_; uint8_t v_isSharedCheck_2146_; 
v_log_2073_ = lean_ctor_get(v_a_2071_, 0);
v_action_2074_ = lean_ctor_get_uint8(v_a_2071_, sizeof(void*)*3);
v_wantsRebuild_2075_ = lean_ctor_get_uint8(v_a_2071_, sizeof(void*)*3 + 1);
v_canceled_2076_ = lean_ctor_get_uint8(v_a_2071_, sizeof(void*)*3 + 2);
v_trace_2077_ = lean_ctor_get(v_a_2071_, 1);
v_buildTime_2078_ = lean_ctor_get(v_a_2071_, 2);
v_isSharedCheck_2146_ = !lean_is_exclusive(v_a_2071_);
if (v_isSharedCheck_2146_ == 0)
{
v___x_2080_ = v_a_2071_;
v_isShared_2081_ = v_isSharedCheck_2146_;
goto v_resetjp_2079_;
}
else
{
lean_inc(v_buildTime_2078_);
lean_inc(v_trace_2077_);
lean_inc(v_log_2073_);
lean_dec(v_a_2071_);
v___x_2080_ = lean_box(0);
v_isShared_2081_ = v_isSharedCheck_2146_;
goto v_resetjp_2079_;
}
v_resetjp_2079_:
{
lean_object* v___f_2082_; lean_object* v___x_2083_; 
v___f_2082_ = ((lean_object*)(l_Lake_instToOutputJsonPUnit___closed__0));
lean_inc_ref(v_traceFile_2062_);
v___x_2083_ = l_Lake_readTraceFile(v_traceFile_2062_, v_log_2073_);
if (lean_ptr_tag(v___x_2083_) == 0)
{
lean_object* v_a_2084_; lean_object* v_a_2085_; lean_object* v___x_2087_; 
v_a_2084_ = lean_ctor_get(v___x_2083_, 0);
lean_inc(v_a_2084_);
v_a_2085_ = lean_ctor_get(v___x_2083_, 1);
lean_inc(v_a_2085_);
lean_dec_ref_known(v___x_2083_, 2);
if (v_isShared_2081_ == 0)
{
lean_ctor_set(v___x_2080_, 0, v_a_2085_);
v___x_2087_ = v___x_2080_;
goto v_reusejp_2086_;
}
else
{
lean_object* v_reuseFailAlloc_2133_; 
v_reuseFailAlloc_2133_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2133_, 0, v_a_2085_);
lean_ctor_set(v_reuseFailAlloc_2133_, 1, v_trace_2077_);
lean_ctor_set(v_reuseFailAlloc_2133_, 2, v_buildTime_2078_);
lean_ctor_set_uint8(v_reuseFailAlloc_2133_, sizeof(void*)*3, v_action_2074_);
lean_ctor_set_uint8(v_reuseFailAlloc_2133_, sizeof(void*)*3 + 1, v_wantsRebuild_2075_);
lean_ctor_set_uint8(v_reuseFailAlloc_2133_, sizeof(void*)*3 + 2, v_canceled_2076_);
v___x_2087_ = v_reuseFailAlloc_2133_;
goto v_reusejp_2086_;
}
v_reusejp_2086_:
{
lean_object* v___x_2088_; 
v___x_2088_ = l_Lake_SavedTrace_replayIfUpToDate_x27___redArg(v_inst_2058_, v_inst_2059_, v_info_2060_, v_depTrace_2061_, v_a_2084_, v_oldTrace_2065_, v_a_2066_, v_a_2067_, v_a_2068_, v_a_2069_, v_a_2070_, v___x_2087_);
if (lean_ptr_tag(v___x_2088_) == 0)
{
lean_object* v_a_2089_; lean_object* v_a_2090_; lean_object* v___x_2092_; uint8_t v_isShared_2093_; uint8_t v_isSharedCheck_2123_; 
v_a_2089_ = lean_ctor_get(v___x_2088_, 0);
v_a_2090_ = lean_ctor_get(v___x_2088_, 1);
v_isSharedCheck_2123_ = !lean_is_exclusive(v___x_2088_);
if (v_isSharedCheck_2123_ == 0)
{
v___x_2092_ = v___x_2088_;
v_isShared_2093_ = v_isSharedCheck_2123_;
goto v_resetjp_2091_;
}
else
{
lean_inc(v_a_2090_);
lean_inc(v_a_2089_);
lean_dec(v___x_2088_);
v___x_2092_ = lean_box(0);
v_isShared_2093_ = v_isSharedCheck_2123_;
goto v_resetjp_2091_;
}
v_resetjp_2091_:
{
lean_object* v___x_2094_; lean_object* v___x_2095_; uint8_t v___x_2096_; 
v___x_2094_ = lean_obj_tag_nat(v_a_2089_);
lean_dec(v_a_2089_);
v___x_2095_ = lean_unsigned_to_nat(0u);
v___x_2096_ = lean_nat_dec_eq(v___x_2094_, v___x_2095_);
if (v___x_2096_ == 0)
{
uint8_t v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2100_; 
lean_dec_ref(v_a_2066_);
lean_dec_ref(v_build_2063_);
lean_dec_ref(v_traceFile_2062_);
lean_dec_ref(v_depTrace_2061_);
v___x_2097_ = 1;
v___x_2098_ = lean_box(v___x_2097_);
if (v_isShared_2093_ == 0)
{
lean_ctor_set(v___x_2092_, 0, v___x_2098_);
v___x_2100_ = v___x_2092_;
goto v_reusejp_2099_;
}
else
{
lean_object* v_reuseFailAlloc_2101_; 
v_reuseFailAlloc_2101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2101_, 0, v___x_2098_);
lean_ctor_set(v_reuseFailAlloc_2101_, 1, v_a_2090_);
v___x_2100_ = v_reuseFailAlloc_2101_;
goto v_reusejp_2099_;
}
v_reusejp_2099_:
{
return v___x_2100_;
}
}
else
{
uint8_t v___x_2102_; lean_object* v___x_2103_; 
lean_del_object(v___x_2092_);
v___x_2102_ = 0;
v___x_2103_ = l_Lake_buildAction___redArg(v___f_2082_, v_depTrace_2061_, v_traceFile_2062_, v_build_2063_, v_action_2064_, v_a_2066_, v_a_2067_, v_a_2068_, v_a_2069_, v_a_2070_, v_a_2090_);
if (lean_ptr_tag(v___x_2103_) == 0)
{
lean_object* v_a_2104_; lean_object* v___x_2106_; uint8_t v_isShared_2107_; uint8_t v_isSharedCheck_2112_; 
v_a_2104_ = lean_ctor_get(v___x_2103_, 1);
v_isSharedCheck_2112_ = !lean_is_exclusive(v___x_2103_);
if (v_isSharedCheck_2112_ == 0)
{
lean_object* v_unused_2113_; 
v_unused_2113_ = lean_ctor_get(v___x_2103_, 0);
lean_dec(v_unused_2113_);
v___x_2106_ = v___x_2103_;
v_isShared_2107_ = v_isSharedCheck_2112_;
goto v_resetjp_2105_;
}
else
{
lean_inc(v_a_2104_);
lean_dec(v___x_2103_);
v___x_2106_ = lean_box(0);
v_isShared_2107_ = v_isSharedCheck_2112_;
goto v_resetjp_2105_;
}
v_resetjp_2105_:
{
lean_object* v___x_2108_; lean_object* v___x_2110_; 
v___x_2108_ = lean_box(v___x_2102_);
if (v_isShared_2107_ == 0)
{
lean_ctor_set(v___x_2106_, 0, v___x_2108_);
v___x_2110_ = v___x_2106_;
goto v_reusejp_2109_;
}
else
{
lean_object* v_reuseFailAlloc_2111_; 
v_reuseFailAlloc_2111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2111_, 0, v___x_2108_);
lean_ctor_set(v_reuseFailAlloc_2111_, 1, v_a_2104_);
v___x_2110_ = v_reuseFailAlloc_2111_;
goto v_reusejp_2109_;
}
v_reusejp_2109_:
{
return v___x_2110_;
}
}
}
else
{
lean_object* v_a_2114_; lean_object* v_a_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2122_; 
v_a_2114_ = lean_ctor_get(v___x_2103_, 0);
v_a_2115_ = lean_ctor_get(v___x_2103_, 1);
v_isSharedCheck_2122_ = !lean_is_exclusive(v___x_2103_);
if (v_isSharedCheck_2122_ == 0)
{
v___x_2117_ = v___x_2103_;
v_isShared_2118_ = v_isSharedCheck_2122_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_a_2115_);
lean_inc(v_a_2114_);
lean_dec(v___x_2103_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2122_;
goto v_resetjp_2116_;
}
v_resetjp_2116_:
{
lean_object* v___x_2120_; 
if (v_isShared_2118_ == 0)
{
v___x_2120_ = v___x_2117_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v_a_2114_);
lean_ctor_set(v_reuseFailAlloc_2121_, 1, v_a_2115_);
v___x_2120_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
return v___x_2120_;
}
}
}
}
}
}
else
{
lean_object* v_a_2124_; lean_object* v_a_2125_; lean_object* v___x_2127_; uint8_t v_isShared_2128_; uint8_t v_isSharedCheck_2132_; 
lean_dec_ref(v_a_2066_);
lean_dec_ref(v_build_2063_);
lean_dec_ref(v_traceFile_2062_);
lean_dec_ref(v_depTrace_2061_);
v_a_2124_ = lean_ctor_get(v___x_2088_, 0);
v_a_2125_ = lean_ctor_get(v___x_2088_, 1);
v_isSharedCheck_2132_ = !lean_is_exclusive(v___x_2088_);
if (v_isSharedCheck_2132_ == 0)
{
v___x_2127_ = v___x_2088_;
v_isShared_2128_ = v_isSharedCheck_2132_;
goto v_resetjp_2126_;
}
else
{
lean_inc(v_a_2125_);
lean_inc(v_a_2124_);
lean_dec(v___x_2088_);
v___x_2127_ = lean_box(0);
v_isShared_2128_ = v_isSharedCheck_2132_;
goto v_resetjp_2126_;
}
v_resetjp_2126_:
{
lean_object* v___x_2130_; 
if (v_isShared_2128_ == 0)
{
v___x_2130_ = v___x_2127_;
goto v_reusejp_2129_;
}
else
{
lean_object* v_reuseFailAlloc_2131_; 
v_reuseFailAlloc_2131_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2131_, 0, v_a_2124_);
lean_ctor_set(v_reuseFailAlloc_2131_, 1, v_a_2125_);
v___x_2130_ = v_reuseFailAlloc_2131_;
goto v_reusejp_2129_;
}
v_reusejp_2129_:
{
return v___x_2130_;
}
}
}
}
}
else
{
lean_object* v_a_2134_; lean_object* v_a_2135_; lean_object* v___x_2137_; uint8_t v_isShared_2138_; uint8_t v_isSharedCheck_2145_; 
lean_dec_ref(v_a_2066_);
lean_dec_ref(v_build_2063_);
lean_dec_ref(v_traceFile_2062_);
lean_dec_ref(v_depTrace_2061_);
lean_dec(v_info_2060_);
lean_dec_ref(v_inst_2059_);
lean_dec_ref(v_inst_2058_);
v_a_2134_ = lean_ctor_get(v___x_2083_, 0);
v_a_2135_ = lean_ctor_get(v___x_2083_, 1);
v_isSharedCheck_2145_ = !lean_is_exclusive(v___x_2083_);
if (v_isSharedCheck_2145_ == 0)
{
v___x_2137_ = v___x_2083_;
v_isShared_2138_ = v_isSharedCheck_2145_;
goto v_resetjp_2136_;
}
else
{
lean_inc(v_a_2135_);
lean_inc(v_a_2134_);
lean_dec(v___x_2083_);
v___x_2137_ = lean_box(0);
v_isShared_2138_ = v_isSharedCheck_2145_;
goto v_resetjp_2136_;
}
v_resetjp_2136_:
{
lean_object* v___x_2140_; 
if (v_isShared_2081_ == 0)
{
lean_ctor_set(v___x_2080_, 0, v_a_2135_);
v___x_2140_ = v___x_2080_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2144_; 
v_reuseFailAlloc_2144_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2144_, 0, v_a_2135_);
lean_ctor_set(v_reuseFailAlloc_2144_, 1, v_trace_2077_);
lean_ctor_set(v_reuseFailAlloc_2144_, 2, v_buildTime_2078_);
lean_ctor_set_uint8(v_reuseFailAlloc_2144_, sizeof(void*)*3, v_action_2074_);
lean_ctor_set_uint8(v_reuseFailAlloc_2144_, sizeof(void*)*3 + 1, v_wantsRebuild_2075_);
lean_ctor_set_uint8(v_reuseFailAlloc_2144_, sizeof(void*)*3 + 2, v_canceled_2076_);
v___x_2140_ = v_reuseFailAlloc_2144_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
lean_object* v___x_2142_; 
if (v_isShared_2138_ == 0)
{
lean_ctor_set(v___x_2137_, 1, v___x_2140_);
v___x_2142_ = v___x_2137_;
goto v_reusejp_2141_;
}
else
{
lean_object* v_reuseFailAlloc_2143_; 
v_reuseFailAlloc_2143_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2143_, 0, v_a_2134_);
lean_ctor_set(v_reuseFailAlloc_2143_, 1, v___x_2140_);
v___x_2142_ = v_reuseFailAlloc_2143_;
goto v_reusejp_2141_;
}
v_reusejp_2141_:
{
return v___x_2142_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate_x3f___boxed(lean_object* v_00_u03b9_2147_, lean_object* v_inst_2148_, lean_object* v_inst_2149_, lean_object* v_info_2150_, lean_object* v_depTrace_2151_, lean_object* v_traceFile_2152_, lean_object* v_build_2153_, lean_object* v_action_2154_, lean_object* v_oldTrace_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_){
_start:
{
uint8_t v_action_boxed_2163_; lean_object* v_res_2164_; 
v_action_boxed_2163_ = lean_unbox(v_action_2154_);
v_res_2164_ = l_Lake_buildUnlessUpToDate_x3f(v_00_u03b9_2147_, v_inst_2148_, v_inst_2149_, v_info_2150_, v_depTrace_2151_, v_traceFile_2152_, v_build_2153_, v_action_boxed_2163_, v_oldTrace_2155_, v_a_2156_, v_a_2157_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_);
lean_dec_ref(v_a_2160_);
lean_dec_ref(v_a_2159_);
lean_dec(v_a_2158_);
lean_dec(v_a_2157_);
lean_dec_ref(v_oldTrace_2155_);
return v_res_2164_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate___redArg(lean_object* v_inst_2165_, lean_object* v_inst_2166_, lean_object* v_info_2167_, lean_object* v_depTrace_2168_, lean_object* v_traceFile_2169_, lean_object* v_build_2170_, uint8_t v_action_2171_, lean_object* v_oldTrace_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_, lean_object* v_a_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_){
_start:
{
lean_object* v_a_2181_; lean_object* v_a_2182_; lean_object* v_log_2184_; uint8_t v_action_2185_; uint8_t v_wantsRebuild_2186_; uint8_t v_canceled_2187_; lean_object* v_trace_2188_; lean_object* v_buildTime_2189_; lean_object* v___x_2191_; uint8_t v_isShared_2192_; uint8_t v_isSharedCheck_2221_; 
v_log_2184_ = lean_ctor_get(v_a_2178_, 0);
v_action_2185_ = lean_ctor_get_uint8(v_a_2178_, sizeof(void*)*3);
v_wantsRebuild_2186_ = lean_ctor_get_uint8(v_a_2178_, sizeof(void*)*3 + 1);
v_canceled_2187_ = lean_ctor_get_uint8(v_a_2178_, sizeof(void*)*3 + 2);
v_trace_2188_ = lean_ctor_get(v_a_2178_, 1);
v_buildTime_2189_ = lean_ctor_get(v_a_2178_, 2);
v_isSharedCheck_2221_ = !lean_is_exclusive(v_a_2178_);
if (v_isSharedCheck_2221_ == 0)
{
v___x_2191_ = v_a_2178_;
v_isShared_2192_ = v_isSharedCheck_2221_;
goto v_resetjp_2190_;
}
else
{
lean_inc(v_buildTime_2189_);
lean_inc(v_trace_2188_);
lean_inc(v_log_2184_);
lean_dec(v_a_2178_);
v___x_2191_ = lean_box(0);
v_isShared_2192_ = v_isSharedCheck_2221_;
goto v_resetjp_2190_;
}
v___jp_2180_:
{
lean_object* v___x_2183_; 
v___x_2183_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2183_, 0, v_a_2181_);
lean_ctor_set(v___x_2183_, 1, v_a_2182_);
return v___x_2183_;
}
v_resetjp_2190_:
{
lean_object* v___x_2193_; lean_object* v_a_2195_; lean_object* v___f_2197_; lean_object* v___x_2198_; 
v___x_2193_ = lean_box(0);
v___f_2197_ = ((lean_object*)(l_Lake_instToOutputJsonPUnit___closed__0));
lean_inc_ref(v_traceFile_2169_);
v___x_2198_ = l_Lake_readTraceFile(v_traceFile_2169_, v_log_2184_);
if (lean_ptr_tag(v___x_2198_) == 0)
{
lean_object* v_a_2199_; lean_object* v_a_2200_; lean_object* v___x_2202_; 
v_a_2199_ = lean_ctor_get(v___x_2198_, 0);
lean_inc(v_a_2199_);
v_a_2200_ = lean_ctor_get(v___x_2198_, 1);
lean_inc(v_a_2200_);
lean_dec_ref_known(v___x_2198_, 2);
if (v_isShared_2192_ == 0)
{
lean_ctor_set(v___x_2191_, 0, v_a_2200_);
v___x_2202_ = v___x_2191_;
goto v_reusejp_2201_;
}
else
{
lean_object* v_reuseFailAlloc_2215_; 
v_reuseFailAlloc_2215_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2215_, 0, v_a_2200_);
lean_ctor_set(v_reuseFailAlloc_2215_, 1, v_trace_2188_);
lean_ctor_set(v_reuseFailAlloc_2215_, 2, v_buildTime_2189_);
lean_ctor_set_uint8(v_reuseFailAlloc_2215_, sizeof(void*)*3, v_action_2185_);
lean_ctor_set_uint8(v_reuseFailAlloc_2215_, sizeof(void*)*3 + 1, v_wantsRebuild_2186_);
lean_ctor_set_uint8(v_reuseFailAlloc_2215_, sizeof(void*)*3 + 2, v_canceled_2187_);
v___x_2202_ = v_reuseFailAlloc_2215_;
goto v_reusejp_2201_;
}
v_reusejp_2201_:
{
lean_object* v___x_2203_; 
v___x_2203_ = l_Lake_SavedTrace_replayIfUpToDate_x27___redArg(v_inst_2165_, v_inst_2166_, v_info_2167_, v_depTrace_2168_, v_a_2199_, v_oldTrace_2172_, v_a_2173_, v_a_2174_, v_a_2175_, v_a_2176_, v_a_2177_, v___x_2202_);
if (lean_ptr_tag(v___x_2203_) == 0)
{
lean_object* v_a_2204_; lean_object* v_a_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; uint8_t v___x_2208_; 
v_a_2204_ = lean_ctor_get(v___x_2203_, 0);
lean_inc(v_a_2204_);
v_a_2205_ = lean_ctor_get(v___x_2203_, 1);
lean_inc(v_a_2205_);
lean_dec_ref_known(v___x_2203_, 2);
v___x_2206_ = lean_obj_tag_nat(v_a_2204_);
lean_dec(v_a_2204_);
v___x_2207_ = lean_unsigned_to_nat(0u);
v___x_2208_ = lean_nat_dec_eq(v___x_2206_, v___x_2207_);
if (v___x_2208_ == 0)
{
lean_dec_ref(v_a_2173_);
lean_dec_ref(v_build_2170_);
lean_dec_ref(v_traceFile_2169_);
lean_dec_ref(v_depTrace_2168_);
v_a_2195_ = v_a_2205_;
goto v___jp_2194_;
}
else
{
lean_object* v___x_2209_; 
v___x_2209_ = l_Lake_buildAction___redArg(v___f_2197_, v_depTrace_2168_, v_traceFile_2169_, v_build_2170_, v_action_2171_, v_a_2173_, v_a_2174_, v_a_2175_, v_a_2176_, v_a_2177_, v_a_2205_);
if (lean_ptr_tag(v___x_2209_) == 0)
{
lean_object* v_a_2210_; 
v_a_2210_ = lean_ctor_get(v___x_2209_, 1);
lean_inc(v_a_2210_);
lean_dec_ref_known(v___x_2209_, 2);
v_a_2195_ = v_a_2210_;
goto v___jp_2194_;
}
else
{
lean_object* v_a_2211_; lean_object* v_a_2212_; 
v_a_2211_ = lean_ctor_get(v___x_2209_, 0);
lean_inc(v_a_2211_);
v_a_2212_ = lean_ctor_get(v___x_2209_, 1);
lean_inc(v_a_2212_);
lean_dec_ref_known(v___x_2209_, 2);
v_a_2181_ = v_a_2211_;
v_a_2182_ = v_a_2212_;
goto v___jp_2180_;
}
}
}
else
{
lean_object* v_a_2213_; lean_object* v_a_2214_; 
lean_dec_ref(v_a_2173_);
lean_dec_ref(v_build_2170_);
lean_dec_ref(v_traceFile_2169_);
lean_dec_ref(v_depTrace_2168_);
v_a_2213_ = lean_ctor_get(v___x_2203_, 0);
lean_inc(v_a_2213_);
v_a_2214_ = lean_ctor_get(v___x_2203_, 1);
lean_inc(v_a_2214_);
lean_dec_ref_known(v___x_2203_, 2);
v_a_2181_ = v_a_2213_;
v_a_2182_ = v_a_2214_;
goto v___jp_2180_;
}
}
}
else
{
lean_object* v_a_2216_; lean_object* v_a_2217_; lean_object* v___x_2219_; 
lean_dec_ref(v_a_2173_);
lean_dec_ref(v_build_2170_);
lean_dec_ref(v_traceFile_2169_);
lean_dec_ref(v_depTrace_2168_);
lean_dec(v_info_2167_);
lean_dec_ref(v_inst_2166_);
lean_dec_ref(v_inst_2165_);
v_a_2216_ = lean_ctor_get(v___x_2198_, 0);
lean_inc(v_a_2216_);
v_a_2217_ = lean_ctor_get(v___x_2198_, 1);
lean_inc(v_a_2217_);
lean_dec_ref_known(v___x_2198_, 2);
if (v_isShared_2192_ == 0)
{
lean_ctor_set(v___x_2191_, 0, v_a_2217_);
v___x_2219_ = v___x_2191_;
goto v_reusejp_2218_;
}
else
{
lean_object* v_reuseFailAlloc_2220_; 
v_reuseFailAlloc_2220_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2220_, 0, v_a_2217_);
lean_ctor_set(v_reuseFailAlloc_2220_, 1, v_trace_2188_);
lean_ctor_set(v_reuseFailAlloc_2220_, 2, v_buildTime_2189_);
lean_ctor_set_uint8(v_reuseFailAlloc_2220_, sizeof(void*)*3, v_action_2185_);
lean_ctor_set_uint8(v_reuseFailAlloc_2220_, sizeof(void*)*3 + 1, v_wantsRebuild_2186_);
lean_ctor_set_uint8(v_reuseFailAlloc_2220_, sizeof(void*)*3 + 2, v_canceled_2187_);
v___x_2219_ = v_reuseFailAlloc_2220_;
goto v_reusejp_2218_;
}
v_reusejp_2218_:
{
v_a_2181_ = v_a_2216_;
v_a_2182_ = v___x_2219_;
goto v___jp_2180_;
}
}
v___jp_2194_:
{
lean_object* v___x_2196_; 
v___x_2196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2196_, 0, v___x_2193_);
lean_ctor_set(v___x_2196_, 1, v_a_2195_);
return v___x_2196_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate___redArg___boxed(lean_object* v_inst_2222_, lean_object* v_inst_2223_, lean_object* v_info_2224_, lean_object* v_depTrace_2225_, lean_object* v_traceFile_2226_, lean_object* v_build_2227_, lean_object* v_action_2228_, lean_object* v_oldTrace_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_){
_start:
{
uint8_t v_action_boxed_2237_; lean_object* v_res_2238_; 
v_action_boxed_2237_ = lean_unbox(v_action_2228_);
v_res_2238_ = l_Lake_buildUnlessUpToDate___redArg(v_inst_2222_, v_inst_2223_, v_info_2224_, v_depTrace_2225_, v_traceFile_2226_, v_build_2227_, v_action_boxed_2237_, v_oldTrace_2229_, v_a_2230_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_);
lean_dec_ref(v_a_2234_);
lean_dec_ref(v_a_2233_);
lean_dec(v_a_2232_);
lean_dec(v_a_2231_);
lean_dec_ref(v_oldTrace_2229_);
return v_res_2238_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate(lean_object* v_00_u03b9_2239_, lean_object* v_inst_2240_, lean_object* v_inst_2241_, lean_object* v_info_2242_, lean_object* v_depTrace_2243_, lean_object* v_traceFile_2244_, lean_object* v_build_2245_, uint8_t v_action_2246_, lean_object* v_oldTrace_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_, lean_object* v_a_2250_, lean_object* v_a_2251_, lean_object* v_a_2252_, lean_object* v_a_2253_){
_start:
{
lean_object* v_a_2256_; lean_object* v_a_2257_; lean_object* v_log_2259_; uint8_t v_action_2260_; uint8_t v_wantsRebuild_2261_; uint8_t v_canceled_2262_; lean_object* v_trace_2263_; lean_object* v_buildTime_2264_; lean_object* v___x_2266_; uint8_t v_isShared_2267_; uint8_t v_isSharedCheck_2296_; 
v_log_2259_ = lean_ctor_get(v_a_2253_, 0);
v_action_2260_ = lean_ctor_get_uint8(v_a_2253_, sizeof(void*)*3);
v_wantsRebuild_2261_ = lean_ctor_get_uint8(v_a_2253_, sizeof(void*)*3 + 1);
v_canceled_2262_ = lean_ctor_get_uint8(v_a_2253_, sizeof(void*)*3 + 2);
v_trace_2263_ = lean_ctor_get(v_a_2253_, 1);
v_buildTime_2264_ = lean_ctor_get(v_a_2253_, 2);
v_isSharedCheck_2296_ = !lean_is_exclusive(v_a_2253_);
if (v_isSharedCheck_2296_ == 0)
{
v___x_2266_ = v_a_2253_;
v_isShared_2267_ = v_isSharedCheck_2296_;
goto v_resetjp_2265_;
}
else
{
lean_inc(v_buildTime_2264_);
lean_inc(v_trace_2263_);
lean_inc(v_log_2259_);
lean_dec(v_a_2253_);
v___x_2266_ = lean_box(0);
v_isShared_2267_ = v_isSharedCheck_2296_;
goto v_resetjp_2265_;
}
v___jp_2255_:
{
lean_object* v___x_2258_; 
v___x_2258_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2258_, 0, v_a_2256_);
lean_ctor_set(v___x_2258_, 1, v_a_2257_);
return v___x_2258_;
}
v_resetjp_2265_:
{
lean_object* v___x_2268_; lean_object* v_a_2270_; lean_object* v___f_2272_; lean_object* v___x_2273_; 
v___x_2268_ = lean_box(0);
v___f_2272_ = ((lean_object*)(l_Lake_instToOutputJsonPUnit___closed__0));
lean_inc_ref(v_traceFile_2244_);
v___x_2273_ = l_Lake_readTraceFile(v_traceFile_2244_, v_log_2259_);
if (lean_ptr_tag(v___x_2273_) == 0)
{
lean_object* v_a_2274_; lean_object* v_a_2275_; lean_object* v___x_2277_; 
v_a_2274_ = lean_ctor_get(v___x_2273_, 0);
lean_inc(v_a_2274_);
v_a_2275_ = lean_ctor_get(v___x_2273_, 1);
lean_inc(v_a_2275_);
lean_dec_ref_known(v___x_2273_, 2);
if (v_isShared_2267_ == 0)
{
lean_ctor_set(v___x_2266_, 0, v_a_2275_);
v___x_2277_ = v___x_2266_;
goto v_reusejp_2276_;
}
else
{
lean_object* v_reuseFailAlloc_2290_; 
v_reuseFailAlloc_2290_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2290_, 0, v_a_2275_);
lean_ctor_set(v_reuseFailAlloc_2290_, 1, v_trace_2263_);
lean_ctor_set(v_reuseFailAlloc_2290_, 2, v_buildTime_2264_);
lean_ctor_set_uint8(v_reuseFailAlloc_2290_, sizeof(void*)*3, v_action_2260_);
lean_ctor_set_uint8(v_reuseFailAlloc_2290_, sizeof(void*)*3 + 1, v_wantsRebuild_2261_);
lean_ctor_set_uint8(v_reuseFailAlloc_2290_, sizeof(void*)*3 + 2, v_canceled_2262_);
v___x_2277_ = v_reuseFailAlloc_2290_;
goto v_reusejp_2276_;
}
v_reusejp_2276_:
{
lean_object* v___x_2278_; 
v___x_2278_ = l_Lake_SavedTrace_replayIfUpToDate_x27___redArg(v_inst_2240_, v_inst_2241_, v_info_2242_, v_depTrace_2243_, v_a_2274_, v_oldTrace_2247_, v_a_2248_, v_a_2249_, v_a_2250_, v_a_2251_, v_a_2252_, v___x_2277_);
if (lean_ptr_tag(v___x_2278_) == 0)
{
lean_object* v_a_2279_; lean_object* v_a_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; uint8_t v___x_2283_; 
v_a_2279_ = lean_ctor_get(v___x_2278_, 0);
lean_inc(v_a_2279_);
v_a_2280_ = lean_ctor_get(v___x_2278_, 1);
lean_inc(v_a_2280_);
lean_dec_ref_known(v___x_2278_, 2);
v___x_2281_ = lean_obj_tag_nat(v_a_2279_);
lean_dec(v_a_2279_);
v___x_2282_ = lean_unsigned_to_nat(0u);
v___x_2283_ = lean_nat_dec_eq(v___x_2281_, v___x_2282_);
if (v___x_2283_ == 0)
{
lean_dec_ref(v_a_2248_);
lean_dec_ref(v_build_2245_);
lean_dec_ref(v_traceFile_2244_);
lean_dec_ref(v_depTrace_2243_);
v_a_2270_ = v_a_2280_;
goto v___jp_2269_;
}
else
{
lean_object* v___x_2284_; 
v___x_2284_ = l_Lake_buildAction___redArg(v___f_2272_, v_depTrace_2243_, v_traceFile_2244_, v_build_2245_, v_action_2246_, v_a_2248_, v_a_2249_, v_a_2250_, v_a_2251_, v_a_2252_, v_a_2280_);
if (lean_ptr_tag(v___x_2284_) == 0)
{
lean_object* v_a_2285_; 
v_a_2285_ = lean_ctor_get(v___x_2284_, 1);
lean_inc(v_a_2285_);
lean_dec_ref_known(v___x_2284_, 2);
v_a_2270_ = v_a_2285_;
goto v___jp_2269_;
}
else
{
lean_object* v_a_2286_; lean_object* v_a_2287_; 
v_a_2286_ = lean_ctor_get(v___x_2284_, 0);
lean_inc(v_a_2286_);
v_a_2287_ = lean_ctor_get(v___x_2284_, 1);
lean_inc(v_a_2287_);
lean_dec_ref_known(v___x_2284_, 2);
v_a_2256_ = v_a_2286_;
v_a_2257_ = v_a_2287_;
goto v___jp_2255_;
}
}
}
else
{
lean_object* v_a_2288_; lean_object* v_a_2289_; 
lean_dec_ref(v_a_2248_);
lean_dec_ref(v_build_2245_);
lean_dec_ref(v_traceFile_2244_);
lean_dec_ref(v_depTrace_2243_);
v_a_2288_ = lean_ctor_get(v___x_2278_, 0);
lean_inc(v_a_2288_);
v_a_2289_ = lean_ctor_get(v___x_2278_, 1);
lean_inc(v_a_2289_);
lean_dec_ref_known(v___x_2278_, 2);
v_a_2256_ = v_a_2288_;
v_a_2257_ = v_a_2289_;
goto v___jp_2255_;
}
}
}
else
{
lean_object* v_a_2291_; lean_object* v_a_2292_; lean_object* v___x_2294_; 
lean_dec_ref(v_a_2248_);
lean_dec_ref(v_build_2245_);
lean_dec_ref(v_traceFile_2244_);
lean_dec_ref(v_depTrace_2243_);
lean_dec(v_info_2242_);
lean_dec_ref(v_inst_2241_);
lean_dec_ref(v_inst_2240_);
v_a_2291_ = lean_ctor_get(v___x_2273_, 0);
lean_inc(v_a_2291_);
v_a_2292_ = lean_ctor_get(v___x_2273_, 1);
lean_inc(v_a_2292_);
lean_dec_ref_known(v___x_2273_, 2);
if (v_isShared_2267_ == 0)
{
lean_ctor_set(v___x_2266_, 0, v_a_2292_);
v___x_2294_ = v___x_2266_;
goto v_reusejp_2293_;
}
else
{
lean_object* v_reuseFailAlloc_2295_; 
v_reuseFailAlloc_2295_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2295_, 0, v_a_2292_);
lean_ctor_set(v_reuseFailAlloc_2295_, 1, v_trace_2263_);
lean_ctor_set(v_reuseFailAlloc_2295_, 2, v_buildTime_2264_);
lean_ctor_set_uint8(v_reuseFailAlloc_2295_, sizeof(void*)*3, v_action_2260_);
lean_ctor_set_uint8(v_reuseFailAlloc_2295_, sizeof(void*)*3 + 1, v_wantsRebuild_2261_);
lean_ctor_set_uint8(v_reuseFailAlloc_2295_, sizeof(void*)*3 + 2, v_canceled_2262_);
v___x_2294_ = v_reuseFailAlloc_2295_;
goto v_reusejp_2293_;
}
v_reusejp_2293_:
{
v_a_2256_ = v_a_2291_;
v_a_2257_ = v___x_2294_;
goto v___jp_2255_;
}
}
v___jp_2269_:
{
lean_object* v___x_2271_; 
v___x_2271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2271_, 0, v___x_2268_);
lean_ctor_set(v___x_2271_, 1, v_a_2270_);
return v___x_2271_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildUnlessUpToDate___boxed(lean_object* v_00_u03b9_2297_, lean_object* v_inst_2298_, lean_object* v_inst_2299_, lean_object* v_info_2300_, lean_object* v_depTrace_2301_, lean_object* v_traceFile_2302_, lean_object* v_build_2303_, lean_object* v_action_2304_, lean_object* v_oldTrace_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_, lean_object* v_a_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_, lean_object* v_a_2312_){
_start:
{
uint8_t v_action_boxed_2313_; lean_object* v_res_2314_; 
v_action_boxed_2313_ = lean_unbox(v_action_2304_);
v_res_2314_ = l_Lake_buildUnlessUpToDate(v_00_u03b9_2297_, v_inst_2298_, v_inst_2299_, v_info_2300_, v_depTrace_2301_, v_traceFile_2302_, v_build_2303_, v_action_boxed_2313_, v_oldTrace_2305_, v_a_2306_, v_a_2307_, v_a_2308_, v_a_2309_, v_a_2310_, v_a_2311_);
lean_dec_ref(v_a_2310_);
lean_dec_ref(v_a_2309_);
lean_dec(v_a_2308_);
lean_dec(v_a_2307_);
lean_dec_ref(v_oldTrace_2305_);
return v_res_2314_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_writeFileHash(lean_object* v_file_2316_, uint64_t v_hash_2317_){
_start:
{
lean_object* v___x_2319_; lean_object* v_hashFile_2320_; lean_object* v___y_2321_; uint8_t v___y_2322_; 
v___x_2319_ = ((lean_object*)(l_Lake_writeFileHash___closed__0));
v_hashFile_2320_ = lean_string_append(v_file_2316_, v___x_2319_);
lean_inc_ref(v_hashFile_2320_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_hashFile_2320_);
v___y_2321_ = _res.v0;
v___y_2322_ = _res.v1;
}
if (v___y_2322_ == 0)
{
lean_object* v___x_2323_; lean_object* v___y_2324_; uint8_t v___y_2325_; 
lean_dec(v___y_2321_);
v___x_2323_ = l_Lake_lowerHexUInt64(v_hash_2317_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_hashFile_2320_, v___x_2323_);
v___y_2324_ = _res.v0;
v___y_2325_ = _res.v1;
}
lean_dec_ref(v___x_2323_);
lean_dec_ref(v_hashFile_2320_);
struct lean_results_1 _res = {v___y_2324_, v___y_2325_};
return _res;
}
else
{
lean_dec_ref(v_hashFile_2320_);
struct lean_results_1 _res = {v___y_2321_, v___y_2322_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_writeFileHash___boxed(lean_object* v_file_2326_, lean_object* v_hash_2327_, lean_object* v_a_2328_){
_start:
{
uint64_t v_hash_boxed_2329_; lean_object* v_res_2330_; 
v_hash_boxed_2329_ = lean_unbox_uint64(v_hash_2327_);
lean_dec_ref(v_hash_2327_);
{
struct lean_results_1 _res = l_Lake_writeFileHash(v_file_2326_, v_hash_boxed_2329_);
v_res_2330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2330_, 0, _res.v0);
}
return v_res_2330_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_cacheFileHash(lean_object* v_file_2331_, uint8_t v_text_2332_){
_start:
{
lean_object* v___y_2335_; 
if (v_text_2332_ == 0)
{
lean_object* v___x_2342_; 
{
struct lean_results_1 _res = l_Lake_computeBinFileHash(v_file_2331_);
v___x_2342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2342_, 0, _res.v0);
}
v___y_2335_ = v___x_2342_;
goto v___jp_2334_;
}
else
{
lean_object* v___x_2343_; 
{
struct lean_results_1 _res = l_Lake_computeTextFileHash(v_file_2331_);
v___x_2343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2343_, 0, _res.v0);
}
v___y_2335_ = v___x_2343_;
goto v___jp_2334_;
}
v___jp_2334_:
{
if (lean_ptr_tag(v___y_2335_) == 0)
{
lean_object* v_a_2336_; uint64_t v___x_2337_; 
v_a_2336_ = lean_ctor_get(v___y_2335_, 0);
lean_inc(v_a_2336_);
lean_dec_ref_known(v___y_2335_, 1);
v___x_2337_ = lean_unbox_uint64(v_a_2336_);
lean_dec(v_a_2336_);
return l_Lake_writeFileHash(v_file_2331_, v___x_2337_);
}
else
{
lean_object* v_a_2340_; uint8_t v_tag_2341_; 
lean_dec_ref(v_file_2331_);
v_a_2340_ = lean_ctor_get(v___y_2335_, 0);
lean_inc(v_a_2340_);
lean_dec_ref_known(v___y_2335_, 1);
v_tag_2341_ = 1;
struct lean_results_1 _res = {v_a_2340_, v_tag_2341_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_cacheFileHash___boxed(lean_object* v_file_2344_, lean_object* v_text_2345_, lean_object* v_a_2346_){
_start:
{
uint8_t v_text_boxed_2347_; lean_object* v_res_2348_; 
v_text_boxed_2347_ = lean_unbox(v_text_2345_);
{
struct lean_results_1 _res = l_Lake_cacheFileHash(v_file_2344_, v_text_boxed_2347_);
v_res_2348_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2348_, 0, _res.v0);
}
return v_res_2348_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_cacheFileHashIfExists(lean_object* v_file_2349_, uint8_t v_text_2350_){
_start:
{
lean_object* v___y_2353_; lean_object* v_a_2354_; lean_object* v___y_2358_; 
if (v_text_2350_ == 0)
{
lean_object* v___x_2371_; 
{
struct lean_results_1 _res = l_Lake_computeBinFileHash(v_file_2349_);
v___x_2371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2371_, 0, _res.v0);
}
v___y_2358_ = v___x_2371_;
goto v___jp_2357_;
}
else
{
lean_object* v___x_2372_; 
{
struct lean_results_1 _res = l_Lake_computeTextFileHash(v_file_2349_);
v___x_2372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2372_, 0, _res.v0);
}
v___y_2358_ = v___x_2372_;
goto v___jp_2357_;
}
v___jp_2352_:
{
if (lean_obj_tag(v_a_2354_) == 11)
{
lean_object* v___x_2355_; uint8_t v_tag_2356_; 
lean_dec_ref_known(v_a_2354_, 2);
lean_dec_ref(v___y_2353_);
v___x_2355_ = lean_box(0);
v_tag_2356_ = 0;
struct lean_results_1 _res = {v___x_2355_, v_tag_2356_};
return _res;
}
else
{
lean_dec(v_a_2354_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2353_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2353_);
lean_dec_ref(v___y_2353_);
return _res;
}
}
v___jp_2357_:
{
if (lean_ptr_tag(v___y_2358_) == 0)
{
lean_object* v_a_2359_; uint64_t v___x_2360_; lean_object* v___x_2361_; 
v_a_2359_ = lean_ctor_get(v___y_2358_, 0);
lean_inc(v_a_2359_);
lean_dec_ref_known(v___y_2358_, 1);
v___x_2360_ = lean_unbox_uint64(v_a_2359_);
lean_dec(v_a_2359_);
{
struct lean_results_1 _res = l_Lake_writeFileHash(v_file_2349_, v___x_2360_);
v___x_2361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2361_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_2361_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2361_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2361_);
lean_dec_ref(v___x_2361_);
return _res;
}
else
{
lean_object* v_a_2362_; 
v_a_2362_ = lean_ctor_get(v___x_2361_, 0);
lean_inc(v_a_2362_);
v___y_2353_ = v___x_2361_;
v_a_2354_ = v_a_2362_;
goto v___jp_2352_;
}
}
else
{
lean_object* v_a_2363_; lean_object* v___x_2365_; uint8_t v_isShared_2366_; uint8_t v_isSharedCheck_2370_; 
lean_dec_ref(v_file_2349_);
v_a_2363_ = lean_ctor_get(v___y_2358_, 0);
v_isSharedCheck_2370_ = !lean_is_exclusive(v___y_2358_);
if (v_isSharedCheck_2370_ == 0)
{
v___x_2365_ = v___y_2358_;
v_isShared_2366_ = v_isSharedCheck_2370_;
goto v_resetjp_2364_;
}
else
{
lean_inc(v_a_2363_);
lean_dec(v___y_2358_);
v___x_2365_ = lean_box(0);
v_isShared_2366_ = v_isSharedCheck_2370_;
goto v_resetjp_2364_;
}
v_resetjp_2364_:
{
lean_object* v___x_2368_; 
lean_inc(v_a_2363_);
if (v_isShared_2366_ == 0)
{
v___x_2368_ = v___x_2365_;
goto v_reusejp_2367_;
}
else
{
lean_object* v_reuseFailAlloc_2369_; 
v_reuseFailAlloc_2369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2369_, 0, v_a_2363_);
v___x_2368_ = v_reuseFailAlloc_2369_;
goto v_reusejp_2367_;
}
v_reusejp_2367_:
{
v___y_2353_ = v___x_2368_;
v_a_2354_ = v_a_2363_;
goto v___jp_2352_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_cacheFileHashIfExists___boxed(lean_object* v_file_2373_, lean_object* v_text_2374_, lean_object* v_a_2375_){
_start:
{
uint8_t v_text_boxed_2376_; lean_object* v_res_2377_; 
v_text_boxed_2376_ = lean_unbox(v_text_2374_);
{
struct lean_results_1 _res = l_Lake_cacheFileHashIfExists(v_file_2373_, v_text_boxed_2376_);
v_res_2377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2377_, 0, _res.v0);
}
return v_res_2377_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_clearFileHash(lean_object* v_file_2378_){
_start:
{
lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___y_2382_; uint8_t v___y_2383_; 
v___x_2380_ = ((lean_object*)(l_Lake_writeFileHash___closed__0));
v___x_2381_ = lean_string_append(v_file_2378_, v___x_2380_);
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v___x_2381_);
v___y_2382_ = _res.v0;
v___y_2383_ = _res.v1;
}
lean_dec_ref(v___x_2381_);
struct lean_results_1 _res = {v___y_2382_, v___y_2383_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_clearFileHash___boxed(lean_object* v_file_2384_, lean_object* v_a_2385_){
_start:
{
lean_object* v_res_2386_; 
{
struct lean_results_1 _res = l_Lake_clearFileHash(v_file_2384_);
v_res_2386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2386_, 0, _res.v0);
}
return v_res_2386_;
}
}
LEAN_EXPORT lean_object* l_Lake_fetchFileHash___redArg(lean_object* v_file_2387_, uint8_t v_text_2388_, lean_object* v_a_2389_, lean_object* v_a_2390_){
_start:
{
lean_object* v_toBuildConfig_2392_; uint8_t v_trustHash_2393_; lean_object* v___x_2394_; lean_object* v_hashFile_2395_; lean_object* v___y_2397_; uint8_t v___y_2398_; uint8_t v___y_2399_; lean_object* v___y_2400_; uint8_t v___y_2401_; lean_object* v___y_2402_; lean_object* v___y_2403_; lean_object* v___y_2436_; 
v_toBuildConfig_2392_ = lean_ctor_get(v_a_2389_, 0);
v_trustHash_2393_ = lean_ctor_get_uint8(v_toBuildConfig_2392_, sizeof(void*)*6 + 1);
v___x_2394_ = ((lean_object*)(l_Lake_writeFileHash___closed__0));
lean_inc_ref(v_file_2387_);
v_hashFile_2395_ = lean_string_append(v_file_2387_, v___x_2394_);
if (v_trustHash_2393_ == 0)
{
v___y_2436_ = v_a_2390_;
goto v___jp_2435_;
}
else
{
lean_object* v___x_2451_; 
v___x_2451_ = l_Lake_Hash_load_x3f(v_hashFile_2395_);
if (lean_obj_tag(v___x_2451_) == 1)
{
lean_object* v_val_2452_; lean_object* v___x_2453_; 
lean_dec_ref(v_hashFile_2395_);
lean_dec_ref(v_file_2387_);
v_val_2452_ = lean_ctor_get(v___x_2451_, 0);
lean_inc(v_val_2452_);
lean_dec_ref_known(v___x_2451_, 1);
v___x_2453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2453_, 0, v_val_2452_);
lean_ctor_set(v___x_2453_, 1, v_a_2390_);
return v___x_2453_;
}
else
{
lean_dec(v___x_2451_);
v___y_2436_ = v_a_2390_;
goto v___jp_2435_;
}
}
v___jp_2396_:
{
if (lean_ptr_tag(v___y_2403_) == 0)
{
lean_object* v_a_2404_; lean_object* v___y_2405_; uint8_t v___y_2406_; 
v_a_2404_ = lean_ctor_get(v___y_2403_, 0);
lean_inc(v_a_2404_);
lean_dec_ref_known(v___y_2403_, 1);
lean_inc_ref(v_hashFile_2395_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_hashFile_2395_);
v___y_2405_ = _res.v0;
v___y_2406_ = _res.v1;
}
if (v___y_2406_ == 0)
{
uint64_t v___x_2407_; lean_object* v___x_2408_; lean_object* v___y_2409_; uint8_t v___y_2410_; 
lean_dec(v___y_2405_);
v___x_2407_ = lean_unbox_uint64(v_a_2404_);
v___x_2408_ = l_Lake_lowerHexUInt64(v___x_2407_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_hashFile_2395_, v___x_2408_);
v___y_2409_ = _res.v0;
v___y_2410_ = _res.v1;
}
lean_dec_ref(v___x_2408_);
lean_dec_ref(v_hashFile_2395_);
if (v___y_2410_ == 0)
{
lean_object* v___x_2411_; lean_object* v___x_2412_; 
lean_dec(v___y_2409_);
v___x_2411_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2411_, 0, v___y_2400_);
lean_ctor_set(v___x_2411_, 1, v___y_2397_);
lean_ctor_set(v___x_2411_, 2, v___y_2402_);
lean_ctor_set_uint8(v___x_2411_, sizeof(void*)*3, v___y_2401_);
lean_ctor_set_uint8(v___x_2411_, sizeof(void*)*3 + 1, v___y_2398_);
lean_ctor_set_uint8(v___x_2411_, sizeof(void*)*3 + 2, v___y_2399_);
v___x_2412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2412_, 0, v_a_2404_);
lean_ctor_set(v___x_2412_, 1, v___x_2411_);
return v___x_2412_;
}
else
{
lean_object* v___x_2413_; uint8_t v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; 
lean_dec(v_a_2404_);
v___x_2413_ = lean_io_error_to_string(v___y_2409_);
v___x_2414_ = 3;
v___x_2415_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2415_, 0, v___x_2413_);
lean_ctor_set_uint8(v___x_2415_, sizeof(void*)*1, v___x_2414_);
v___x_2416_ = lean_array_get_size(v___y_2400_);
v___x_2417_ = lean_array_push(v___y_2400_, v___x_2415_);
v___x_2418_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2418_, 0, v___x_2417_);
lean_ctor_set(v___x_2418_, 1, v___y_2397_);
lean_ctor_set(v___x_2418_, 2, v___y_2402_);
lean_ctor_set_uint8(v___x_2418_, sizeof(void*)*3, v___y_2401_);
lean_ctor_set_uint8(v___x_2418_, sizeof(void*)*3 + 1, v___y_2398_);
lean_ctor_set_uint8(v___x_2418_, sizeof(void*)*3 + 2, v___y_2399_);
v___x_2419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2419_, 0, v___x_2416_);
lean_ctor_set(v___x_2419_, 1, v___x_2418_);
return v___x_2419_;
}
}
else
{
lean_object* v___x_2420_; uint8_t v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; 
lean_dec(v_a_2404_);
lean_dec_ref(v_hashFile_2395_);
v___x_2420_ = lean_io_error_to_string(v___y_2405_);
v___x_2421_ = 3;
v___x_2422_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2422_, 0, v___x_2420_);
lean_ctor_set_uint8(v___x_2422_, sizeof(void*)*1, v___x_2421_);
v___x_2423_ = lean_array_get_size(v___y_2400_);
v___x_2424_ = lean_array_push(v___y_2400_, v___x_2422_);
v___x_2425_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2425_, 0, v___x_2424_);
lean_ctor_set(v___x_2425_, 1, v___y_2397_);
lean_ctor_set(v___x_2425_, 2, v___y_2402_);
lean_ctor_set_uint8(v___x_2425_, sizeof(void*)*3, v___y_2401_);
lean_ctor_set_uint8(v___x_2425_, sizeof(void*)*3 + 1, v___y_2398_);
lean_ctor_set_uint8(v___x_2425_, sizeof(void*)*3 + 2, v___y_2399_);
v___x_2426_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2426_, 0, v___x_2423_);
lean_ctor_set(v___x_2426_, 1, v___x_2425_);
return v___x_2426_;
}
}
else
{
lean_object* v_a_2427_; lean_object* v___x_2428_; uint8_t v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; 
lean_dec_ref(v_hashFile_2395_);
v_a_2427_ = lean_ctor_get(v___y_2403_, 0);
lean_inc(v_a_2427_);
lean_dec_ref_known(v___y_2403_, 1);
v___x_2428_ = lean_io_error_to_string(v_a_2427_);
v___x_2429_ = 3;
v___x_2430_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2430_, 0, v___x_2428_);
lean_ctor_set_uint8(v___x_2430_, sizeof(void*)*1, v___x_2429_);
v___x_2431_ = lean_array_get_size(v___y_2400_);
v___x_2432_ = lean_array_push(v___y_2400_, v___x_2430_);
v___x_2433_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2433_, 0, v___x_2432_);
lean_ctor_set(v___x_2433_, 1, v___y_2397_);
lean_ctor_set(v___x_2433_, 2, v___y_2402_);
lean_ctor_set_uint8(v___x_2433_, sizeof(void*)*3, v___y_2401_);
lean_ctor_set_uint8(v___x_2433_, sizeof(void*)*3 + 1, v___y_2398_);
lean_ctor_set_uint8(v___x_2433_, sizeof(void*)*3 + 2, v___y_2399_);
v___x_2434_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2434_, 0, v___x_2431_);
lean_ctor_set(v___x_2434_, 1, v___x_2433_);
return v___x_2434_;
}
}
v___jp_2435_:
{
if (v_text_2388_ == 0)
{
lean_object* v_log_2437_; uint8_t v_action_2438_; uint8_t v_wantsRebuild_2439_; uint8_t v_canceled_2440_; lean_object* v_trace_2441_; lean_object* v_buildTime_2442_; lean_object* v___x_2443_; 
v_log_2437_ = lean_ctor_get(v___y_2436_, 0);
lean_inc_ref(v_log_2437_);
v_action_2438_ = lean_ctor_get_uint8(v___y_2436_, sizeof(void*)*3);
v_wantsRebuild_2439_ = lean_ctor_get_uint8(v___y_2436_, sizeof(void*)*3 + 1);
v_canceled_2440_ = lean_ctor_get_uint8(v___y_2436_, sizeof(void*)*3 + 2);
v_trace_2441_ = lean_ctor_get(v___y_2436_, 1);
lean_inc_ref(v_trace_2441_);
v_buildTime_2442_ = lean_ctor_get(v___y_2436_, 2);
lean_inc(v_buildTime_2442_);
lean_dec_ref(v___y_2436_);
{
struct lean_results_1 _res = l_Lake_computeBinFileHash(v_file_2387_);
v___x_2443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2443_, 0, _res.v0);
}
lean_dec_ref(v_file_2387_);
v___y_2397_ = v_trace_2441_;
v___y_2398_ = v_wantsRebuild_2439_;
v___y_2399_ = v_canceled_2440_;
v___y_2400_ = v_log_2437_;
v___y_2401_ = v_action_2438_;
v___y_2402_ = v_buildTime_2442_;
v___y_2403_ = v___x_2443_;
goto v___jp_2396_;
}
else
{
lean_object* v_log_2444_; uint8_t v_action_2445_; uint8_t v_wantsRebuild_2446_; uint8_t v_canceled_2447_; lean_object* v_trace_2448_; lean_object* v_buildTime_2449_; lean_object* v___x_2450_; 
v_log_2444_ = lean_ctor_get(v___y_2436_, 0);
lean_inc_ref(v_log_2444_);
v_action_2445_ = lean_ctor_get_uint8(v___y_2436_, sizeof(void*)*3);
v_wantsRebuild_2446_ = lean_ctor_get_uint8(v___y_2436_, sizeof(void*)*3 + 1);
v_canceled_2447_ = lean_ctor_get_uint8(v___y_2436_, sizeof(void*)*3 + 2);
v_trace_2448_ = lean_ctor_get(v___y_2436_, 1);
lean_inc_ref(v_trace_2448_);
v_buildTime_2449_ = lean_ctor_get(v___y_2436_, 2);
lean_inc(v_buildTime_2449_);
lean_dec_ref(v___y_2436_);
{
struct lean_results_1 _res = l_Lake_computeTextFileHash(v_file_2387_);
v___x_2450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2450_, 0, _res.v0);
}
lean_dec_ref(v_file_2387_);
v___y_2397_ = v_trace_2448_;
v___y_2398_ = v_wantsRebuild_2446_;
v___y_2399_ = v_canceled_2447_;
v___y_2400_ = v_log_2444_;
v___y_2401_ = v_action_2445_;
v___y_2402_ = v_buildTime_2449_;
v___y_2403_ = v___x_2450_;
goto v___jp_2396_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_fetchFileHash___redArg___boxed(lean_object* v_file_2454_, lean_object* v_text_2455_, lean_object* v_a_2456_, lean_object* v_a_2457_, lean_object* v_a_2458_){
_start:
{
uint8_t v_text_boxed_2459_; lean_object* v_res_2460_; 
v_text_boxed_2459_ = lean_unbox(v_text_2455_);
v_res_2460_ = l_Lake_fetchFileHash___redArg(v_file_2454_, v_text_boxed_2459_, v_a_2456_, v_a_2457_);
lean_dec_ref(v_a_2456_);
return v_res_2460_;
}
}
LEAN_EXPORT lean_object* l_Lake_fetchFileHash(lean_object* v_file_2461_, uint8_t v_text_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_, lean_object* v_a_2465_, lean_object* v_a_2466_, lean_object* v_a_2467_, lean_object* v_a_2468_){
_start:
{
lean_object* v___x_2470_; 
v___x_2470_ = l_Lake_fetchFileHash___redArg(v_file_2461_, v_text_2462_, v_a_2467_, v_a_2468_);
return v___x_2470_;
}
}
LEAN_EXPORT lean_object* l_Lake_fetchFileHash___boxed(lean_object* v_file_2471_, lean_object* v_text_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_){
_start:
{
uint8_t v_text_boxed_2480_; lean_object* v_res_2481_; 
v_text_boxed_2480_ = lean_unbox(v_text_2472_);
v_res_2481_ = l_Lake_fetchFileHash(v_file_2471_, v_text_boxed_2480_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_, v_a_2478_);
lean_dec_ref(v_a_2477_);
lean_dec_ref(v_a_2476_);
lean_dec(v_a_2475_);
lean_dec(v_a_2474_);
lean_dec_ref(v_a_2473_);
return v_res_2481_;
}
}
LEAN_EXPORT lean_object* l_Lake_fetchFileTrace___redArg(lean_object* v_file_2482_, uint8_t v_text_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_){
_start:
{
lean_object* v___x_2487_; 
lean_inc_ref(v_file_2482_);
v___x_2487_ = l_Lake_fetchFileHash___redArg(v_file_2482_, v_text_2483_, v_a_2484_, v_a_2485_);
if (lean_ptr_tag(v___x_2487_) == 0)
{
lean_object* v_a_2488_; lean_object* v_a_2489_; lean_object* v___x_2491_; uint8_t v_isShared_2492_; uint8_t v_isSharedCheck_2527_; 
v_a_2488_ = lean_ctor_get(v___x_2487_, 1);
v_a_2489_ = lean_ctor_get(v___x_2487_, 0);
v_isSharedCheck_2527_ = !lean_is_exclusive(v___x_2487_);
if (v_isSharedCheck_2527_ == 0)
{
v___x_2491_ = v___x_2487_;
v_isShared_2492_ = v_isSharedCheck_2527_;
goto v_resetjp_2490_;
}
else
{
lean_inc(v_a_2488_);
lean_inc(v_a_2489_);
lean_dec(v___x_2487_);
v___x_2491_ = lean_box(0);
v_isShared_2492_ = v_isSharedCheck_2527_;
goto v_resetjp_2490_;
}
v_resetjp_2490_:
{
lean_object* v_log_2493_; uint8_t v_action_2494_; uint8_t v_wantsRebuild_2495_; uint8_t v_canceled_2496_; lean_object* v_trace_2497_; lean_object* v_buildTime_2498_; lean_object* v___x_2499_; 
v_log_2493_ = lean_ctor_get(v_a_2488_, 0);
v_action_2494_ = lean_ctor_get_uint8(v_a_2488_, sizeof(void*)*3);
v_wantsRebuild_2495_ = lean_ctor_get_uint8(v_a_2488_, sizeof(void*)*3 + 1);
v_canceled_2496_ = lean_ctor_get_uint8(v_a_2488_, sizeof(void*)*3 + 2);
v_trace_2497_ = lean_ctor_get(v_a_2488_, 1);
v_buildTime_2498_ = lean_ctor_get(v_a_2488_, 2);
v___x_2499_ = lean_io_metadata(v_file_2482_);
if (lean_ptr_tag(v___x_2499_) == 0)
{
lean_object* v_a_2500_; lean_object* v_modified_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; uint64_t v___x_2504_; lean_object* v___x_2506_; 
v_a_2500_ = lean_ctor_get(v___x_2499_, 0);
lean_inc(v_a_2500_);
lean_dec_ref_known(v___x_2499_, 1);
v_modified_2501_ = lean_ctor_get(v_a_2500_, 1);
lean_inc_ref(v_modified_2501_);
lean_dec(v_a_2500_);
v___x_2502_ = lean_box(0);
v___x_2503_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_2503_, 0, v_file_2482_);
lean_ctor_set(v___x_2503_, 1, v___x_2502_);
lean_ctor_set(v___x_2503_, 2, v_modified_2501_);
v___x_2504_ = lean_unbox_uint64(v_a_2489_);
lean_dec(v_a_2489_);
lean_ctor_set_uint64(v___x_2503_, sizeof(void*)*3, v___x_2504_);
if (v_isShared_2492_ == 0)
{
lean_ctor_set(v___x_2491_, 0, v___x_2503_);
v___x_2506_ = v___x_2491_;
goto v_reusejp_2505_;
}
else
{
lean_object* v_reuseFailAlloc_2507_; 
v_reuseFailAlloc_2507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2507_, 0, v___x_2503_);
lean_ctor_set(v_reuseFailAlloc_2507_, 1, v_a_2488_);
v___x_2506_ = v_reuseFailAlloc_2507_;
goto v_reusejp_2505_;
}
v_reusejp_2505_:
{
return v___x_2506_;
}
}
else
{
lean_object* v___x_2509_; uint8_t v_isShared_2510_; uint8_t v_isSharedCheck_2523_; 
lean_inc(v_buildTime_2498_);
lean_inc_ref(v_trace_2497_);
lean_inc_ref(v_log_2493_);
lean_dec(v_a_2489_);
lean_dec_ref(v_file_2482_);
v_isSharedCheck_2523_ = !lean_is_exclusive(v_a_2488_);
if (v_isSharedCheck_2523_ == 0)
{
lean_object* v_unused_2524_; lean_object* v_unused_2525_; lean_object* v_unused_2526_; 
v_unused_2524_ = lean_ctor_get(v_a_2488_, 2);
lean_dec(v_unused_2524_);
v_unused_2525_ = lean_ctor_get(v_a_2488_, 1);
lean_dec(v_unused_2525_);
v_unused_2526_ = lean_ctor_get(v_a_2488_, 0);
lean_dec(v_unused_2526_);
v___x_2509_ = v_a_2488_;
v_isShared_2510_ = v_isSharedCheck_2523_;
goto v_resetjp_2508_;
}
else
{
lean_dec(v_a_2488_);
v___x_2509_ = lean_box(0);
v_isShared_2510_ = v_isSharedCheck_2523_;
goto v_resetjp_2508_;
}
v_resetjp_2508_:
{
lean_object* v_a_2511_; lean_object* v___x_2512_; uint8_t v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2518_; 
v_a_2511_ = lean_ctor_get(v___x_2499_, 0);
lean_inc(v_a_2511_);
lean_dec_ref_known(v___x_2499_, 1);
v___x_2512_ = lean_io_error_to_string(v_a_2511_);
v___x_2513_ = 3;
v___x_2514_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2514_, 0, v___x_2512_);
lean_ctor_set_uint8(v___x_2514_, sizeof(void*)*1, v___x_2513_);
v___x_2515_ = lean_array_get_size(v_log_2493_);
v___x_2516_ = lean_array_push(v_log_2493_, v___x_2514_);
if (v_isShared_2510_ == 0)
{
lean_ctor_set(v___x_2509_, 0, v___x_2516_);
v___x_2518_ = v___x_2509_;
goto v_reusejp_2517_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v___x_2516_);
lean_ctor_set(v_reuseFailAlloc_2522_, 1, v_trace_2497_);
lean_ctor_set(v_reuseFailAlloc_2522_, 2, v_buildTime_2498_);
lean_ctor_set_uint8(v_reuseFailAlloc_2522_, sizeof(void*)*3, v_action_2494_);
lean_ctor_set_uint8(v_reuseFailAlloc_2522_, sizeof(void*)*3 + 1, v_wantsRebuild_2495_);
lean_ctor_set_uint8(v_reuseFailAlloc_2522_, sizeof(void*)*3 + 2, v_canceled_2496_);
v___x_2518_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2517_;
}
v_reusejp_2517_:
{
lean_object* v___x_2520_; 
if (v_isShared_2492_ == 0)
{
lean_ctor_set_tag(v___x_2491_, 1);
lean_ctor_set(v___x_2491_, 1, v___x_2518_);
lean_ctor_set(v___x_2491_, 0, v___x_2515_);
v___x_2520_ = v___x_2491_;
goto v_reusejp_2519_;
}
else
{
lean_object* v_reuseFailAlloc_2521_; 
v_reuseFailAlloc_2521_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2521_, 0, v___x_2515_);
lean_ctor_set(v_reuseFailAlloc_2521_, 1, v___x_2518_);
v___x_2520_ = v_reuseFailAlloc_2521_;
goto v_reusejp_2519_;
}
v_reusejp_2519_:
{
return v___x_2520_;
}
}
}
}
}
}
else
{
lean_object* v_a_2528_; lean_object* v_a_2529_; lean_object* v___x_2531_; uint8_t v_isShared_2532_; uint8_t v_isSharedCheck_2536_; 
lean_dec_ref(v_file_2482_);
v_a_2528_ = lean_ctor_get(v___x_2487_, 0);
v_a_2529_ = lean_ctor_get(v___x_2487_, 1);
v_isSharedCheck_2536_ = !lean_is_exclusive(v___x_2487_);
if (v_isSharedCheck_2536_ == 0)
{
v___x_2531_ = v___x_2487_;
v_isShared_2532_ = v_isSharedCheck_2536_;
goto v_resetjp_2530_;
}
else
{
lean_inc(v_a_2529_);
lean_inc(v_a_2528_);
lean_dec(v___x_2487_);
v___x_2531_ = lean_box(0);
v_isShared_2532_ = v_isSharedCheck_2536_;
goto v_resetjp_2530_;
}
v_resetjp_2530_:
{
lean_object* v___x_2534_; 
if (v_isShared_2532_ == 0)
{
v___x_2534_ = v___x_2531_;
goto v_reusejp_2533_;
}
else
{
lean_object* v_reuseFailAlloc_2535_; 
v_reuseFailAlloc_2535_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2535_, 0, v_a_2528_);
lean_ctor_set(v_reuseFailAlloc_2535_, 1, v_a_2529_);
v___x_2534_ = v_reuseFailAlloc_2535_;
goto v_reusejp_2533_;
}
v_reusejp_2533_:
{
return v___x_2534_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_fetchFileTrace___redArg___boxed(lean_object* v_file_2537_, lean_object* v_text_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_){
_start:
{
uint8_t v_text_boxed_2542_; lean_object* v_res_2543_; 
v_text_boxed_2542_ = lean_unbox(v_text_2538_);
v_res_2543_ = l_Lake_fetchFileTrace___redArg(v_file_2537_, v_text_boxed_2542_, v_a_2539_, v_a_2540_);
lean_dec_ref(v_a_2539_);
return v_res_2543_;
}
}
LEAN_EXPORT lean_object* l_Lake_fetchFileTrace(lean_object* v_file_2544_, uint8_t v_text_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_){
_start:
{
lean_object* v___x_2553_; 
v___x_2553_ = l_Lake_fetchFileTrace___redArg(v_file_2544_, v_text_2545_, v_a_2550_, v_a_2551_);
return v___x_2553_;
}
}
LEAN_EXPORT lean_object* l_Lake_fetchFileTrace___boxed(lean_object* v_file_2554_, lean_object* v_text_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_){
_start:
{
uint8_t v_text_boxed_2563_; lean_object* v_res_2564_; 
v_text_boxed_2563_ = lean_unbox(v_text_2555_);
v_res_2564_ = l_Lake_fetchFileTrace(v_file_2554_, v_text_boxed_2563_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_);
lean_dec_ref(v_a_2560_);
lean_dec_ref(v_a_2559_);
lean_dec(v_a_2558_);
lean_dec(v_a_2557_);
lean_dec_ref(v_a_2556_);
return v_res_2564_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00Lake_buildFileUnlessUpToDate_x27_spec__1___lam__0(lean_object* v_val_2565_, lean_object* v_a_x3f_2566_, lean_object* v___y_2567_){
_start:
{
lean_object* v_log_2569_; uint8_t v_action_2570_; uint8_t v_wantsRebuild_2571_; uint8_t v_canceled_2572_; lean_object* v_trace_2573_; lean_object* v_buildTime_2574_; lean_object* v___x_2576_; uint8_t v_isShared_2577_; uint8_t v_isSharedCheck_2586_; 
v_log_2569_ = lean_ctor_get(v___y_2567_, 0);
v_action_2570_ = lean_ctor_get_uint8(v___y_2567_, sizeof(void*)*3);
v_wantsRebuild_2571_ = lean_ctor_get_uint8(v___y_2567_, sizeof(void*)*3 + 1);
v_canceled_2572_ = lean_ctor_get_uint8(v___y_2567_, sizeof(void*)*3 + 2);
v_trace_2573_ = lean_ctor_get(v___y_2567_, 1);
v_buildTime_2574_ = lean_ctor_get(v___y_2567_, 2);
v_isSharedCheck_2586_ = !lean_is_exclusive(v___y_2567_);
if (v_isSharedCheck_2586_ == 0)
{
v___x_2576_ = v___y_2567_;
v_isShared_2577_ = v_isSharedCheck_2586_;
goto v_resetjp_2575_;
}
else
{
lean_inc(v_buildTime_2574_);
lean_inc(v_trace_2573_);
lean_inc(v_log_2569_);
lean_dec(v___y_2567_);
v___x_2576_ = lean_box(0);
v_isShared_2577_ = v_isSharedCheck_2586_;
goto v_resetjp_2575_;
}
v_resetjp_2575_:
{
lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2583_; 
v___x_2578_ = lean_io_mono_ms_now();
v___x_2579_ = lean_nat_sub(v___x_2578_, v_val_2565_);
lean_dec(v___x_2578_);
v___x_2580_ = lean_box(0);
v___x_2581_ = lean_nat_add(v_buildTime_2574_, v___x_2579_);
lean_dec(v___x_2579_);
lean_dec(v_buildTime_2574_);
if (v_isShared_2577_ == 0)
{
lean_ctor_set(v___x_2576_, 2, v___x_2581_);
v___x_2583_ = v___x_2576_;
goto v_reusejp_2582_;
}
else
{
lean_object* v_reuseFailAlloc_2585_; 
v_reuseFailAlloc_2585_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2585_, 0, v_log_2569_);
lean_ctor_set(v_reuseFailAlloc_2585_, 1, v_trace_2573_);
lean_ctor_set(v_reuseFailAlloc_2585_, 2, v___x_2581_);
lean_ctor_set_uint8(v_reuseFailAlloc_2585_, sizeof(void*)*3, v_action_2570_);
lean_ctor_set_uint8(v_reuseFailAlloc_2585_, sizeof(void*)*3 + 1, v_wantsRebuild_2571_);
lean_ctor_set_uint8(v_reuseFailAlloc_2585_, sizeof(void*)*3 + 2, v_canceled_2572_);
v___x_2583_ = v_reuseFailAlloc_2585_;
goto v_reusejp_2582_;
}
v_reusejp_2582_:
{
lean_object* v___x_2584_; 
v___x_2584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2584_, 0, v___x_2580_);
lean_ctor_set(v___x_2584_, 1, v___x_2583_);
return v___x_2584_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00Lake_buildFileUnlessUpToDate_x27_spec__1___lam__0___boxed(lean_object* v_val_2587_, lean_object* v_a_x3f_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_){
_start:
{
lean_object* v_res_2591_; 
v_res_2591_ = l_Lake_buildAction___at___00Lake_buildFileUnlessUpToDate_x27_spec__1___lam__0(v_val_2587_, v_a_x3f_2588_, v___y_2589_);
lean_dec(v_a_x3f_2588_);
lean_dec(v_val_2587_);
return v_res_2591_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00Lake_buildFileUnlessUpToDate_x27_spec__1(lean_object* v_build_2592_, lean_object* v_file_2593_, lean_object* v_a_2594_, lean_object* v_depTrace_2595_, lean_object* v_traceFile_2596_, uint8_t v_action_2597_, lean_object* v_a_2598_, lean_object* v_a_2599_, lean_object* v_a_2600_, lean_object* v_a_2601_, lean_object* v_a_2602_){
_start:
{
lean_object* v_a_2605_; lean_object* v_a_2606_; lean_object* v_log_2609_; uint8_t v_action_2610_; uint8_t v_wantsRebuild_2611_; uint8_t v_canceled_2612_; lean_object* v_trace_2613_; lean_object* v_buildTime_2614_; lean_object* v_toBuildConfig_2620_; lean_object* v_log_2621_; uint8_t v_action_2622_; uint8_t v_wantsRebuild_2623_; uint8_t v_canceled_2624_; lean_object* v_trace_2625_; lean_object* v_buildTime_2626_; lean_object* v___x_2628_; uint8_t v_isShared_2629_; uint8_t v_isSharedCheck_2746_; 
v_toBuildConfig_2620_ = lean_ctor_get(v_a_2601_, 0);
v_log_2621_ = lean_ctor_get(v_a_2602_, 0);
v_action_2622_ = lean_ctor_get_uint8(v_a_2602_, sizeof(void*)*3);
v_wantsRebuild_2623_ = lean_ctor_get_uint8(v_a_2602_, sizeof(void*)*3 + 1);
v_canceled_2624_ = lean_ctor_get_uint8(v_a_2602_, sizeof(void*)*3 + 2);
v_trace_2625_ = lean_ctor_get(v_a_2602_, 1);
v_buildTime_2626_ = lean_ctor_get(v_a_2602_, 2);
v_isSharedCheck_2746_ = !lean_is_exclusive(v_a_2602_);
if (v_isSharedCheck_2746_ == 0)
{
v___x_2628_ = v_a_2602_;
v_isShared_2629_ = v_isSharedCheck_2746_;
goto v_resetjp_2627_;
}
else
{
lean_inc(v_buildTime_2626_);
lean_inc(v_trace_2625_);
lean_inc(v_log_2621_);
lean_dec(v_a_2602_);
v___x_2628_ = lean_box(0);
v_isShared_2629_ = v_isSharedCheck_2746_;
goto v_resetjp_2627_;
}
v___jp_2604_:
{
lean_object* v___x_2607_; 
v___x_2607_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2607_, 0, v_a_2605_);
lean_ctor_set(v___x_2607_, 1, v_a_2606_);
return v___x_2607_;
}
v___jp_2608_:
{
lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; 
v___x_2615_ = ((lean_object*)(l_Lake_buildAction___redArg___closed__1));
v___x_2616_ = lean_array_get_size(v_log_2609_);
v___x_2617_ = lean_array_push(v_log_2609_, v___x_2615_);
v___x_2618_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2618_, 0, v___x_2617_);
lean_ctor_set(v___x_2618_, 1, v_trace_2613_);
lean_ctor_set(v___x_2618_, 2, v_buildTime_2614_);
lean_ctor_set_uint8(v___x_2618_, sizeof(void*)*3, v_action_2610_);
lean_ctor_set_uint8(v___x_2618_, sizeof(void*)*3 + 1, v_wantsRebuild_2611_);
lean_ctor_set_uint8(v___x_2618_, sizeof(void*)*3 + 2, v_canceled_2612_);
v___x_2619_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2619_, 0, v___x_2616_);
lean_ctor_set(v___x_2619_, 1, v___x_2618_);
return v___x_2619_;
}
v_resetjp_2627_:
{
uint8_t v_noBuild_2630_; uint8_t v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; 
v_noBuild_2630_ = lean_ctor_get_uint8(v_toBuildConfig_2620_, sizeof(void*)*6 + 2);
v___x_2631_ = l_Lake_JobAction_merge(v_action_2622_, v_action_2597_);
v___x_2632_ = ((lean_object*)(l_Lake_buildAction___redArg___closed__2));
lean_inc_ref(v_traceFile_2596_);
v___x_2633_ = l_System_FilePath_addExtension(v_traceFile_2596_, v___x_2632_);
if (v_noBuild_2630_ == 0)
{
lean_object* v___y_2634_; uint8_t v___y_2635_; 
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v_traceFile_2596_);
v___y_2634_ = _res.v0;
v___y_2635_ = _res.v1;
}
if (v___y_2635_ == 0)
{
lean_object* v___x_2636_; lean_object* v_a_2638_; lean_object* v_a_2639_; lean_object* v___x_2644_; 
lean_dec(v___y_2634_);
v___x_2636_ = lean_io_mono_ms_now();
lean_inc_ref(v_log_2621_);
if (v_isShared_2629_ == 0)
{
v___x_2644_ = v___x_2628_;
goto v_reusejp_2643_;
}
else
{
lean_object* v_reuseFailAlloc_2721_; 
v_reuseFailAlloc_2721_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2721_, 0, v_log_2621_);
lean_ctor_set(v_reuseFailAlloc_2721_, 1, v_trace_2625_);
lean_ctor_set(v_reuseFailAlloc_2721_, 2, v_buildTime_2626_);
lean_ctor_set_uint8(v_reuseFailAlloc_2721_, sizeof(void*)*3 + 1, v_wantsRebuild_2623_);
lean_ctor_set_uint8(v_reuseFailAlloc_2721_, sizeof(void*)*3 + 2, v_canceled_2624_);
v___x_2644_ = v_reuseFailAlloc_2721_;
goto v_reusejp_2643_;
}
v___jp_2637_:
{
lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v_a_2642_; 
v___x_2640_ = lean_box(0);
v___x_2641_ = l_Lake_buildAction___at___00Lake_buildFileUnlessUpToDate_x27_spec__1___lam__0(v___x_2636_, v___x_2640_, v_a_2639_);
lean_dec(v___x_2636_);
v_a_2642_ = lean_ctor_get(v___x_2641_, 1);
lean_inc(v_a_2642_);
lean_dec_ref(v___x_2641_);
v_a_2605_ = v_a_2638_;
v_a_2606_ = v_a_2642_;
goto v___jp_2604_;
}
v_reusejp_2643_:
{
lean_object* v___x_2645_; lean_object* v___x_2646_; 
lean_ctor_set_uint8(v___x_2644_, sizeof(void*)*3, v___x_2631_);
v___x_2645_ = lean_array_get_size(v_log_2621_);
lean_dec_ref(v_log_2621_);
lean_inc_ref(v_a_2601_);
lean_inc_ref(v_a_2600_);
lean_inc(v_a_2599_);
lean_inc(v_a_2598_);
v___x_2646_ = lean_apply_7(v_build_2592_, v_a_2594_, v_a_2598_, v_a_2599_, v_a_2600_, v_a_2601_, v___x_2644_, lean_box(0));
if (lean_ptr_tag(v___x_2646_) == 0)
{
lean_object* v_a_2647_; lean_object* v_log_2648_; uint8_t v_action_2649_; uint8_t v_wantsRebuild_2650_; uint8_t v_canceled_2651_; lean_object* v_trace_2652_; lean_object* v_buildTime_2653_; lean_object* v___y_2654_; uint8_t v___y_2655_; 
v_a_2647_ = lean_ctor_get(v___x_2646_, 1);
lean_inc(v_a_2647_);
lean_dec_ref_known(v___x_2646_, 2);
v_log_2648_ = lean_ctor_get(v_a_2647_, 0);
v_action_2649_ = lean_ctor_get_uint8(v_a_2647_, sizeof(void*)*3);
v_wantsRebuild_2650_ = lean_ctor_get_uint8(v_a_2647_, sizeof(void*)*3 + 1);
v_canceled_2651_ = lean_ctor_get_uint8(v_a_2647_, sizeof(void*)*3 + 2);
v_trace_2652_ = lean_ctor_get(v_a_2647_, 1);
v_buildTime_2653_ = lean_ctor_get(v_a_2647_, 2);
{
struct lean_results_1 _res = l_Lake_clearFileHash(v_file_2593_);
v___y_2654_ = _res.v0;
v___y_2655_ = _res.v1;
}
if (v___y_2655_ == 0)
{
lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___y_2660_; uint8_t v___y_2661_; 
v___x_2656_ = lean_array_get_size(v_log_2648_);
v___x_2657_ = l_Array_extract___redArg(v_log_2648_, v___x_2645_, v___x_2656_);
v___x_2658_ = lean_box(0);
v___x_2659_ = l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(v_depTrace_2595_, v___x_2658_, v___x_2657_);
{
struct lean_results_1 _res = l_Lake_BuildMetadata_writeFile(v_traceFile_2596_, v___x_2659_);
v___y_2660_ = _res.v0;
v___y_2661_ = _res.v1;
}
if (v___y_2661_ == 0)
{
lean_object* v___y_2662_; uint8_t v___y_2663_; 
lean_dec(v___y_2660_);
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v___x_2633_);
v___y_2662_ = _res.v0;
v___y_2663_ = _res.v1;
}
lean_dec_ref(v___x_2633_);
if (v___y_2663_ == 0)
{
lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v_a_2667_; lean_object* v___x_2669_; uint8_t v_isShared_2670_; uint8_t v_isSharedCheck_2674_; 
lean_dec(v___y_2662_);
lean_inc(v___y_2654_);
v___x_2664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2664_, 0, v___y_2654_);
v___x_2665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2665_, 0, v___x_2664_);
v___x_2666_ = l_Lake_buildAction___at___00Lake_buildFileUnlessUpToDate_x27_spec__1___lam__0(v___x_2636_, v___x_2665_, v_a_2647_);
lean_dec_ref_known(v___x_2665_, 1);
lean_dec(v___x_2636_);
v_a_2667_ = lean_ctor_get(v___x_2666_, 1);
v_isSharedCheck_2674_ = !lean_is_exclusive(v___x_2666_);
if (v_isSharedCheck_2674_ == 0)
{
lean_object* v_unused_2675_; 
v_unused_2675_ = lean_ctor_get(v___x_2666_, 0);
lean_dec(v_unused_2675_);
v___x_2669_ = v___x_2666_;
v_isShared_2670_ = v_isSharedCheck_2674_;
goto v_resetjp_2668_;
}
else
{
lean_inc(v_a_2667_);
lean_dec(v___x_2666_);
v___x_2669_ = lean_box(0);
v_isShared_2670_ = v_isSharedCheck_2674_;
goto v_resetjp_2668_;
}
v_resetjp_2668_:
{
lean_object* v___x_2672_; 
if (v_isShared_2670_ == 0)
{
lean_ctor_set(v___x_2669_, 0, v___y_2654_);
v___x_2672_ = v___x_2669_;
goto v_reusejp_2671_;
}
else
{
lean_object* v_reuseFailAlloc_2673_; 
v_reuseFailAlloc_2673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2673_, 0, v___y_2654_);
lean_ctor_set(v_reuseFailAlloc_2673_, 1, v_a_2667_);
v___x_2672_ = v_reuseFailAlloc_2673_;
goto v_reusejp_2671_;
}
v_reusejp_2671_:
{
return v___x_2672_;
}
}
}
else
{
lean_object* v___x_2677_; uint8_t v_isShared_2678_; uint8_t v_isSharedCheck_2686_; 
lean_inc(v_buildTime_2653_);
lean_inc_ref(v_trace_2652_);
lean_inc_ref(v_log_2648_);
lean_dec(v___y_2654_);
v_isSharedCheck_2686_ = !lean_is_exclusive(v_a_2647_);
if (v_isSharedCheck_2686_ == 0)
{
lean_object* v_unused_2687_; lean_object* v_unused_2688_; lean_object* v_unused_2689_; 
v_unused_2687_ = lean_ctor_get(v_a_2647_, 2);
lean_dec(v_unused_2687_);
v_unused_2688_ = lean_ctor_get(v_a_2647_, 1);
lean_dec(v_unused_2688_);
v_unused_2689_ = lean_ctor_get(v_a_2647_, 0);
lean_dec(v_unused_2689_);
v___x_2677_ = v_a_2647_;
v_isShared_2678_ = v_isSharedCheck_2686_;
goto v_resetjp_2676_;
}
else
{
lean_dec(v_a_2647_);
v___x_2677_ = lean_box(0);
v_isShared_2678_ = v_isSharedCheck_2686_;
goto v_resetjp_2676_;
}
v_resetjp_2676_:
{
lean_object* v___x_2679_; uint8_t v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2684_; 
v___x_2679_ = lean_io_error_to_string(v___y_2662_);
v___x_2680_ = 3;
v___x_2681_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2681_, 0, v___x_2679_);
lean_ctor_set_uint8(v___x_2681_, sizeof(void*)*1, v___x_2680_);
v___x_2682_ = lean_array_push(v_log_2648_, v___x_2681_);
if (v_isShared_2678_ == 0)
{
lean_ctor_set(v___x_2677_, 0, v___x_2682_);
v___x_2684_ = v___x_2677_;
goto v_reusejp_2683_;
}
else
{
lean_object* v_reuseFailAlloc_2685_; 
v_reuseFailAlloc_2685_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2685_, 0, v___x_2682_);
lean_ctor_set(v_reuseFailAlloc_2685_, 1, v_trace_2652_);
lean_ctor_set(v_reuseFailAlloc_2685_, 2, v_buildTime_2653_);
lean_ctor_set_uint8(v_reuseFailAlloc_2685_, sizeof(void*)*3, v_action_2649_);
lean_ctor_set_uint8(v_reuseFailAlloc_2685_, sizeof(void*)*3 + 1, v_wantsRebuild_2650_);
lean_ctor_set_uint8(v_reuseFailAlloc_2685_, sizeof(void*)*3 + 2, v_canceled_2651_);
v___x_2684_ = v_reuseFailAlloc_2685_;
goto v_reusejp_2683_;
}
v_reusejp_2683_:
{
v_a_2638_ = v___x_2656_;
v_a_2639_ = v___x_2684_;
goto v___jp_2637_;
}
}
}
}
else
{
lean_object* v___x_2691_; uint8_t v_isShared_2692_; uint8_t v_isSharedCheck_2700_; 
lean_inc(v_buildTime_2653_);
lean_inc_ref(v_trace_2652_);
lean_inc_ref(v_log_2648_);
lean_dec(v___y_2654_);
lean_dec_ref(v___x_2633_);
v_isSharedCheck_2700_ = !lean_is_exclusive(v_a_2647_);
if (v_isSharedCheck_2700_ == 0)
{
lean_object* v_unused_2701_; lean_object* v_unused_2702_; lean_object* v_unused_2703_; 
v_unused_2701_ = lean_ctor_get(v_a_2647_, 2);
lean_dec(v_unused_2701_);
v_unused_2702_ = lean_ctor_get(v_a_2647_, 1);
lean_dec(v_unused_2702_);
v_unused_2703_ = lean_ctor_get(v_a_2647_, 0);
lean_dec(v_unused_2703_);
v___x_2691_ = v_a_2647_;
v_isShared_2692_ = v_isSharedCheck_2700_;
goto v_resetjp_2690_;
}
else
{
lean_dec(v_a_2647_);
v___x_2691_ = lean_box(0);
v_isShared_2692_ = v_isSharedCheck_2700_;
goto v_resetjp_2690_;
}
v_resetjp_2690_:
{
lean_object* v___x_2693_; uint8_t v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2698_; 
v___x_2693_ = lean_io_error_to_string(v___y_2660_);
v___x_2694_ = 3;
v___x_2695_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2695_, 0, v___x_2693_);
lean_ctor_set_uint8(v___x_2695_, sizeof(void*)*1, v___x_2694_);
v___x_2696_ = lean_array_push(v_log_2648_, v___x_2695_);
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 0, v___x_2696_);
v___x_2698_ = v___x_2691_;
goto v_reusejp_2697_;
}
else
{
lean_object* v_reuseFailAlloc_2699_; 
v_reuseFailAlloc_2699_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2699_, 0, v___x_2696_);
lean_ctor_set(v_reuseFailAlloc_2699_, 1, v_trace_2652_);
lean_ctor_set(v_reuseFailAlloc_2699_, 2, v_buildTime_2653_);
lean_ctor_set_uint8(v_reuseFailAlloc_2699_, sizeof(void*)*3, v_action_2649_);
lean_ctor_set_uint8(v_reuseFailAlloc_2699_, sizeof(void*)*3 + 1, v_wantsRebuild_2650_);
lean_ctor_set_uint8(v_reuseFailAlloc_2699_, sizeof(void*)*3 + 2, v_canceled_2651_);
v___x_2698_ = v_reuseFailAlloc_2699_;
goto v_reusejp_2697_;
}
v_reusejp_2697_:
{
v_a_2638_ = v___x_2656_;
v_a_2639_ = v___x_2698_;
goto v___jp_2637_;
}
}
}
}
else
{
lean_object* v___x_2705_; uint8_t v_isShared_2706_; uint8_t v_isSharedCheck_2715_; 
lean_inc(v_buildTime_2653_);
lean_inc_ref(v_trace_2652_);
lean_inc_ref(v_log_2648_);
lean_dec_ref(v___x_2633_);
lean_dec_ref(v_traceFile_2596_);
lean_dec_ref(v_depTrace_2595_);
v_isSharedCheck_2715_ = !lean_is_exclusive(v_a_2647_);
if (v_isSharedCheck_2715_ == 0)
{
lean_object* v_unused_2716_; lean_object* v_unused_2717_; lean_object* v_unused_2718_; 
v_unused_2716_ = lean_ctor_get(v_a_2647_, 2);
lean_dec(v_unused_2716_);
v_unused_2717_ = lean_ctor_get(v_a_2647_, 1);
lean_dec(v_unused_2717_);
v_unused_2718_ = lean_ctor_get(v_a_2647_, 0);
lean_dec(v_unused_2718_);
v___x_2705_ = v_a_2647_;
v_isShared_2706_ = v_isSharedCheck_2715_;
goto v_resetjp_2704_;
}
else
{
lean_dec(v_a_2647_);
v___x_2705_ = lean_box(0);
v_isShared_2706_ = v_isSharedCheck_2715_;
goto v_resetjp_2704_;
}
v_resetjp_2704_:
{
lean_object* v___x_2707_; uint8_t v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2713_; 
v___x_2707_ = lean_io_error_to_string(v___y_2654_);
v___x_2708_ = 3;
v___x_2709_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2709_, 0, v___x_2707_);
lean_ctor_set_uint8(v___x_2709_, sizeof(void*)*1, v___x_2708_);
v___x_2710_ = lean_array_get_size(v_log_2648_);
v___x_2711_ = lean_array_push(v_log_2648_, v___x_2709_);
if (v_isShared_2706_ == 0)
{
lean_ctor_set(v___x_2705_, 0, v___x_2711_);
v___x_2713_ = v___x_2705_;
goto v_reusejp_2712_;
}
else
{
lean_object* v_reuseFailAlloc_2714_; 
v_reuseFailAlloc_2714_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2714_, 0, v___x_2711_);
lean_ctor_set(v_reuseFailAlloc_2714_, 1, v_trace_2652_);
lean_ctor_set(v_reuseFailAlloc_2714_, 2, v_buildTime_2653_);
lean_ctor_set_uint8(v_reuseFailAlloc_2714_, sizeof(void*)*3, v_action_2649_);
lean_ctor_set_uint8(v_reuseFailAlloc_2714_, sizeof(void*)*3 + 1, v_wantsRebuild_2650_);
lean_ctor_set_uint8(v_reuseFailAlloc_2714_, sizeof(void*)*3 + 2, v_canceled_2651_);
v___x_2713_ = v_reuseFailAlloc_2714_;
goto v_reusejp_2712_;
}
v_reusejp_2712_:
{
v_a_2638_ = v___x_2710_;
v_a_2639_ = v___x_2713_;
goto v___jp_2637_;
}
}
}
}
else
{
lean_object* v_a_2719_; lean_object* v_a_2720_; 
lean_dec_ref(v___x_2633_);
lean_dec_ref(v_traceFile_2596_);
lean_dec_ref(v_depTrace_2595_);
lean_dec_ref(v_file_2593_);
v_a_2719_ = lean_ctor_get(v___x_2646_, 0);
lean_inc(v_a_2719_);
v_a_2720_ = lean_ctor_get(v___x_2646_, 1);
lean_inc(v_a_2720_);
lean_dec_ref_known(v___x_2646_, 2);
v_a_2638_ = v_a_2719_;
v_a_2639_ = v_a_2720_;
goto v___jp_2637_;
}
}
}
else
{
lean_object* v___x_2722_; uint8_t v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2728_; 
lean_dec_ref(v___x_2633_);
lean_dec_ref(v_traceFile_2596_);
lean_dec_ref(v_depTrace_2595_);
lean_dec_ref(v_a_2594_);
lean_dec_ref(v_file_2593_);
lean_dec_ref(v_build_2592_);
v___x_2722_ = lean_io_error_to_string(v___y_2634_);
v___x_2723_ = 3;
v___x_2724_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2724_, 0, v___x_2722_);
lean_ctor_set_uint8(v___x_2724_, sizeof(void*)*1, v___x_2723_);
v___x_2725_ = lean_array_get_size(v_log_2621_);
v___x_2726_ = lean_array_push(v_log_2621_, v___x_2724_);
if (v_isShared_2629_ == 0)
{
lean_ctor_set(v___x_2628_, 0, v___x_2726_);
v___x_2728_ = v___x_2628_;
goto v_reusejp_2727_;
}
else
{
lean_object* v_reuseFailAlloc_2730_; 
v_reuseFailAlloc_2730_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2730_, 0, v___x_2726_);
lean_ctor_set(v_reuseFailAlloc_2730_, 1, v_trace_2625_);
lean_ctor_set(v_reuseFailAlloc_2730_, 2, v_buildTime_2626_);
lean_ctor_set_uint8(v_reuseFailAlloc_2730_, sizeof(void*)*3 + 1, v_wantsRebuild_2623_);
lean_ctor_set_uint8(v_reuseFailAlloc_2730_, sizeof(void*)*3 + 2, v_canceled_2624_);
v___x_2728_ = v_reuseFailAlloc_2730_;
goto v_reusejp_2727_;
}
v_reusejp_2727_:
{
lean_object* v___x_2729_; 
lean_ctor_set_uint8(v___x_2728_, sizeof(void*)*3, v___x_2631_);
v___x_2729_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2729_, 0, v___x_2725_);
lean_ctor_set(v___x_2729_, 1, v___x_2728_);
return v___x_2729_;
}
}
}
else
{
uint8_t v___x_2731_; 
lean_dec_ref(v_a_2594_);
lean_dec_ref(v_file_2593_);
lean_dec_ref(v_build_2592_);
v___x_2731_ = l_System_FilePath_pathExists(v_traceFile_2596_);
lean_dec_ref(v_traceFile_2596_);
if (v___x_2731_ == 0)
{
lean_dec_ref(v___x_2633_);
lean_del_object(v___x_2628_);
lean_dec_ref(v_depTrace_2595_);
v_log_2609_ = v_log_2621_;
v_action_2610_ = v___x_2631_;
v_wantsRebuild_2611_ = v_noBuild_2630_;
v_canceled_2612_ = v_canceled_2624_;
v_trace_2613_ = v_trace_2625_;
v_buildTime_2614_ = v_buildTime_2626_;
goto v___jp_2608_;
}
else
{
lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___y_2735_; uint8_t v___y_2736_; 
v___x_2732_ = lean_box(0);
v___x_2733_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__1));
v___x_2734_ = l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(v_depTrace_2595_, v___x_2732_, v___x_2733_);
{
struct lean_results_1 _res = l_Lake_BuildMetadata_writeFile(v___x_2633_, v___x_2734_);
v___y_2735_ = _res.v0;
v___y_2736_ = _res.v1;
}
if (v___y_2736_ == 0)
{
lean_dec(v___y_2735_);
lean_del_object(v___x_2628_);
v_log_2609_ = v_log_2621_;
v_action_2610_ = v___x_2631_;
v_wantsRebuild_2611_ = v_noBuild_2630_;
v_canceled_2612_ = v_canceled_2624_;
v_trace_2613_ = v_trace_2625_;
v_buildTime_2614_ = v_buildTime_2626_;
goto v___jp_2608_;
}
else
{
lean_object* v___x_2737_; uint8_t v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2743_; 
v___x_2737_ = lean_io_error_to_string(v___y_2735_);
v___x_2738_ = 3;
v___x_2739_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2739_, 0, v___x_2737_);
lean_ctor_set_uint8(v___x_2739_, sizeof(void*)*1, v___x_2738_);
v___x_2740_ = lean_array_get_size(v_log_2621_);
v___x_2741_ = lean_array_push(v_log_2621_, v___x_2739_);
if (v_isShared_2629_ == 0)
{
lean_ctor_set(v___x_2628_, 0, v___x_2741_);
v___x_2743_ = v___x_2628_;
goto v_reusejp_2742_;
}
else
{
lean_object* v_reuseFailAlloc_2745_; 
v_reuseFailAlloc_2745_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2745_, 0, v___x_2741_);
lean_ctor_set(v_reuseFailAlloc_2745_, 1, v_trace_2625_);
lean_ctor_set(v_reuseFailAlloc_2745_, 2, v_buildTime_2626_);
lean_ctor_set_uint8(v_reuseFailAlloc_2745_, sizeof(void*)*3 + 2, v_canceled_2624_);
v___x_2743_ = v_reuseFailAlloc_2745_;
goto v_reusejp_2742_;
}
v_reusejp_2742_:
{
lean_object* v___x_2744_; 
lean_ctor_set_uint8(v___x_2743_, sizeof(void*)*3, v___x_2631_);
lean_ctor_set_uint8(v___x_2743_, sizeof(void*)*3 + 1, v_noBuild_2630_);
v___x_2744_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2744_, 0, v___x_2740_);
lean_ctor_set(v___x_2744_, 1, v___x_2743_);
return v___x_2744_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00Lake_buildFileUnlessUpToDate_x27_spec__1___boxed(lean_object* v_build_2747_, lean_object* v_file_2748_, lean_object* v_a_2749_, lean_object* v_depTrace_2750_, lean_object* v_traceFile_2751_, lean_object* v_action_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_){
_start:
{
uint8_t v_action_boxed_2759_; lean_object* v_res_2760_; 
v_action_boxed_2759_ = lean_unbox(v_action_2752_);
v_res_2760_ = l_Lake_buildAction___at___00Lake_buildFileUnlessUpToDate_x27_spec__1(v_build_2747_, v_file_2748_, v_a_2749_, v_depTrace_2750_, v_traceFile_2751_, v_action_boxed_2759_, v_a_2753_, v_a_2754_, v_a_2755_, v_a_2756_, v_a_2757_);
lean_dec_ref(v_a_2756_);
lean_dec_ref(v_a_2755_);
lean_dec(v_a_2754_);
lean_dec(v_a_2753_);
return v_res_2760_;
}
}
LEAN_EXPORT uint8_t l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__1(lean_object* v_info_2761_, lean_object* v_self_2762_){
_start:
{
lean_object* v___x_2764_; 
v___x_2764_ = lean_io_metadata(v_info_2761_);
if (lean_ptr_tag(v___x_2764_) == 0)
{
lean_object* v_a_2765_; lean_object* v_modified_2766_; uint8_t v___x_2767_; 
v_a_2765_ = lean_ctor_get(v___x_2764_, 0);
lean_inc(v_a_2765_);
lean_dec_ref_known(v___x_2764_, 1);
v_modified_2766_ = lean_ctor_get(v_a_2765_, 1);
lean_inc_ref(v_modified_2766_);
lean_dec(v_a_2765_);
v___x_2767_ = l_IO_FS_instOrdSystemTime_ord(v_self_2762_, v_modified_2766_);
lean_dec_ref(v_modified_2766_);
if (v___x_2767_ == 0)
{
uint8_t v___x_2768_; 
v___x_2768_ = 1;
return v___x_2768_;
}
else
{
uint8_t v___x_2769_; 
v___x_2769_ = 0;
return v___x_2769_;
}
}
else
{
uint8_t v___x_2770_; 
lean_dec_ref_known(v___x_2764_, 1);
v___x_2770_ = 0;
return v___x_2770_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__1___boxed(lean_object* v_info_2771_, lean_object* v_self_2772_, lean_object* v_a_2773_){
_start:
{
uint8_t v_res_2774_; lean_object* v_r_2775_; 
v_res_2774_ = l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__1(v_info_2771_, v_self_2772_);
lean_dec_ref(v_self_2772_);
lean_dec_ref(v_info_2771_);
v_r_2775_ = lean_box(v_res_2774_);
return v_r_2775_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0_spec__2(lean_object* v_x_2776_, lean_object* v_x_2777_){
_start:
{
if (!lean_is_scalar(v_x_2776_))
{
if (!lean_is_scalar(v_x_2777_))
{
lean_object* v_val_2781_; lean_object* v_val_2782_; uint64_t v___x_2783_; uint64_t v___x_2784_; uint8_t v___x_2785_; 
v_val_2781_ = lean_ctor_get(v_x_2776_, 0);
v_val_2782_ = lean_ctor_get(v_x_2777_, 0);
v___x_2783_ = lean_unbox_uint64(v_val_2781_);
v___x_2784_ = lean_unbox_uint64(v_val_2782_);
v___x_2785_ = lean_uint64_dec_eq(v___x_2783_, v___x_2784_);
return v___x_2785_;
}
else
{
uint8_t v___x_2780_; 
v___x_2780_ = 0;
return v___x_2780_;
}
}
else
{
if (!lean_is_scalar(v_x_2777_))
{
uint8_t v___x_2779_; 
v___x_2779_ = 0;
return v___x_2779_;
}
else
{
uint8_t v___x_2778_; 
v___x_2778_ = 1;
return v___x_2778_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0_spec__2___boxed(lean_object* v_x_2786_, lean_object* v_x_2787_){
_start:
{
uint8_t v_res_2788_; lean_object* v_r_2789_; 
v_res_2788_ = l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0_spec__2(v_x_2786_, v_x_2787_);
lean_dec(v_x_2787_);
lean_dec(v_x_2786_);
v_r_2789_ = lean_box(v_res_2788_);
return v_r_2789_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0___redArg(lean_object* v_info_2790_, lean_object* v_depTrace_2791_, lean_object* v_depHash_2792_, lean_object* v_oldTrace_2793_, lean_object* v_a_2794_, lean_object* v_a_2795_){
_start:
{
uint64_t v_hash_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; uint8_t v___x_2800_; 
v_hash_2797_ = lean_ctor_get_uint64(v_depTrace_2791_, sizeof(void*)*3);
v___x_2798_ = lean_box_uint64(v_hash_2797_);
v___x_2799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2799_, 0, v___x_2798_);
v___x_2800_ = l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0_spec__2(v___x_2799_, v_depHash_2792_);
lean_dec_ref_known(v___x_2799_, 1);
if (v___x_2800_ == 0)
{
lean_object* v_toBuildConfig_2801_; uint8_t v_oldMode_2802_; 
v_toBuildConfig_2801_ = lean_ctor_get(v_a_2794_, 0);
v_oldMode_2802_ = lean_ctor_get_uint8(v_toBuildConfig_2801_, sizeof(void*)*6);
if (v_oldMode_2802_ == 0)
{
uint8_t v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; 
v___x_2803_ = 0;
v___x_2804_ = lean_box(v___x_2803_);
v___x_2805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2805_, 0, v___x_2804_);
lean_ctor_set(v___x_2805_, 1, v_a_2795_);
return v___x_2805_;
}
else
{
uint8_t v___x_2806_; 
v___x_2806_ = l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__1(v_info_2790_, v_oldTrace_2793_);
if (v___x_2806_ == 0)
{
uint8_t v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___x_2807_ = 0;
v___x_2808_ = lean_box(v___x_2807_);
v___x_2809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2809_, 0, v___x_2808_);
lean_ctor_set(v___x_2809_, 1, v_a_2795_);
return v___x_2809_;
}
else
{
uint8_t v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; 
v___x_2810_ = 1;
v___x_2811_ = lean_box(v___x_2810_);
v___x_2812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2812_, 0, v___x_2811_);
lean_ctor_set(v___x_2812_, 1, v_a_2795_);
return v___x_2812_;
}
}
}
else
{
uint8_t v___x_2813_; 
v___x_2813_ = l_System_FilePath_pathExists(v_info_2790_);
if (v___x_2813_ == 0)
{
uint8_t v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; 
v___x_2814_ = 0;
v___x_2815_ = lean_box(v___x_2814_);
v___x_2816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2816_, 0, v___x_2815_);
lean_ctor_set(v___x_2816_, 1, v_a_2795_);
return v___x_2816_;
}
else
{
uint8_t v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; 
v___x_2817_ = 2;
v___x_2818_ = lean_box(v___x_2817_);
v___x_2819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2819_, 0, v___x_2818_);
lean_ctor_set(v___x_2819_, 1, v_a_2795_);
return v___x_2819_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0___redArg___boxed(lean_object* v_info_2820_, lean_object* v_depTrace_2821_, lean_object* v_depHash_2822_, lean_object* v_oldTrace_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_){
_start:
{
lean_object* v_res_2827_; 
v_res_2827_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0___redArg(v_info_2820_, v_depTrace_2821_, v_depHash_2822_, v_oldTrace_2823_, v_a_2824_, v_a_2825_);
lean_dec_ref(v_a_2824_);
lean_dec_ref(v_oldTrace_2823_);
lean_dec(v_depHash_2822_);
lean_dec_ref(v_depTrace_2821_);
lean_dec_ref(v_info_2820_);
return v_res_2827_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0(lean_object* v_a_2828_, lean_object* v_info_2829_, lean_object* v_depTrace_2830_, lean_object* v_savedTrace_2831_, lean_object* v_oldTrace_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_, lean_object* v_a_2835_, lean_object* v_a_2836_, lean_object* v_a_2837_){
_start:
{
if (lean_obj_tag(v_savedTrace_2831_) == 2)
{
lean_object* v_data_2839_; lean_object* v___x_2841_; uint8_t v_isShared_2842_; uint8_t v_isSharedCheck_2890_; 
v_data_2839_ = lean_ctor_get(v_savedTrace_2831_, 0);
v_isSharedCheck_2890_ = !lean_is_exclusive(v_savedTrace_2831_);
if (v_isSharedCheck_2890_ == 0)
{
v___x_2841_ = v_savedTrace_2831_;
v_isShared_2842_ = v_isSharedCheck_2890_;
goto v_resetjp_2840_;
}
else
{
lean_inc(v_data_2839_);
lean_dec(v_savedTrace_2831_);
v___x_2841_ = lean_box(0);
v_isShared_2842_ = v_isSharedCheck_2890_;
goto v_resetjp_2840_;
}
v_resetjp_2840_:
{
uint64_t v_depHash_2843_; lean_object* v_log_2844_; lean_object* v___x_2845_; lean_object* v___x_2847_; 
v_depHash_2843_ = lean_ctor_get_uint64(v_data_2839_, sizeof(void*)*3);
v_log_2844_ = lean_ctor_get(v_data_2839_, 2);
lean_inc_ref(v_log_2844_);
lean_dec_ref(v_data_2839_);
v___x_2845_ = lean_box_uint64(v_depHash_2843_);
if (v_isShared_2842_ == 0)
{
lean_ctor_set_tag(v___x_2841_, 1);
lean_ctor_set(v___x_2841_, 0, v___x_2845_);
v___x_2847_ = v___x_2841_;
goto v_reusejp_2846_;
}
else
{
lean_object* v_reuseFailAlloc_2889_; 
v_reuseFailAlloc_2889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2889_, 0, v___x_2845_);
v___x_2847_ = v_reuseFailAlloc_2889_;
goto v_reusejp_2846_;
}
v_reusejp_2846_:
{
lean_object* v___x_2848_; lean_object* v_a_2849_; lean_object* v_a_2850_; lean_object* v___x_2852_; uint8_t v_isShared_2853_; uint8_t v_isSharedCheck_2888_; 
v___x_2848_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0___redArg(v_info_2829_, v_depTrace_2830_, v___x_2847_, v_oldTrace_2832_, v_a_2836_, v_a_2837_);
lean_dec_ref(v___x_2847_);
v_a_2849_ = lean_ctor_get(v___x_2848_, 0);
v_a_2850_ = lean_ctor_get(v___x_2848_, 1);
v_isSharedCheck_2888_ = !lean_is_exclusive(v___x_2848_);
if (v_isSharedCheck_2888_ == 0)
{
v___x_2852_ = v___x_2848_;
v_isShared_2853_ = v_isSharedCheck_2888_;
goto v_resetjp_2851_;
}
else
{
lean_inc(v_a_2850_);
lean_inc(v_a_2849_);
lean_dec(v___x_2848_);
v___x_2852_ = lean_box(0);
v_isShared_2853_ = v_isSharedCheck_2888_;
goto v_resetjp_2851_;
}
v_resetjp_2851_:
{
lean_object* v___y_2855_; lean_object* v___x_2859_; lean_object* v___x_2860_; uint8_t v___x_2861_; 
v___x_2859_ = lean_obj_tag_nat(v_a_2849_);
v___x_2860_ = lean_unsigned_to_nat(0u);
v___x_2861_ = lean_nat_dec_eq(v___x_2859_, v___x_2860_);
if (v___x_2861_ == 0)
{
lean_object* v_log_2862_; uint8_t v_action_2863_; uint8_t v_wantsRebuild_2864_; uint8_t v_canceled_2865_; lean_object* v_trace_2866_; lean_object* v_buildTime_2867_; lean_object* v___x_2869_; uint8_t v_isShared_2870_; uint8_t v_isSharedCheck_2887_; 
v_log_2862_ = lean_ctor_get(v_a_2850_, 0);
v_action_2863_ = lean_ctor_get_uint8(v_a_2850_, sizeof(void*)*3);
v_wantsRebuild_2864_ = lean_ctor_get_uint8(v_a_2850_, sizeof(void*)*3 + 1);
v_canceled_2865_ = lean_ctor_get_uint8(v_a_2850_, sizeof(void*)*3 + 2);
v_trace_2866_ = lean_ctor_get(v_a_2850_, 1);
v_buildTime_2867_ = lean_ctor_get(v_a_2850_, 2);
v_isSharedCheck_2887_ = !lean_is_exclusive(v_a_2850_);
if (v_isSharedCheck_2887_ == 0)
{
v___x_2869_ = v_a_2850_;
v_isShared_2870_ = v_isSharedCheck_2887_;
goto v_resetjp_2868_;
}
else
{
lean_inc(v_buildTime_2867_);
lean_inc(v_trace_2866_);
lean_inc(v_log_2862_);
lean_dec(v_a_2850_);
v___x_2869_ = lean_box(0);
v_isShared_2870_ = v_isSharedCheck_2887_;
goto v_resetjp_2868_;
}
v_resetjp_2868_:
{
uint8_t v___x_2871_; uint8_t v___x_2872_; lean_object* v___x_2874_; 
v___x_2871_ = 2;
v___x_2872_ = l_Lake_JobAction_merge(v_action_2863_, v___x_2871_);
if (v_isShared_2870_ == 0)
{
v___x_2874_ = v___x_2869_;
goto v_reusejp_2873_;
}
else
{
lean_object* v_reuseFailAlloc_2886_; 
v_reuseFailAlloc_2886_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2886_, 0, v_log_2862_);
lean_ctor_set(v_reuseFailAlloc_2886_, 1, v_trace_2866_);
lean_ctor_set(v_reuseFailAlloc_2886_, 2, v_buildTime_2867_);
lean_ctor_set_uint8(v_reuseFailAlloc_2886_, sizeof(void*)*3 + 1, v_wantsRebuild_2864_);
lean_ctor_set_uint8(v_reuseFailAlloc_2886_, sizeof(void*)*3 + 2, v_canceled_2865_);
v___x_2874_ = v_reuseFailAlloc_2886_;
goto v_reusejp_2873_;
}
v_reusejp_2873_:
{
lean_object* v___x_2875_; 
lean_ctor_set_uint8(v___x_2874_, sizeof(void*)*3, v___x_2872_);
v___x_2875_ = l___private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay(v_log_2844_, v_a_2828_, v_a_2833_, v_a_2834_, v_a_2835_, v_a_2836_, v___x_2874_);
lean_dec_ref(v_log_2844_);
if (lean_ptr_tag(v___x_2875_) == 0)
{
lean_object* v_a_2876_; 
v_a_2876_ = lean_ctor_get(v___x_2875_, 1);
lean_inc(v_a_2876_);
lean_dec_ref_known(v___x_2875_, 2);
v___y_2855_ = v_a_2876_;
goto v___jp_2854_;
}
else
{
lean_object* v_a_2877_; lean_object* v_a_2878_; lean_object* v___x_2880_; uint8_t v_isShared_2881_; uint8_t v_isSharedCheck_2885_; 
lean_del_object(v___x_2852_);
lean_dec(v_a_2849_);
v_a_2877_ = lean_ctor_get(v___x_2875_, 0);
v_a_2878_ = lean_ctor_get(v___x_2875_, 1);
v_isSharedCheck_2885_ = !lean_is_exclusive(v___x_2875_);
if (v_isSharedCheck_2885_ == 0)
{
v___x_2880_ = v___x_2875_;
v_isShared_2881_ = v_isSharedCheck_2885_;
goto v_resetjp_2879_;
}
else
{
lean_inc(v_a_2878_);
lean_inc(v_a_2877_);
lean_dec(v___x_2875_);
v___x_2880_ = lean_box(0);
v_isShared_2881_ = v_isSharedCheck_2885_;
goto v_resetjp_2879_;
}
v_resetjp_2879_:
{
lean_object* v___x_2883_; 
if (v_isShared_2881_ == 0)
{
v___x_2883_ = v___x_2880_;
goto v_reusejp_2882_;
}
else
{
lean_object* v_reuseFailAlloc_2884_; 
v_reuseFailAlloc_2884_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2884_, 0, v_a_2877_);
lean_ctor_set(v_reuseFailAlloc_2884_, 1, v_a_2878_);
v___x_2883_ = v_reuseFailAlloc_2884_;
goto v_reusejp_2882_;
}
v_reusejp_2882_:
{
return v___x_2883_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_log_2844_);
v___y_2855_ = v_a_2850_;
goto v___jp_2854_;
}
v___jp_2854_:
{
lean_object* v___x_2857_; 
if (v_isShared_2853_ == 0)
{
lean_ctor_set(v___x_2852_, 1, v___y_2855_);
v___x_2857_ = v___x_2852_;
goto v_reusejp_2856_;
}
else
{
lean_object* v_reuseFailAlloc_2858_; 
v_reuseFailAlloc_2858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2858_, 0, v_a_2849_);
lean_ctor_set(v_reuseFailAlloc_2858_, 1, v___y_2855_);
v___x_2857_ = v_reuseFailAlloc_2858_;
goto v_reusejp_2856_;
}
v_reusejp_2856_:
{
return v___x_2857_;
}
}
}
}
}
}
else
{
lean_object* v_toBuildConfig_2891_; uint8_t v_oldMode_2892_; 
lean_dec(v_savedTrace_2831_);
v_toBuildConfig_2891_ = lean_ctor_get(v_a_2836_, 0);
v_oldMode_2892_ = lean_ctor_get_uint8(v_toBuildConfig_2891_, sizeof(void*)*6);
if (v_oldMode_2892_ == 0)
{
uint8_t v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; 
v___x_2893_ = 0;
v___x_2894_ = lean_box(v___x_2893_);
v___x_2895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2895_, 0, v___x_2894_);
lean_ctor_set(v___x_2895_, 1, v_a_2837_);
return v___x_2895_;
}
else
{
uint8_t v___x_2896_; 
v___x_2896_ = l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__1(v_info_2829_, v_oldTrace_2832_);
if (v___x_2896_ == 0)
{
uint8_t v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; 
v___x_2897_ = 0;
v___x_2898_ = lean_box(v___x_2897_);
v___x_2899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2899_, 0, v___x_2898_);
lean_ctor_set(v___x_2899_, 1, v_a_2837_);
return v___x_2899_;
}
else
{
uint8_t v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; 
v___x_2900_ = 1;
v___x_2901_ = lean_box(v___x_2900_);
v___x_2902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2902_, 0, v___x_2901_);
lean_ctor_set(v___x_2902_, 1, v_a_2837_);
return v___x_2902_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0___boxed(lean_object* v_a_2903_, lean_object* v_info_2904_, lean_object* v_depTrace_2905_, lean_object* v_savedTrace_2906_, lean_object* v_oldTrace_2907_, lean_object* v_a_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_, lean_object* v_a_2911_, lean_object* v_a_2912_, lean_object* v_a_2913_){
_start:
{
lean_object* v_res_2914_; 
v_res_2914_ = l_Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0(v_a_2903_, v_info_2904_, v_depTrace_2905_, v_savedTrace_2906_, v_oldTrace_2907_, v_a_2908_, v_a_2909_, v_a_2910_, v_a_2911_, v_a_2912_);
lean_dec_ref(v_a_2911_);
lean_dec_ref(v_a_2910_);
lean_dec(v_a_2909_);
lean_dec(v_a_2908_);
lean_dec_ref(v_oldTrace_2907_);
lean_dec_ref(v_depTrace_2905_);
lean_dec_ref(v_info_2904_);
lean_dec_ref(v_a_2903_);
return v_res_2914_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildFileUnlessUpToDate_x27(lean_object* v_file_2916_, lean_object* v_build_2917_, uint8_t v_text_2918_, lean_object* v_a_2919_, lean_object* v_a_2920_, lean_object* v_a_2921_, lean_object* v_a_2922_, lean_object* v_a_2923_, lean_object* v_a_2924_){
_start:
{
lean_object* v_a_2927_; lean_object* v_a_2962_; lean_object* v_a_2963_; lean_object* v_trace_2965_; lean_object* v_log_2966_; uint8_t v_action_2967_; uint8_t v_wantsRebuild_2968_; uint8_t v_canceled_2969_; lean_object* v_buildTime_2970_; lean_object* v___x_2972_; uint8_t v_isShared_2973_; uint8_t v_isSharedCheck_3001_; 
v_trace_2965_ = lean_ctor_get(v_a_2924_, 1);
v_log_2966_ = lean_ctor_get(v_a_2924_, 0);
v_action_2967_ = lean_ctor_get_uint8(v_a_2924_, sizeof(void*)*3);
v_wantsRebuild_2968_ = lean_ctor_get_uint8(v_a_2924_, sizeof(void*)*3 + 1);
v_canceled_2969_ = lean_ctor_get_uint8(v_a_2924_, sizeof(void*)*3 + 2);
v_buildTime_2970_ = lean_ctor_get(v_a_2924_, 2);
v_isSharedCheck_3001_ = !lean_is_exclusive(v_a_2924_);
if (v_isSharedCheck_3001_ == 0)
{
v___x_2972_ = v_a_2924_;
v_isShared_2973_ = v_isSharedCheck_3001_;
goto v_resetjp_2971_;
}
else
{
lean_inc(v_buildTime_2970_);
lean_inc(v_trace_2965_);
lean_inc(v_log_2966_);
lean_dec(v_a_2924_);
v___x_2972_ = lean_box(0);
v_isShared_2973_ = v_isSharedCheck_3001_;
goto v_resetjp_2971_;
}
v___jp_2926_:
{
lean_object* v___x_2928_; 
v___x_2928_ = l_Lake_fetchFileTrace___redArg(v_file_2916_, v_text_2918_, v_a_2923_, v_a_2927_);
if (lean_ptr_tag(v___x_2928_) == 0)
{
lean_object* v_a_2929_; lean_object* v_a_2930_; lean_object* v___x_2932_; uint8_t v_isShared_2933_; uint8_t v_isSharedCheck_2951_; 
v_a_2929_ = lean_ctor_get(v___x_2928_, 1);
v_a_2930_ = lean_ctor_get(v___x_2928_, 0);
v_isSharedCheck_2951_ = !lean_is_exclusive(v___x_2928_);
if (v_isSharedCheck_2951_ == 0)
{
v___x_2932_ = v___x_2928_;
v_isShared_2933_ = v_isSharedCheck_2951_;
goto v_resetjp_2931_;
}
else
{
lean_inc(v_a_2929_);
lean_inc(v_a_2930_);
lean_dec(v___x_2928_);
v___x_2932_ = lean_box(0);
v_isShared_2933_ = v_isSharedCheck_2951_;
goto v_resetjp_2931_;
}
v_resetjp_2931_:
{
lean_object* v_log_2934_; uint8_t v_action_2935_; uint8_t v_wantsRebuild_2936_; uint8_t v_canceled_2937_; lean_object* v_buildTime_2938_; lean_object* v___x_2940_; uint8_t v_isShared_2941_; uint8_t v_isSharedCheck_2949_; 
v_log_2934_ = lean_ctor_get(v_a_2929_, 0);
v_action_2935_ = lean_ctor_get_uint8(v_a_2929_, sizeof(void*)*3);
v_wantsRebuild_2936_ = lean_ctor_get_uint8(v_a_2929_, sizeof(void*)*3 + 1);
v_canceled_2937_ = lean_ctor_get_uint8(v_a_2929_, sizeof(void*)*3 + 2);
v_buildTime_2938_ = lean_ctor_get(v_a_2929_, 2);
v_isSharedCheck_2949_ = !lean_is_exclusive(v_a_2929_);
if (v_isSharedCheck_2949_ == 0)
{
lean_object* v_unused_2950_; 
v_unused_2950_ = lean_ctor_get(v_a_2929_, 1);
lean_dec(v_unused_2950_);
v___x_2940_ = v_a_2929_;
v_isShared_2941_ = v_isSharedCheck_2949_;
goto v_resetjp_2939_;
}
else
{
lean_inc(v_buildTime_2938_);
lean_inc(v_log_2934_);
lean_dec(v_a_2929_);
v___x_2940_ = lean_box(0);
v_isShared_2941_ = v_isSharedCheck_2949_;
goto v_resetjp_2939_;
}
v_resetjp_2939_:
{
lean_object* v___x_2942_; lean_object* v___x_2944_; 
v___x_2942_ = lean_box(0);
if (v_isShared_2941_ == 0)
{
lean_ctor_set(v___x_2940_, 1, v_a_2930_);
v___x_2944_ = v___x_2940_;
goto v_reusejp_2943_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v_log_2934_);
lean_ctor_set(v_reuseFailAlloc_2948_, 1, v_a_2930_);
lean_ctor_set(v_reuseFailAlloc_2948_, 2, v_buildTime_2938_);
lean_ctor_set_uint8(v_reuseFailAlloc_2948_, sizeof(void*)*3, v_action_2935_);
lean_ctor_set_uint8(v_reuseFailAlloc_2948_, sizeof(void*)*3 + 1, v_wantsRebuild_2936_);
lean_ctor_set_uint8(v_reuseFailAlloc_2948_, sizeof(void*)*3 + 2, v_canceled_2937_);
v___x_2944_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2943_;
}
v_reusejp_2943_:
{
lean_object* v___x_2946_; 
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 1, v___x_2944_);
lean_ctor_set(v___x_2932_, 0, v___x_2942_);
v___x_2946_ = v___x_2932_;
goto v_reusejp_2945_;
}
else
{
lean_object* v_reuseFailAlloc_2947_; 
v_reuseFailAlloc_2947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2947_, 0, v___x_2942_);
lean_ctor_set(v_reuseFailAlloc_2947_, 1, v___x_2944_);
v___x_2946_ = v_reuseFailAlloc_2947_;
goto v_reusejp_2945_;
}
v_reusejp_2945_:
{
return v___x_2946_;
}
}
}
}
}
else
{
lean_object* v_a_2952_; lean_object* v_a_2953_; lean_object* v___x_2955_; uint8_t v_isShared_2956_; uint8_t v_isSharedCheck_2960_; 
v_a_2952_ = lean_ctor_get(v___x_2928_, 0);
v_a_2953_ = lean_ctor_get(v___x_2928_, 1);
v_isSharedCheck_2960_ = !lean_is_exclusive(v___x_2928_);
if (v_isSharedCheck_2960_ == 0)
{
v___x_2955_ = v___x_2928_;
v_isShared_2956_ = v_isSharedCheck_2960_;
goto v_resetjp_2954_;
}
else
{
lean_inc(v_a_2953_);
lean_inc(v_a_2952_);
lean_dec(v___x_2928_);
v___x_2955_ = lean_box(0);
v_isShared_2956_ = v_isSharedCheck_2960_;
goto v_resetjp_2954_;
}
v_resetjp_2954_:
{
lean_object* v___x_2958_; 
if (v_isShared_2956_ == 0)
{
v___x_2958_ = v___x_2955_;
goto v_reusejp_2957_;
}
else
{
lean_object* v_reuseFailAlloc_2959_; 
v_reuseFailAlloc_2959_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2959_, 0, v_a_2952_);
lean_ctor_set(v_reuseFailAlloc_2959_, 1, v_a_2953_);
v___x_2958_ = v_reuseFailAlloc_2959_;
goto v_reusejp_2957_;
}
v_reusejp_2957_:
{
return v___x_2958_;
}
}
}
}
v___jp_2961_:
{
lean_object* v___x_2964_; 
v___x_2964_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2964_, 0, v_a_2962_);
lean_ctor_set(v___x_2964_, 1, v_a_2963_);
return v___x_2964_;
}
v_resetjp_2971_:
{
lean_object* v_mtime_2974_; lean_object* v___x_2975_; lean_object* v_traceFile_2976_; uint8_t v___x_2977_; lean_object* v___x_2978_; 
v_mtime_2974_ = lean_ctor_get(v_trace_2965_, 2);
v___x_2975_ = ((lean_object*)(l_Lake_buildFileUnlessUpToDate_x27___closed__0));
lean_inc_ref(v_file_2916_);
v_traceFile_2976_ = lean_string_append(v_file_2916_, v___x_2975_);
v___x_2977_ = 5;
lean_inc_ref(v_traceFile_2976_);
v___x_2978_ = l_Lake_readTraceFile(v_traceFile_2976_, v_log_2966_);
if (lean_ptr_tag(v___x_2978_) == 0)
{
lean_object* v_a_2979_; lean_object* v_a_2980_; lean_object* v___x_2982_; 
v_a_2979_ = lean_ctor_get(v___x_2978_, 0);
lean_inc(v_a_2979_);
v_a_2980_ = lean_ctor_get(v___x_2978_, 1);
lean_inc(v_a_2980_);
lean_dec_ref_known(v___x_2978_, 2);
lean_inc_ref(v_trace_2965_);
if (v_isShared_2973_ == 0)
{
lean_ctor_set(v___x_2972_, 0, v_a_2980_);
v___x_2982_ = v___x_2972_;
goto v_reusejp_2981_;
}
else
{
lean_object* v_reuseFailAlloc_2995_; 
v_reuseFailAlloc_2995_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2995_, 0, v_a_2980_);
lean_ctor_set(v_reuseFailAlloc_2995_, 1, v_trace_2965_);
lean_ctor_set(v_reuseFailAlloc_2995_, 2, v_buildTime_2970_);
lean_ctor_set_uint8(v_reuseFailAlloc_2995_, sizeof(void*)*3, v_action_2967_);
lean_ctor_set_uint8(v_reuseFailAlloc_2995_, sizeof(void*)*3 + 1, v_wantsRebuild_2968_);
lean_ctor_set_uint8(v_reuseFailAlloc_2995_, sizeof(void*)*3 + 2, v_canceled_2969_);
v___x_2982_ = v_reuseFailAlloc_2995_;
goto v_reusejp_2981_;
}
v_reusejp_2981_:
{
lean_object* v___x_2983_; 
v___x_2983_ = l_Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0(v_a_2919_, v_file_2916_, v_trace_2965_, v_a_2979_, v_mtime_2974_, v_a_2920_, v_a_2921_, v_a_2922_, v_a_2923_, v___x_2982_);
if (lean_ptr_tag(v___x_2983_) == 0)
{
lean_object* v_a_2984_; lean_object* v_a_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; uint8_t v___x_2988_; 
v_a_2984_ = lean_ctor_get(v___x_2983_, 0);
lean_inc(v_a_2984_);
v_a_2985_ = lean_ctor_get(v___x_2983_, 1);
lean_inc(v_a_2985_);
lean_dec_ref_known(v___x_2983_, 2);
v___x_2986_ = lean_obj_tag_nat(v_a_2984_);
lean_dec(v_a_2984_);
v___x_2987_ = lean_unsigned_to_nat(0u);
v___x_2988_ = lean_nat_dec_eq(v___x_2986_, v___x_2987_);
if (v___x_2988_ == 0)
{
lean_dec_ref(v_traceFile_2976_);
lean_dec_ref(v_trace_2965_);
lean_dec_ref(v_a_2919_);
lean_dec_ref(v_build_2917_);
v_a_2927_ = v_a_2985_;
goto v___jp_2926_;
}
else
{
lean_object* v___x_2989_; 
lean_inc_ref(v_file_2916_);
v___x_2989_ = l_Lake_buildAction___at___00Lake_buildFileUnlessUpToDate_x27_spec__1(v_build_2917_, v_file_2916_, v_a_2919_, v_trace_2965_, v_traceFile_2976_, v___x_2977_, v_a_2920_, v_a_2921_, v_a_2922_, v_a_2923_, v_a_2985_);
if (lean_ptr_tag(v___x_2989_) == 0)
{
lean_object* v_a_2990_; 
v_a_2990_ = lean_ctor_get(v___x_2989_, 1);
lean_inc(v_a_2990_);
lean_dec_ref_known(v___x_2989_, 2);
v_a_2927_ = v_a_2990_;
goto v___jp_2926_;
}
else
{
lean_object* v_a_2991_; lean_object* v_a_2992_; 
lean_dec_ref(v_file_2916_);
v_a_2991_ = lean_ctor_get(v___x_2989_, 0);
lean_inc(v_a_2991_);
v_a_2992_ = lean_ctor_get(v___x_2989_, 1);
lean_inc(v_a_2992_);
lean_dec_ref_known(v___x_2989_, 2);
v_a_2962_ = v_a_2991_;
v_a_2963_ = v_a_2992_;
goto v___jp_2961_;
}
}
}
else
{
lean_object* v_a_2993_; lean_object* v_a_2994_; 
lean_dec_ref(v_traceFile_2976_);
lean_dec_ref(v_trace_2965_);
lean_dec_ref(v_a_2919_);
lean_dec_ref(v_build_2917_);
lean_dec_ref(v_file_2916_);
v_a_2993_ = lean_ctor_get(v___x_2983_, 0);
lean_inc(v_a_2993_);
v_a_2994_ = lean_ctor_get(v___x_2983_, 1);
lean_inc(v_a_2994_);
lean_dec_ref_known(v___x_2983_, 2);
v_a_2962_ = v_a_2993_;
v_a_2963_ = v_a_2994_;
goto v___jp_2961_;
}
}
}
else
{
lean_object* v_a_2996_; lean_object* v_a_2997_; lean_object* v___x_2999_; 
lean_dec_ref(v_traceFile_2976_);
lean_dec_ref(v_a_2919_);
lean_dec_ref(v_build_2917_);
lean_dec_ref(v_file_2916_);
v_a_2996_ = lean_ctor_get(v___x_2978_, 0);
lean_inc(v_a_2996_);
v_a_2997_ = lean_ctor_get(v___x_2978_, 1);
lean_inc(v_a_2997_);
lean_dec_ref_known(v___x_2978_, 2);
if (v_isShared_2973_ == 0)
{
lean_ctor_set(v___x_2972_, 0, v_a_2997_);
v___x_2999_ = v___x_2972_;
goto v_reusejp_2998_;
}
else
{
lean_object* v_reuseFailAlloc_3000_; 
v_reuseFailAlloc_3000_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3000_, 0, v_a_2997_);
lean_ctor_set(v_reuseFailAlloc_3000_, 1, v_trace_2965_);
lean_ctor_set(v_reuseFailAlloc_3000_, 2, v_buildTime_2970_);
lean_ctor_set_uint8(v_reuseFailAlloc_3000_, sizeof(void*)*3, v_action_2967_);
lean_ctor_set_uint8(v_reuseFailAlloc_3000_, sizeof(void*)*3 + 1, v_wantsRebuild_2968_);
lean_ctor_set_uint8(v_reuseFailAlloc_3000_, sizeof(void*)*3 + 2, v_canceled_2969_);
v___x_2999_ = v_reuseFailAlloc_3000_;
goto v_reusejp_2998_;
}
v_reusejp_2998_:
{
v_a_2962_ = v_a_2996_;
v_a_2963_ = v___x_2999_;
goto v___jp_2961_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildFileUnlessUpToDate_x27___boxed(lean_object* v_file_3002_, lean_object* v_build_3003_, lean_object* v_text_3004_, lean_object* v_a_3005_, lean_object* v_a_3006_, lean_object* v_a_3007_, lean_object* v_a_3008_, lean_object* v_a_3009_, lean_object* v_a_3010_, lean_object* v_a_3011_){
_start:
{
uint8_t v_text_boxed_3012_; lean_object* v_res_3013_; 
v_text_boxed_3012_ = lean_unbox(v_text_3004_);
v_res_3013_ = l_Lake_buildFileUnlessUpToDate_x27(v_file_3002_, v_build_3003_, v_text_boxed_3012_, v_a_3005_, v_a_3006_, v_a_3007_, v_a_3008_, v_a_3009_, v_a_3010_);
lean_dec_ref(v_a_3009_);
lean_dec_ref(v_a_3008_);
lean_dec(v_a_3007_);
lean_dec(v_a_3006_);
return v_res_3013_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0(lean_object* v_a_3014_, lean_object* v_info_3015_, lean_object* v_depTrace_3016_, lean_object* v_depHash_3017_, lean_object* v_oldTrace_3018_, lean_object* v_a_3019_, lean_object* v_a_3020_, lean_object* v_a_3021_, lean_object* v_a_3022_, lean_object* v_a_3023_){
_start:
{
lean_object* v___x_3025_; 
v___x_3025_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0___redArg(v_info_3015_, v_depTrace_3016_, v_depHash_3017_, v_oldTrace_3018_, v_a_3022_, v_a_3023_);
return v___x_3025_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0___boxed(lean_object* v_a_3026_, lean_object* v_info_3027_, lean_object* v_depTrace_3028_, lean_object* v_depHash_3029_, lean_object* v_oldTrace_3030_, lean_object* v_a_3031_, lean_object* v_a_3032_, lean_object* v_a_3033_, lean_object* v_a_3034_, lean_object* v_a_3035_, lean_object* v_a_3036_){
_start:
{
lean_object* v_res_3037_; 
v_res_3037_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0_spec__0(v_a_3026_, v_info_3027_, v_depTrace_3028_, v_depHash_3029_, v_oldTrace_3030_, v_a_3031_, v_a_3032_, v_a_3033_, v_a_3034_, v_a_3035_);
lean_dec_ref(v_a_3034_);
lean_dec_ref(v_a_3033_);
lean_dec(v_a_3032_);
lean_dec(v_a_3031_);
lean_dec_ref(v_oldTrace_3030_);
lean_dec(v_depHash_3029_);
lean_dec_ref(v_depTrace_3028_);
lean_dec_ref(v_info_3027_);
lean_dec_ref(v_a_3026_);
return v_res_3037_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Cache_saveArtifact___lam__0(lean_object* v___x_3038_, lean_object* v___x_3039_, lean_object* v_file_3040_, uint64_t v___x_3041_, lean_object* v___x_3042_, uint8_t v_useLocalFile_3043_, lean_object* v_____r_3044_){
_start:
{
lean_object* v___y_3046_; uint8_t v___y_3047_; 
{
struct lean_results_1 _res = l_IO_setAccessRights(v___x_3038_, v___x_3039_);
v___y_3046_ = _res.v0;
v___y_3047_ = _res.v1;
}
if (v___y_3047_ == 0)
{
lean_object* v___y_3048_; uint8_t v___y_3049_; 
lean_dec(v___y_3046_);
lean_inc_ref(v_file_3040_);
{
struct lean_results_1 _res = l_Lake_writeFileHash(v_file_3040_, v___x_3041_);
v___y_3048_ = _res.v0;
v___y_3049_ = _res.v1;
}
if (v___y_3049_ == 0)
{
lean_object* v___x_3050_; 
lean_dec(v___y_3048_);
v___x_3050_ = lean_io_metadata(v___x_3038_);
if (lean_ptr_tag(v___x_3050_) == 0)
{
lean_object* v_a_3051_; lean_object* v___x_3053_; uint8_t v_isShared_3054_; uint8_t v_isSharedCheck_3063_; 
v_a_3051_ = lean_ctor_get(v___x_3050_, 0);
v_isSharedCheck_3063_ = !lean_is_exclusive(v___x_3050_);
if (v_isSharedCheck_3063_ == 0)
{
v___x_3053_ = v___x_3050_;
v_isShared_3054_ = v_isSharedCheck_3063_;
goto v_resetjp_3052_;
}
else
{
lean_inc(v_a_3051_);
lean_dec(v___x_3050_);
v___x_3053_ = lean_box(0);
v_isShared_3054_ = v_isSharedCheck_3063_;
goto v_resetjp_3052_;
}
v_resetjp_3052_:
{
lean_object* v_modified_3055_; lean_object* v___y_3057_; 
v_modified_3055_ = lean_ctor_get(v_a_3051_, 1);
lean_inc_ref(v_modified_3055_);
lean_dec(v_a_3051_);
if (v_useLocalFile_3043_ == 0)
{
v___y_3057_ = v___x_3038_;
goto v___jp_3056_;
}
else
{
lean_dec_ref(v___x_3038_);
lean_inc_ref(v_file_3040_);
v___y_3057_ = v_file_3040_;
goto v___jp_3056_;
}
v___jp_3056_:
{
lean_object* v___x_3058_; lean_object* v___x_3060_; 
v___x_3058_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3058_, 0, v___x_3042_);
lean_ctor_set(v___x_3058_, 1, v___y_3057_);
lean_ctor_set(v___x_3058_, 2, v_file_3040_);
lean_ctor_set(v___x_3058_, 3, v_modified_3055_);
if (v_isShared_3054_ == 0)
{
lean_ctor_set(v___x_3053_, 0, v___x_3058_);
v___x_3060_ = v___x_3053_;
goto v_reusejp_3059_;
}
else
{
lean_object* v_reuseFailAlloc_3062_; 
v_reuseFailAlloc_3062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3062_, 0, v___x_3058_);
v___x_3060_ = v_reuseFailAlloc_3062_;
goto v_reusejp_3059_;
}
v_reusejp_3059_:
{
uint8_t v_tag_3061_; 
v_tag_3061_ = 0;
struct lean_results_1 _res = {v___x_3060_, v_tag_3061_};
return _res;
}
}
}
}
else
{
lean_object* v_a_3064_; uint8_t v_tag_3065_; 
lean_dec_ref(v___x_3042_);
lean_dec_ref(v_file_3040_);
lean_dec_ref(v___x_3038_);
v_a_3064_ = lean_ctor_get(v___x_3050_, 0);
lean_inc(v_a_3064_);
lean_dec_ref_known(v___x_3050_, 1);
v_tag_3065_ = 1;
struct lean_results_1 _res = {v_a_3064_, v_tag_3065_};
return _res;
}
}
else
{
uint8_t v_tag_3066_; 
lean_dec_ref(v___x_3042_);
lean_dec_ref(v_file_3040_);
lean_dec_ref(v___x_3038_);
v_tag_3066_ = 1;
struct lean_results_1 _res = {v___y_3048_, v_tag_3066_};
return _res;
}
}
else
{
uint8_t v_tag_3067_; 
lean_dec_ref(v___x_3042_);
lean_dec_ref(v_file_3040_);
lean_dec_ref(v___x_3038_);
v_tag_3067_ = 1;
struct lean_results_1 _res = {v___y_3046_, v_tag_3067_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Cache_saveArtifact___lam__0___boxed(lean_object* v___x_3068_, lean_object* v___x_3069_, lean_object* v_file_3070_, lean_object* v___x_3071_, lean_object* v___x_3072_, lean_object* v_useLocalFile_3073_, lean_object* v_____r_3074_, lean_object* v___y_3075_){
_start:
{
uint64_t v___x_1990__boxed_3076_; uint8_t v_useLocalFile_boxed_3077_; lean_object* v_res_3078_; 
v___x_1990__boxed_3076_ = lean_unbox_uint64(v___x_3071_);
lean_dec_ref(v___x_3071_);
v_useLocalFile_boxed_3077_ = lean_unbox(v_useLocalFile_3073_);
{
struct lean_results_1 _res = l_Lake_Cache_saveArtifact___lam__0(v___x_3068_, v___x_3069_, v_file_3070_, v___x_1990__boxed_3076_, v___x_3072_, v_useLocalFile_boxed_3077_, v_____r_3074_);
v_res_3078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3078_, 0, _res.v0);
}
lean_dec_ref(v___x_3069_);
return v_res_3078_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Cache_saveArtifact(lean_object* v_cache_3086_, lean_object* v_file_3087_, lean_object* v_ext_3088_, uint8_t v_text_3089_, uint8_t v_exe_3090_, uint8_t v_useLocalFile_3091_){
_start:
{
lean_object* v_a_3094_; lean_object* v___y_3101_; uint8_t v___x_3106_; 
v___x_3106_ = 1;
if (v_text_3089_ == 0)
{
lean_object* v___y_3107_; uint8_t v___y_3108_; 
{
struct lean_results_1 _res = l_IO_FS_readBinFile(v_file_3087_);
v___y_3107_ = _res.v0;
v___y_3108_ = _res.v1;
}
if (v___y_3108_ == 0)
{
uint64_t v___x_3109_; uint64_t v___x_3110_; uint64_t v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___y_3116_; lean_object* v___x_3136_; lean_object* v___x_3137_; uint8_t v___x_3138_; 
v___x_3109_ = l_Lake_Hash_nil;
v___x_3110_ = lean_byte_array_hash(v___y_3107_);
v___x_3111_ = lean_uint64_mix_hash(v___x_3109_, v___x_3110_);
lean_inc_ref(v_ext_3088_);
v___x_3112_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3112_, 0, v_ext_3088_);
lean_ctor_set_uint64(v___x_3112_, sizeof(void*)*1, v___x_3111_);
v___x_3113_ = ((lean_object*)(l_Lake_Cache_saveArtifact___closed__1));
v___x_3114_ = l_System_FilePath_join(v_cache_3086_, v___x_3113_);
v___x_3136_ = lean_string_utf8_byte_size(v_ext_3088_);
v___x_3137_ = lean_unsigned_to_nat(0u);
v___x_3138_ = lean_nat_dec_eq(v___x_3136_, v___x_3137_);
if (v___x_3138_ == 0)
{
lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; 
v___x_3139_ = l_Lake_lowerHexUInt64(v___x_3111_);
v___x_3140_ = ((lean_object*)(l_Lake_instToOutputJsonArtifact___lam__0___closed__0));
v___x_3141_ = lean_string_append(v___x_3139_, v___x_3140_);
v___x_3142_ = lean_string_append(v___x_3141_, v_ext_3088_);
lean_dec_ref(v_ext_3088_);
v___y_3116_ = v___x_3142_;
goto v___jp_3115_;
}
else
{
lean_object* v___x_3143_; 
lean_dec_ref(v_ext_3088_);
v___x_3143_ = l_Lake_lowerHexUInt64(v___x_3111_);
v___y_3116_ = v___x_3143_;
goto v___jp_3115_;
}
v___jp_3115_:
{
lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___y_3120_; uint8_t v___y_3121_; 
v___x_3117_ = l_Lake_joinRelative(v___x_3114_, v___y_3116_);
v___x_3118_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v___x_3118_, 0, v___x_3106_);
lean_ctor_set_uint8(v___x_3118_, 1, v_text_3089_);
lean_ctor_set_uint8(v___x_3118_, 2, v_exe_3090_);
lean_inc_ref_n(v___x_3118_, 2);
v___x_3119_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3119_, 0, v___x_3118_);
lean_ctor_set(v___x_3119_, 1, v___x_3118_);
lean_ctor_set(v___x_3119_, 2, v___x_3118_);
{
struct lean_results_1 _res = l_IO_setAccessRights(v_file_3087_, v___x_3119_);
v___y_3120_ = _res.v0;
v___y_3121_ = _res.v1;
}
if (v___y_3121_ == 0)
{
uint8_t v___x_3122_; 
lean_dec(v___y_3120_);
v___x_3122_ = l_System_FilePath_pathExists(v___x_3117_);
if (v___x_3122_ == 0)
{
lean_object* v___y_3123_; uint8_t v___y_3124_; 
lean_inc_ref(v___x_3117_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v___x_3117_);
v___y_3123_ = _res.v0;
v___y_3124_ = _res.v1;
}
if (v___y_3124_ == 0)
{
lean_object* v___x_3125_; 
lean_dec(v___y_3123_);
v___x_3125_ = lean_io_hard_link(v_file_3087_, v___x_3117_);
if (lean_ptr_tag(v___x_3125_) == 0)
{
lean_object* v___x_3126_; lean_object* v___x_3127_; 
lean_dec_ref_known(v___x_3125_, 1);
lean_dec(v___y_3107_);
v___x_3126_ = lean_box(0);
{
struct lean_results_1 _res = l_Lake_Cache_saveArtifact___lam__0(v___x_3117_, v___x_3119_, v_file_3087_, v___x_3111_, v___x_3112_, v_useLocalFile_3091_, v___x_3126_);
v___x_3127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3127_, 0, _res.v0);
}
lean_dec_ref_known(v___x_3119_, 3);
v___y_3101_ = v___x_3127_;
goto v___jp_3100_;
}
else
{
lean_object* v_a_3128_; 
v_a_3128_ = lean_ctor_get(v___x_3125_, 0);
lean_inc(v_a_3128_);
lean_dec_ref_known(v___x_3125_, 1);
if (lean_obj_tag(v_a_3128_) == 0)
{
lean_object* v___x_3129_; lean_object* v___x_3130_; 
lean_dec_ref_known(v_a_3128_, 2);
lean_dec(v___y_3107_);
v___x_3129_ = lean_box(0);
{
struct lean_results_1 _res = l_Lake_Cache_saveArtifact___lam__0(v___x_3117_, v___x_3119_, v_file_3087_, v___x_3111_, v___x_3112_, v_useLocalFile_3091_, v___x_3129_);
v___x_3130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3130_, 0, _res.v0);
}
lean_dec_ref_known(v___x_3119_, 3);
v___y_3101_ = v___x_3130_;
goto v___jp_3100_;
}
else
{
lean_object* v___y_3131_; uint8_t v___y_3132_; 
lean_dec(v_a_3128_);
lean_inc_ref(v___x_3117_);
{
struct lean_results_1 _res = l_Lake_writeBinFileAtomicIfNew(v___x_3117_, v___y_3107_);
v___y_3131_ = _res.v0;
v___y_3132_ = _res.v1;
}
lean_dec(v___y_3107_);
if (v___y_3132_ == 0)
{
lean_object* v___x_3133_; 
{
struct lean_results_1 _res = l_Lake_Cache_saveArtifact___lam__0(v___x_3117_, v___x_3119_, v_file_3087_, v___x_3111_, v___x_3112_, v_useLocalFile_3091_, v___y_3131_);
v___x_3133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3133_, 0, _res.v0);
}
lean_dec_ref_known(v___x_3119_, 3);
v___y_3101_ = v___x_3133_;
goto v___jp_3100_;
}
else
{
lean_dec_ref_known(v___x_3119_, 3);
lean_dec_ref(v___x_3117_);
lean_dec_ref_known(v___x_3112_, 1);
lean_dec_ref(v_file_3087_);
v_a_3094_ = v___y_3131_;
goto v___jp_3093_;
}
}
}
}
else
{
lean_dec_ref_known(v___x_3119_, 3);
lean_dec_ref(v___x_3117_);
lean_dec_ref_known(v___x_3112_, 1);
lean_dec(v___y_3107_);
lean_dec_ref(v_file_3087_);
v_a_3094_ = v___y_3123_;
goto v___jp_3093_;
}
}
else
{
lean_object* v___x_3134_; lean_object* v___x_3135_; 
lean_dec(v___y_3107_);
v___x_3134_ = lean_box(0);
{
struct lean_results_1 _res = l_Lake_Cache_saveArtifact___lam__0(v___x_3117_, v___x_3119_, v_file_3087_, v___x_3111_, v___x_3112_, v_useLocalFile_3091_, v___x_3134_);
v___x_3135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3135_, 0, _res.v0);
}
lean_dec_ref_known(v___x_3119_, 3);
v___y_3101_ = v___x_3135_;
goto v___jp_3100_;
}
}
else
{
lean_dec_ref_known(v___x_3119_, 3);
lean_dec_ref(v___x_3117_);
lean_dec_ref_known(v___x_3112_, 1);
lean_dec(v___y_3107_);
lean_dec_ref(v_file_3087_);
v_a_3094_ = v___y_3120_;
goto v___jp_3093_;
}
}
}
else
{
lean_dec_ref(v_ext_3088_);
lean_dec_ref(v_file_3087_);
lean_dec_ref(v_cache_3086_);
v_a_3094_ = v___y_3107_;
goto v___jp_3093_;
}
}
else
{
lean_object* v___y_3144_; uint8_t v___y_3145_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_file_3087_);
v___y_3144_ = _res.v0;
v___y_3145_ = _res.v1;
}
if (v___y_3145_ == 0)
{
lean_object* v___x_3146_; uint64_t v___x_3147_; uint64_t v___x_3148_; uint64_t v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___y_3154_; lean_object* v___x_3168_; lean_object* v___x_3169_; uint8_t v___x_3170_; 
v___x_3146_ = l_String_crlfToLf(v___y_3144_);
lean_dec(v___y_3144_);
v___x_3147_ = l_Lake_Hash_nil;
v___x_3148_ = lean_string_hash(v___x_3146_);
v___x_3149_ = lean_uint64_mix_hash(v___x_3147_, v___x_3148_);
lean_inc_ref(v_ext_3088_);
v___x_3150_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3150_, 0, v_ext_3088_);
lean_ctor_set_uint64(v___x_3150_, sizeof(void*)*1, v___x_3149_);
v___x_3151_ = ((lean_object*)(l_Lake_Cache_saveArtifact___closed__1));
v___x_3152_ = l_System_FilePath_join(v_cache_3086_, v___x_3151_);
v___x_3168_ = lean_string_utf8_byte_size(v_ext_3088_);
v___x_3169_ = lean_unsigned_to_nat(0u);
v___x_3170_ = lean_nat_dec_eq(v___x_3168_, v___x_3169_);
if (v___x_3170_ == 0)
{
lean_object* v___x_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; 
v___x_3171_ = l_Lake_lowerHexUInt64(v___x_3149_);
v___x_3172_ = ((lean_object*)(l_Lake_instToOutputJsonArtifact___lam__0___closed__0));
v___x_3173_ = lean_string_append(v___x_3171_, v___x_3172_);
v___x_3174_ = lean_string_append(v___x_3173_, v_ext_3088_);
lean_dec_ref(v_ext_3088_);
v___y_3154_ = v___x_3174_;
goto v___jp_3153_;
}
else
{
lean_object* v___x_3175_; 
lean_dec_ref(v_ext_3088_);
v___x_3175_ = l_Lake_lowerHexUInt64(v___x_3149_);
v___y_3154_ = v___x_3175_;
goto v___jp_3153_;
}
v___jp_3153_:
{
lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___y_3157_; uint8_t v___y_3158_; 
v___x_3155_ = l_Lake_joinRelative(v___x_3152_, v___y_3154_);
v___x_3156_ = ((lean_object*)(l_Lake_Cache_saveArtifact___closed__3));
{
struct lean_results_1 _res = l_IO_setAccessRights(v_file_3087_, v___x_3156_);
v___y_3157_ = _res.v0;
v___y_3158_ = _res.v1;
}
if (v___y_3158_ == 0)
{
uint8_t v___x_3159_; 
lean_dec(v___y_3157_);
v___x_3159_ = l_System_FilePath_pathExists(v___x_3155_);
if (v___x_3159_ == 0)
{
lean_object* v___y_3160_; uint8_t v___y_3161_; 
lean_inc_ref(v___x_3155_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v___x_3155_);
v___y_3160_ = _res.v0;
v___y_3161_ = _res.v1;
}
if (v___y_3161_ == 0)
{
lean_object* v___x_3162_; lean_object* v___y_3163_; uint8_t v___y_3164_; 
lean_dec(v___y_3160_);
v___x_3162_ = lean_string_to_utf8(v___x_3146_);
lean_inc_ref(v___x_3155_);
{
struct lean_results_1 _res = l_Lake_writeBinFileAtomicIfNew(v___x_3155_, v___x_3162_);
v___y_3163_ = _res.v0;
v___y_3164_ = _res.v1;
}
lean_dec_ref(v___x_3162_);
if (v___y_3164_ == 0)
{
lean_object* v___x_3165_; 
{
struct lean_results_1 _res = l_Lake_Cache_saveArtifact___lam__0(v___x_3155_, v___x_3156_, v_file_3087_, v___x_3149_, v___x_3150_, v_useLocalFile_3091_, v___y_3163_);
v___x_3165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3165_, 0, _res.v0);
}
v___y_3101_ = v___x_3165_;
goto v___jp_3100_;
}
else
{
lean_dec_ref(v___x_3155_);
lean_dec_ref_known(v___x_3150_, 1);
lean_dec_ref(v_file_3087_);
v_a_3094_ = v___y_3163_;
goto v___jp_3093_;
}
}
else
{
lean_dec_ref(v___x_3155_);
lean_dec_ref_known(v___x_3150_, 1);
lean_dec_ref(v___x_3146_);
lean_dec_ref(v_file_3087_);
v_a_3094_ = v___y_3160_;
goto v___jp_3093_;
}
}
else
{
lean_object* v___x_3166_; lean_object* v___x_3167_; 
lean_dec_ref(v___x_3146_);
v___x_3166_ = lean_box(0);
{
struct lean_results_1 _res = l_Lake_Cache_saveArtifact___lam__0(v___x_3155_, v___x_3156_, v_file_3087_, v___x_3149_, v___x_3150_, v_useLocalFile_3091_, v___x_3166_);
v___x_3167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3167_, 0, _res.v0);
}
v___y_3101_ = v___x_3167_;
goto v___jp_3100_;
}
}
else
{
lean_dec_ref(v___x_3155_);
lean_dec_ref_known(v___x_3150_, 1);
lean_dec_ref(v___x_3146_);
lean_dec_ref(v_file_3087_);
v_a_3094_ = v___y_3157_;
goto v___jp_3093_;
}
}
}
else
{
lean_dec_ref(v_ext_3088_);
lean_dec_ref(v_file_3087_);
lean_dec_ref(v_cache_3086_);
v_a_3094_ = v___y_3144_;
goto v___jp_3093_;
}
}
v___jp_3093_:
{
lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; uint8_t v_tag_3099_; 
v___x_3095_ = ((lean_object*)(l_Lake_Cache_saveArtifact___closed__0));
v___x_3096_ = lean_io_error_to_string(v_a_3094_);
v___x_3097_ = lean_string_append(v___x_3095_, v___x_3096_);
lean_dec_ref(v___x_3096_);
v___x_3098_ = lean_mk_io_user_error(v___x_3097_);
v_tag_3099_ = 1;
struct lean_results_1 _res = {v___x_3098_, v_tag_3099_};
return _res;
}
v___jp_3100_:
{
if (lean_ptr_tag(v___y_3101_) == 0)
{
lean_object* v_a_3102_; lean_object* v_a_3103_; uint8_t v_tag_3104_; 
v_a_3102_ = lean_ctor_get(v___y_3101_, 0);
lean_inc(v_a_3102_);
lean_dec_ref_known(v___y_3101_, 1);
v_a_3103_ = lean_ctor_get(v_a_3102_, 0);
lean_inc(v_a_3103_);
lean_dec(v_a_3102_);
v_tag_3104_ = 0;
struct lean_results_1 _res = {v_a_3103_, v_tag_3104_};
return _res;
}
else
{
lean_object* v_a_3105_; 
v_a_3105_ = lean_ctor_get(v___y_3101_, 0);
lean_inc(v_a_3105_);
lean_dec_ref_known(v___y_3101_, 1);
v_a_3094_ = v_a_3105_;
goto v___jp_3093_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Cache_saveArtifact___boxed(lean_object* v_cache_3176_, lean_object* v_file_3177_, lean_object* v_ext_3178_, lean_object* v_text_3179_, lean_object* v_exe_3180_, lean_object* v_useLocalFile_3181_, lean_object* v_a_3182_){
_start:
{
uint8_t v_text_boxed_3183_; uint8_t v_exe_boxed_3184_; uint8_t v_useLocalFile_boxed_3185_; lean_object* v_res_3186_; 
v_text_boxed_3183_ = lean_unbox(v_text_3179_);
v_exe_boxed_3184_ = lean_unbox(v_exe_3180_);
v_useLocalFile_boxed_3185_ = lean_unbox(v_useLocalFile_3181_);
{
struct lean_results_1 _res = l_Lake_Cache_saveArtifact(v_cache_3176_, v_file_3177_, v_ext_3178_, v_text_boxed_3183_, v_exe_boxed_3184_, v_useLocalFile_boxed_3185_);
v_res_3186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3186_, 0, _res.v0);
}
return v_res_3186_;
}
}
LEAN_EXPORT lean_object* l_Lake_cacheArtifact___redArg___lam__0(lean_object* v_x_3187_){
_start:
{
lean_object* v_lakeCache_3188_; 
v_lakeCache_3188_ = lean_ctor_get(v_x_3187_, 2);
lean_inc_ref(v_lakeCache_3188_);
return v_lakeCache_3188_;
}
}
LEAN_EXPORT lean_object* l_Lake_cacheArtifact___redArg___lam__0___boxed(lean_object* v_x_3189_){
_start:
{
lean_object* v_res_3190_; 
v_res_3190_ = l_Lake_cacheArtifact___redArg___lam__0(v_x_3189_);
lean_dec_ref(v_x_3189_);
return v_res_3190_;
}
}
LEAN_EXPORT lean_object* l_Lake_cacheArtifact___redArg___lam__1(lean_object* v_file_3191_, lean_object* v_ext_3192_, uint8_t v_text_3193_, uint8_t v_exe_3194_, uint8_t v_useLocalFile_3195_, lean_object* v_inst_3196_, lean_object* v_____do__lift_3197_){
_start:
{
lean_object* v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; 
v___x_3198_ = lean_box(v_text_3193_);
v___x_3199_ = lean_box(v_exe_3194_);
v___x_3200_ = lean_box(v_useLocalFile_3195_);
v___x_3201_ = lean_alloc_closure((void*)(l_Lake_Cache_saveArtifact___boxed), 7, 6);
lean_closure_set(v___x_3201_, 0, v_____do__lift_3197_);
lean_closure_set(v___x_3201_, 1, v_file_3191_);
lean_closure_set(v___x_3201_, 2, v_ext_3192_);
lean_closure_set(v___x_3201_, 3, v___x_3198_);
lean_closure_set(v___x_3201_, 4, v___x_3199_);
lean_closure_set(v___x_3201_, 5, v___x_3200_);
v___x_3202_ = lean_apply_2(v_inst_3196_, lean_box(0), v___x_3201_);
return v___x_3202_;
}
}
LEAN_EXPORT lean_object* l_Lake_cacheArtifact___redArg___lam__1___boxed(lean_object* v_file_3203_, lean_object* v_ext_3204_, lean_object* v_text_3205_, lean_object* v_exe_3206_, lean_object* v_useLocalFile_3207_, lean_object* v_inst_3208_, lean_object* v_____do__lift_3209_){
_start:
{
uint8_t v_text_boxed_3210_; uint8_t v_exe_boxed_3211_; uint8_t v_useLocalFile_boxed_3212_; lean_object* v_res_3213_; 
v_text_boxed_3210_ = lean_unbox(v_text_3205_);
v_exe_boxed_3211_ = lean_unbox(v_exe_3206_);
v_useLocalFile_boxed_3212_ = lean_unbox(v_useLocalFile_3207_);
v_res_3213_ = l_Lake_cacheArtifact___redArg___lam__1(v_file_3203_, v_ext_3204_, v_text_boxed_3210_, v_exe_boxed_3211_, v_useLocalFile_boxed_3212_, v_inst_3208_, v_____do__lift_3209_);
return v_res_3213_;
}
}
LEAN_EXPORT lean_object* l_Lake_cacheArtifact___redArg(lean_object* v_inst_3215_, lean_object* v_inst_3216_, lean_object* v_inst_3217_, lean_object* v_file_3218_, lean_object* v_ext_3219_, uint8_t v_text_3220_, uint8_t v_exe_3221_, uint8_t v_useLocalFile_3222_){
_start:
{
lean_object* v_toApplicative_3223_; lean_object* v_toFunctor_3224_; lean_object* v_toBind_3225_; lean_object* v_map_3226_; lean_object* v___f_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; lean_object* v___f_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; 
v_toApplicative_3223_ = lean_ctor_get(v_inst_3217_, 0);
v_toFunctor_3224_ = lean_ctor_get(v_toApplicative_3223_, 0);
lean_inc_ref(v_toFunctor_3224_);
v_toBind_3225_ = lean_ctor_get(v_inst_3217_, 1);
lean_inc(v_toBind_3225_);
lean_dec_ref(v_inst_3217_);
v_map_3226_ = lean_ctor_get(v_toFunctor_3224_, 0);
lean_inc(v_map_3226_);
lean_dec_ref(v_toFunctor_3224_);
v___f_3227_ = ((lean_object*)(l_Lake_cacheArtifact___redArg___closed__0));
v___x_3228_ = lean_box(v_text_3220_);
v___x_3229_ = lean_box(v_exe_3221_);
v___x_3230_ = lean_box(v_useLocalFile_3222_);
v___f_3231_ = lean_alloc_closure((void*)(l_Lake_cacheArtifact___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_3231_, 0, v_file_3218_);
lean_closure_set(v___f_3231_, 1, v_ext_3219_);
lean_closure_set(v___f_3231_, 2, v___x_3228_);
lean_closure_set(v___f_3231_, 3, v___x_3229_);
lean_closure_set(v___f_3231_, 4, v___x_3230_);
lean_closure_set(v___f_3231_, 5, v_inst_3216_);
v___x_3232_ = lean_apply_4(v_map_3226_, lean_box(0), lean_box(0), v___f_3227_, v_inst_3215_);
v___x_3233_ = lean_apply_4(v_toBind_3225_, lean_box(0), lean_box(0), v___x_3232_, v___f_3231_);
return v___x_3233_;
}
}
LEAN_EXPORT lean_object* l_Lake_cacheArtifact___redArg___boxed(lean_object* v_inst_3234_, lean_object* v_inst_3235_, lean_object* v_inst_3236_, lean_object* v_file_3237_, lean_object* v_ext_3238_, lean_object* v_text_3239_, lean_object* v_exe_3240_, lean_object* v_useLocalFile_3241_){
_start:
{
uint8_t v_text_boxed_3242_; uint8_t v_exe_boxed_3243_; uint8_t v_useLocalFile_boxed_3244_; lean_object* v_res_3245_; 
v_text_boxed_3242_ = lean_unbox(v_text_3239_);
v_exe_boxed_3243_ = lean_unbox(v_exe_3240_);
v_useLocalFile_boxed_3244_ = lean_unbox(v_useLocalFile_3241_);
v_res_3245_ = l_Lake_cacheArtifact___redArg(v_inst_3234_, v_inst_3235_, v_inst_3236_, v_file_3237_, v_ext_3238_, v_text_boxed_3242_, v_exe_boxed_3243_, v_useLocalFile_boxed_3244_);
return v_res_3245_;
}
}
LEAN_EXPORT lean_object* l_Lake_cacheArtifact(lean_object* v_m_3246_, lean_object* v_inst_3247_, lean_object* v_inst_3248_, lean_object* v_inst_3249_, lean_object* v_file_3250_, lean_object* v_ext_3251_, uint8_t v_text_3252_, uint8_t v_exe_3253_, uint8_t v_useLocalFile_3254_){
_start:
{
lean_object* v_toApplicative_3255_; lean_object* v_toFunctor_3256_; lean_object* v_toBind_3257_; lean_object* v_map_3258_; lean_object* v___f_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___f_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; 
v_toApplicative_3255_ = lean_ctor_get(v_inst_3249_, 0);
v_toFunctor_3256_ = lean_ctor_get(v_toApplicative_3255_, 0);
lean_inc_ref(v_toFunctor_3256_);
v_toBind_3257_ = lean_ctor_get(v_inst_3249_, 1);
lean_inc(v_toBind_3257_);
lean_dec_ref(v_inst_3249_);
v_map_3258_ = lean_ctor_get(v_toFunctor_3256_, 0);
lean_inc(v_map_3258_);
lean_dec_ref(v_toFunctor_3256_);
v___f_3259_ = ((lean_object*)(l_Lake_cacheArtifact___redArg___closed__0));
v___x_3260_ = lean_box(v_text_3252_);
v___x_3261_ = lean_box(v_exe_3253_);
v___x_3262_ = lean_box(v_useLocalFile_3254_);
v___f_3263_ = lean_alloc_closure((void*)(l_Lake_cacheArtifact___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_3263_, 0, v_file_3250_);
lean_closure_set(v___f_3263_, 1, v_ext_3251_);
lean_closure_set(v___f_3263_, 2, v___x_3260_);
lean_closure_set(v___f_3263_, 3, v___x_3261_);
lean_closure_set(v___f_3263_, 4, v___x_3262_);
lean_closure_set(v___f_3263_, 5, v_inst_3248_);
v___x_3264_ = lean_apply_4(v_map_3258_, lean_box(0), lean_box(0), v___f_3259_, v_inst_3247_);
v___x_3265_ = lean_apply_4(v_toBind_3257_, lean_box(0), lean_box(0), v___x_3264_, v___f_3263_);
return v___x_3265_;
}
}
LEAN_EXPORT lean_object* l_Lake_cacheArtifact___boxed(lean_object* v_m_3266_, lean_object* v_inst_3267_, lean_object* v_inst_3268_, lean_object* v_inst_3269_, lean_object* v_file_3270_, lean_object* v_ext_3271_, lean_object* v_text_3272_, lean_object* v_exe_3273_, lean_object* v_useLocalFile_3274_){
_start:
{
uint8_t v_text_boxed_3275_; uint8_t v_exe_boxed_3276_; uint8_t v_useLocalFile_boxed_3277_; lean_object* v_res_3278_; 
v_text_boxed_3275_ = lean_unbox(v_text_3272_);
v_exe_boxed_3276_ = lean_unbox(v_exe_3273_);
v_useLocalFile_boxed_3277_ = lean_unbox(v_useLocalFile_3274_);
v_res_3278_ = l_Lake_cacheArtifact(v_m_3266_, v_inst_3267_, v_inst_3268_, v_inst_3269_, v_file_3270_, v_ext_3271_, v_text_boxed_3275_, v_exe_boxed_3276_, v_useLocalFile_boxed_3277_);
return v_res_3278_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___lam__0(lean_object* v_x1_3280_, lean_object* v_x2_3281_){
_start:
{
lean_object* v_message_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; 
v_message_3282_ = lean_ctor_get(v_x2_3281_, 0);
v___x_3283_ = ((lean_object*)(l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___lam__0___closed__0));
v___x_3284_ = lean_string_append(v_x1_3280_, v___x_3283_);
v___x_3285_ = lean_string_append(v___x_3284_, v_message_3282_);
return v___x_3285_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___lam__0___boxed(lean_object* v_x1_3286_, lean_object* v_x2_3287_){
_start:
{
lean_object* v_res_3288_; 
v_res_3288_ = l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___lam__0(v_x1_3286_, v_x2_3287_);
lean_dec_ref(v_x2_3287_);
return v_res_3288_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg(lean_object* v_inst_3292_, uint64_t v_inputHash_3293_, lean_object* v_pkg_3294_, lean_object* v_a_3295_, lean_object* v_a_3296_, lean_object* v_a_3297_, lean_object* v_a_3298_, lean_object* v_a_3299_, lean_object* v_a_3300_){
_start:
{
lean_object* v_r_3303_; lean_object* v___y_3304_; uint8_t v___y_3307_; uint8_t v___y_3308_; lean_object* v___y_3309_; lean_object* v___y_3310_; lean_object* v___y_3311_; uint8_t v___y_3312_; lean_object* v___y_3313_; lean_object* v_toContext_3319_; lean_object* v_log_3320_; uint8_t v_action_3321_; uint8_t v_wantsRebuild_3322_; uint8_t v_canceled_3323_; lean_object* v_trace_3324_; lean_object* v_buildTime_3325_; lean_object* v___x_3327_; uint8_t v_isShared_3328_; uint8_t v_isSharedCheck_3389_; 
v_toContext_3319_ = lean_ctor_get(v_a_3299_, 1);
v_log_3320_ = lean_ctor_get(v_a_3300_, 0);
v_action_3321_ = lean_ctor_get_uint8(v_a_3300_, sizeof(void*)*3);
v_wantsRebuild_3322_ = lean_ctor_get_uint8(v_a_3300_, sizeof(void*)*3 + 1);
v_canceled_3323_ = lean_ctor_get_uint8(v_a_3300_, sizeof(void*)*3 + 2);
v_trace_3324_ = lean_ctor_get(v_a_3300_, 1);
v_buildTime_3325_ = lean_ctor_get(v_a_3300_, 2);
v_isSharedCheck_3389_ = !lean_is_exclusive(v_a_3300_);
if (v_isSharedCheck_3389_ == 0)
{
v___x_3327_ = v_a_3300_;
v_isShared_3328_ = v_isSharedCheck_3389_;
goto v_resetjp_3326_;
}
else
{
lean_inc(v_buildTime_3325_);
lean_inc(v_trace_3324_);
lean_inc(v_log_3320_);
lean_dec(v_a_3300_);
v___x_3327_ = lean_box(0);
v_isShared_3328_ = v_isSharedCheck_3389_;
goto v_resetjp_3326_;
}
v___jp_3302_:
{
lean_object* v___x_3305_; 
v___x_3305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3305_, 0, v_r_3303_);
lean_ctor_set(v___x_3305_, 1, v___y_3304_);
return v___x_3305_;
}
v___jp_3306_:
{
uint8_t v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; 
v___x_3314_ = 0;
v___x_3315_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3315_, 0, v___y_3313_);
lean_ctor_set_uint8(v___x_3315_, sizeof(void*)*1, v___x_3314_);
v___x_3316_ = lean_array_push(v___y_3311_, v___x_3315_);
v___x_3317_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_3317_, 0, v___x_3316_);
lean_ctor_set(v___x_3317_, 1, v___y_3310_);
lean_ctor_set(v___x_3317_, 2, v___y_3309_);
lean_ctor_set_uint8(v___x_3317_, sizeof(void*)*3, v___y_3308_);
lean_ctor_set_uint8(v___x_3317_, sizeof(void*)*3 + 1, v___y_3312_);
lean_ctor_set_uint8(v___x_3317_, sizeof(void*)*3 + 2, v___y_3307_);
v___x_3318_ = lean_box(0);
v_r_3303_ = v___x_3318_;
v___y_3304_ = v___x_3317_;
goto v___jp_3302_;
}
v_resetjp_3326_:
{
lean_object* v_lakeCache_3329_; lean_object* v___f_3330_; lean_object* v_a_3332_; lean_object* v_log_3333_; uint8_t v_action_3334_; uint8_t v_wantsRebuild_3335_; uint8_t v_canceled_3336_; lean_object* v_trace_3337_; lean_object* v_buildTime_3338_; lean_object* v___x_3360_; lean_object* v___x_3361_; 
v_lakeCache_3329_ = lean_ctor_get(v_toContext_3319_, 2);
v___f_3330_ = ((lean_object*)(l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___closed__0));
v___x_3360_ = l_Lake_Package_cacheScope(v_pkg_3294_);
lean_inc_ref(v_lakeCache_3329_);
v___x_3361_ = l_Lake_Cache_readOutputs_x3f(v_lakeCache_3329_, v___x_3360_, v_inputHash_3293_, v_log_3320_);
if (lean_ptr_tag(v___x_3361_) == 0)
{
lean_object* v_a_3362_; lean_object* v_a_3363_; lean_object* v___x_3365_; 
v_a_3362_ = lean_ctor_get(v___x_3361_, 0);
lean_inc(v_a_3362_);
v_a_3363_ = lean_ctor_get(v___x_3361_, 1);
lean_inc(v_a_3363_);
lean_dec_ref_known(v___x_3361_, 2);
if (v_isShared_3328_ == 0)
{
lean_ctor_set(v___x_3327_, 0, v_a_3363_);
v___x_3365_ = v___x_3327_;
goto v_reusejp_3364_;
}
else
{
lean_object* v_reuseFailAlloc_3386_; 
v_reuseFailAlloc_3386_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3386_, 0, v_a_3363_);
lean_ctor_set(v_reuseFailAlloc_3386_, 1, v_trace_3324_);
lean_ctor_set(v_reuseFailAlloc_3386_, 2, v_buildTime_3325_);
lean_ctor_set_uint8(v_reuseFailAlloc_3386_, sizeof(void*)*3, v_action_3321_);
lean_ctor_set_uint8(v_reuseFailAlloc_3386_, sizeof(void*)*3 + 1, v_wantsRebuild_3322_);
lean_ctor_set_uint8(v_reuseFailAlloc_3386_, sizeof(void*)*3 + 2, v_canceled_3323_);
v___x_3365_ = v_reuseFailAlloc_3386_;
goto v_reusejp_3364_;
}
v_reusejp_3364_:
{
if (!lean_is_scalar(v_a_3362_))
{
lean_object* v_val_3367_; lean_object* v___x_3369_; uint8_t v_isShared_3370_; uint8_t v_isSharedCheck_3385_; 
v_val_3367_ = lean_ctor_get(v_a_3362_, 0);
v_isSharedCheck_3385_ = !lean_is_exclusive(v_a_3362_);
if (v_isSharedCheck_3385_ == 0)
{
v___x_3369_ = v_a_3362_;
v_isShared_3370_ = v_isSharedCheck_3385_;
goto v_resetjp_3368_;
}
else
{
lean_inc(v_val_3367_);
lean_dec(v_a_3362_);
v___x_3369_ = lean_box(0);
v_isShared_3370_ = v_isSharedCheck_3385_;
goto v_resetjp_3368_;
}
v_resetjp_3368_:
{
lean_object* v___x_3371_; 
lean_inc_ref(v_a_3299_);
lean_inc_ref(v_a_3298_);
lean_inc(v_a_3297_);
lean_inc(v_a_3296_);
v___x_3371_ = lean_apply_8(v_inst_3292_, v_val_3367_, v_a_3295_, v_a_3296_, v_a_3297_, v_a_3298_, v_a_3299_, v___x_3365_, lean_box(0));
if (lean_ptr_tag(v___x_3371_) == 0)
{
lean_object* v_a_3372_; lean_object* v_a_3373_; lean_object* v___x_3375_; 
v_a_3372_ = lean_ctor_get(v___x_3371_, 0);
lean_inc(v_a_3372_);
v_a_3373_ = lean_ctor_get(v___x_3371_, 1);
lean_inc(v_a_3373_);
lean_dec_ref_known(v___x_3371_, 2);
if (v_isShared_3370_ == 0)
{
lean_ctor_set(v___x_3369_, 0, v_a_3372_);
v___x_3375_ = v___x_3369_;
goto v_reusejp_3374_;
}
else
{
lean_object* v_reuseFailAlloc_3376_; 
v_reuseFailAlloc_3376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3376_, 0, v_a_3372_);
v___x_3375_ = v_reuseFailAlloc_3376_;
goto v_reusejp_3374_;
}
v_reusejp_3374_:
{
v_r_3303_ = v___x_3375_;
v___y_3304_ = v_a_3373_;
goto v___jp_3302_;
}
}
else
{
lean_object* v_a_3377_; lean_object* v_a_3378_; lean_object* v_log_3379_; uint8_t v_action_3380_; uint8_t v_wantsRebuild_3381_; uint8_t v_canceled_3382_; lean_object* v_trace_3383_; lean_object* v_buildTime_3384_; 
lean_del_object(v___x_3369_);
v_a_3377_ = lean_ctor_get(v___x_3371_, 1);
lean_inc(v_a_3377_);
v_a_3378_ = lean_ctor_get(v___x_3371_, 0);
lean_inc(v_a_3378_);
lean_dec_ref_known(v___x_3371_, 2);
v_log_3379_ = lean_ctor_get(v_a_3377_, 0);
lean_inc_ref(v_log_3379_);
v_action_3380_ = lean_ctor_get_uint8(v_a_3377_, sizeof(void*)*3);
v_wantsRebuild_3381_ = lean_ctor_get_uint8(v_a_3377_, sizeof(void*)*3 + 1);
v_canceled_3382_ = lean_ctor_get_uint8(v_a_3377_, sizeof(void*)*3 + 2);
v_trace_3383_ = lean_ctor_get(v_a_3377_, 1);
lean_inc_ref(v_trace_3383_);
v_buildTime_3384_ = lean_ctor_get(v_a_3377_, 2);
lean_inc(v_buildTime_3384_);
lean_dec(v_a_3377_);
v_a_3332_ = v_a_3378_;
v_log_3333_ = v_log_3379_;
v_action_3334_ = v_action_3380_;
v_wantsRebuild_3335_ = v_wantsRebuild_3381_;
v_canceled_3336_ = v_canceled_3382_;
v_trace_3337_ = v_trace_3383_;
v_buildTime_3338_ = v_buildTime_3384_;
goto v___jp_3331_;
}
}
}
else
{
lean_object* v___x_3366_; 
lean_dec_ref(v_a_3295_);
lean_dec_ref(v_inst_3292_);
v___x_3366_ = lean_box(0);
v_r_3303_ = v___x_3366_;
v___y_3304_ = v___x_3365_;
goto v___jp_3302_;
}
}
}
else
{
lean_object* v_a_3387_; lean_object* v_a_3388_; 
lean_del_object(v___x_3327_);
lean_dec_ref(v_a_3295_);
lean_dec_ref(v_inst_3292_);
v_a_3387_ = lean_ctor_get(v___x_3361_, 0);
lean_inc(v_a_3387_);
v_a_3388_ = lean_ctor_get(v___x_3361_, 1);
lean_inc(v_a_3388_);
lean_dec_ref_known(v___x_3361_, 2);
v_a_3332_ = v_a_3387_;
v_log_3333_ = v_a_3388_;
v_action_3334_ = v_action_3321_;
v_wantsRebuild_3335_ = v_wantsRebuild_3322_;
v_canceled_3336_ = v_canceled_3323_;
v_trace_3337_ = v_trace_3324_;
v_buildTime_3338_ = v_buildTime_3325_;
goto v___jp_3331_;
}
v___jp_3331_:
{
lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; uint8_t v___x_3356_; 
v___x_3339_ = lean_array_get_size(v_log_3333_);
lean_inc(v_a_3332_);
v___x_3340_ = l_Array_extract___redArg(v_log_3333_, v_a_3332_, v___x_3339_);
v___x_3341_ = l_Array_shrink___redArg(v_log_3333_, v_a_3332_);
lean_dec(v_a_3332_);
v___x_3342_ = ((lean_object*)(l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___closed__1));
v___x_3343_ = l_Lake_lowerHexUInt64(v_inputHash_3293_);
v___x_3344_ = lean_unsigned_to_nat(7u);
v___x_3345_ = lean_unsigned_to_nat(0u);
v___x_3346_ = lean_string_utf8_byte_size(v___x_3343_);
lean_inc_ref(v___x_3343_);
v___x_3347_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3347_, 0, v___x_3343_);
lean_ctor_set(v___x_3347_, 1, v___x_3345_);
lean_ctor_set(v___x_3347_, 2, v___x_3346_);
v___x_3348_ = l_String_Slice_Pos_nextn(v___x_3347_, v___x_3345_, v___x_3344_);
lean_dec_ref_known(v___x_3347_, 3);
v___x_3349_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3349_, 0, v___x_3343_);
lean_ctor_set(v___x_3349_, 1, v___x_3345_);
lean_ctor_set(v___x_3349_, 2, v___x_3348_);
v___x_3350_ = l_String_Slice_toString(v___x_3349_);
lean_dec_ref_known(v___x_3349_, 3);
v___x_3351_ = lean_string_append(v___x_3342_, v___x_3350_);
lean_dec_ref(v___x_3350_);
v___x_3352_ = ((lean_object*)(l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___closed__2));
v___x_3353_ = lean_string_append(v___x_3351_, v___x_3352_);
v___x_3354_ = lean_array_get_size(v___x_3340_);
v___x_3355_ = ((lean_object*)(l_Lake_instMonadWorkspaceJobM___closed__9));
v___x_3356_ = lean_nat_dec_lt(v___x_3345_, v___x_3354_);
if (v___x_3356_ == 0)
{
lean_dec_ref(v___x_3340_);
v___y_3307_ = v_canceled_3336_;
v___y_3308_ = v_action_3334_;
v___y_3309_ = v_buildTime_3338_;
v___y_3310_ = v_trace_3337_;
v___y_3311_ = v___x_3341_;
v___y_3312_ = v_wantsRebuild_3335_;
v___y_3313_ = v___x_3353_;
goto v___jp_3306_;
}
else
{
size_t v___x_3357_; size_t v___x_3358_; lean_object* v___x_3359_; 
v___x_3357_ = ((size_t)0ULL);
v___x_3358_ = lean_usize_of_nat(v___x_3354_);
v___x_3359_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3355_, v___f_3330_, v___x_3340_, v___x_3357_, v___x_3358_, v___x_3353_);
v___y_3307_ = v_canceled_3336_;
v___y_3308_ = v_action_3334_;
v___y_3309_ = v_buildTime_3338_;
v___y_3310_ = v_trace_3337_;
v___y_3311_ = v___x_3341_;
v___y_3312_ = v_wantsRebuild_3335_;
v___y_3313_ = v___x_3359_;
goto v___jp_3306_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___boxed(lean_object* v_inst_3390_, lean_object* v_inputHash_3391_, lean_object* v_pkg_3392_, lean_object* v_a_3393_, lean_object* v_a_3394_, lean_object* v_a_3395_, lean_object* v_a_3396_, lean_object* v_a_3397_, lean_object* v_a_3398_, lean_object* v_a_3399_){
_start:
{
uint64_t v_inputHash_boxed_3400_; lean_object* v_res_3401_; 
v_inputHash_boxed_3400_ = lean_unbox_uint64(v_inputHash_3391_);
lean_dec_ref(v_inputHash_3391_);
v_res_3401_ = l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg(v_inst_3390_, v_inputHash_boxed_3400_, v_pkg_3392_, v_a_3393_, v_a_3394_, v_a_3395_, v_a_3396_, v_a_3397_, v_a_3398_);
lean_dec_ref(v_a_3397_);
lean_dec_ref(v_a_3396_);
lean_dec(v_a_3395_);
lean_dec(v_a_3394_);
return v_res_3401_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f(lean_object* v_00_u03b1_3402_, lean_object* v_inst_3403_, uint64_t v_inputHash_3404_, lean_object* v_pkg_3405_, lean_object* v_a_3406_, lean_object* v_a_3407_, lean_object* v_a_3408_, lean_object* v_a_3409_, lean_object* v_a_3410_, lean_object* v_a_3411_){
_start:
{
lean_object* v___x_3413_; 
v___x_3413_ = l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg(v_inst_3403_, v_inputHash_3404_, v_pkg_3405_, v_a_3406_, v_a_3407_, v_a_3408_, v_a_3409_, v_a_3410_, v_a_3411_);
return v___x_3413_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___boxed(lean_object* v_00_u03b1_3414_, lean_object* v_inst_3415_, lean_object* v_inputHash_3416_, lean_object* v_pkg_3417_, lean_object* v_a_3418_, lean_object* v_a_3419_, lean_object* v_a_3420_, lean_object* v_a_3421_, lean_object* v_a_3422_, lean_object* v_a_3423_, lean_object* v_a_3424_){
_start:
{
uint64_t v_inputHash_boxed_3425_; lean_object* v_res_3426_; 
v_inputHash_boxed_3425_ = lean_unbox_uint64(v_inputHash_3416_);
lean_dec_ref(v_inputHash_3416_);
v_res_3426_ = l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f(v_00_u03b1_3414_, v_inst_3415_, v_inputHash_boxed_3425_, v_pkg_3417_, v_a_3418_, v_a_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_);
lean_dec_ref(v_a_3422_);
lean_dec_ref(v_a_3421_);
lean_dec(v_a_3420_);
lean_dec(v_a_3419_);
return v_res_3426_;
}
}
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___redArg___lam__0(lean_object* v_a_3427_, lean_object* v_____r_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_){
_start:
{
lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; 
v___x_3436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3436_, 0, v_a_3427_);
v___x_3437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3437_, 0, v___x_3436_);
v___x_3438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3438_, 0, v___x_3437_);
lean_ctor_set(v___x_3438_, 1, v___y_3434_);
return v___x_3438_;
}
}
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___redArg___lam__0___boxed(lean_object* v_a_3439_, lean_object* v_____r_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_){
_start:
{
lean_object* v_res_3448_; 
v_res_3448_ = l_Lake_getArtifactsUsingTrace_x3f___redArg___lam__0(v_a_3439_, v_____r_3440_, v___y_3441_, v___y_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_);
lean_dec_ref(v___y_3445_);
lean_dec_ref(v___y_3444_);
lean_dec(v___y_3443_);
lean_dec(v___y_3442_);
lean_dec_ref(v___y_3441_);
return v_res_3448_;
}
}
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___redArg(lean_object* v_inst_3450_, uint64_t v_inputHash_3451_, lean_object* v_savedTrace_3452_, lean_object* v_pkg_3453_, lean_object* v_a_3454_, lean_object* v_a_3455_, lean_object* v_a_3456_, lean_object* v_a_3457_, lean_object* v_a_3458_, lean_object* v_a_3459_){
_start:
{
lean_object* v___y_3462_; lean_object* v_a_3466_; lean_object* v_a_3467_; lean_object* v___y_3483_; 
if (lean_obj_tag(v_savedTrace_3452_) == 2)
{
lean_object* v_data_3498_; uint64_t v_depHash_3499_; lean_object* v_outputs_x3f_3500_; uint8_t v___x_3501_; 
v_data_3498_ = lean_ctor_get(v_savedTrace_3452_, 0);
lean_inc_ref(v_data_3498_);
lean_dec_ref_known(v_savedTrace_3452_, 1);
v_depHash_3499_ = lean_ctor_get_uint64(v_data_3498_, sizeof(void*)*3);
v_outputs_x3f_3500_ = lean_ctor_get(v_data_3498_, 1);
lean_inc(v_outputs_x3f_3500_);
lean_dec_ref(v_data_3498_);
v___x_3501_ = lean_uint64_dec_eq(v_depHash_3499_, v_inputHash_3451_);
if (v___x_3501_ == 0)
{
lean_dec(v_outputs_x3f_3500_);
lean_dec_ref(v_a_3454_);
lean_dec_ref(v_pkg_3453_);
lean_dec_ref(v_inst_3450_);
v___y_3462_ = v_a_3459_;
goto v___jp_3461_;
}
else
{
if (lean_obj_tag(v_outputs_x3f_3500_) == 1)
{
lean_object* v_val_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; 
v_val_3502_ = lean_ctor_get(v_outputs_x3f_3500_, 0);
lean_inc_n(v_val_3502_, 2);
lean_dec_ref_known(v_outputs_x3f_3500_, 1);
v___x_3503_ = lean_box(0);
v___x_3504_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3504_, 0, v_val_3502_);
lean_ctor_set(v___x_3504_, 1, v___x_3503_);
lean_ctor_set(v___x_3504_, 2, v___x_3503_);
lean_inc_ref(v_a_3458_);
lean_inc_ref(v_a_3457_);
lean_inc(v_a_3456_);
lean_inc(v_a_3455_);
lean_inc_ref(v_a_3454_);
v___x_3505_ = lean_apply_8(v_inst_3450_, v___x_3504_, v_a_3454_, v_a_3455_, v_a_3456_, v_a_3457_, v_a_3458_, v_a_3459_, lean_box(0));
if (lean_ptr_tag(v___x_3505_) == 0)
{
lean_object* v_config_3506_; lean_object* v_a_3507_; lean_object* v_a_3508_; lean_object* v_enableArtifactCache_x3f_3509_; lean_object* v_a_3511_; uint8_t v_a_3515_; lean_object* v_a_3516_; 
v_config_3506_ = lean_ctor_get(v_pkg_3453_, 6);
v_a_3507_ = lean_ctor_get(v___x_3505_, 0);
lean_inc(v_a_3507_);
v_a_3508_ = lean_ctor_get(v___x_3505_, 1);
lean_inc(v_a_3508_);
lean_dec_ref_known(v___x_3505_, 2);
v_enableArtifactCache_x3f_3509_ = lean_ctor_get(v_config_3506_, 25);
if (!lean_is_scalar(v_enableArtifactCache_x3f_3509_))
{
lean_object* v_val_3561_; uint8_t v___x_3562_; 
v_val_3561_ = lean_ctor_get(v_enableArtifactCache_x3f_3509_, 0);
v___x_3562_ = lean_unbox(v_val_3561_);
v_a_3515_ = v___x_3562_;
v_a_3516_ = v_a_3508_;
goto v___jp_3514_;
}
else
{
lean_object* v_toContext_3549_; lean_object* v_lakeEnv_3550_; lean_object* v_enableArtifactCache_x3f_3551_; 
v_toContext_3549_ = lean_ctor_get(v_a_3458_, 1);
v_lakeEnv_3550_ = lean_ctor_get(v_toContext_3549_, 0);
v_enableArtifactCache_x3f_3551_ = lean_ctor_get(v_lakeEnv_3550_, 6);
if (!lean_is_scalar(v_enableArtifactCache_x3f_3551_))
{
lean_object* v_val_3559_; uint8_t v___x_3560_; 
v_val_3559_ = lean_ctor_get(v_enableArtifactCache_x3f_3551_, 0);
v___x_3560_ = lean_unbox(v_val_3559_);
v_a_3515_ = v___x_3560_;
v_a_3516_ = v_a_3508_;
goto v___jp_3514_;
}
else
{
lean_object* v_packages_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; lean_object* v_config_3555_; lean_object* v_enableArtifactCache_x3f_3556_; 
v_packages_3552_ = lean_ctor_get(v_toContext_3549_, 4);
v___x_3553_ = lean_unsigned_to_nat(0u);
v___x_3554_ = lean_array_fget_borrowed(v_packages_3552_, v___x_3553_);
v_config_3555_ = lean_ctor_get(v___x_3554_, 6);
v_enableArtifactCache_x3f_3556_ = lean_ctor_get(v_config_3555_, 25);
if (!lean_is_scalar(v_enableArtifactCache_x3f_3556_))
{
lean_object* v_val_3557_; uint8_t v___x_3558_; 
v_val_3557_ = lean_ctor_get(v_enableArtifactCache_x3f_3556_, 0);
v___x_3558_ = lean_unbox(v_val_3557_);
v_a_3515_ = v___x_3558_;
v_a_3516_ = v_a_3508_;
goto v___jp_3514_;
}
else
{
lean_dec(v_val_3502_);
lean_dec_ref(v_pkg_3453_);
v_a_3511_ = v_a_3508_;
goto v___jp_3510_;
}
}
}
v___jp_3510_:
{
lean_object* v___x_3512_; lean_object* v___x_3513_; 
v___x_3512_ = lean_box(0);
v___x_3513_ = l_Lake_getArtifactsUsingTrace_x3f___redArg___lam__0(v_a_3507_, v___x_3512_, v_a_3454_, v_a_3455_, v_a_3456_, v_a_3457_, v_a_3458_, v_a_3511_);
lean_dec_ref(v_a_3454_);
v___y_3483_ = v___x_3513_;
goto v___jp_3482_;
}
v___jp_3514_:
{
if (v_a_3515_ == 0)
{
lean_dec(v_val_3502_);
lean_dec_ref(v_pkg_3453_);
v_a_3511_ = v_a_3516_;
goto v___jp_3510_;
}
else
{
lean_object* v_toContext_3517_; lean_object* v_log_3518_; uint8_t v_action_3519_; uint8_t v_wantsRebuild_3520_; uint8_t v_canceled_3521_; lean_object* v_trace_3522_; lean_object* v_buildTime_3523_; lean_object* v_lakeCache_3524_; lean_object* v___x_3525_; uint8_t v___x_3526_; lean_object* v___y_3527_; uint8_t v___y_3528_; 
v_toContext_3517_ = lean_ctor_get(v_a_3458_, 1);
v_log_3518_ = lean_ctor_get(v_a_3516_, 0);
v_action_3519_ = lean_ctor_get_uint8(v_a_3516_, sizeof(void*)*3);
v_wantsRebuild_3520_ = lean_ctor_get_uint8(v_a_3516_, sizeof(void*)*3 + 1);
v_canceled_3521_ = lean_ctor_get_uint8(v_a_3516_, sizeof(void*)*3 + 2);
v_trace_3522_ = lean_ctor_get(v_a_3516_, 1);
v_buildTime_3523_ = lean_ctor_get(v_a_3516_, 2);
v_lakeCache_3524_ = lean_ctor_get(v_toContext_3517_, 2);
v___x_3525_ = l_Lake_Package_cacheScope(v_pkg_3453_);
v___x_3526_ = 0;
lean_inc_ref(v_lakeCache_3524_);
{
struct lean_results_1 _res = l___private_Lake_Config_Cache_0__Lake_Cache_writeOutputsCore(v_lakeCache_3524_, v___x_3525_, v_inputHash_3451_, v_val_3502_, v___x_3503_, v___x_3503_, v___x_3526_);
v___y_3527_ = _res.v0;
v___y_3528_ = _res.v1;
}
if (v___y_3528_ == 0)
{
lean_object* v___x_3529_; lean_object* v___x_3530_; 
lean_dec(v___y_3527_);
v___x_3529_ = lean_box(0);
v___x_3530_ = l_Lake_getArtifactsUsingTrace_x3f___redArg___lam__0(v_a_3507_, v___x_3529_, v_a_3454_, v_a_3455_, v_a_3456_, v_a_3457_, v_a_3458_, v_a_3516_);
lean_dec_ref(v_a_3454_);
v___y_3483_ = v___x_3530_;
goto v___jp_3482_;
}
else
{
lean_object* v___x_3532_; uint8_t v_isShared_3533_; uint8_t v_isSharedCheck_3545_; 
lean_inc(v_buildTime_3523_);
lean_inc_ref(v_trace_3522_);
lean_inc_ref(v_log_3518_);
v_isSharedCheck_3545_ = !lean_is_exclusive(v_a_3516_);
if (v_isSharedCheck_3545_ == 0)
{
lean_object* v_unused_3546_; lean_object* v_unused_3547_; lean_object* v_unused_3548_; 
v_unused_3546_ = lean_ctor_get(v_a_3516_, 2);
lean_dec(v_unused_3546_);
v_unused_3547_ = lean_ctor_get(v_a_3516_, 1);
lean_dec(v_unused_3547_);
v_unused_3548_ = lean_ctor_get(v_a_3516_, 0);
lean_dec(v_unused_3548_);
v___x_3532_ = v_a_3516_;
v_isShared_3533_ = v_isSharedCheck_3545_;
goto v_resetjp_3531_;
}
else
{
lean_dec(v_a_3516_);
v___x_3532_ = lean_box(0);
v_isShared_3533_ = v_isSharedCheck_3545_;
goto v_resetjp_3531_;
}
v_resetjp_3531_:
{
lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; uint8_t v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3542_; 
v___x_3534_ = ((lean_object*)(l_Lake_getArtifactsUsingTrace_x3f___redArg___closed__0));
v___x_3535_ = lean_io_error_to_string(v___y_3527_);
v___x_3536_ = lean_string_append(v___x_3534_, v___x_3535_);
lean_dec_ref(v___x_3535_);
v___x_3537_ = 2;
v___x_3538_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3538_, 0, v___x_3536_);
lean_ctor_set_uint8(v___x_3538_, sizeof(void*)*1, v___x_3537_);
v___x_3539_ = lean_box(0);
v___x_3540_ = lean_array_push(v_log_3518_, v___x_3538_);
if (v_isShared_3533_ == 0)
{
lean_ctor_set(v___x_3532_, 0, v___x_3540_);
v___x_3542_ = v___x_3532_;
goto v_reusejp_3541_;
}
else
{
lean_object* v_reuseFailAlloc_3544_; 
v_reuseFailAlloc_3544_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3544_, 0, v___x_3540_);
lean_ctor_set(v_reuseFailAlloc_3544_, 1, v_trace_3522_);
lean_ctor_set(v_reuseFailAlloc_3544_, 2, v_buildTime_3523_);
lean_ctor_set_uint8(v_reuseFailAlloc_3544_, sizeof(void*)*3, v_action_3519_);
lean_ctor_set_uint8(v_reuseFailAlloc_3544_, sizeof(void*)*3 + 1, v_wantsRebuild_3520_);
lean_ctor_set_uint8(v_reuseFailAlloc_3544_, sizeof(void*)*3 + 2, v_canceled_3521_);
v___x_3542_ = v_reuseFailAlloc_3544_;
goto v_reusejp_3541_;
}
v_reusejp_3541_:
{
lean_object* v___x_3543_; 
v___x_3543_ = l_Lake_getArtifactsUsingTrace_x3f___redArg___lam__0(v_a_3507_, v___x_3539_, v_a_3454_, v_a_3455_, v_a_3456_, v_a_3457_, v_a_3458_, v___x_3542_);
lean_dec_ref(v_a_3454_);
v___y_3483_ = v___x_3543_;
goto v___jp_3482_;
}
}
}
}
}
}
else
{
lean_object* v_a_3563_; lean_object* v_a_3564_; 
lean_dec(v_val_3502_);
lean_dec_ref(v_a_3454_);
lean_dec_ref(v_pkg_3453_);
v_a_3563_ = lean_ctor_get(v___x_3505_, 0);
lean_inc(v_a_3563_);
v_a_3564_ = lean_ctor_get(v___x_3505_, 1);
lean_inc(v_a_3564_);
lean_dec_ref_known(v___x_3505_, 2);
v_a_3466_ = v_a_3563_;
v_a_3467_ = v_a_3564_;
goto v___jp_3465_;
}
}
else
{
lean_dec(v_outputs_x3f_3500_);
lean_dec_ref(v_a_3454_);
lean_dec_ref(v_pkg_3453_);
lean_dec_ref(v_inst_3450_);
v___y_3462_ = v_a_3459_;
goto v___jp_3461_;
}
}
}
else
{
lean_dec_ref(v_a_3454_);
lean_dec_ref(v_pkg_3453_);
lean_dec(v_savedTrace_3452_);
lean_dec_ref(v_inst_3450_);
v___y_3462_ = v_a_3459_;
goto v___jp_3461_;
}
v___jp_3461_:
{
lean_object* v___x_3463_; lean_object* v___x_3464_; 
v___x_3463_ = lean_box(0);
v___x_3464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3464_, 0, v___x_3463_);
lean_ctor_set(v___x_3464_, 1, v___y_3462_);
return v___x_3464_;
}
v___jp_3465_:
{
lean_object* v_log_3468_; uint8_t v_action_3469_; uint8_t v_wantsRebuild_3470_; uint8_t v_canceled_3471_; lean_object* v_trace_3472_; lean_object* v_buildTime_3473_; lean_object* v___x_3475_; uint8_t v_isShared_3476_; uint8_t v_isSharedCheck_3481_; 
v_log_3468_ = lean_ctor_get(v_a_3467_, 0);
v_action_3469_ = lean_ctor_get_uint8(v_a_3467_, sizeof(void*)*3);
v_wantsRebuild_3470_ = lean_ctor_get_uint8(v_a_3467_, sizeof(void*)*3 + 1);
v_canceled_3471_ = lean_ctor_get_uint8(v_a_3467_, sizeof(void*)*3 + 2);
v_trace_3472_ = lean_ctor_get(v_a_3467_, 1);
v_buildTime_3473_ = lean_ctor_get(v_a_3467_, 2);
v_isSharedCheck_3481_ = !lean_is_exclusive(v_a_3467_);
if (v_isSharedCheck_3481_ == 0)
{
v___x_3475_ = v_a_3467_;
v_isShared_3476_ = v_isSharedCheck_3481_;
goto v_resetjp_3474_;
}
else
{
lean_inc(v_buildTime_3473_);
lean_inc(v_trace_3472_);
lean_inc(v_log_3468_);
lean_dec(v_a_3467_);
v___x_3475_ = lean_box(0);
v_isShared_3476_ = v_isSharedCheck_3481_;
goto v_resetjp_3474_;
}
v_resetjp_3474_:
{
lean_object* v___x_3477_; lean_object* v___x_3479_; 
v___x_3477_ = l_Array_shrink___redArg(v_log_3468_, v_a_3466_);
lean_dec(v_a_3466_);
if (v_isShared_3476_ == 0)
{
lean_ctor_set(v___x_3475_, 0, v___x_3477_);
v___x_3479_ = v___x_3475_;
goto v_reusejp_3478_;
}
else
{
lean_object* v_reuseFailAlloc_3480_; 
v_reuseFailAlloc_3480_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3480_, 0, v___x_3477_);
lean_ctor_set(v_reuseFailAlloc_3480_, 1, v_trace_3472_);
lean_ctor_set(v_reuseFailAlloc_3480_, 2, v_buildTime_3473_);
lean_ctor_set_uint8(v_reuseFailAlloc_3480_, sizeof(void*)*3, v_action_3469_);
lean_ctor_set_uint8(v_reuseFailAlloc_3480_, sizeof(void*)*3 + 1, v_wantsRebuild_3470_);
lean_ctor_set_uint8(v_reuseFailAlloc_3480_, sizeof(void*)*3 + 2, v_canceled_3471_);
v___x_3479_ = v_reuseFailAlloc_3480_;
goto v_reusejp_3478_;
}
v_reusejp_3478_:
{
v___y_3462_ = v___x_3479_;
goto v___jp_3461_;
}
}
}
v___jp_3482_:
{
if (lean_ptr_tag(v___y_3483_) == 0)
{
lean_object* v_a_3484_; 
v_a_3484_ = lean_ctor_get(v___y_3483_, 0);
if (lean_obj_tag(v_a_3484_) == 0)
{
lean_object* v_a_3485_; lean_object* v___x_3487_; uint8_t v_isShared_3488_; uint8_t v_isSharedCheck_3493_; 
lean_inc_ref(v_a_3484_);
v_a_3485_ = lean_ctor_get(v___y_3483_, 1);
v_isSharedCheck_3493_ = !lean_is_exclusive(v___y_3483_);
if (v_isSharedCheck_3493_ == 0)
{
lean_object* v_unused_3494_; 
v_unused_3494_ = lean_ctor_get(v___y_3483_, 0);
lean_dec(v_unused_3494_);
v___x_3487_ = v___y_3483_;
v_isShared_3488_ = v_isSharedCheck_3493_;
goto v_resetjp_3486_;
}
else
{
lean_inc(v_a_3485_);
lean_dec(v___y_3483_);
v___x_3487_ = lean_box(0);
v_isShared_3488_ = v_isSharedCheck_3493_;
goto v_resetjp_3486_;
}
v_resetjp_3486_:
{
lean_object* v_a_3489_; lean_object* v___x_3491_; 
v_a_3489_ = lean_ctor_get(v_a_3484_, 0);
lean_inc(v_a_3489_);
lean_dec_ref_known(v_a_3484_, 1);
if (v_isShared_3488_ == 0)
{
lean_ctor_set(v___x_3487_, 0, v_a_3489_);
v___x_3491_ = v___x_3487_;
goto v_reusejp_3490_;
}
else
{
lean_object* v_reuseFailAlloc_3492_; 
v_reuseFailAlloc_3492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3492_, 0, v_a_3489_);
lean_ctor_set(v_reuseFailAlloc_3492_, 1, v_a_3485_);
v___x_3491_ = v_reuseFailAlloc_3492_;
goto v_reusejp_3490_;
}
v_reusejp_3490_:
{
return v___x_3491_;
}
}
}
else
{
lean_object* v_a_3495_; 
v_a_3495_ = lean_ctor_get(v___y_3483_, 1);
lean_inc(v_a_3495_);
lean_dec_ref_known(v___y_3483_, 2);
v___y_3462_ = v_a_3495_;
goto v___jp_3461_;
}
}
else
{
lean_object* v_a_3496_; lean_object* v_a_3497_; 
v_a_3496_ = lean_ctor_get(v___y_3483_, 0);
lean_inc(v_a_3496_);
v_a_3497_ = lean_ctor_get(v___y_3483_, 1);
lean_inc(v_a_3497_);
lean_dec_ref_known(v___y_3483_, 2);
v_a_3466_ = v_a_3496_;
v_a_3467_ = v_a_3497_;
goto v___jp_3465_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___redArg___boxed(lean_object* v_inst_3565_, lean_object* v_inputHash_3566_, lean_object* v_savedTrace_3567_, lean_object* v_pkg_3568_, lean_object* v_a_3569_, lean_object* v_a_3570_, lean_object* v_a_3571_, lean_object* v_a_3572_, lean_object* v_a_3573_, lean_object* v_a_3574_, lean_object* v_a_3575_){
_start:
{
uint64_t v_inputHash_boxed_3576_; lean_object* v_res_3577_; 
v_inputHash_boxed_3576_ = lean_unbox_uint64(v_inputHash_3566_);
lean_dec_ref(v_inputHash_3566_);
v_res_3577_ = l_Lake_getArtifactsUsingTrace_x3f___redArg(v_inst_3565_, v_inputHash_boxed_3576_, v_savedTrace_3567_, v_pkg_3568_, v_a_3569_, v_a_3570_, v_a_3571_, v_a_3572_, v_a_3573_, v_a_3574_);
lean_dec_ref(v_a_3573_);
lean_dec_ref(v_a_3572_);
lean_dec(v_a_3571_);
lean_dec(v_a_3570_);
return v_res_3577_;
}
}
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f(lean_object* v_00_u03b1_3578_, lean_object* v_inst_3579_, uint64_t v_inputHash_3580_, lean_object* v_savedTrace_3581_, lean_object* v_pkg_3582_, lean_object* v_a_3583_, lean_object* v_a_3584_, lean_object* v_a_3585_, lean_object* v_a_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_){
_start:
{
lean_object* v___x_3590_; 
v___x_3590_ = l_Lake_getArtifactsUsingTrace_x3f___redArg(v_inst_3579_, v_inputHash_3580_, v_savedTrace_3581_, v_pkg_3582_, v_a_3583_, v_a_3584_, v_a_3585_, v_a_3586_, v_a_3587_, v_a_3588_);
return v___x_3590_;
}
}
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___boxed(lean_object* v_00_u03b1_3591_, lean_object* v_inst_3592_, lean_object* v_inputHash_3593_, lean_object* v_savedTrace_3594_, lean_object* v_pkg_3595_, lean_object* v_a_3596_, lean_object* v_a_3597_, lean_object* v_a_3598_, lean_object* v_a_3599_, lean_object* v_a_3600_, lean_object* v_a_3601_, lean_object* v_a_3602_){
_start:
{
uint64_t v_inputHash_boxed_3603_; lean_object* v_res_3604_; 
v_inputHash_boxed_3603_ = lean_unbox_uint64(v_inputHash_3593_);
lean_dec_ref(v_inputHash_3593_);
v_res_3604_ = l_Lake_getArtifactsUsingTrace_x3f(v_00_u03b1_3591_, v_inst_3592_, v_inputHash_boxed_3603_, v_savedTrace_3594_, v_pkg_3595_, v_a_3596_, v_a_3597_, v_a_3598_, v_a_3599_, v_a_3600_, v_a_3601_);
lean_dec_ref(v_a_3600_);
lean_dec_ref(v_a_3599_);
lean_dec(v_a_3598_);
lean_dec(v_a_3597_);
return v_res_3604_;
}
}
LEAN_EXPORT lean_object* l_Lake_getArtifacts_x3f___redArg(lean_object* v_inst_3605_, uint64_t v_inputHash_3606_, lean_object* v_savedTrace_3607_, lean_object* v_pkg_3608_, lean_object* v_a_3609_, lean_object* v_a_3610_, lean_object* v_a_3611_, lean_object* v_a_3612_, lean_object* v_a_3613_, lean_object* v_a_3614_){
_start:
{
lean_object* v_a_3617_; lean_object* v___y_3618_; lean_object* v___x_3621_; lean_object* v_a_3622_; 
lean_inc_ref(v_a_3609_);
lean_inc_ref(v_pkg_3608_);
lean_inc_ref(v_inst_3605_);
v___x_3621_ = l_Lake_getArtifactsUsingTrace_x3f___redArg(v_inst_3605_, v_inputHash_3606_, v_savedTrace_3607_, v_pkg_3608_, v_a_3609_, v_a_3610_, v_a_3611_, v_a_3612_, v_a_3613_, v_a_3614_);
v_a_3622_ = lean_ctor_get(v___x_3621_, 0);
if (lean_obj_tag(v_a_3622_) == 1)
{
lean_object* v_a_3623_; lean_object* v_val_3624_; 
lean_inc_ref(v_a_3622_);
lean_dec_ref(v_a_3609_);
lean_dec_ref(v_pkg_3608_);
lean_dec_ref(v_inst_3605_);
v_a_3623_ = lean_ctor_get(v___x_3621_, 1);
lean_inc(v_a_3623_);
lean_dec_ref(v___x_3621_);
v_val_3624_ = lean_ctor_get(v_a_3622_, 0);
lean_inc(v_val_3624_);
lean_dec_ref_known(v_a_3622_, 1);
v_a_3617_ = v_val_3624_;
v___y_3618_ = v_a_3623_;
goto v___jp_3616_;
}
else
{
lean_object* v_a_3625_; lean_object* v___x_3626_; lean_object* v_a_3627_; 
v_a_3625_ = lean_ctor_get(v___x_3621_, 1);
lean_inc(v_a_3625_);
lean_dec_ref(v___x_3621_);
v___x_3626_ = l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg(v_inst_3605_, v_inputHash_3606_, v_pkg_3608_, v_a_3609_, v_a_3610_, v_a_3611_, v_a_3612_, v_a_3613_, v_a_3625_);
v_a_3627_ = lean_ctor_get(v___x_3626_, 0);
if (lean_obj_tag(v_a_3627_) == 1)
{
lean_object* v_a_3628_; lean_object* v_val_3629_; 
lean_inc_ref(v_a_3627_);
v_a_3628_ = lean_ctor_get(v___x_3626_, 1);
lean_inc(v_a_3628_);
lean_dec_ref(v___x_3626_);
v_val_3629_ = lean_ctor_get(v_a_3627_, 0);
lean_inc(v_val_3629_);
lean_dec_ref_known(v_a_3627_, 1);
v_a_3617_ = v_val_3629_;
v___y_3618_ = v_a_3628_;
goto v___jp_3616_;
}
else
{
lean_object* v_a_3630_; lean_object* v___x_3632_; uint8_t v_isShared_3633_; uint8_t v_isSharedCheck_3638_; 
v_a_3630_ = lean_ctor_get(v___x_3626_, 1);
v_isSharedCheck_3638_ = !lean_is_exclusive(v___x_3626_);
if (v_isSharedCheck_3638_ == 0)
{
lean_object* v_unused_3639_; 
v_unused_3639_ = lean_ctor_get(v___x_3626_, 0);
lean_dec(v_unused_3639_);
v___x_3632_ = v___x_3626_;
v_isShared_3633_ = v_isSharedCheck_3638_;
goto v_resetjp_3631_;
}
else
{
lean_inc(v_a_3630_);
lean_dec(v___x_3626_);
v___x_3632_ = lean_box(0);
v_isShared_3633_ = v_isSharedCheck_3638_;
goto v_resetjp_3631_;
}
v_resetjp_3631_:
{
lean_object* v___x_3634_; lean_object* v___x_3636_; 
v___x_3634_ = lean_box(0);
if (v_isShared_3633_ == 0)
{
lean_ctor_set(v___x_3632_, 0, v___x_3634_);
v___x_3636_ = v___x_3632_;
goto v_reusejp_3635_;
}
else
{
lean_object* v_reuseFailAlloc_3637_; 
v_reuseFailAlloc_3637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3637_, 0, v___x_3634_);
lean_ctor_set(v_reuseFailAlloc_3637_, 1, v_a_3630_);
v___x_3636_ = v_reuseFailAlloc_3637_;
goto v_reusejp_3635_;
}
v_reusejp_3635_:
{
return v___x_3636_;
}
}
}
}
v___jp_3616_:
{
lean_object* v___x_3619_; lean_object* v___x_3620_; 
v___x_3619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3619_, 0, v_a_3617_);
v___x_3620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3620_, 0, v___x_3619_);
lean_ctor_set(v___x_3620_, 1, v___y_3618_);
return v___x_3620_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_getArtifacts_x3f___redArg___boxed(lean_object* v_inst_3640_, lean_object* v_inputHash_3641_, lean_object* v_savedTrace_3642_, lean_object* v_pkg_3643_, lean_object* v_a_3644_, lean_object* v_a_3645_, lean_object* v_a_3646_, lean_object* v_a_3647_, lean_object* v_a_3648_, lean_object* v_a_3649_, lean_object* v_a_3650_){
_start:
{
uint64_t v_inputHash_boxed_3651_; lean_object* v_res_3652_; 
v_inputHash_boxed_3651_ = lean_unbox_uint64(v_inputHash_3641_);
lean_dec_ref(v_inputHash_3641_);
v_res_3652_ = l_Lake_getArtifacts_x3f___redArg(v_inst_3640_, v_inputHash_boxed_3651_, v_savedTrace_3642_, v_pkg_3643_, v_a_3644_, v_a_3645_, v_a_3646_, v_a_3647_, v_a_3648_, v_a_3649_);
lean_dec_ref(v_a_3648_);
lean_dec_ref(v_a_3647_);
lean_dec(v_a_3646_);
lean_dec(v_a_3645_);
return v_res_3652_;
}
}
LEAN_EXPORT lean_object* l_Lake_getArtifacts_x3f(lean_object* v_00_u03b1_3653_, lean_object* v_inst_3654_, uint64_t v_inputHash_3655_, lean_object* v_savedTrace_3656_, lean_object* v_pkg_3657_, lean_object* v_a_3658_, lean_object* v_a_3659_, lean_object* v_a_3660_, lean_object* v_a_3661_, lean_object* v_a_3662_, lean_object* v_a_3663_){
_start:
{
lean_object* v_a_3666_; lean_object* v___y_3667_; lean_object* v___x_3670_; lean_object* v_a_3671_; 
lean_inc_ref(v_a_3658_);
lean_inc_ref(v_pkg_3657_);
lean_inc_ref(v_inst_3654_);
v___x_3670_ = l_Lake_getArtifactsUsingTrace_x3f___redArg(v_inst_3654_, v_inputHash_3655_, v_savedTrace_3656_, v_pkg_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_);
v_a_3671_ = lean_ctor_get(v___x_3670_, 0);
if (lean_obj_tag(v_a_3671_) == 1)
{
lean_object* v_a_3672_; lean_object* v_val_3673_; 
lean_inc_ref(v_a_3671_);
lean_dec_ref(v_a_3658_);
lean_dec_ref(v_pkg_3657_);
lean_dec_ref(v_inst_3654_);
v_a_3672_ = lean_ctor_get(v___x_3670_, 1);
lean_inc(v_a_3672_);
lean_dec_ref(v___x_3670_);
v_val_3673_ = lean_ctor_get(v_a_3671_, 0);
lean_inc(v_val_3673_);
lean_dec_ref_known(v_a_3671_, 1);
v_a_3666_ = v_val_3673_;
v___y_3667_ = v_a_3672_;
goto v___jp_3665_;
}
else
{
lean_object* v_a_3674_; lean_object* v___x_3675_; lean_object* v_a_3676_; 
v_a_3674_ = lean_ctor_get(v___x_3670_, 1);
lean_inc(v_a_3674_);
lean_dec_ref(v___x_3670_);
v___x_3675_ = l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg(v_inst_3654_, v_inputHash_3655_, v_pkg_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3674_);
v_a_3676_ = lean_ctor_get(v___x_3675_, 0);
if (lean_obj_tag(v_a_3676_) == 1)
{
lean_object* v_a_3677_; lean_object* v_val_3678_; 
lean_inc_ref(v_a_3676_);
v_a_3677_ = lean_ctor_get(v___x_3675_, 1);
lean_inc(v_a_3677_);
lean_dec_ref(v___x_3675_);
v_val_3678_ = lean_ctor_get(v_a_3676_, 0);
lean_inc(v_val_3678_);
lean_dec_ref_known(v_a_3676_, 1);
v_a_3666_ = v_val_3678_;
v___y_3667_ = v_a_3677_;
goto v___jp_3665_;
}
else
{
lean_object* v_a_3679_; lean_object* v___x_3681_; uint8_t v_isShared_3682_; uint8_t v_isSharedCheck_3687_; 
v_a_3679_ = lean_ctor_get(v___x_3675_, 1);
v_isSharedCheck_3687_ = !lean_is_exclusive(v___x_3675_);
if (v_isSharedCheck_3687_ == 0)
{
lean_object* v_unused_3688_; 
v_unused_3688_ = lean_ctor_get(v___x_3675_, 0);
lean_dec(v_unused_3688_);
v___x_3681_ = v___x_3675_;
v_isShared_3682_ = v_isSharedCheck_3687_;
goto v_resetjp_3680_;
}
else
{
lean_inc(v_a_3679_);
lean_dec(v___x_3675_);
v___x_3681_ = lean_box(0);
v_isShared_3682_ = v_isSharedCheck_3687_;
goto v_resetjp_3680_;
}
v_resetjp_3680_:
{
lean_object* v___x_3683_; lean_object* v___x_3685_; 
v___x_3683_ = lean_box(0);
if (v_isShared_3682_ == 0)
{
lean_ctor_set(v___x_3681_, 0, v___x_3683_);
v___x_3685_ = v___x_3681_;
goto v_reusejp_3684_;
}
else
{
lean_object* v_reuseFailAlloc_3686_; 
v_reuseFailAlloc_3686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3686_, 0, v___x_3683_);
lean_ctor_set(v_reuseFailAlloc_3686_, 1, v_a_3679_);
v___x_3685_ = v_reuseFailAlloc_3686_;
goto v_reusejp_3684_;
}
v_reusejp_3684_:
{
return v___x_3685_;
}
}
}
}
v___jp_3665_:
{
lean_object* v___x_3668_; lean_object* v___x_3669_; 
v___x_3668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3668_, 0, v_a_3666_);
v___x_3669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3669_, 0, v___x_3668_);
lean_ctor_set(v___x_3669_, 1, v___y_3667_);
return v___x_3669_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_getArtifacts_x3f___boxed(lean_object* v_00_u03b1_3689_, lean_object* v_inst_3690_, lean_object* v_inputHash_3691_, lean_object* v_savedTrace_3692_, lean_object* v_pkg_3693_, lean_object* v_a_3694_, lean_object* v_a_3695_, lean_object* v_a_3696_, lean_object* v_a_3697_, lean_object* v_a_3698_, lean_object* v_a_3699_, lean_object* v_a_3700_){
_start:
{
uint64_t v_inputHash_boxed_3701_; lean_object* v_res_3702_; 
v_inputHash_boxed_3701_ = lean_unbox_uint64(v_inputHash_3691_);
lean_dec_ref(v_inputHash_3691_);
v_res_3702_ = l_Lake_getArtifacts_x3f(v_00_u03b1_3689_, v_inst_3690_, v_inputHash_boxed_3701_, v_savedTrace_3692_, v_pkg_3693_, v_a_3694_, v_a_3695_, v_a_3696_, v_a_3697_, v_a_3698_, v_a_3699_);
lean_dec_ref(v_a_3698_);
lean_dec_ref(v_a_3697_);
lean_dec(v_a_3696_);
lean_dec(v_a_3695_);
return v_res_3702_;
}
}
LEAN_EXPORT lean_object* l_Lake_resolveArtifact___lam__0(lean_object* v___x_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_){
_start:
{
lean_object* v___x_3710_; 
v___x_3710_ = lean_io_metadata(v___x_3703_);
if (lean_ptr_tag(v___x_3710_) == 0)
{
lean_object* v_a_3711_; lean_object* v___x_3713_; uint8_t v_isShared_3714_; uint8_t v_isSharedCheck_3719_; 
v_a_3711_ = lean_ctor_get(v___x_3710_, 0);
v_isSharedCheck_3719_ = !lean_is_exclusive(v___x_3710_);
if (v_isSharedCheck_3719_ == 0)
{
v___x_3713_ = v___x_3710_;
v_isShared_3714_ = v_isSharedCheck_3719_;
goto v_resetjp_3712_;
}
else
{
lean_inc(v_a_3711_);
lean_dec(v___x_3710_);
v___x_3713_ = lean_box(0);
v_isShared_3714_ = v_isSharedCheck_3719_;
goto v_resetjp_3712_;
}
v_resetjp_3712_:
{
lean_object* v_modified_3715_; lean_object* v___x_3717_; 
v_modified_3715_ = lean_ctor_get(v_a_3711_, 1);
lean_inc_ref(v_modified_3715_);
lean_dec(v_a_3711_);
if (v_isShared_3714_ == 0)
{
lean_ctor_set_tag(v___x_3713_, 1);
lean_ctor_set(v___x_3713_, 0, v_modified_3715_);
v___x_3717_ = v___x_3713_;
goto v_reusejp_3716_;
}
else
{
lean_object* v_reuseFailAlloc_3718_; 
v_reuseFailAlloc_3718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3718_, 0, v_modified_3715_);
v___x_3717_ = v_reuseFailAlloc_3718_;
goto v_reusejp_3716_;
}
v_reusejp_3716_:
{
return v___x_3717_;
}
}
}
else
{
lean_object* v_a_3720_; lean_object* v___x_3722_; uint8_t v_isShared_3723_; uint8_t v_isSharedCheck_3727_; 
v_a_3720_ = lean_ctor_get(v___x_3710_, 0);
v_isSharedCheck_3727_ = !lean_is_exclusive(v___x_3710_);
if (v_isSharedCheck_3727_ == 0)
{
v___x_3722_ = v___x_3710_;
v_isShared_3723_ = v_isSharedCheck_3727_;
goto v_resetjp_3721_;
}
else
{
lean_inc(v_a_3720_);
lean_dec(v___x_3710_);
v___x_3722_ = lean_box(0);
v_isShared_3723_ = v_isSharedCheck_3727_;
goto v_resetjp_3721_;
}
v_resetjp_3721_:
{
lean_object* v___x_3725_; 
if (v_isShared_3723_ == 0)
{
lean_ctor_set_tag(v___x_3722_, 0);
v___x_3725_ = v___x_3722_;
goto v_reusejp_3724_;
}
else
{
lean_object* v_reuseFailAlloc_3726_; 
v_reuseFailAlloc_3726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3726_, 0, v_a_3720_);
v___x_3725_ = v_reuseFailAlloc_3726_;
goto v_reusejp_3724_;
}
v_reusejp_3724_:
{
return v___x_3725_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_resolveArtifact___lam__0___boxed(lean_object* v___x_3728_, lean_object* v___y_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_){
_start:
{
lean_object* v_res_3735_; 
v_res_3735_ = l_Lake_resolveArtifact___lam__0(v___x_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_);
lean_dec_ref(v___y_3733_);
lean_dec_ref(v___y_3732_);
lean_dec_ref(v___y_3731_);
lean_dec(v___y_3730_);
lean_dec(v___y_3729_);
lean_dec_ref(v___x_3728_);
return v_res_3735_;
}
}
LEAN_EXPORT lean_object* l_Lake_resolveArtifact___lam__1(lean_object* v_descr_3736_, lean_object* v___x_3737_, lean_object* v_mtime_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_, lean_object* v___y_3742_, lean_object* v___y_3743_, lean_object* v___y_3744_){
_start:
{
lean_object* v___x_3746_; lean_object* v___x_3747_; 
lean_inc_ref(v___x_3737_);
v___x_3746_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3746_, 0, v_descr_3736_);
lean_ctor_set(v___x_3746_, 1, v___x_3737_);
lean_ctor_set(v___x_3746_, 2, v___x_3737_);
lean_ctor_set(v___x_3746_, 3, v_mtime_3738_);
v___x_3747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3747_, 0, v___x_3746_);
lean_ctor_set(v___x_3747_, 1, v___y_3744_);
return v___x_3747_;
}
}
LEAN_EXPORT lean_object* l_Lake_resolveArtifact___lam__1___boxed(lean_object* v_descr_3748_, lean_object* v___x_3749_, lean_object* v_mtime_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_, lean_object* v___y_3757_){
_start:
{
lean_object* v_res_3758_; 
v_res_3758_ = l_Lake_resolveArtifact___lam__1(v_descr_3748_, v___x_3749_, v_mtime_3750_, v___y_3751_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_, v___y_3756_);
lean_dec_ref(v___y_3755_);
lean_dec_ref(v___y_3754_);
lean_dec(v___y_3753_);
lean_dec(v___y_3752_);
lean_dec_ref(v___y_3751_);
return v_res_3758_;
}
}
static lean_object* _init_l_Lake_resolveArtifact___lam__2___closed__1(void){
_start:
{
lean_object* v___x_3760_; lean_object* v___x_3761_; 
v___x_3760_ = ((lean_object*)(l_Lake_resolveArtifact___lam__2___closed__0));
v___x_3761_ = l_Lake_BuildTrace_nil(v___x_3760_);
return v___x_3761_;
}
}
LEAN_EXPORT lean_object* l_Lake_resolveArtifact___lam__2(lean_object* v___f_3763_, lean_object* v___f_3764_, lean_object* v_____r_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_){
_start:
{
lean_object* v_log_3773_; uint8_t v_action_3774_; uint8_t v_wantsRebuild_3775_; uint8_t v_canceled_3776_; lean_object* v_trace_3777_; lean_object* v_buildTime_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; 
v_log_3773_ = lean_ctor_get(v___y_3771_, 0);
v_action_3774_ = lean_ctor_get_uint8(v___y_3771_, sizeof(void*)*3);
v_wantsRebuild_3775_ = lean_ctor_get_uint8(v___y_3771_, sizeof(void*)*3 + 1);
v_canceled_3776_ = lean_ctor_get_uint8(v___y_3771_, sizeof(void*)*3 + 2);
v_trace_3777_ = lean_ctor_get(v___y_3771_, 1);
v_buildTime_3778_ = lean_ctor_get(v___y_3771_, 2);
v___x_3779_ = lean_obj_once(&l_Lake_resolveArtifact___lam__2___closed__1, &l_Lake_resolveArtifact___lam__2___closed__1_once, _init_l_Lake_resolveArtifact___lam__2___closed__1);
lean_inc_ref(v___y_3770_);
lean_inc_ref(v___y_3769_);
lean_inc(v___y_3768_);
lean_inc(v___y_3767_);
v___x_3780_ = lean_apply_6(v___f_3763_, v___y_3767_, v___y_3768_, v___y_3769_, v___y_3770_, v___x_3779_, lean_box(0));
if (lean_ptr_tag(v___x_3780_) == 0)
{
lean_object* v___x_3782_; uint8_t v_isShared_3783_; uint8_t v_isSharedCheck_3796_; 
lean_inc(v_buildTime_3778_);
lean_inc_ref(v_trace_3777_);
lean_inc_ref(v_log_3773_);
lean_dec_ref(v___y_3766_);
lean_dec_ref(v___f_3764_);
v_isSharedCheck_3796_ = !lean_is_exclusive(v___y_3771_);
if (v_isSharedCheck_3796_ == 0)
{
lean_object* v_unused_3797_; lean_object* v_unused_3798_; lean_object* v_unused_3799_; 
v_unused_3797_ = lean_ctor_get(v___y_3771_, 2);
lean_dec(v_unused_3797_);
v_unused_3798_ = lean_ctor_get(v___y_3771_, 1);
lean_dec(v_unused_3798_);
v_unused_3799_ = lean_ctor_get(v___y_3771_, 0);
lean_dec(v_unused_3799_);
v___x_3782_ = v___y_3771_;
v_isShared_3783_ = v_isSharedCheck_3796_;
goto v_resetjp_3781_;
}
else
{
lean_dec(v___y_3771_);
v___x_3782_ = lean_box(0);
v_isShared_3783_ = v_isSharedCheck_3796_;
goto v_resetjp_3781_;
}
v_resetjp_3781_:
{
lean_object* v_a_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; uint8_t v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3793_; 
v_a_3784_ = lean_ctor_get(v___x_3780_, 0);
lean_inc(v_a_3784_);
lean_dec_ref_known(v___x_3780_, 1);
v___x_3785_ = ((lean_object*)(l_Lake_resolveArtifact___lam__2___closed__2));
v___x_3786_ = lean_io_error_to_string(v_a_3784_);
v___x_3787_ = lean_string_append(v___x_3785_, v___x_3786_);
lean_dec_ref(v___x_3786_);
v___x_3788_ = 3;
v___x_3789_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3789_, 0, v___x_3787_);
lean_ctor_set_uint8(v___x_3789_, sizeof(void*)*1, v___x_3788_);
v___x_3790_ = lean_array_get_size(v_log_3773_);
v___x_3791_ = lean_array_push(v_log_3773_, v___x_3789_);
if (v_isShared_3783_ == 0)
{
lean_ctor_set(v___x_3782_, 0, v___x_3791_);
v___x_3793_ = v___x_3782_;
goto v_reusejp_3792_;
}
else
{
lean_object* v_reuseFailAlloc_3795_; 
v_reuseFailAlloc_3795_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3795_, 0, v___x_3791_);
lean_ctor_set(v_reuseFailAlloc_3795_, 1, v_trace_3777_);
lean_ctor_set(v_reuseFailAlloc_3795_, 2, v_buildTime_3778_);
lean_ctor_set_uint8(v_reuseFailAlloc_3795_, sizeof(void*)*3, v_action_3774_);
lean_ctor_set_uint8(v_reuseFailAlloc_3795_, sizeof(void*)*3 + 1, v_wantsRebuild_3775_);
lean_ctor_set_uint8(v_reuseFailAlloc_3795_, sizeof(void*)*3 + 2, v_canceled_3776_);
v___x_3793_ = v_reuseFailAlloc_3795_;
goto v_reusejp_3792_;
}
v_reusejp_3792_:
{
lean_object* v___x_3794_; 
v___x_3794_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3794_, 0, v___x_3790_);
lean_ctor_set(v___x_3794_, 1, v___x_3793_);
return v___x_3794_;
}
}
}
else
{
lean_object* v_a_3800_; lean_object* v___x_3801_; 
v_a_3800_ = lean_ctor_get(v___x_3780_, 0);
lean_inc(v_a_3800_);
lean_dec_ref_known(v___x_3780_, 1);
lean_inc_ref(v___y_3770_);
lean_inc_ref(v___y_3769_);
lean_inc(v___y_3768_);
lean_inc(v___y_3767_);
v___x_3801_ = lean_apply_8(v___f_3764_, v_a_3800_, v___y_3766_, v___y_3767_, v___y_3768_, v___y_3769_, v___y_3770_, v___y_3771_, lean_box(0));
return v___x_3801_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_resolveArtifact___lam__2___boxed(lean_object* v___f_3802_, lean_object* v___f_3803_, lean_object* v_____r_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_, lean_object* v___y_3807_, lean_object* v___y_3808_, lean_object* v___y_3809_, lean_object* v___y_3810_, lean_object* v___y_3811_){
_start:
{
lean_object* v_res_3812_; 
v_res_3812_ = l_Lake_resolveArtifact___lam__2(v___f_3802_, v___f_3803_, v_____r_3804_, v___y_3805_, v___y_3806_, v___y_3807_, v___y_3808_, v___y_3809_, v___y_3810_);
lean_dec_ref(v___y_3809_);
lean_dec_ref(v___y_3808_);
lean_dec(v___y_3807_);
lean_dec(v___y_3806_);
return v_res_3812_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_resolveArtifact_spec__0(lean_object* v___x_3816_, lean_object* v_as_3817_, size_t v_sz_3818_, size_t v_i_3819_, lean_object* v_b_3820_){
_start:
{
uint8_t v___x_3821_; 
v___x_3821_ = lean_usize_dec_lt(v_i_3819_, v_sz_3818_);
if (v___x_3821_ == 0)
{
lean_inc_ref(v_b_3820_);
return v_b_3820_;
}
else
{
lean_object* v_a_3822_; lean_object* v_cacheServices_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; 
v_a_3822_ = lean_array_uget_borrowed(v_as_3817_, v_i_3819_);
v_cacheServices_3823_ = lean_ctor_get(v_a_3822_, 18);
v___x_3824_ = lean_box(0);
v___x_3825_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_cacheServices_3823_, v___x_3816_);
if (!lean_is_scalar(v___x_3825_))
{
lean_object* v___x_3830_; lean_object* v___x_3831_; 
v___x_3830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3830_, 0, v___x_3825_);
v___x_3831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3831_, 0, v___x_3830_);
lean_ctor_set(v___x_3831_, 1, v___x_3824_);
return v___x_3831_;
}
else
{
lean_object* v___x_3826_; size_t v___x_3827_; size_t v___x_3828_; 
v___x_3826_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_resolveArtifact_spec__0___closed__0));
v___x_3827_ = ((size_t)1ULL);
v___x_3828_ = lean_usize_add(v_i_3819_, v___x_3827_);
v_i_3819_ = v___x_3828_;
v_b_3820_ = v___x_3826_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_resolveArtifact_spec__0___boxed(lean_object* v___x_3832_, lean_object* v_as_3833_, lean_object* v_sz_3834_, lean_object* v_i_3835_, lean_object* v_b_3836_){
_start:
{
size_t v_sz_boxed_3837_; size_t v_i_boxed_3838_; lean_object* v_res_3839_; 
v_sz_boxed_3837_ = lean_unbox_usize(v_sz_3834_);
lean_dec(v_sz_3834_);
v_i_boxed_3838_ = lean_unbox_usize(v_i_3835_);
lean_dec(v_i_3835_);
v_res_3839_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_resolveArtifact_spec__0(v___x_3832_, v_as_3833_, v_sz_boxed_3837_, v_i_boxed_3838_, v_b_3836_);
lean_dec_ref(v_b_3836_);
lean_dec_ref(v_as_3833_);
lean_dec(v___x_3832_);
return v_res_3839_;
}
}
LEAN_EXPORT lean_object* l_Lake_resolveArtifact(lean_object* v_descr_3851_, lean_object* v_service_x3f_3852_, lean_object* v_scope_x3f_3853_, uint8_t v_exe_3854_, lean_object* v_a_3855_, lean_object* v_a_3856_, lean_object* v_a_3857_, lean_object* v_a_3858_, lean_object* v_a_3859_, lean_object* v_a_3860_){
_start:
{
lean_object* v___y_3863_; lean_object* v_a_3864_; lean_object* v___y_3867_; lean_object* v___y_3868_; lean_object* v_log_3870_; uint8_t v_action_3871_; uint8_t v_wantsRebuild_3872_; uint8_t v_canceled_3873_; lean_object* v_trace_3874_; lean_object* v_buildTime_3875_; lean_object* v___y_3877_; uint8_t v___y_3878_; lean_object* v___y_3879_; lean_object* v_toContext_3886_; lean_object* v_lakeConfig_3887_; lean_object* v_lakeCache_3888_; lean_object* v_packages_3889_; uint64_t v_hash_3890_; lean_object* v_ext_3891_; lean_object* v___y_3893_; uint8_t v___y_3894_; lean_object* v___y_3895_; lean_object* v___y_3896_; lean_object* v_val_3897_; lean_object* v___x_3937_; lean_object* v___x_3938_; lean_object* v___y_3940_; lean_object* v___x_3992_; lean_object* v___x_3993_; uint8_t v___x_3994_; 
v_log_3870_ = lean_ctor_get(v_a_3860_, 0);
v_action_3871_ = lean_ctor_get_uint8(v_a_3860_, sizeof(void*)*3);
v_wantsRebuild_3872_ = lean_ctor_get_uint8(v_a_3860_, sizeof(void*)*3 + 1);
v_canceled_3873_ = lean_ctor_get_uint8(v_a_3860_, sizeof(void*)*3 + 2);
v_trace_3874_ = lean_ctor_get(v_a_3860_, 1);
v_buildTime_3875_ = lean_ctor_get(v_a_3860_, 2);
v_toContext_3886_ = lean_ctor_get(v_a_3859_, 1);
v_lakeConfig_3887_ = lean_ctor_get(v_toContext_3886_, 1);
v_lakeCache_3888_ = lean_ctor_get(v_toContext_3886_, 2);
v_packages_3889_ = lean_ctor_get(v_toContext_3886_, 4);
v_hash_3890_ = lean_ctor_get_uint64(v_descr_3851_, sizeof(void*)*1);
v_ext_3891_ = lean_ctor_get(v_descr_3851_, 0);
v___x_3937_ = ((lean_object*)(l_Lake_Cache_saveArtifact___closed__1));
lean_inc_ref(v_lakeCache_3888_);
v___x_3938_ = l_System_FilePath_join(v_lakeCache_3888_, v___x_3937_);
v___x_3992_ = lean_string_utf8_byte_size(v_ext_3891_);
v___x_3993_ = lean_unsigned_to_nat(0u);
v___x_3994_ = lean_nat_dec_eq(v___x_3992_, v___x_3993_);
if (v___x_3994_ == 0)
{
lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; 
v___x_3995_ = l_Lake_lowerHexUInt64(v_hash_3890_);
v___x_3996_ = ((lean_object*)(l_Lake_instToOutputJsonArtifact___lam__0___closed__0));
v___x_3997_ = lean_string_append(v___x_3995_, v___x_3996_);
v___x_3998_ = lean_string_append(v___x_3997_, v_ext_3891_);
v___y_3940_ = v___x_3998_;
goto v___jp_3939_;
}
else
{
lean_object* v___x_3999_; 
v___x_3999_ = l_Lake_lowerHexUInt64(v_hash_3890_);
v___y_3940_ = v___x_3999_;
goto v___jp_3939_;
}
v___jp_3862_:
{
lean_object* v___x_3865_; 
v___x_3865_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3865_, 0, v___y_3863_);
lean_ctor_set(v___x_3865_, 1, v_a_3864_);
return v___x_3865_;
}
v___jp_3866_:
{
if (lean_ptr_tag(v___y_3868_) == 0)
{
lean_dec(v___y_3867_);
return v___y_3868_;
}
else
{
lean_object* v_a_3869_; 
v_a_3869_ = lean_ctor_get(v___y_3868_, 1);
lean_inc(v_a_3869_);
lean_dec_ref_known(v___y_3868_, 2);
v___y_3863_ = v___y_3867_;
v_a_3864_ = v_a_3869_;
goto v___jp_3862_;
}
}
v___jp_3876_:
{
lean_object* v___x_3880_; lean_object* v___x_3881_; uint8_t v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; 
v___x_3880_ = ((lean_object*)(l_Lake_resolveArtifact___closed__0));
v___x_3881_ = lean_string_append(v___x_3880_, v___y_3879_);
lean_dec_ref(v___y_3879_);
v___x_3882_ = 3;
v___x_3883_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3883_, 0, v___x_3881_);
lean_ctor_set_uint8(v___x_3883_, sizeof(void*)*1, v___x_3882_);
v___x_3884_ = lean_array_push(v_log_3870_, v___x_3883_);
v___x_3885_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_3885_, 0, v___x_3884_);
lean_ctor_set(v___x_3885_, 1, v_trace_3874_);
lean_ctor_set(v___x_3885_, 2, v_buildTime_3875_);
lean_ctor_set_uint8(v___x_3885_, sizeof(void*)*3, v___y_3878_);
lean_ctor_set_uint8(v___x_3885_, sizeof(void*)*3 + 1, v_wantsRebuild_3872_);
lean_ctor_set_uint8(v___x_3885_, sizeof(void*)*3 + 2, v_canceled_3873_);
v___y_3863_ = v___y_3877_;
v_a_3864_ = v___x_3885_;
goto v___jp_3862_;
}
v___jp_3892_:
{
if (lean_obj_tag(v_scope_x3f_3853_) == 1)
{
lean_object* v_val_3898_; lean_object* v___x_3899_; lean_object* v___x_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; uint8_t v___x_3909_; lean_object* v___x_3910_; lean_object* v___x_3911_; lean_object* v___x_3912_; 
v_val_3898_ = lean_ctor_get(v_scope_x3f_3853_, 0);
lean_inc(v_val_3898_);
lean_dec_ref_known(v_scope_x3f_3853_, 1);
v___x_3899_ = l_Lake_CacheService_artifactUrl(v_hash_3890_, v_val_3897_, v_val_3898_);
v___x_3900_ = ((lean_object*)(l_Lake_resolveArtifact___closed__1));
v___x_3901_ = l_Lake_lowerHexUInt64(v_hash_3890_);
v___x_3902_ = lean_string_append(v___x_3900_, v___x_3901_);
lean_dec_ref(v___x_3901_);
v___x_3903_ = ((lean_object*)(l_Lake_resolveArtifact___closed__2));
v___x_3904_ = lean_string_append(v___x_3902_, v___x_3903_);
v___x_3905_ = lean_string_append(v___x_3904_, v___y_3895_);
v___x_3906_ = ((lean_object*)(l_Lake_resolveArtifact___closed__3));
v___x_3907_ = lean_string_append(v___x_3905_, v___x_3906_);
v___x_3908_ = lean_string_append(v___x_3907_, v___x_3899_);
v___x_3909_ = 0;
v___x_3910_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3910_, 0, v___x_3908_);
lean_ctor_set_uint8(v___x_3910_, sizeof(void*)*1, v___x_3909_);
v___x_3911_ = lean_array_push(v_log_3870_, v___x_3910_);
lean_inc_ref(v___y_3895_);
v___x_3912_ = l_Lake_downloadArtifactCore(v_hash_3890_, v___x_3899_, v___y_3895_, v___x_3911_);
if (lean_ptr_tag(v___x_3912_) == 0)
{
lean_object* v_a_3913_; uint8_t v___x_3914_; uint8_t v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v___y_3918_; uint8_t v___y_3919_; 
v_a_3913_ = lean_ctor_get(v___x_3912_, 1);
lean_inc(v_a_3913_);
lean_dec_ref_known(v___x_3912_, 2);
v___x_3914_ = 1;
v___x_3915_ = 0;
v___x_3916_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v___x_3916_, 0, v___x_3914_);
lean_ctor_set_uint8(v___x_3916_, 1, v___x_3915_);
lean_ctor_set_uint8(v___x_3916_, 2, v_exe_3854_);
lean_inc_ref_n(v___x_3916_, 2);
v___x_3917_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3917_, 0, v___x_3916_);
lean_ctor_set(v___x_3917_, 1, v___x_3916_);
lean_ctor_set(v___x_3917_, 2, v___x_3916_);
{
struct lean_results_1 _res = l_IO_setAccessRights(v___y_3895_, v___x_3917_);
v___y_3918_ = _res.v0;
v___y_3919_ = _res.v1;
}
lean_dec_ref_known(v___x_3917_, 3);
lean_dec_ref(v___y_3895_);
if (v___y_3919_ == 0)
{
lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; 
lean_dec(v___y_3918_);
v___x_3920_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_3920_, 0, v_a_3913_);
lean_ctor_set(v___x_3920_, 1, v_trace_3874_);
lean_ctor_set(v___x_3920_, 2, v_buildTime_3875_);
lean_ctor_set_uint8(v___x_3920_, sizeof(void*)*3, v___y_3894_);
lean_ctor_set_uint8(v___x_3920_, sizeof(void*)*3 + 1, v_wantsRebuild_3872_);
lean_ctor_set_uint8(v___x_3920_, sizeof(void*)*3 + 2, v_canceled_3873_);
v___x_3921_ = lean_box(0);
lean_inc_ref(v_a_3859_);
lean_inc_ref(v_a_3858_);
lean_inc(v_a_3857_);
lean_inc(v_a_3856_);
v___x_3922_ = lean_apply_8(v___y_3896_, v___x_3921_, v_a_3855_, v_a_3856_, v_a_3857_, v_a_3858_, v_a_3859_, v___x_3920_, lean_box(0));
v___y_3867_ = v___y_3893_;
v___y_3868_ = v___x_3922_;
goto v___jp_3866_;
}
else
{
lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; uint8_t v___x_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; 
v___x_3923_ = ((lean_object*)(l_Lake_resolveArtifact___closed__4));
v___x_3924_ = lean_io_error_to_string(v___y_3918_);
v___x_3925_ = lean_string_append(v___x_3923_, v___x_3924_);
lean_dec_ref(v___x_3924_);
v___x_3926_ = 2;
v___x_3927_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3927_, 0, v___x_3925_);
lean_ctor_set_uint8(v___x_3927_, sizeof(void*)*1, v___x_3926_);
v___x_3928_ = lean_box(0);
v___x_3929_ = lean_array_push(v_a_3913_, v___x_3927_);
v___x_3930_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_3930_, 0, v___x_3929_);
lean_ctor_set(v___x_3930_, 1, v_trace_3874_);
lean_ctor_set(v___x_3930_, 2, v_buildTime_3875_);
lean_ctor_set_uint8(v___x_3930_, sizeof(void*)*3, v___y_3894_);
lean_ctor_set_uint8(v___x_3930_, sizeof(void*)*3 + 1, v_wantsRebuild_3872_);
lean_ctor_set_uint8(v___x_3930_, sizeof(void*)*3 + 2, v_canceled_3873_);
lean_inc_ref(v_a_3859_);
lean_inc_ref(v_a_3858_);
lean_inc(v_a_3857_);
lean_inc(v_a_3856_);
v___x_3931_ = lean_apply_8(v___y_3896_, v___x_3928_, v_a_3855_, v_a_3856_, v_a_3857_, v_a_3858_, v_a_3859_, v___x_3930_, lean_box(0));
v___y_3867_ = v___y_3893_;
v___y_3868_ = v___x_3931_;
goto v___jp_3866_;
}
}
else
{
lean_object* v_a_3932_; lean_object* v___x_3933_; 
lean_dec_ref(v___y_3896_);
lean_dec_ref(v___y_3895_);
lean_dec_ref(v_a_3855_);
v_a_3932_ = lean_ctor_get(v___x_3912_, 1);
lean_inc(v_a_3932_);
lean_dec_ref_known(v___x_3912_, 2);
v___x_3933_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_3933_, 0, v_a_3932_);
lean_ctor_set(v___x_3933_, 1, v_trace_3874_);
lean_ctor_set(v___x_3933_, 2, v_buildTime_3875_);
lean_ctor_set_uint8(v___x_3933_, sizeof(void*)*3, v___y_3894_);
lean_ctor_set_uint8(v___x_3933_, sizeof(void*)*3 + 1, v_wantsRebuild_3872_);
lean_ctor_set_uint8(v___x_3933_, sizeof(void*)*3 + 2, v_canceled_3873_);
v___y_3863_ = v___y_3893_;
v_a_3864_ = v___x_3933_;
goto v___jp_3862_;
}
}
else
{
lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; 
lean_dec_ref(v_val_3897_);
lean_dec_ref(v___y_3896_);
lean_dec_ref(v___y_3895_);
lean_dec_ref(v_a_3855_);
lean_dec(v_scope_x3f_3853_);
v___x_3934_ = ((lean_object*)(l_Lake_resolveArtifact___closed__6));
v___x_3935_ = lean_array_push(v_log_3870_, v___x_3934_);
v___x_3936_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_3936_, 0, v___x_3935_);
lean_ctor_set(v___x_3936_, 1, v_trace_3874_);
lean_ctor_set(v___x_3936_, 2, v_buildTime_3875_);
lean_ctor_set_uint8(v___x_3936_, sizeof(void*)*3, v___y_3894_);
lean_ctor_set_uint8(v___x_3936_, sizeof(void*)*3 + 1, v_wantsRebuild_3872_);
lean_ctor_set_uint8(v___x_3936_, sizeof(void*)*3 + 2, v_canceled_3873_);
v___y_3863_ = v___y_3893_;
v_a_3864_ = v___x_3936_;
goto v___jp_3862_;
}
}
v___jp_3939_:
{
lean_object* v___x_3941_; lean_object* v___f_3942_; lean_object* v___f_3943_; lean_object* v___f_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; 
v___x_3941_ = l_Lake_joinRelative(v___x_3938_, v___y_3940_);
lean_inc_ref_n(v___x_3941_, 2);
v___f_3942_ = lean_alloc_closure((void*)(l_Lake_resolveArtifact___lam__0___boxed), 7, 1);
lean_closure_set(v___f_3942_, 0, v___x_3941_);
lean_inc_ref(v_descr_3851_);
v___f_3943_ = lean_alloc_closure((void*)(l_Lake_resolveArtifact___lam__1___boxed), 10, 2);
lean_closure_set(v___f_3943_, 0, v_descr_3851_);
lean_closure_set(v___f_3943_, 1, v___x_3941_);
v___f_3944_ = lean_alloc_closure((void*)(l_Lake_resolveArtifact___lam__2___boxed), 10, 2);
lean_closure_set(v___f_3944_, 0, v___f_3942_);
lean_closure_set(v___f_3944_, 1, v___f_3943_);
v___x_3945_ = lean_obj_once(&l_Lake_resolveArtifact___lam__2___closed__1, &l_Lake_resolveArtifact___lam__2___closed__1_once, _init_l_Lake_resolveArtifact___lam__2___closed__1);
v___x_3946_ = l_Lake_resolveArtifact___lam__0(v___x_3941_, v_a_3856_, v_a_3857_, v_a_3858_, v_a_3859_, v___x_3945_);
if (lean_ptr_tag(v___x_3946_) == 0)
{
lean_object* v___x_3948_; uint8_t v_isShared_3949_; uint8_t v_isSharedCheck_3986_; 
lean_inc(v_buildTime_3875_);
lean_inc_ref(v_trace_3874_);
lean_inc_ref(v_log_3870_);
lean_dec_ref(v_descr_3851_);
v_isSharedCheck_3986_ = !lean_is_exclusive(v_a_3860_);
if (v_isSharedCheck_3986_ == 0)
{
lean_object* v_unused_3987_; lean_object* v_unused_3988_; lean_object* v_unused_3989_; 
v_unused_3987_ = lean_ctor_get(v_a_3860_, 2);
lean_dec(v_unused_3987_);
v_unused_3988_ = lean_ctor_get(v_a_3860_, 1);
lean_dec(v_unused_3988_);
v_unused_3989_ = lean_ctor_get(v_a_3860_, 0);
lean_dec(v_unused_3989_);
v___x_3948_ = v_a_3860_;
v_isShared_3949_ = v_isSharedCheck_3986_;
goto v_resetjp_3947_;
}
else
{
lean_dec(v_a_3860_);
v___x_3948_ = lean_box(0);
v_isShared_3949_ = v_isSharedCheck_3986_;
goto v_resetjp_3947_;
}
v_resetjp_3947_:
{
lean_object* v_a_3950_; 
v_a_3950_ = lean_ctor_get(v___x_3946_, 0);
lean_inc(v_a_3950_);
lean_dec_ref_known(v___x_3946_, 1);
if (lean_obj_tag(v_a_3950_) == 11)
{
lean_object* v___x_3951_; 
lean_dec_ref_known(v_a_3950_, 2);
v___x_3951_ = lean_array_get_size(v_log_3870_);
if (lean_obj_tag(v_service_x3f_3852_) == 1)
{
lean_object* v_val_3952_; lean_object* v_cacheServices_3953_; uint8_t v___x_3954_; uint8_t v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; 
lean_del_object(v___x_3948_);
v_val_3952_ = lean_ctor_get(v_service_x3f_3852_, 0);
lean_inc_n(v_val_3952_, 2);
lean_dec_ref_known(v_service_x3f_3852_, 1);
v_cacheServices_3953_ = lean_ctor_get(v_lakeConfig_3887_, 3);
v___x_3954_ = 4;
v___x_3955_ = l_Lake_JobAction_merge(v_action_3871_, v___x_3954_);
v___x_3956_ = lean_box(0);
v___x_3957_ = l_Lean_Name_str___override(v___x_3956_, v_val_3952_);
v___x_3958_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_cacheServices_3953_, v___x_3957_);
if (!lean_is_scalar(v___x_3958_))
{
lean_object* v_val_3966_; 
lean_dec(v___x_3957_);
lean_dec(v_val_3952_);
v_val_3966_ = lean_ctor_get(v___x_3958_, 0);
lean_inc(v_val_3966_);
lean_dec_ref_known(v___x_3958_, 1);
v___y_3893_ = v___x_3951_;
v___y_3894_ = v___x_3955_;
v___y_3895_ = v___x_3941_;
v___y_3896_ = v___f_3944_;
v_val_3897_ = v_val_3966_;
goto v___jp_3892_;
}
else
{
lean_object* v___x_3959_; size_t v_sz_3960_; size_t v___x_3961_; lean_object* v___x_3962_; lean_object* v_fst_3963_; 
v___x_3959_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_resolveArtifact_spec__0___closed__0));
v_sz_3960_ = lean_array_size(v_packages_3889_);
v___x_3961_ = ((size_t)0ULL);
v___x_3962_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_resolveArtifact_spec__0(v___x_3957_, v_packages_3889_, v_sz_3960_, v___x_3961_, v___x_3959_);
lean_dec(v___x_3957_);
v_fst_3963_ = lean_ctor_get(v___x_3962_, 0);
lean_inc(v_fst_3963_);
lean_dec_ref(v___x_3962_);
if (!lean_is_scalar(v_fst_3963_))
{
lean_object* v_val_3964_; 
v_val_3964_ = lean_ctor_get(v_fst_3963_, 0);
lean_inc(v_val_3964_);
lean_dec_ref_known(v_fst_3963_, 1);
if (lean_obj_tag(v_val_3964_) == 1)
{
lean_object* v_val_3965_; 
lean_dec(v_val_3952_);
v_val_3965_ = lean_ctor_get(v_val_3964_, 0);
lean_inc(v_val_3965_);
lean_dec_ref_known(v_val_3964_, 1);
v___y_3893_ = v___x_3951_;
v___y_3894_ = v___x_3955_;
v___y_3895_ = v___x_3941_;
v___y_3896_ = v___f_3944_;
v_val_3897_ = v_val_3965_;
goto v___jp_3892_;
}
else
{
lean_dec(v_val_3964_);
lean_dec_ref(v___f_3944_);
lean_dec_ref(v___x_3941_);
lean_dec_ref(v_a_3855_);
lean_dec(v_scope_x3f_3853_);
v___y_3877_ = v___x_3951_;
v___y_3878_ = v___x_3955_;
v___y_3879_ = v_val_3952_;
goto v___jp_3876_;
}
}
else
{
lean_dec_ref(v___f_3944_);
lean_dec_ref(v___x_3941_);
lean_dec_ref(v_a_3855_);
lean_dec(v_scope_x3f_3853_);
v___y_3877_ = v___x_3951_;
v___y_3878_ = v___x_3955_;
v___y_3879_ = v_val_3952_;
goto v___jp_3876_;
}
}
}
else
{
lean_object* v___x_3967_; lean_object* v___x_3968_; uint8_t v___x_3969_; lean_object* v___x_3970_; lean_object* v___x_3971_; lean_object* v___x_3973_; 
lean_dec_ref(v___f_3944_);
lean_dec_ref(v_a_3855_);
lean_dec(v_scope_x3f_3853_);
lean_dec(v_service_x3f_3852_);
v___x_3967_ = ((lean_object*)(l_Lake_resolveArtifact___closed__7));
v___x_3968_ = lean_string_append(v___x_3967_, v___x_3941_);
lean_dec_ref(v___x_3941_);
v___x_3969_ = 3;
v___x_3970_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3970_, 0, v___x_3968_);
lean_ctor_set_uint8(v___x_3970_, sizeof(void*)*1, v___x_3969_);
v___x_3971_ = lean_array_push(v_log_3870_, v___x_3970_);
if (v_isShared_3949_ == 0)
{
lean_ctor_set(v___x_3948_, 0, v___x_3971_);
v___x_3973_ = v___x_3948_;
goto v_reusejp_3972_;
}
else
{
lean_object* v_reuseFailAlloc_3974_; 
v_reuseFailAlloc_3974_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3974_, 0, v___x_3971_);
lean_ctor_set(v_reuseFailAlloc_3974_, 1, v_trace_3874_);
lean_ctor_set(v_reuseFailAlloc_3974_, 2, v_buildTime_3875_);
lean_ctor_set_uint8(v_reuseFailAlloc_3974_, sizeof(void*)*3, v_action_3871_);
lean_ctor_set_uint8(v_reuseFailAlloc_3974_, sizeof(void*)*3 + 1, v_wantsRebuild_3872_);
lean_ctor_set_uint8(v_reuseFailAlloc_3974_, sizeof(void*)*3 + 2, v_canceled_3873_);
v___x_3973_ = v_reuseFailAlloc_3974_;
goto v_reusejp_3972_;
}
v_reusejp_3972_:
{
v___y_3863_ = v___x_3951_;
v_a_3864_ = v___x_3973_;
goto v___jp_3862_;
}
}
}
else
{
lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; uint8_t v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3983_; 
lean_dec_ref(v___f_3944_);
lean_dec_ref(v___x_3941_);
lean_dec_ref(v_a_3855_);
lean_dec(v_scope_x3f_3853_);
lean_dec(v_service_x3f_3852_);
v___x_3975_ = ((lean_object*)(l_Lake_resolveArtifact___closed__8));
v___x_3976_ = lean_io_error_to_string(v_a_3950_);
v___x_3977_ = lean_string_append(v___x_3975_, v___x_3976_);
lean_dec_ref(v___x_3976_);
v___x_3978_ = 3;
v___x_3979_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3979_, 0, v___x_3977_);
lean_ctor_set_uint8(v___x_3979_, sizeof(void*)*1, v___x_3978_);
v___x_3980_ = lean_array_get_size(v_log_3870_);
v___x_3981_ = lean_array_push(v_log_3870_, v___x_3979_);
if (v_isShared_3949_ == 0)
{
lean_ctor_set(v___x_3948_, 0, v___x_3981_);
v___x_3983_ = v___x_3948_;
goto v_reusejp_3982_;
}
else
{
lean_object* v_reuseFailAlloc_3985_; 
v_reuseFailAlloc_3985_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3985_, 0, v___x_3981_);
lean_ctor_set(v_reuseFailAlloc_3985_, 1, v_trace_3874_);
lean_ctor_set(v_reuseFailAlloc_3985_, 2, v_buildTime_3875_);
lean_ctor_set_uint8(v_reuseFailAlloc_3985_, sizeof(void*)*3, v_action_3871_);
lean_ctor_set_uint8(v_reuseFailAlloc_3985_, sizeof(void*)*3 + 1, v_wantsRebuild_3872_);
lean_ctor_set_uint8(v_reuseFailAlloc_3985_, sizeof(void*)*3 + 2, v_canceled_3873_);
v___x_3983_ = v_reuseFailAlloc_3985_;
goto v_reusejp_3982_;
}
v_reusejp_3982_:
{
lean_object* v___x_3984_; 
v___x_3984_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3984_, 0, v___x_3980_);
lean_ctor_set(v___x_3984_, 1, v___x_3983_);
return v___x_3984_;
}
}
}
}
else
{
lean_object* v_a_3990_; lean_object* v___x_3991_; 
lean_dec_ref(v___f_3944_);
lean_dec(v_scope_x3f_3853_);
lean_dec(v_service_x3f_3852_);
v_a_3990_ = lean_ctor_get(v___x_3946_, 0);
lean_inc(v_a_3990_);
lean_dec_ref_known(v___x_3946_, 1);
v___x_3991_ = l_Lake_resolveArtifact___lam__1(v_descr_3851_, v___x_3941_, v_a_3990_, v_a_3855_, v_a_3856_, v_a_3857_, v_a_3858_, v_a_3859_, v_a_3860_);
lean_dec_ref(v_a_3855_);
return v___x_3991_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_resolveArtifact___boxed(lean_object* v_descr_4000_, lean_object* v_service_x3f_4001_, lean_object* v_scope_x3f_4002_, lean_object* v_exe_4003_, lean_object* v_a_4004_, lean_object* v_a_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_, lean_object* v_a_4008_, lean_object* v_a_4009_, lean_object* v_a_4010_){
_start:
{
uint8_t v_exe_boxed_4011_; lean_object* v_res_4012_; 
v_exe_boxed_4011_ = lean_unbox(v_exe_4003_);
v_res_4012_ = l_Lake_resolveArtifact(v_descr_4000_, v_service_x3f_4001_, v_scope_x3f_4002_, v_exe_boxed_4011_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_);
lean_dec_ref(v_a_4008_);
lean_dec_ref(v_a_4007_);
lean_dec(v_a_4006_);
lean_dec(v_a_4005_);
return v_res_4012_;
}
}
LEAN_EXPORT lean_object* l_Lake_resolveArtifactOutput(lean_object* v_out_4015_, uint8_t v_exe_4016_, lean_object* v_a_4017_, lean_object* v_a_4018_, lean_object* v_a_4019_, lean_object* v_a_4020_, lean_object* v_a_4021_, lean_object* v_a_4022_){
_start:
{
lean_object* v_data_4024_; lean_object* v_service_x3f_4025_; lean_object* v_scope_x3f_4026_; lean_object* v___y_4027_; uint8_t v___y_4028_; 
v_data_4024_ = lean_ctor_get(v_out_4015_, 0);
lean_inc(v_data_4024_);
v_service_x3f_4025_ = lean_ctor_get(v_out_4015_, 1);
lean_inc(v_service_x3f_4025_);
v_scope_x3f_4026_ = lean_ctor_get(v_out_4015_, 2);
lean_inc(v_scope_x3f_4026_);
lean_dec_ref(v_out_4015_);
{
struct lean_results_1 _res = l_Lake_ArtifactDescr_fromJson_x3f(v_data_4024_);
v___y_4027_ = _res.v0;
v___y_4028_ = _res.v1;
}
if (v___y_4028_ == 0)
{
lean_object* v_log_4029_; uint8_t v_action_4030_; uint8_t v_wantsRebuild_4031_; uint8_t v_canceled_4032_; lean_object* v_trace_4033_; lean_object* v_buildTime_4034_; lean_object* v___x_4036_; uint8_t v_isShared_4037_; uint8_t v_isSharedCheck_4056_; 
lean_dec(v_scope_x3f_4026_);
lean_dec(v_service_x3f_4025_);
lean_dec_ref(v_a_4017_);
v_log_4029_ = lean_ctor_get(v_a_4022_, 0);
v_action_4030_ = lean_ctor_get_uint8(v_a_4022_, sizeof(void*)*3);
v_wantsRebuild_4031_ = lean_ctor_get_uint8(v_a_4022_, sizeof(void*)*3 + 1);
v_canceled_4032_ = lean_ctor_get_uint8(v_a_4022_, sizeof(void*)*3 + 2);
v_trace_4033_ = lean_ctor_get(v_a_4022_, 1);
v_buildTime_4034_ = lean_ctor_get(v_a_4022_, 2);
v_isSharedCheck_4056_ = !lean_is_exclusive(v_a_4022_);
if (v_isSharedCheck_4056_ == 0)
{
v___x_4036_ = v_a_4022_;
v_isShared_4037_ = v_isSharedCheck_4056_;
goto v_resetjp_4035_;
}
else
{
lean_inc(v_buildTime_4034_);
lean_inc(v_trace_4033_);
lean_inc(v_log_4029_);
lean_dec(v_a_4022_);
v___x_4036_ = lean_box(0);
v_isShared_4037_ = v_isSharedCheck_4056_;
goto v_resetjp_4035_;
}
v_resetjp_4035_:
{
lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4041_; lean_object* v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; uint8_t v___x_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v___x_4051_; lean_object* v___x_4053_; 
v___x_4038_ = ((lean_object*)(l_Lake_resolveArtifactOutput___closed__0));
v___x_4039_ = l_Lean_Json_render(v_data_4024_);
v___x_4040_ = lean_unsigned_to_nat(80u);
v___x_4041_ = lean_unsigned_to_nat(2u);
v___x_4042_ = lean_unsigned_to_nat(0u);
v___x_4043_ = l_Std_Format_pretty(v___x_4039_, v___x_4040_, v___x_4041_, v___x_4042_);
v___x_4044_ = lean_string_append(v___x_4038_, v___x_4043_);
lean_dec_ref(v___x_4043_);
v___x_4045_ = ((lean_object*)(l_Lake_resolveArtifactOutput___closed__1));
v___x_4046_ = lean_string_append(v___x_4044_, v___x_4045_);
v___x_4047_ = lean_string_append(v___x_4046_, v___y_4027_);
lean_dec(v___y_4027_);
v___x_4048_ = 3;
v___x_4049_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4049_, 0, v___x_4047_);
lean_ctor_set_uint8(v___x_4049_, sizeof(void*)*1, v___x_4048_);
v___x_4050_ = lean_array_get_size(v_log_4029_);
v___x_4051_ = lean_array_push(v_log_4029_, v___x_4049_);
if (v_isShared_4037_ == 0)
{
lean_ctor_set(v___x_4036_, 0, v___x_4051_);
v___x_4053_ = v___x_4036_;
goto v_reusejp_4052_;
}
else
{
lean_object* v_reuseFailAlloc_4055_; 
v_reuseFailAlloc_4055_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4055_, 0, v___x_4051_);
lean_ctor_set(v_reuseFailAlloc_4055_, 1, v_trace_4033_);
lean_ctor_set(v_reuseFailAlloc_4055_, 2, v_buildTime_4034_);
lean_ctor_set_uint8(v_reuseFailAlloc_4055_, sizeof(void*)*3, v_action_4030_);
lean_ctor_set_uint8(v_reuseFailAlloc_4055_, sizeof(void*)*3 + 1, v_wantsRebuild_4031_);
lean_ctor_set_uint8(v_reuseFailAlloc_4055_, sizeof(void*)*3 + 2, v_canceled_4032_);
v___x_4053_ = v_reuseFailAlloc_4055_;
goto v_reusejp_4052_;
}
v_reusejp_4052_:
{
lean_object* v___x_4054_; 
v___x_4054_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4054_, 0, v___x_4050_);
lean_ctor_set(v___x_4054_, 1, v___x_4053_);
return v___x_4054_;
}
}
}
else
{
lean_object* v___x_4057_; 
lean_dec(v_data_4024_);
v___x_4057_ = l_Lake_resolveArtifact(v___y_4027_, v_service_x3f_4025_, v_scope_x3f_4026_, v_exe_4016_, v_a_4017_, v_a_4018_, v_a_4019_, v_a_4020_, v_a_4021_, v_a_4022_);
return v___x_4057_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_resolveArtifactOutput___boxed(lean_object* v_out_4058_, lean_object* v_exe_4059_, lean_object* v_a_4060_, lean_object* v_a_4061_, lean_object* v_a_4062_, lean_object* v_a_4063_, lean_object* v_a_4064_, lean_object* v_a_4065_, lean_object* v_a_4066_){
_start:
{
uint8_t v_exe_boxed_4067_; lean_object* v_res_4068_; 
v_exe_boxed_4067_ = lean_unbox(v_exe_4059_);
v_res_4068_ = l_Lake_resolveArtifactOutput(v_out_4058_, v_exe_boxed_4067_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_);
lean_dec_ref(v_a_4064_);
lean_dec_ref(v_a_4063_);
lean_dec(v_a_4062_);
lean_dec(v_a_4061_);
return v_res_4068_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_instResolveOutputsXArtifact___lam__0(uint8_t v_exe_4069_, lean_object* v_out_4070_, lean_object* v___y_4071_, lean_object* v___y_4072_, lean_object* v___y_4073_, lean_object* v___y_4074_, lean_object* v___y_4075_, lean_object* v___y_4076_){
_start:
{
lean_object* v___x_4078_; 
v___x_4078_ = l_Lake_resolveArtifactOutput(v_out_4070_, v_exe_4069_, v___y_4071_, v___y_4072_, v___y_4073_, v___y_4074_, v___y_4075_, v___y_4076_);
return v___x_4078_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_instResolveOutputsXArtifact___lam__0___boxed(lean_object* v_exe_4079_, lean_object* v_out_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_, lean_object* v___y_4085_, lean_object* v___y_4086_, lean_object* v___y_4087_){
_start:
{
uint8_t v_exe_boxed_4088_; lean_object* v_res_4089_; 
v_exe_boxed_4088_ = lean_unbox(v_exe_4079_);
v_res_4089_ = l___private_Lake_Build_Common_0__Lake_instResolveOutputsXArtifact___lam__0(v_exe_boxed_4088_, v_out_4080_, v___y_4081_, v___y_4082_, v___y_4083_, v___y_4084_, v___y_4085_, v___y_4086_);
lean_dec_ref(v___y_4085_);
lean_dec_ref(v___y_4084_);
lean_dec(v___y_4083_);
lean_dec(v___y_4082_);
return v_res_4089_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_instResolveOutputsXArtifact(uint8_t v_exe_4090_){
_start:
{
lean_object* v___x_4091_; lean_object* v___f_4092_; 
v___x_4091_ = lean_box(v_exe_4090_);
v___f_4092_ = lean_alloc_closure((void*)(l___private_Lake_Build_Common_0__Lake_instResolveOutputsXArtifact___lam__0___boxed), 9, 1);
lean_closure_set(v___f_4092_, 0, v___x_4091_);
return v___f_4092_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_instResolveOutputsXArtifact___boxed(lean_object* v_exe_4093_){
_start:
{
uint8_t v_exe_boxed_4094_; lean_object* v_res_4095_; 
v_exe_boxed_4094_ = lean_unbox(v_exe_4093_);
v_res_4095_ = l___private_Lake_Build_Common_0__Lake_instResolveOutputsXArtifact(v_exe_boxed_4094_);
return v_res_4095_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeArtifact___redArg(lean_object* v_path_4096_, lean_object* v_ext_4097_, uint8_t v_text_4098_, lean_object* v_a_4099_, lean_object* v_a_4100_){
_start:
{
lean_object* v___x_4102_; 
lean_inc_ref(v_path_4096_);
v___x_4102_ = l_Lake_fetchFileHash___redArg(v_path_4096_, v_text_4098_, v_a_4099_, v_a_4100_);
if (lean_ptr_tag(v___x_4102_) == 0)
{
lean_object* v_a_4103_; lean_object* v_a_4104_; lean_object* v___x_4106_; uint8_t v_isShared_4107_; uint8_t v_isSharedCheck_4121_; 
v_a_4103_ = lean_ctor_get(v___x_4102_, 0);
v_a_4104_ = lean_ctor_get(v___x_4102_, 1);
v_isSharedCheck_4121_ = !lean_is_exclusive(v___x_4102_);
if (v_isSharedCheck_4121_ == 0)
{
v___x_4106_ = v___x_4102_;
v_isShared_4107_ = v_isSharedCheck_4121_;
goto v_resetjp_4105_;
}
else
{
lean_inc(v_a_4104_);
lean_inc(v_a_4103_);
lean_dec(v___x_4102_);
v___x_4106_ = lean_box(0);
v_isShared_4107_ = v_isSharedCheck_4121_;
goto v_resetjp_4105_;
}
v_resetjp_4105_:
{
lean_object* v___y_4109_; lean_object* v___y_4110_; lean_object* v___x_4117_; 
v___x_4117_ = lean_io_metadata(v_path_4096_);
if (lean_ptr_tag(v___x_4117_) == 0)
{
lean_object* v_a_4118_; lean_object* v_modified_4119_; 
v_a_4118_ = lean_ctor_get(v___x_4117_, 0);
lean_inc(v_a_4118_);
lean_dec_ref_known(v___x_4117_, 1);
v_modified_4119_ = lean_ctor_get(v_a_4118_, 1);
lean_inc_ref(v_modified_4119_);
lean_dec(v_a_4118_);
v___y_4109_ = v_a_4104_;
v___y_4110_ = v_modified_4119_;
goto v___jp_4108_;
}
else
{
lean_object* v___x_4120_; 
lean_dec_ref_known(v___x_4117_, 1);
v___x_4120_ = lean_obj_once(&l_Lake_platformTrace___closed__3, &l_Lake_platformTrace___closed__3_once, _init_l_Lake_platformTrace___closed__3);
v___y_4109_ = v_a_4104_;
v___y_4110_ = v___x_4120_;
goto v___jp_4108_;
}
v___jp_4108_:
{
lean_object* v___x_4111_; uint64_t v___x_4112_; lean_object* v___x_4113_; lean_object* v___x_4115_; 
v___x_4111_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4111_, 0, v_ext_4097_);
v___x_4112_ = lean_unbox_uint64(v_a_4103_);
lean_dec(v_a_4103_);
lean_ctor_set_uint64(v___x_4111_, sizeof(void*)*1, v___x_4112_);
lean_inc_ref(v_path_4096_);
v___x_4113_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4113_, 0, v___x_4111_);
lean_ctor_set(v___x_4113_, 1, v_path_4096_);
lean_ctor_set(v___x_4113_, 2, v_path_4096_);
lean_ctor_set(v___x_4113_, 3, v___y_4110_);
if (v_isShared_4107_ == 0)
{
lean_ctor_set(v___x_4106_, 1, v___y_4109_);
lean_ctor_set(v___x_4106_, 0, v___x_4113_);
v___x_4115_ = v___x_4106_;
goto v_reusejp_4114_;
}
else
{
lean_object* v_reuseFailAlloc_4116_; 
v_reuseFailAlloc_4116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4116_, 0, v___x_4113_);
lean_ctor_set(v_reuseFailAlloc_4116_, 1, v___y_4109_);
v___x_4115_ = v_reuseFailAlloc_4116_;
goto v_reusejp_4114_;
}
v_reusejp_4114_:
{
return v___x_4115_;
}
}
}
}
else
{
lean_object* v_a_4122_; lean_object* v_a_4123_; lean_object* v___x_4125_; uint8_t v_isShared_4126_; uint8_t v_isSharedCheck_4130_; 
lean_dec_ref(v_ext_4097_);
lean_dec_ref(v_path_4096_);
v_a_4122_ = lean_ctor_get(v___x_4102_, 0);
v_a_4123_ = lean_ctor_get(v___x_4102_, 1);
v_isSharedCheck_4130_ = !lean_is_exclusive(v___x_4102_);
if (v_isSharedCheck_4130_ == 0)
{
v___x_4125_ = v___x_4102_;
v_isShared_4126_ = v_isSharedCheck_4130_;
goto v_resetjp_4124_;
}
else
{
lean_inc(v_a_4123_);
lean_inc(v_a_4122_);
lean_dec(v___x_4102_);
v___x_4125_ = lean_box(0);
v_isShared_4126_ = v_isSharedCheck_4130_;
goto v_resetjp_4124_;
}
v_resetjp_4124_:
{
lean_object* v___x_4128_; 
if (v_isShared_4126_ == 0)
{
v___x_4128_ = v___x_4125_;
goto v_reusejp_4127_;
}
else
{
lean_object* v_reuseFailAlloc_4129_; 
v_reuseFailAlloc_4129_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4129_, 0, v_a_4122_);
lean_ctor_set(v_reuseFailAlloc_4129_, 1, v_a_4123_);
v___x_4128_ = v_reuseFailAlloc_4129_;
goto v_reusejp_4127_;
}
v_reusejp_4127_:
{
return v___x_4128_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_computeArtifact___redArg___boxed(lean_object* v_path_4131_, lean_object* v_ext_4132_, lean_object* v_text_4133_, lean_object* v_a_4134_, lean_object* v_a_4135_, lean_object* v_a_4136_){
_start:
{
uint8_t v_text_boxed_4137_; lean_object* v_res_4138_; 
v_text_boxed_4137_ = lean_unbox(v_text_4133_);
v_res_4138_ = l_Lake_computeArtifact___redArg(v_path_4131_, v_ext_4132_, v_text_boxed_4137_, v_a_4134_, v_a_4135_);
lean_dec_ref(v_a_4134_);
return v_res_4138_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeArtifact(lean_object* v_path_4139_, lean_object* v_ext_4140_, uint8_t v_text_4141_, lean_object* v_a_4142_, lean_object* v_a_4143_, lean_object* v_a_4144_, lean_object* v_a_4145_, lean_object* v_a_4146_, lean_object* v_a_4147_){
_start:
{
lean_object* v___x_4149_; 
v___x_4149_ = l_Lake_computeArtifact___redArg(v_path_4139_, v_ext_4140_, v_text_4141_, v_a_4146_, v_a_4147_);
return v___x_4149_;
}
}
LEAN_EXPORT lean_object* l_Lake_computeArtifact___boxed(lean_object* v_path_4150_, lean_object* v_ext_4151_, lean_object* v_text_4152_, lean_object* v_a_4153_, lean_object* v_a_4154_, lean_object* v_a_4155_, lean_object* v_a_4156_, lean_object* v_a_4157_, lean_object* v_a_4158_, lean_object* v_a_4159_){
_start:
{
uint8_t v_text_boxed_4160_; lean_object* v_res_4161_; 
v_text_boxed_4160_ = lean_unbox(v_text_4152_);
v_res_4161_ = l_Lake_computeArtifact(v_path_4150_, v_ext_4151_, v_text_boxed_4160_, v_a_4153_, v_a_4154_, v_a_4155_, v_a_4156_, v_a_4157_, v_a_4158_);
lean_dec_ref(v_a_4157_);
lean_dec_ref(v_a_4156_);
lean_dec(v_a_4155_);
lean_dec(v_a_4154_);
lean_dec_ref(v_a_4153_);
return v_res_4161_;
}
}
LEAN_EXPORT lean_object* l_Lake_restoreArtifact(lean_object* v_file_4165_, lean_object* v_art_4166_, uint8_t v_exe_4167_, lean_object* v_a_4168_){
_start:
{
lean_object* v___y_4171_; lean_object* v___y_4185_; uint8_t v___x_4201_; 
v___x_4201_ = l_System_FilePath_pathExists(v_file_4165_);
if (v___x_4201_ == 0)
{
lean_object* v_path_4202_; uint8_t v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; uint8_t v___x_4206_; lean_object* v___x_4207_; lean_object* v___x_4208_; lean_object* v___y_4209_; uint8_t v___y_4210_; 
v_path_4202_ = lean_ctor_get(v_art_4166_, 1);
v___x_4203_ = 1;
v___x_4204_ = ((lean_object*)(l_Lake_restoreArtifact___closed__1));
v___x_4205_ = lean_string_append(v___x_4204_, v_path_4202_);
v___x_4206_ = 0;
v___x_4207_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4207_, 0, v___x_4205_);
lean_ctor_set_uint8(v___x_4207_, sizeof(void*)*1, v___x_4206_);
v___x_4208_ = lean_array_push(v_a_4168_, v___x_4207_);
lean_inc_ref(v_file_4165_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_file_4165_);
v___y_4209_ = _res.v0;
v___y_4210_ = _res.v1;
}
if (v___y_4210_ == 0)
{
lean_object* v___x_4211_; 
lean_dec(v___y_4209_);
v___x_4211_ = lean_io_hard_link(v_path_4202_, v_file_4165_);
if (lean_ptr_tag(v___x_4211_) == 0)
{
lean_dec_ref_known(v___x_4211_, 1);
if (v_exe_4167_ == 0)
{
v___y_4185_ = v___x_4208_;
goto v___jp_4184_;
}
else
{
lean_object* v___x_4212_; lean_object* v___x_4213_; lean_object* v___y_4214_; uint8_t v___y_4215_; 
v___x_4212_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v___x_4212_, 0, v___x_4203_);
lean_ctor_set_uint8(v___x_4212_, 1, v___x_4201_);
lean_ctor_set_uint8(v___x_4212_, 2, v_exe_4167_);
lean_inc_ref_n(v___x_4212_, 2);
v___x_4213_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4213_, 0, v___x_4212_);
lean_ctor_set(v___x_4213_, 1, v___x_4212_);
lean_ctor_set(v___x_4213_, 2, v___x_4212_);
{
struct lean_results_1 _res = l_IO_setAccessRights(v_file_4165_, v___x_4213_);
v___y_4214_ = _res.v0;
v___y_4215_ = _res.v1;
}
lean_dec_ref_known(v___x_4213_, 3);
if (v___y_4215_ == 0)
{
lean_dec(v___y_4214_);
v___y_4185_ = v___x_4208_;
goto v___jp_4184_;
}
else
{
lean_object* v___x_4216_; uint8_t v___x_4217_; lean_object* v___x_4218_; lean_object* v___x_4219_; lean_object* v___x_4220_; lean_object* v___x_4221_; 
lean_dec_ref(v_art_4166_);
lean_dec_ref(v_file_4165_);
v___x_4216_ = lean_io_error_to_string(v___y_4214_);
v___x_4217_ = 3;
v___x_4218_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4218_, 0, v___x_4216_);
lean_ctor_set_uint8(v___x_4218_, sizeof(void*)*1, v___x_4217_);
v___x_4219_ = lean_array_get_size(v___x_4208_);
v___x_4220_ = lean_array_push(v___x_4208_, v___x_4218_);
v___x_4221_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4221_, 0, v___x_4219_);
lean_ctor_set(v___x_4221_, 1, v___x_4220_);
return v___x_4221_;
}
}
}
else
{
lean_object* v_a_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; lean_object* v___x_4225_; lean_object* v___x_4226_; lean_object* v___x_4227_; lean_object* v___y_4228_; uint8_t v___y_4229_; 
v_a_4222_ = lean_ctor_get(v___x_4211_, 0);
lean_inc(v_a_4222_);
lean_dec_ref_known(v___x_4211_, 1);
v___x_4223_ = ((lean_object*)(l_Lake_restoreArtifact___closed__2));
v___x_4224_ = lean_io_error_to_string(v_a_4222_);
v___x_4225_ = lean_string_append(v___x_4223_, v___x_4224_);
lean_dec_ref(v___x_4224_);
v___x_4226_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4226_, 0, v___x_4225_);
lean_ctor_set_uint8(v___x_4226_, sizeof(void*)*1, v___x_4206_);
v___x_4227_ = lean_array_push(v___x_4208_, v___x_4226_);
{
struct lean_results_1 _res = l_Lake_copyFile(v_path_4202_, v_file_4165_);
v___y_4228_ = _res.v0;
v___y_4229_ = _res.v1;
}
if (v___y_4229_ == 0)
{
lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___y_4232_; uint8_t v___y_4233_; 
lean_dec(v___y_4228_);
v___x_4230_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v___x_4230_, 0, v___x_4203_);
lean_ctor_set_uint8(v___x_4230_, 1, v___x_4201_);
lean_ctor_set_uint8(v___x_4230_, 2, v_exe_4167_);
lean_inc_ref_n(v___x_4230_, 2);
v___x_4231_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4231_, 0, v___x_4230_);
lean_ctor_set(v___x_4231_, 1, v___x_4230_);
lean_ctor_set(v___x_4231_, 2, v___x_4230_);
{
struct lean_results_1 _res = l_IO_setAccessRights(v_file_4165_, v___x_4231_);
v___y_4232_ = _res.v0;
v___y_4233_ = _res.v1;
}
lean_dec_ref_known(v___x_4231_, 3);
if (v___y_4233_ == 0)
{
lean_dec(v___y_4232_);
v___y_4185_ = v___x_4227_;
goto v___jp_4184_;
}
else
{
lean_object* v___x_4234_; uint8_t v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; lean_object* v___x_4239_; 
lean_dec_ref(v_art_4166_);
lean_dec_ref(v_file_4165_);
v___x_4234_ = lean_io_error_to_string(v___y_4232_);
v___x_4235_ = 3;
v___x_4236_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4236_, 0, v___x_4234_);
lean_ctor_set_uint8(v___x_4236_, sizeof(void*)*1, v___x_4235_);
v___x_4237_ = lean_array_get_size(v___x_4227_);
v___x_4238_ = lean_array_push(v___x_4227_, v___x_4236_);
v___x_4239_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4239_, 0, v___x_4237_);
lean_ctor_set(v___x_4239_, 1, v___x_4238_);
return v___x_4239_;
}
}
else
{
lean_object* v___x_4240_; uint8_t v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; 
lean_dec_ref(v_art_4166_);
lean_dec_ref(v_file_4165_);
v___x_4240_ = lean_io_error_to_string(v___y_4228_);
v___x_4241_ = 3;
v___x_4242_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4242_, 0, v___x_4240_);
lean_ctor_set_uint8(v___x_4242_, sizeof(void*)*1, v___x_4241_);
v___x_4243_ = lean_array_get_size(v___x_4227_);
v___x_4244_ = lean_array_push(v___x_4227_, v___x_4242_);
v___x_4245_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4245_, 0, v___x_4243_);
lean_ctor_set(v___x_4245_, 1, v___x_4244_);
return v___x_4245_;
}
}
}
else
{
lean_object* v___x_4246_; uint8_t v___x_4247_; lean_object* v___x_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; 
lean_dec_ref(v_art_4166_);
lean_dec_ref(v_file_4165_);
v___x_4246_ = lean_io_error_to_string(v___y_4209_);
v___x_4247_ = 3;
v___x_4248_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4248_, 0, v___x_4246_);
lean_ctor_set_uint8(v___x_4248_, sizeof(void*)*1, v___x_4247_);
v___x_4249_ = lean_array_get_size(v___x_4208_);
v___x_4250_ = lean_array_push(v___x_4208_, v___x_4248_);
v___x_4251_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4251_, 0, v___x_4249_);
lean_ctor_set(v___x_4251_, 1, v___x_4250_);
return v___x_4251_;
}
}
else
{
v___y_4171_ = v_a_4168_;
goto v___jp_4170_;
}
v___jp_4170_:
{
lean_object* v_descr_4172_; lean_object* v_mtime_4173_; lean_object* v___x_4175_; uint8_t v_isShared_4176_; uint8_t v_isSharedCheck_4181_; 
v_descr_4172_ = lean_ctor_get(v_art_4166_, 0);
v_mtime_4173_ = lean_ctor_get(v_art_4166_, 3);
v_isSharedCheck_4181_ = !lean_is_exclusive(v_art_4166_);
if (v_isSharedCheck_4181_ == 0)
{
lean_object* v_unused_4182_; lean_object* v_unused_4183_; 
v_unused_4182_ = lean_ctor_get(v_art_4166_, 2);
lean_dec(v_unused_4182_);
v_unused_4183_ = lean_ctor_get(v_art_4166_, 1);
lean_dec(v_unused_4183_);
v___x_4175_ = v_art_4166_;
v_isShared_4176_ = v_isSharedCheck_4181_;
goto v_resetjp_4174_;
}
else
{
lean_inc(v_mtime_4173_);
lean_inc(v_descr_4172_);
lean_dec(v_art_4166_);
v___x_4175_ = lean_box(0);
v_isShared_4176_ = v_isSharedCheck_4181_;
goto v_resetjp_4174_;
}
v_resetjp_4174_:
{
lean_object* v___x_4178_; 
lean_inc_ref(v_file_4165_);
if (v_isShared_4176_ == 0)
{
lean_ctor_set(v___x_4175_, 2, v_file_4165_);
lean_ctor_set(v___x_4175_, 1, v_file_4165_);
v___x_4178_ = v___x_4175_;
goto v_reusejp_4177_;
}
else
{
lean_object* v_reuseFailAlloc_4180_; 
v_reuseFailAlloc_4180_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_4180_, 0, v_descr_4172_);
lean_ctor_set(v_reuseFailAlloc_4180_, 1, v_file_4165_);
lean_ctor_set(v_reuseFailAlloc_4180_, 2, v_file_4165_);
lean_ctor_set(v_reuseFailAlloc_4180_, 3, v_mtime_4173_);
v___x_4178_ = v_reuseFailAlloc_4180_;
goto v_reusejp_4177_;
}
v_reusejp_4177_:
{
lean_object* v___x_4179_; 
v___x_4179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4179_, 0, v___x_4178_);
lean_ctor_set(v___x_4179_, 1, v___y_4171_);
return v___x_4179_;
}
}
}
v___jp_4184_:
{
lean_object* v_descr_4186_; uint64_t v_hash_4187_; lean_object* v___x_4188_; lean_object* v___x_4189_; uint8_t v___x_4190_; lean_object* v___x_4191_; lean_object* v___x_4192_; lean_object* v___y_4193_; uint8_t v___y_4194_; 
v_descr_4186_ = lean_ctor_get(v_art_4166_, 0);
v_hash_4187_ = lean_ctor_get_uint64(v_descr_4186_, sizeof(void*)*1);
v___x_4188_ = ((lean_object*)(l_Lake_restoreArtifact___closed__0));
v___x_4189_ = lean_string_append(v___x_4188_, v_file_4165_);
v___x_4190_ = 0;
v___x_4191_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4191_, 0, v___x_4189_);
lean_ctor_set_uint8(v___x_4191_, sizeof(void*)*1, v___x_4190_);
v___x_4192_ = lean_array_push(v___y_4185_, v___x_4191_);
lean_inc_ref(v_file_4165_);
{
struct lean_results_1 _res = l_Lake_writeFileHash(v_file_4165_, v_hash_4187_);
v___y_4193_ = _res.v0;
v___y_4194_ = _res.v1;
}
if (v___y_4194_ == 0)
{
lean_dec(v___y_4193_);
v___y_4171_ = v___x_4192_;
goto v___jp_4170_;
}
else
{
lean_object* v___x_4195_; uint8_t v___x_4196_; lean_object* v___x_4197_; lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; 
lean_dec_ref(v_art_4166_);
lean_dec_ref(v_file_4165_);
v___x_4195_ = lean_io_error_to_string(v___y_4193_);
v___x_4196_ = 3;
v___x_4197_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4197_, 0, v___x_4195_);
lean_ctor_set_uint8(v___x_4197_, sizeof(void*)*1, v___x_4196_);
v___x_4198_ = lean_array_get_size(v___x_4192_);
v___x_4199_ = lean_array_push(v___x_4192_, v___x_4197_);
v___x_4200_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4200_, 0, v___x_4198_);
lean_ctor_set(v___x_4200_, 1, v___x_4199_);
return v___x_4200_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_restoreArtifact___boxed(lean_object* v_file_4252_, lean_object* v_art_4253_, lean_object* v_exe_4254_, lean_object* v_a_4255_, lean_object* v_a_4256_){
_start:
{
uint8_t v_exe_boxed_4257_; lean_object* v_res_4258_; 
v_exe_boxed_4257_ = lean_unbox(v_exe_4254_);
v_res_4258_ = l_Lake_restoreArtifact(v_file_4252_, v_art_4253_, v_exe_boxed_4257_, v_a_4255_);
return v_res_4258_;
}
}
LEAN_EXPORT lean_object* l_Lake_Internal_getOutputsRef_x3f___redArg___lam__0(lean_object* v_pkg_4259_, lean_object* v_ctx_4260_){
_start:
{
lean_object* v_toBuildConfig_4261_; lean_object* v_wsIdx_4262_; lean_object* v_outputsRef_x3f_4263_; lean_object* v_outputsIdx_4264_; uint8_t v___x_4265_; 
v_toBuildConfig_4261_ = lean_ctor_get(v_ctx_4260_, 0);
v_wsIdx_4262_ = lean_ctor_get(v_pkg_4259_, 0);
v_outputsRef_x3f_4263_ = lean_ctor_get(v_ctx_4260_, 5);
v_outputsIdx_4264_ = lean_ctor_get(v_toBuildConfig_4261_, 2);
v___x_4265_ = lean_nat_dec_eq(v_wsIdx_4262_, v_outputsIdx_4264_);
if (v___x_4265_ == 0)
{
lean_object* v___x_4266_; 
v___x_4266_ = lean_box(0);
return v___x_4266_;
}
else
{
lean_inc(v_outputsRef_x3f_4263_);
return v_outputsRef_x3f_4263_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Internal_getOutputsRef_x3f___redArg___lam__0___boxed(lean_object* v_pkg_4267_, lean_object* v_ctx_4268_){
_start:
{
lean_object* v_res_4269_; 
v_res_4269_ = l_Lake_Internal_getOutputsRef_x3f___redArg___lam__0(v_pkg_4267_, v_ctx_4268_);
lean_dec_ref(v_ctx_4268_);
lean_dec_ref(v_pkg_4267_);
return v_res_4269_;
}
}
LEAN_EXPORT lean_object* l_Lake_Internal_getOutputsRef_x3f___redArg(lean_object* v_inst_4270_, lean_object* v_inst_4271_, lean_object* v_pkg_4272_){
_start:
{
lean_object* v___f_4273_; lean_object* v___x_4274_; 
v___f_4273_ = lean_alloc_closure((void*)(l_Lake_Internal_getOutputsRef_x3f___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4273_, 0, v_pkg_4272_);
v___x_4274_ = l_Functor_mapRev___redArg(v_inst_4270_, v_inst_4271_, v___f_4273_);
return v___x_4274_;
}
}
LEAN_EXPORT lean_object* l_Lake_Internal_getOutputsRef_x3f(lean_object* v_m_4275_, lean_object* v_inst_4276_, lean_object* v_inst_4277_, lean_object* v_pkg_4278_){
_start:
{
lean_object* v___f_4279_; lean_object* v___x_4280_; 
v___f_4279_ = lean_alloc_closure((void*)(l_Lake_Internal_getOutputsRef_x3f___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4279_, 0, v_pkg_4278_);
v___x_4280_ = l_Functor_mapRev___redArg(v_inst_4276_, v_inst_4277_, v___f_4279_);
return v___x_4280_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild_spec__0___lam__0(lean_object* v_val_4281_, lean_object* v_a_x3f_4282_, lean_object* v___y_4283_){
_start:
{
lean_object* v_log_4285_; uint8_t v_action_4286_; uint8_t v_wantsRebuild_4287_; uint8_t v_canceled_4288_; lean_object* v_trace_4289_; lean_object* v_buildTime_4290_; lean_object* v___x_4292_; uint8_t v_isShared_4293_; uint8_t v_isSharedCheck_4302_; 
v_log_4285_ = lean_ctor_get(v___y_4283_, 0);
v_action_4286_ = lean_ctor_get_uint8(v___y_4283_, sizeof(void*)*3);
v_wantsRebuild_4287_ = lean_ctor_get_uint8(v___y_4283_, sizeof(void*)*3 + 1);
v_canceled_4288_ = lean_ctor_get_uint8(v___y_4283_, sizeof(void*)*3 + 2);
v_trace_4289_ = lean_ctor_get(v___y_4283_, 1);
v_buildTime_4290_ = lean_ctor_get(v___y_4283_, 2);
v_isSharedCheck_4302_ = !lean_is_exclusive(v___y_4283_);
if (v_isSharedCheck_4302_ == 0)
{
v___x_4292_ = v___y_4283_;
v_isShared_4293_ = v_isSharedCheck_4302_;
goto v_resetjp_4291_;
}
else
{
lean_inc(v_buildTime_4290_);
lean_inc(v_trace_4289_);
lean_inc(v_log_4285_);
lean_dec(v___y_4283_);
v___x_4292_ = lean_box(0);
v_isShared_4293_ = v_isSharedCheck_4302_;
goto v_resetjp_4291_;
}
v_resetjp_4291_:
{
lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4296_; lean_object* v___x_4297_; lean_object* v___x_4299_; 
v___x_4294_ = lean_io_mono_ms_now();
v___x_4295_ = lean_nat_sub(v___x_4294_, v_val_4281_);
lean_dec(v___x_4294_);
v___x_4296_ = lean_box(0);
v___x_4297_ = lean_nat_add(v_buildTime_4290_, v___x_4295_);
lean_dec(v___x_4295_);
lean_dec(v_buildTime_4290_);
if (v_isShared_4293_ == 0)
{
lean_ctor_set(v___x_4292_, 2, v___x_4297_);
v___x_4299_ = v___x_4292_;
goto v_reusejp_4298_;
}
else
{
lean_object* v_reuseFailAlloc_4301_; 
v_reuseFailAlloc_4301_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4301_, 0, v_log_4285_);
lean_ctor_set(v_reuseFailAlloc_4301_, 1, v_trace_4289_);
lean_ctor_set(v_reuseFailAlloc_4301_, 2, v___x_4297_);
lean_ctor_set_uint8(v_reuseFailAlloc_4301_, sizeof(void*)*3, v_action_4286_);
lean_ctor_set_uint8(v_reuseFailAlloc_4301_, sizeof(void*)*3 + 1, v_wantsRebuild_4287_);
lean_ctor_set_uint8(v_reuseFailAlloc_4301_, sizeof(void*)*3 + 2, v_canceled_4288_);
v___x_4299_ = v_reuseFailAlloc_4301_;
goto v_reusejp_4298_;
}
v_reusejp_4298_:
{
lean_object* v___x_4300_; 
v___x_4300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4300_, 0, v___x_4296_);
lean_ctor_set(v___x_4300_, 1, v___x_4299_);
return v___x_4300_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild_spec__0___lam__0___boxed(lean_object* v_val_4303_, lean_object* v_a_x3f_4304_, lean_object* v___y_4305_, lean_object* v___y_4306_){
_start:
{
lean_object* v_res_4307_; 
v_res_4307_ = l_Lake_buildAction___at___00__private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild_spec__0___lam__0(v_val_4303_, v_a_x3f_4304_, v___y_4305_);
lean_dec(v_a_x3f_4304_);
lean_dec(v_val_4303_);
return v_res_4307_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild_spec__0(lean_object* v_file_4308_, lean_object* v_build_4309_, lean_object* v_ext_4310_, uint8_t v_text_4311_, lean_object* v_a_4312_, lean_object* v_depTrace_4313_, lean_object* v_traceFile_4314_, uint8_t v_action_4315_, lean_object* v_a_4316_, lean_object* v_a_4317_, lean_object* v_a_4318_, lean_object* v_a_4319_, lean_object* v_a_4320_){
_start:
{
lean_object* v_a_4323_; lean_object* v_a_4324_; lean_object* v_log_4327_; uint8_t v_action_4328_; uint8_t v_wantsRebuild_4329_; uint8_t v_canceled_4330_; lean_object* v_trace_4331_; lean_object* v_buildTime_4332_; lean_object* v_toBuildConfig_4338_; lean_object* v_log_4339_; uint8_t v_action_4340_; uint8_t v_wantsRebuild_4341_; uint8_t v_canceled_4342_; lean_object* v_trace_4343_; lean_object* v_buildTime_4344_; lean_object* v___x_4346_; uint8_t v_isShared_4347_; uint8_t v_isSharedCheck_4497_; 
v_toBuildConfig_4338_ = lean_ctor_get(v_a_4319_, 0);
v_log_4339_ = lean_ctor_get(v_a_4320_, 0);
v_action_4340_ = lean_ctor_get_uint8(v_a_4320_, sizeof(void*)*3);
v_wantsRebuild_4341_ = lean_ctor_get_uint8(v_a_4320_, sizeof(void*)*3 + 1);
v_canceled_4342_ = lean_ctor_get_uint8(v_a_4320_, sizeof(void*)*3 + 2);
v_trace_4343_ = lean_ctor_get(v_a_4320_, 1);
v_buildTime_4344_ = lean_ctor_get(v_a_4320_, 2);
v_isSharedCheck_4497_ = !lean_is_exclusive(v_a_4320_);
if (v_isSharedCheck_4497_ == 0)
{
v___x_4346_ = v_a_4320_;
v_isShared_4347_ = v_isSharedCheck_4497_;
goto v_resetjp_4345_;
}
else
{
lean_inc(v_buildTime_4344_);
lean_inc(v_trace_4343_);
lean_inc(v_log_4339_);
lean_dec(v_a_4320_);
v___x_4346_ = lean_box(0);
v_isShared_4347_ = v_isSharedCheck_4497_;
goto v_resetjp_4345_;
}
v___jp_4322_:
{
lean_object* v___x_4325_; 
v___x_4325_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4325_, 0, v_a_4323_);
lean_ctor_set(v___x_4325_, 1, v_a_4324_);
return v___x_4325_;
}
v___jp_4326_:
{
lean_object* v___x_4333_; lean_object* v___x_4334_; lean_object* v___x_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; 
v___x_4333_ = ((lean_object*)(l_Lake_buildAction___redArg___closed__1));
v___x_4334_ = lean_array_get_size(v_log_4327_);
v___x_4335_ = lean_array_push(v_log_4327_, v___x_4333_);
v___x_4336_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_4336_, 0, v___x_4335_);
lean_ctor_set(v___x_4336_, 1, v_trace_4331_);
lean_ctor_set(v___x_4336_, 2, v_buildTime_4332_);
lean_ctor_set_uint8(v___x_4336_, sizeof(void*)*3, v_action_4328_);
lean_ctor_set_uint8(v___x_4336_, sizeof(void*)*3 + 1, v_wantsRebuild_4329_);
lean_ctor_set_uint8(v___x_4336_, sizeof(void*)*3 + 2, v_canceled_4330_);
v___x_4337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4337_, 0, v___x_4334_);
lean_ctor_set(v___x_4337_, 1, v___x_4336_);
return v___x_4337_;
}
v_resetjp_4345_:
{
uint8_t v_noBuild_4348_; uint8_t v___x_4349_; lean_object* v___x_4350_; lean_object* v___x_4351_; 
v_noBuild_4348_ = lean_ctor_get_uint8(v_toBuildConfig_4338_, sizeof(void*)*6 + 2);
v___x_4349_ = l_Lake_JobAction_merge(v_action_4340_, v_action_4315_);
v___x_4350_ = ((lean_object*)(l_Lake_buildAction___redArg___closed__2));
lean_inc_ref(v_traceFile_4314_);
v___x_4351_ = l_System_FilePath_addExtension(v_traceFile_4314_, v___x_4350_);
if (v_noBuild_4348_ == 0)
{
lean_object* v___y_4352_; uint8_t v___y_4353_; 
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v_traceFile_4314_);
v___y_4352_ = _res.v0;
v___y_4353_ = _res.v1;
}
if (v___y_4353_ == 0)
{
lean_object* v___x_4354_; lean_object* v_a_4356_; lean_object* v_a_4357_; lean_object* v___x_4361_; lean_object* v___y_4362_; uint8_t v___y_4363_; 
lean_dec(v___y_4352_);
v___x_4354_ = lean_io_mono_ms_now();
v___x_4361_ = lean_array_get_size(v_log_4339_);
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v_file_4308_);
v___y_4362_ = _res.v0;
v___y_4363_ = _res.v1;
}
if (v___y_4363_ == 0)
{
lean_object* v___x_4365_; 
lean_dec(v___y_4362_);
if (v_isShared_4347_ == 0)
{
v___x_4365_ = v___x_4346_;
goto v_reusejp_4364_;
}
else
{
lean_object* v_reuseFailAlloc_4465_; 
v_reuseFailAlloc_4465_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4465_, 0, v_log_4339_);
lean_ctor_set(v_reuseFailAlloc_4465_, 1, v_trace_4343_);
lean_ctor_set(v_reuseFailAlloc_4465_, 2, v_buildTime_4344_);
lean_ctor_set_uint8(v_reuseFailAlloc_4465_, sizeof(void*)*3 + 1, v_wantsRebuild_4341_);
lean_ctor_set_uint8(v_reuseFailAlloc_4465_, sizeof(void*)*3 + 2, v_canceled_4342_);
v___x_4365_ = v_reuseFailAlloc_4465_;
goto v_reusejp_4364_;
}
v_reusejp_4364_:
{
lean_object* v___x_4366_; 
lean_ctor_set_uint8(v___x_4365_, sizeof(void*)*3, v___x_4349_);
lean_inc_ref(v_a_4319_);
lean_inc_ref(v_a_4318_);
lean_inc(v_a_4317_);
lean_inc(v_a_4316_);
v___x_4366_ = lean_apply_7(v_build_4309_, v_a_4312_, v_a_4316_, v_a_4317_, v_a_4318_, v_a_4319_, v___x_4365_, lean_box(0));
if (lean_ptr_tag(v___x_4366_) == 0)
{
lean_object* v_a_4367_; lean_object* v_log_4368_; uint8_t v_action_4369_; uint8_t v_wantsRebuild_4370_; uint8_t v_canceled_4371_; lean_object* v_trace_4372_; lean_object* v_buildTime_4373_; lean_object* v___y_4374_; uint8_t v___y_4375_; 
v_a_4367_ = lean_ctor_get(v___x_4366_, 1);
lean_inc(v_a_4367_);
lean_dec_ref_known(v___x_4366_, 2);
v_log_4368_ = lean_ctor_get(v_a_4367_, 0);
v_action_4369_ = lean_ctor_get_uint8(v_a_4367_, sizeof(void*)*3);
v_wantsRebuild_4370_ = lean_ctor_get_uint8(v_a_4367_, sizeof(void*)*3 + 1);
v_canceled_4371_ = lean_ctor_get_uint8(v_a_4367_, sizeof(void*)*3 + 2);
v_trace_4372_ = lean_ctor_get(v_a_4367_, 1);
v_buildTime_4373_ = lean_ctor_get(v_a_4367_, 2);
lean_inc_ref(v_file_4308_);
{
struct lean_results_1 _res = l_Lake_clearFileHash(v_file_4308_);
v___y_4374_ = _res.v0;
v___y_4375_ = _res.v1;
}
if (v___y_4375_ == 0)
{
lean_object* v___x_4376_; 
lean_dec(v___y_4374_);
v___x_4376_ = l_Lake_computeArtifact___redArg(v_file_4308_, v_ext_4310_, v_text_4311_, v_a_4319_, v_a_4367_);
if (lean_ptr_tag(v___x_4376_) == 0)
{
lean_object* v_a_4377_; lean_object* v_a_4378_; lean_object* v_descr_4379_; lean_object* v_log_4380_; uint8_t v_action_4381_; uint8_t v_wantsRebuild_4382_; uint8_t v_canceled_4383_; lean_object* v_trace_4384_; lean_object* v_buildTime_4385_; uint64_t v_hash_4386_; lean_object* v_ext_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; lean_object* v___y_4391_; lean_object* v___x_4438_; lean_object* v___x_4439_; uint8_t v___x_4440_; 
v_a_4377_ = lean_ctor_get(v___x_4376_, 1);
lean_inc(v_a_4377_);
v_a_4378_ = lean_ctor_get(v___x_4376_, 0);
lean_inc(v_a_4378_);
lean_dec_ref_known(v___x_4376_, 2);
v_descr_4379_ = lean_ctor_get(v_a_4378_, 0);
v_log_4380_ = lean_ctor_get(v_a_4377_, 0);
v_action_4381_ = lean_ctor_get_uint8(v_a_4377_, sizeof(void*)*3);
v_wantsRebuild_4382_ = lean_ctor_get_uint8(v_a_4377_, sizeof(void*)*3 + 1);
v_canceled_4383_ = lean_ctor_get_uint8(v_a_4377_, sizeof(void*)*3 + 2);
v_trace_4384_ = lean_ctor_get(v_a_4377_, 1);
v_buildTime_4385_ = lean_ctor_get(v_a_4377_, 2);
v_hash_4386_ = lean_ctor_get_uint64(v_descr_4379_, sizeof(void*)*1);
v_ext_4387_ = lean_ctor_get(v_descr_4379_, 0);
v___x_4388_ = lean_array_get_size(v_log_4380_);
v___x_4389_ = l_Array_extract___redArg(v_log_4380_, v___x_4361_, v___x_4388_);
v___x_4438_ = lean_string_utf8_byte_size(v_ext_4387_);
v___x_4439_ = lean_unsigned_to_nat(0u);
v___x_4440_ = lean_nat_dec_eq(v___x_4438_, v___x_4439_);
if (v___x_4440_ == 0)
{
lean_object* v___x_4441_; lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; 
v___x_4441_ = l_Lake_lowerHexUInt64(v_hash_4386_);
v___x_4442_ = ((lean_object*)(l_Lake_instToOutputJsonArtifact___lam__0___closed__0));
v___x_4443_ = lean_string_append(v___x_4441_, v___x_4442_);
v___x_4444_ = lean_string_append(v___x_4443_, v_ext_4387_);
v___y_4391_ = v___x_4444_;
goto v___jp_4390_;
}
else
{
lean_object* v___x_4445_; 
v___x_4445_ = l_Lake_lowerHexUInt64(v_hash_4386_);
v___y_4391_ = v___x_4445_;
goto v___jp_4390_;
}
v___jp_4390_:
{
lean_object* v___x_4392_; lean_object* v___x_4393_; lean_object* v___y_4394_; uint8_t v___y_4395_; 
v___x_4392_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4392_, 0, v___y_4391_);
v___x_4393_ = l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(v_depTrace_4313_, v___x_4392_, v___x_4389_);
{
struct lean_results_1 _res = l_Lake_BuildMetadata_writeFile(v_traceFile_4314_, v___x_4393_);
v___y_4394_ = _res.v0;
v___y_4395_ = _res.v1;
}
if (v___y_4395_ == 0)
{
lean_object* v___y_4396_; uint8_t v___y_4397_; 
lean_dec(v___y_4394_);
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v___x_4351_);
v___y_4396_ = _res.v0;
v___y_4397_ = _res.v1;
}
lean_dec_ref(v___x_4351_);
if (v___y_4397_ == 0)
{
lean_object* v___x_4398_; lean_object* v___x_4399_; lean_object* v___x_4400_; lean_object* v_a_4401_; lean_object* v___x_4403_; uint8_t v_isShared_4404_; uint8_t v_isSharedCheck_4408_; 
lean_dec(v___y_4396_);
lean_inc(v_a_4378_);
v___x_4398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4398_, 0, v_a_4378_);
v___x_4399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4399_, 0, v___x_4398_);
v___x_4400_ = l_Lake_buildAction___at___00__private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild_spec__0___lam__0(v___x_4354_, v___x_4399_, v_a_4377_);
lean_dec_ref_known(v___x_4399_, 1);
lean_dec(v___x_4354_);
v_a_4401_ = lean_ctor_get(v___x_4400_, 1);
v_isSharedCheck_4408_ = !lean_is_exclusive(v___x_4400_);
if (v_isSharedCheck_4408_ == 0)
{
lean_object* v_unused_4409_; 
v_unused_4409_ = lean_ctor_get(v___x_4400_, 0);
lean_dec(v_unused_4409_);
v___x_4403_ = v___x_4400_;
v_isShared_4404_ = v_isSharedCheck_4408_;
goto v_resetjp_4402_;
}
else
{
lean_inc(v_a_4401_);
lean_dec(v___x_4400_);
v___x_4403_ = lean_box(0);
v_isShared_4404_ = v_isSharedCheck_4408_;
goto v_resetjp_4402_;
}
v_resetjp_4402_:
{
lean_object* v___x_4406_; 
if (v_isShared_4404_ == 0)
{
lean_ctor_set(v___x_4403_, 0, v_a_4378_);
v___x_4406_ = v___x_4403_;
goto v_reusejp_4405_;
}
else
{
lean_object* v_reuseFailAlloc_4407_; 
v_reuseFailAlloc_4407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4407_, 0, v_a_4378_);
lean_ctor_set(v_reuseFailAlloc_4407_, 1, v_a_4401_);
v___x_4406_ = v_reuseFailAlloc_4407_;
goto v_reusejp_4405_;
}
v_reusejp_4405_:
{
return v___x_4406_;
}
}
}
else
{
lean_object* v___x_4411_; uint8_t v_isShared_4412_; uint8_t v_isSharedCheck_4420_; 
lean_inc(v_buildTime_4385_);
lean_inc_ref(v_trace_4384_);
lean_inc_ref(v_log_4380_);
lean_dec(v_a_4378_);
v_isSharedCheck_4420_ = !lean_is_exclusive(v_a_4377_);
if (v_isSharedCheck_4420_ == 0)
{
lean_object* v_unused_4421_; lean_object* v_unused_4422_; lean_object* v_unused_4423_; 
v_unused_4421_ = lean_ctor_get(v_a_4377_, 2);
lean_dec(v_unused_4421_);
v_unused_4422_ = lean_ctor_get(v_a_4377_, 1);
lean_dec(v_unused_4422_);
v_unused_4423_ = lean_ctor_get(v_a_4377_, 0);
lean_dec(v_unused_4423_);
v___x_4411_ = v_a_4377_;
v_isShared_4412_ = v_isSharedCheck_4420_;
goto v_resetjp_4410_;
}
else
{
lean_dec(v_a_4377_);
v___x_4411_ = lean_box(0);
v_isShared_4412_ = v_isSharedCheck_4420_;
goto v_resetjp_4410_;
}
v_resetjp_4410_:
{
lean_object* v___x_4413_; uint8_t v___x_4414_; lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4418_; 
v___x_4413_ = lean_io_error_to_string(v___y_4396_);
v___x_4414_ = 3;
v___x_4415_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4415_, 0, v___x_4413_);
lean_ctor_set_uint8(v___x_4415_, sizeof(void*)*1, v___x_4414_);
v___x_4416_ = lean_array_push(v_log_4380_, v___x_4415_);
if (v_isShared_4412_ == 0)
{
lean_ctor_set(v___x_4411_, 0, v___x_4416_);
v___x_4418_ = v___x_4411_;
goto v_reusejp_4417_;
}
else
{
lean_object* v_reuseFailAlloc_4419_; 
v_reuseFailAlloc_4419_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4419_, 0, v___x_4416_);
lean_ctor_set(v_reuseFailAlloc_4419_, 1, v_trace_4384_);
lean_ctor_set(v_reuseFailAlloc_4419_, 2, v_buildTime_4385_);
lean_ctor_set_uint8(v_reuseFailAlloc_4419_, sizeof(void*)*3, v_action_4381_);
lean_ctor_set_uint8(v_reuseFailAlloc_4419_, sizeof(void*)*3 + 1, v_wantsRebuild_4382_);
lean_ctor_set_uint8(v_reuseFailAlloc_4419_, sizeof(void*)*3 + 2, v_canceled_4383_);
v___x_4418_ = v_reuseFailAlloc_4419_;
goto v_reusejp_4417_;
}
v_reusejp_4417_:
{
v_a_4356_ = v___x_4388_;
v_a_4357_ = v___x_4418_;
goto v___jp_4355_;
}
}
}
}
else
{
lean_object* v___x_4425_; uint8_t v_isShared_4426_; uint8_t v_isSharedCheck_4434_; 
lean_inc(v_buildTime_4385_);
lean_inc_ref(v_trace_4384_);
lean_inc_ref(v_log_4380_);
lean_dec(v_a_4378_);
lean_dec_ref(v___x_4351_);
v_isSharedCheck_4434_ = !lean_is_exclusive(v_a_4377_);
if (v_isSharedCheck_4434_ == 0)
{
lean_object* v_unused_4435_; lean_object* v_unused_4436_; lean_object* v_unused_4437_; 
v_unused_4435_ = lean_ctor_get(v_a_4377_, 2);
lean_dec(v_unused_4435_);
v_unused_4436_ = lean_ctor_get(v_a_4377_, 1);
lean_dec(v_unused_4436_);
v_unused_4437_ = lean_ctor_get(v_a_4377_, 0);
lean_dec(v_unused_4437_);
v___x_4425_ = v_a_4377_;
v_isShared_4426_ = v_isSharedCheck_4434_;
goto v_resetjp_4424_;
}
else
{
lean_dec(v_a_4377_);
v___x_4425_ = lean_box(0);
v_isShared_4426_ = v_isSharedCheck_4434_;
goto v_resetjp_4424_;
}
v_resetjp_4424_:
{
lean_object* v___x_4427_; uint8_t v___x_4428_; lean_object* v___x_4429_; lean_object* v___x_4430_; lean_object* v___x_4432_; 
v___x_4427_ = lean_io_error_to_string(v___y_4394_);
v___x_4428_ = 3;
v___x_4429_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4429_, 0, v___x_4427_);
lean_ctor_set_uint8(v___x_4429_, sizeof(void*)*1, v___x_4428_);
v___x_4430_ = lean_array_push(v_log_4380_, v___x_4429_);
if (v_isShared_4426_ == 0)
{
lean_ctor_set(v___x_4425_, 0, v___x_4430_);
v___x_4432_ = v___x_4425_;
goto v_reusejp_4431_;
}
else
{
lean_object* v_reuseFailAlloc_4433_; 
v_reuseFailAlloc_4433_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4433_, 0, v___x_4430_);
lean_ctor_set(v_reuseFailAlloc_4433_, 1, v_trace_4384_);
lean_ctor_set(v_reuseFailAlloc_4433_, 2, v_buildTime_4385_);
lean_ctor_set_uint8(v_reuseFailAlloc_4433_, sizeof(void*)*3, v_action_4381_);
lean_ctor_set_uint8(v_reuseFailAlloc_4433_, sizeof(void*)*3 + 1, v_wantsRebuild_4382_);
lean_ctor_set_uint8(v_reuseFailAlloc_4433_, sizeof(void*)*3 + 2, v_canceled_4383_);
v___x_4432_ = v_reuseFailAlloc_4433_;
goto v_reusejp_4431_;
}
v_reusejp_4431_:
{
v_a_4356_ = v___x_4388_;
v_a_4357_ = v___x_4432_;
goto v___jp_4355_;
}
}
}
}
}
else
{
lean_object* v_a_4446_; lean_object* v_a_4447_; 
lean_dec_ref(v___x_4351_);
lean_dec_ref(v_traceFile_4314_);
lean_dec_ref(v_depTrace_4313_);
v_a_4446_ = lean_ctor_get(v___x_4376_, 0);
lean_inc(v_a_4446_);
v_a_4447_ = lean_ctor_get(v___x_4376_, 1);
lean_inc(v_a_4447_);
lean_dec_ref_known(v___x_4376_, 2);
v_a_4356_ = v_a_4446_;
v_a_4357_ = v_a_4447_;
goto v___jp_4355_;
}
}
else
{
lean_object* v___x_4449_; uint8_t v_isShared_4450_; uint8_t v_isSharedCheck_4459_; 
lean_inc(v_buildTime_4373_);
lean_inc_ref(v_trace_4372_);
lean_inc_ref(v_log_4368_);
lean_dec_ref(v___x_4351_);
lean_dec_ref(v_traceFile_4314_);
lean_dec_ref(v_depTrace_4313_);
lean_dec_ref(v_ext_4310_);
lean_dec_ref(v_file_4308_);
v_isSharedCheck_4459_ = !lean_is_exclusive(v_a_4367_);
if (v_isSharedCheck_4459_ == 0)
{
lean_object* v_unused_4460_; lean_object* v_unused_4461_; lean_object* v_unused_4462_; 
v_unused_4460_ = lean_ctor_get(v_a_4367_, 2);
lean_dec(v_unused_4460_);
v_unused_4461_ = lean_ctor_get(v_a_4367_, 1);
lean_dec(v_unused_4461_);
v_unused_4462_ = lean_ctor_get(v_a_4367_, 0);
lean_dec(v_unused_4462_);
v___x_4449_ = v_a_4367_;
v_isShared_4450_ = v_isSharedCheck_4459_;
goto v_resetjp_4448_;
}
else
{
lean_dec(v_a_4367_);
v___x_4449_ = lean_box(0);
v_isShared_4450_ = v_isSharedCheck_4459_;
goto v_resetjp_4448_;
}
v_resetjp_4448_:
{
lean_object* v___x_4451_; uint8_t v___x_4452_; lean_object* v___x_4453_; lean_object* v___x_4454_; lean_object* v___x_4455_; lean_object* v___x_4457_; 
v___x_4451_ = lean_io_error_to_string(v___y_4374_);
v___x_4452_ = 3;
v___x_4453_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4453_, 0, v___x_4451_);
lean_ctor_set_uint8(v___x_4453_, sizeof(void*)*1, v___x_4452_);
v___x_4454_ = lean_array_get_size(v_log_4368_);
v___x_4455_ = lean_array_push(v_log_4368_, v___x_4453_);
if (v_isShared_4450_ == 0)
{
lean_ctor_set(v___x_4449_, 0, v___x_4455_);
v___x_4457_ = v___x_4449_;
goto v_reusejp_4456_;
}
else
{
lean_object* v_reuseFailAlloc_4458_; 
v_reuseFailAlloc_4458_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4458_, 0, v___x_4455_);
lean_ctor_set(v_reuseFailAlloc_4458_, 1, v_trace_4372_);
lean_ctor_set(v_reuseFailAlloc_4458_, 2, v_buildTime_4373_);
lean_ctor_set_uint8(v_reuseFailAlloc_4458_, sizeof(void*)*3, v_action_4369_);
lean_ctor_set_uint8(v_reuseFailAlloc_4458_, sizeof(void*)*3 + 1, v_wantsRebuild_4370_);
lean_ctor_set_uint8(v_reuseFailAlloc_4458_, sizeof(void*)*3 + 2, v_canceled_4371_);
v___x_4457_ = v_reuseFailAlloc_4458_;
goto v_reusejp_4456_;
}
v_reusejp_4456_:
{
v_a_4356_ = v___x_4454_;
v_a_4357_ = v___x_4457_;
goto v___jp_4355_;
}
}
}
}
else
{
lean_object* v_a_4463_; lean_object* v_a_4464_; 
lean_dec_ref(v___x_4351_);
lean_dec_ref(v_traceFile_4314_);
lean_dec_ref(v_depTrace_4313_);
lean_dec_ref(v_ext_4310_);
lean_dec_ref(v_file_4308_);
v_a_4463_ = lean_ctor_get(v___x_4366_, 0);
lean_inc(v_a_4463_);
v_a_4464_ = lean_ctor_get(v___x_4366_, 1);
lean_inc(v_a_4464_);
lean_dec_ref_known(v___x_4366_, 2);
v_a_4356_ = v_a_4463_;
v_a_4357_ = v_a_4464_;
goto v___jp_4355_;
}
}
}
else
{
lean_object* v___x_4466_; uint8_t v___x_4467_; lean_object* v___x_4468_; lean_object* v___x_4469_; lean_object* v___x_4471_; 
lean_dec_ref(v___x_4351_);
lean_dec_ref(v_traceFile_4314_);
lean_dec_ref(v_depTrace_4313_);
lean_dec_ref(v_a_4312_);
lean_dec_ref(v_ext_4310_);
lean_dec_ref(v_build_4309_);
lean_dec_ref(v_file_4308_);
v___x_4466_ = lean_io_error_to_string(v___y_4362_);
v___x_4467_ = 3;
v___x_4468_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4468_, 0, v___x_4466_);
lean_ctor_set_uint8(v___x_4468_, sizeof(void*)*1, v___x_4467_);
v___x_4469_ = lean_array_push(v_log_4339_, v___x_4468_);
if (v_isShared_4347_ == 0)
{
lean_ctor_set(v___x_4346_, 0, v___x_4469_);
v___x_4471_ = v___x_4346_;
goto v_reusejp_4470_;
}
else
{
lean_object* v_reuseFailAlloc_4472_; 
v_reuseFailAlloc_4472_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4472_, 0, v___x_4469_);
lean_ctor_set(v_reuseFailAlloc_4472_, 1, v_trace_4343_);
lean_ctor_set(v_reuseFailAlloc_4472_, 2, v_buildTime_4344_);
lean_ctor_set_uint8(v_reuseFailAlloc_4472_, sizeof(void*)*3 + 1, v_wantsRebuild_4341_);
lean_ctor_set_uint8(v_reuseFailAlloc_4472_, sizeof(void*)*3 + 2, v_canceled_4342_);
v___x_4471_ = v_reuseFailAlloc_4472_;
goto v_reusejp_4470_;
}
v_reusejp_4470_:
{
lean_ctor_set_uint8(v___x_4471_, sizeof(void*)*3, v___x_4349_);
v_a_4356_ = v___x_4361_;
v_a_4357_ = v___x_4471_;
goto v___jp_4355_;
}
}
v___jp_4355_:
{
lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v_a_4360_; 
v___x_4358_ = lean_box(0);
v___x_4359_ = l_Lake_buildAction___at___00__private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild_spec__0___lam__0(v___x_4354_, v___x_4358_, v_a_4357_);
lean_dec(v___x_4354_);
v_a_4360_ = lean_ctor_get(v___x_4359_, 1);
lean_inc(v_a_4360_);
lean_dec_ref(v___x_4359_);
v_a_4323_ = v_a_4356_;
v_a_4324_ = v_a_4360_;
goto v___jp_4322_;
}
}
else
{
lean_object* v___x_4473_; uint8_t v___x_4474_; lean_object* v___x_4475_; lean_object* v___x_4476_; lean_object* v___x_4477_; lean_object* v___x_4479_; 
lean_dec_ref(v___x_4351_);
lean_dec_ref(v_traceFile_4314_);
lean_dec_ref(v_depTrace_4313_);
lean_dec_ref(v_a_4312_);
lean_dec_ref(v_ext_4310_);
lean_dec_ref(v_build_4309_);
lean_dec_ref(v_file_4308_);
v___x_4473_ = lean_io_error_to_string(v___y_4352_);
v___x_4474_ = 3;
v___x_4475_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4475_, 0, v___x_4473_);
lean_ctor_set_uint8(v___x_4475_, sizeof(void*)*1, v___x_4474_);
v___x_4476_ = lean_array_get_size(v_log_4339_);
v___x_4477_ = lean_array_push(v_log_4339_, v___x_4475_);
if (v_isShared_4347_ == 0)
{
lean_ctor_set(v___x_4346_, 0, v___x_4477_);
v___x_4479_ = v___x_4346_;
goto v_reusejp_4478_;
}
else
{
lean_object* v_reuseFailAlloc_4481_; 
v_reuseFailAlloc_4481_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4481_, 0, v___x_4477_);
lean_ctor_set(v_reuseFailAlloc_4481_, 1, v_trace_4343_);
lean_ctor_set(v_reuseFailAlloc_4481_, 2, v_buildTime_4344_);
lean_ctor_set_uint8(v_reuseFailAlloc_4481_, sizeof(void*)*3 + 1, v_wantsRebuild_4341_);
lean_ctor_set_uint8(v_reuseFailAlloc_4481_, sizeof(void*)*3 + 2, v_canceled_4342_);
v___x_4479_ = v_reuseFailAlloc_4481_;
goto v_reusejp_4478_;
}
v_reusejp_4478_:
{
lean_object* v___x_4480_; 
lean_ctor_set_uint8(v___x_4479_, sizeof(void*)*3, v___x_4349_);
v___x_4480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4480_, 0, v___x_4476_);
lean_ctor_set(v___x_4480_, 1, v___x_4479_);
return v___x_4480_;
}
}
}
else
{
uint8_t v___x_4482_; 
lean_dec_ref(v_a_4312_);
lean_dec_ref(v_ext_4310_);
lean_dec_ref(v_build_4309_);
lean_dec_ref(v_file_4308_);
v___x_4482_ = l_System_FilePath_pathExists(v_traceFile_4314_);
lean_dec_ref(v_traceFile_4314_);
if (v___x_4482_ == 0)
{
lean_dec_ref(v___x_4351_);
lean_del_object(v___x_4346_);
lean_dec_ref(v_depTrace_4313_);
v_log_4327_ = v_log_4339_;
v_action_4328_ = v___x_4349_;
v_wantsRebuild_4329_ = v_noBuild_4348_;
v_canceled_4330_ = v_canceled_4342_;
v_trace_4331_ = v_trace_4343_;
v_buildTime_4332_ = v_buildTime_4344_;
goto v___jp_4326_;
}
else
{
lean_object* v___x_4483_; lean_object* v___x_4484_; lean_object* v___x_4485_; lean_object* v___y_4486_; uint8_t v___y_4487_; 
v___x_4483_ = lean_box(0);
v___x_4484_ = ((lean_object*)(l_Lake_BuildMetadata_fromJsonObject_x3f___closed__1));
v___x_4485_ = l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(v_depTrace_4313_, v___x_4483_, v___x_4484_);
{
struct lean_results_1 _res = l_Lake_BuildMetadata_writeFile(v___x_4351_, v___x_4485_);
v___y_4486_ = _res.v0;
v___y_4487_ = _res.v1;
}
if (v___y_4487_ == 0)
{
lean_dec(v___y_4486_);
lean_del_object(v___x_4346_);
v_log_4327_ = v_log_4339_;
v_action_4328_ = v___x_4349_;
v_wantsRebuild_4329_ = v_noBuild_4348_;
v_canceled_4330_ = v_canceled_4342_;
v_trace_4331_ = v_trace_4343_;
v_buildTime_4332_ = v_buildTime_4344_;
goto v___jp_4326_;
}
else
{
lean_object* v___x_4488_; uint8_t v___x_4489_; lean_object* v___x_4490_; lean_object* v___x_4491_; lean_object* v___x_4492_; lean_object* v___x_4494_; 
v___x_4488_ = lean_io_error_to_string(v___y_4486_);
v___x_4489_ = 3;
v___x_4490_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4490_, 0, v___x_4488_);
lean_ctor_set_uint8(v___x_4490_, sizeof(void*)*1, v___x_4489_);
v___x_4491_ = lean_array_get_size(v_log_4339_);
v___x_4492_ = lean_array_push(v_log_4339_, v___x_4490_);
if (v_isShared_4347_ == 0)
{
lean_ctor_set(v___x_4346_, 0, v___x_4492_);
v___x_4494_ = v___x_4346_;
goto v_reusejp_4493_;
}
else
{
lean_object* v_reuseFailAlloc_4496_; 
v_reuseFailAlloc_4496_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4496_, 0, v___x_4492_);
lean_ctor_set(v_reuseFailAlloc_4496_, 1, v_trace_4343_);
lean_ctor_set(v_reuseFailAlloc_4496_, 2, v_buildTime_4344_);
lean_ctor_set_uint8(v_reuseFailAlloc_4496_, sizeof(void*)*3 + 2, v_canceled_4342_);
v___x_4494_ = v_reuseFailAlloc_4496_;
goto v_reusejp_4493_;
}
v_reusejp_4493_:
{
lean_object* v___x_4495_; 
lean_ctor_set_uint8(v___x_4494_, sizeof(void*)*3, v___x_4349_);
lean_ctor_set_uint8(v___x_4494_, sizeof(void*)*3 + 1, v_noBuild_4348_);
v___x_4495_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4495_, 0, v___x_4491_);
lean_ctor_set(v___x_4495_, 1, v___x_4494_);
return v___x_4495_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild_spec__0___boxed(lean_object* v_file_4498_, lean_object* v_build_4499_, lean_object* v_ext_4500_, lean_object* v_text_4501_, lean_object* v_a_4502_, lean_object* v_depTrace_4503_, lean_object* v_traceFile_4504_, lean_object* v_action_4505_, lean_object* v_a_4506_, lean_object* v_a_4507_, lean_object* v_a_4508_, lean_object* v_a_4509_, lean_object* v_a_4510_, lean_object* v_a_4511_){
_start:
{
uint8_t v_text_boxed_4512_; uint8_t v_action_boxed_4513_; lean_object* v_res_4514_; 
v_text_boxed_4512_ = lean_unbox(v_text_4501_);
v_action_boxed_4513_ = lean_unbox(v_action_4505_);
v_res_4514_ = l_Lake_buildAction___at___00__private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild_spec__0(v_file_4498_, v_build_4499_, v_ext_4500_, v_text_boxed_4512_, v_a_4502_, v_depTrace_4503_, v_traceFile_4504_, v_action_boxed_4513_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_, v_a_4510_);
lean_dec_ref(v_a_4509_);
lean_dec_ref(v_a_4508_);
lean_dec(v_a_4507_);
lean_dec(v_a_4506_);
return v_res_4514_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild(lean_object* v_file_4515_, lean_object* v_build_4516_, uint8_t v_text_4517_, lean_object* v_ext_4518_, lean_object* v_depTrace_4519_, lean_object* v_traceFile_4520_, lean_object* v_a_4521_, lean_object* v_a_4522_, lean_object* v_a_4523_, lean_object* v_a_4524_, lean_object* v_a_4525_, lean_object* v_a_4526_){
_start:
{
uint8_t v___x_4528_; lean_object* v___x_4529_; 
v___x_4528_ = 5;
v___x_4529_ = l_Lake_buildAction___at___00__private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild_spec__0(v_file_4515_, v_build_4516_, v_ext_4518_, v_text_4517_, v_a_4521_, v_depTrace_4519_, v_traceFile_4520_, v___x_4528_, v_a_4522_, v_a_4523_, v_a_4524_, v_a_4525_, v_a_4526_);
return v___x_4529_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild___boxed(lean_object* v_file_4530_, lean_object* v_build_4531_, lean_object* v_text_4532_, lean_object* v_ext_4533_, lean_object* v_depTrace_4534_, lean_object* v_traceFile_4535_, lean_object* v_a_4536_, lean_object* v_a_4537_, lean_object* v_a_4538_, lean_object* v_a_4539_, lean_object* v_a_4540_, lean_object* v_a_4541_, lean_object* v_a_4542_){
_start:
{
uint8_t v_text_boxed_4543_; lean_object* v_res_4544_; 
v_text_boxed_4543_ = lean_unbox(v_text_4532_);
v_res_4544_ = l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild(v_file_4530_, v_build_4531_, v_text_boxed_4543_, v_ext_4533_, v_depTrace_4534_, v_traceFile_4535_, v_a_4536_, v_a_4537_, v_a_4538_, v_a_4539_, v_a_4540_, v_a_4541_);
lean_dec_ref(v_a_4540_);
lean_dec_ref(v_a_4539_);
lean_dec(v_a_4538_);
lean_dec(v_a_4537_);
return v_res_4544_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime___redArg(lean_object* v_art_4546_, lean_object* v_traceFile_4547_, lean_object* v_a_4548_){
_start:
{
lean_object* v_log_4550_; uint8_t v_action_4551_; uint8_t v_wantsRebuild_4552_; uint8_t v_canceled_4553_; lean_object* v_trace_4554_; lean_object* v_buildTime_4555_; lean_object* v___x_4556_; 
v_log_4550_ = lean_ctor_get(v_a_4548_, 0);
v_action_4551_ = lean_ctor_get_uint8(v_a_4548_, sizeof(void*)*3);
v_wantsRebuild_4552_ = lean_ctor_get_uint8(v_a_4548_, sizeof(void*)*3 + 1);
v_canceled_4553_ = lean_ctor_get_uint8(v_a_4548_, sizeof(void*)*3 + 2);
v_trace_4554_ = lean_ctor_get(v_a_4548_, 1);
v_buildTime_4555_ = lean_ctor_get(v_a_4548_, 2);
v___x_4556_ = lean_io_metadata(v_traceFile_4547_);
if (lean_ptr_tag(v___x_4556_) == 0)
{
lean_object* v_a_4557_; lean_object* v_modified_4558_; lean_object* v_descr_4559_; lean_object* v_path_4560_; lean_object* v_name_4561_; lean_object* v___x_4563_; uint8_t v_isShared_4564_; uint8_t v_isSharedCheck_4569_; 
v_a_4557_ = lean_ctor_get(v___x_4556_, 0);
lean_inc(v_a_4557_);
lean_dec_ref_known(v___x_4556_, 1);
v_modified_4558_ = lean_ctor_get(v_a_4557_, 1);
lean_inc_ref(v_modified_4558_);
lean_dec(v_a_4557_);
v_descr_4559_ = lean_ctor_get(v_art_4546_, 0);
v_path_4560_ = lean_ctor_get(v_art_4546_, 1);
v_name_4561_ = lean_ctor_get(v_art_4546_, 2);
v_isSharedCheck_4569_ = !lean_is_exclusive(v_art_4546_);
if (v_isSharedCheck_4569_ == 0)
{
lean_object* v_unused_4570_; 
v_unused_4570_ = lean_ctor_get(v_art_4546_, 3);
lean_dec(v_unused_4570_);
v___x_4563_ = v_art_4546_;
v_isShared_4564_ = v_isSharedCheck_4569_;
goto v_resetjp_4562_;
}
else
{
lean_inc(v_name_4561_);
lean_inc(v_path_4560_);
lean_inc(v_descr_4559_);
lean_dec(v_art_4546_);
v___x_4563_ = lean_box(0);
v_isShared_4564_ = v_isSharedCheck_4569_;
goto v_resetjp_4562_;
}
v_resetjp_4562_:
{
lean_object* v___x_4566_; 
if (v_isShared_4564_ == 0)
{
lean_ctor_set(v___x_4563_, 3, v_modified_4558_);
v___x_4566_ = v___x_4563_;
goto v_reusejp_4565_;
}
else
{
lean_object* v_reuseFailAlloc_4568_; 
v_reuseFailAlloc_4568_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_4568_, 0, v_descr_4559_);
lean_ctor_set(v_reuseFailAlloc_4568_, 1, v_path_4560_);
lean_ctor_set(v_reuseFailAlloc_4568_, 2, v_name_4561_);
lean_ctor_set(v_reuseFailAlloc_4568_, 3, v_modified_4558_);
v___x_4566_ = v_reuseFailAlloc_4568_;
goto v_reusejp_4565_;
}
v_reusejp_4565_:
{
lean_object* v___x_4567_; 
v___x_4567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4567_, 0, v___x_4566_);
lean_ctor_set(v___x_4567_, 1, v_a_4548_);
return v___x_4567_;
}
}
}
else
{
lean_object* v_a_4571_; 
v_a_4571_ = lean_ctor_get(v___x_4556_, 0);
lean_inc(v_a_4571_);
lean_dec_ref_known(v___x_4556_, 1);
if (lean_obj_tag(v_a_4571_) == 11)
{
lean_object* v___x_4572_; 
lean_dec_ref_known(v_a_4571_, 2);
v___x_4572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4572_, 0, v_art_4546_);
lean_ctor_set(v___x_4572_, 1, v_a_4548_);
return v___x_4572_;
}
else
{
lean_object* v___x_4574_; uint8_t v_isShared_4575_; uint8_t v_isSharedCheck_4587_; 
lean_inc(v_buildTime_4555_);
lean_inc_ref(v_trace_4554_);
lean_inc_ref(v_log_4550_);
lean_dec_ref(v_art_4546_);
v_isSharedCheck_4587_ = !lean_is_exclusive(v_a_4548_);
if (v_isSharedCheck_4587_ == 0)
{
lean_object* v_unused_4588_; lean_object* v_unused_4589_; lean_object* v_unused_4590_; 
v_unused_4588_ = lean_ctor_get(v_a_4548_, 2);
lean_dec(v_unused_4588_);
v_unused_4589_ = lean_ctor_get(v_a_4548_, 1);
lean_dec(v_unused_4589_);
v_unused_4590_ = lean_ctor_get(v_a_4548_, 0);
lean_dec(v_unused_4590_);
v___x_4574_ = v_a_4548_;
v_isShared_4575_ = v_isSharedCheck_4587_;
goto v_resetjp_4573_;
}
else
{
lean_dec(v_a_4548_);
v___x_4574_ = lean_box(0);
v_isShared_4575_ = v_isSharedCheck_4587_;
goto v_resetjp_4573_;
}
v_resetjp_4573_:
{
lean_object* v___x_4576_; lean_object* v___x_4577_; lean_object* v___x_4578_; uint8_t v___x_4579_; lean_object* v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4584_; 
v___x_4576_ = ((lean_object*)(l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime___redArg___closed__0));
v___x_4577_ = lean_io_error_to_string(v_a_4571_);
v___x_4578_ = lean_string_append(v___x_4576_, v___x_4577_);
lean_dec_ref(v___x_4577_);
v___x_4579_ = 3;
v___x_4580_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4580_, 0, v___x_4578_);
lean_ctor_set_uint8(v___x_4580_, sizeof(void*)*1, v___x_4579_);
v___x_4581_ = lean_array_get_size(v_log_4550_);
v___x_4582_ = lean_array_push(v_log_4550_, v___x_4580_);
if (v_isShared_4575_ == 0)
{
lean_ctor_set(v___x_4574_, 0, v___x_4582_);
v___x_4584_ = v___x_4574_;
goto v_reusejp_4583_;
}
else
{
lean_object* v_reuseFailAlloc_4586_; 
v_reuseFailAlloc_4586_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4586_, 0, v___x_4582_);
lean_ctor_set(v_reuseFailAlloc_4586_, 1, v_trace_4554_);
lean_ctor_set(v_reuseFailAlloc_4586_, 2, v_buildTime_4555_);
lean_ctor_set_uint8(v_reuseFailAlloc_4586_, sizeof(void*)*3, v_action_4551_);
lean_ctor_set_uint8(v_reuseFailAlloc_4586_, sizeof(void*)*3 + 1, v_wantsRebuild_4552_);
lean_ctor_set_uint8(v_reuseFailAlloc_4586_, sizeof(void*)*3 + 2, v_canceled_4553_);
v___x_4584_ = v_reuseFailAlloc_4586_;
goto v_reusejp_4583_;
}
v_reusejp_4583_:
{
lean_object* v___x_4585_; 
v___x_4585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4585_, 0, v___x_4581_);
lean_ctor_set(v___x_4585_, 1, v___x_4584_);
return v___x_4585_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime___redArg___boxed(lean_object* v_art_4591_, lean_object* v_traceFile_4592_, lean_object* v_a_4593_, lean_object* v_a_4594_){
_start:
{
lean_object* v_res_4595_; 
v_res_4595_ = l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime___redArg(v_art_4591_, v_traceFile_4592_, v_a_4593_);
lean_dec_ref(v_traceFile_4592_);
return v_res_4595_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime(lean_object* v_art_4596_, lean_object* v_traceFile_4597_, lean_object* v_a_4598_, lean_object* v_a_4599_, lean_object* v_a_4600_, lean_object* v_a_4601_, lean_object* v_a_4602_, lean_object* v_a_4603_){
_start:
{
lean_object* v___x_4605_; 
v___x_4605_ = l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime___redArg(v_art_4596_, v_traceFile_4597_, v_a_4603_);
return v___x_4605_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime___boxed(lean_object* v_art_4606_, lean_object* v_traceFile_4607_, lean_object* v_a_4608_, lean_object* v_a_4609_, lean_object* v_a_4610_, lean_object* v_a_4611_, lean_object* v_a_4612_, lean_object* v_a_4613_, lean_object* v_a_4614_){
_start:
{
lean_object* v_res_4615_; 
v_res_4615_ = l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime(v_art_4606_, v_traceFile_4607_, v_a_4608_, v_a_4609_, v_a_4610_, v_a_4611_, v_a_4612_, v_a_4613_);
lean_dec_ref(v_a_4612_);
lean_dec_ref(v_a_4611_);
lean_dec(v_a_4610_);
lean_dec(v_a_4609_);
lean_dec_ref(v_a_4608_);
lean_dec_ref(v_traceFile_4607_);
return v_res_4615_;
}
}
LEAN_EXPORT lean_object* l_Functor_mapRev___at___00Lake_buildArtifactUnlessUpToDate_spec__0___redArg(lean_object* v_a_4616_, lean_object* v_f_4617_, lean_object* v___y_4618_, lean_object* v___y_4619_, lean_object* v___y_4620_, lean_object* v___y_4621_, lean_object* v___y_4622_, lean_object* v___y_4623_){
_start:
{
lean_object* v___x_4625_; 
lean_inc_ref(v___y_4622_);
lean_inc_ref(v___y_4621_);
lean_inc(v___y_4620_);
lean_inc(v___y_4619_);
v___x_4625_ = lean_apply_7(v_a_4616_, v___y_4618_, v___y_4619_, v___y_4620_, v___y_4621_, v___y_4622_, v___y_4623_, lean_box(0));
if (lean_ptr_tag(v___x_4625_) == 0)
{
lean_object* v_a_4626_; lean_object* v_a_4627_; lean_object* v___x_4629_; uint8_t v_isShared_4630_; uint8_t v_isSharedCheck_4635_; 
v_a_4626_ = lean_ctor_get(v___x_4625_, 0);
v_a_4627_ = lean_ctor_get(v___x_4625_, 1);
v_isSharedCheck_4635_ = !lean_is_exclusive(v___x_4625_);
if (v_isSharedCheck_4635_ == 0)
{
v___x_4629_ = v___x_4625_;
v_isShared_4630_ = v_isSharedCheck_4635_;
goto v_resetjp_4628_;
}
else
{
lean_inc(v_a_4627_);
lean_inc(v_a_4626_);
lean_dec(v___x_4625_);
v___x_4629_ = lean_box(0);
v_isShared_4630_ = v_isSharedCheck_4635_;
goto v_resetjp_4628_;
}
v_resetjp_4628_:
{
lean_object* v___x_4631_; lean_object* v___x_4633_; 
v___x_4631_ = lean_apply_1(v_f_4617_, v_a_4626_);
if (v_isShared_4630_ == 0)
{
lean_ctor_set(v___x_4629_, 0, v___x_4631_);
v___x_4633_ = v___x_4629_;
goto v_reusejp_4632_;
}
else
{
lean_object* v_reuseFailAlloc_4634_; 
v_reuseFailAlloc_4634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4634_, 0, v___x_4631_);
lean_ctor_set(v_reuseFailAlloc_4634_, 1, v_a_4627_);
v___x_4633_ = v_reuseFailAlloc_4634_;
goto v_reusejp_4632_;
}
v_reusejp_4632_:
{
return v___x_4633_;
}
}
}
else
{
lean_object* v_a_4636_; lean_object* v_a_4637_; lean_object* v___x_4639_; uint8_t v_isShared_4640_; uint8_t v_isSharedCheck_4644_; 
lean_dec(v_f_4617_);
v_a_4636_ = lean_ctor_get(v___x_4625_, 0);
v_a_4637_ = lean_ctor_get(v___x_4625_, 1);
v_isSharedCheck_4644_ = !lean_is_exclusive(v___x_4625_);
if (v_isSharedCheck_4644_ == 0)
{
v___x_4639_ = v___x_4625_;
v_isShared_4640_ = v_isSharedCheck_4644_;
goto v_resetjp_4638_;
}
else
{
lean_inc(v_a_4637_);
lean_inc(v_a_4636_);
lean_dec(v___x_4625_);
v___x_4639_ = lean_box(0);
v_isShared_4640_ = v_isSharedCheck_4644_;
goto v_resetjp_4638_;
}
v_resetjp_4638_:
{
lean_object* v___x_4642_; 
if (v_isShared_4640_ == 0)
{
v___x_4642_ = v___x_4639_;
goto v_reusejp_4641_;
}
else
{
lean_object* v_reuseFailAlloc_4643_; 
v_reuseFailAlloc_4643_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4643_, 0, v_a_4636_);
lean_ctor_set(v_reuseFailAlloc_4643_, 1, v_a_4637_);
v___x_4642_ = v_reuseFailAlloc_4643_;
goto v_reusejp_4641_;
}
v_reusejp_4641_:
{
return v___x_4642_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Functor_mapRev___at___00Lake_buildArtifactUnlessUpToDate_spec__0___redArg___boxed(lean_object* v_a_4645_, lean_object* v_f_4646_, lean_object* v___y_4647_, lean_object* v___y_4648_, lean_object* v___y_4649_, lean_object* v___y_4650_, lean_object* v___y_4651_, lean_object* v___y_4652_, lean_object* v___y_4653_){
_start:
{
lean_object* v_res_4654_; 
v_res_4654_ = l_Functor_mapRev___at___00Lake_buildArtifactUnlessUpToDate_spec__0___redArg(v_a_4645_, v_f_4646_, v___y_4647_, v___y_4648_, v___y_4649_, v___y_4650_, v___y_4651_, v___y_4652_);
lean_dec_ref(v___y_4651_);
lean_dec_ref(v___y_4650_);
lean_dec(v___y_4649_);
lean_dec(v___y_4648_);
return v_res_4654_;
}
}
LEAN_EXPORT lean_object* l_Functor_mapRev___at___00Lake_buildArtifactUnlessUpToDate_spec__0(lean_object* v_00_u03b1_4655_, lean_object* v_00_u03b2_4656_, lean_object* v_a_4657_, lean_object* v_f_4658_, lean_object* v___y_4659_, lean_object* v___y_4660_, lean_object* v___y_4661_, lean_object* v___y_4662_, lean_object* v___y_4663_, lean_object* v___y_4664_){
_start:
{
lean_object* v___x_4666_; 
v___x_4666_ = l_Functor_mapRev___at___00Lake_buildArtifactUnlessUpToDate_spec__0___redArg(v_a_4657_, v_f_4658_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_, v___y_4663_, v___y_4664_);
return v___x_4666_;
}
}
LEAN_EXPORT lean_object* l_Functor_mapRev___at___00Lake_buildArtifactUnlessUpToDate_spec__0___boxed(lean_object* v_00_u03b1_4667_, lean_object* v_00_u03b2_4668_, lean_object* v_a_4669_, lean_object* v_f_4670_, lean_object* v___y_4671_, lean_object* v___y_4672_, lean_object* v___y_4673_, lean_object* v___y_4674_, lean_object* v___y_4675_, lean_object* v___y_4676_, lean_object* v___y_4677_){
_start:
{
lean_object* v_res_4678_; 
v_res_4678_ = l_Functor_mapRev___at___00Lake_buildArtifactUnlessUpToDate_spec__0(v_00_u03b1_4667_, v_00_u03b2_4668_, v_a_4669_, v_f_4670_, v___y_4671_, v___y_4672_, v___y_4673_, v___y_4674_, v___y_4675_, v___y_4676_);
lean_dec_ref(v___y_4675_);
lean_dec_ref(v___y_4674_);
lean_dec(v___y_4673_);
lean_dec(v___y_4672_);
return v_res_4678_;
}
}
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__1___lam__0(lean_object* v_a_4679_, lean_object* v_____r_4680_, lean_object* v___y_4681_, lean_object* v___y_4682_, lean_object* v___y_4683_, lean_object* v___y_4684_, lean_object* v___y_4685_, lean_object* v___y_4686_){
_start:
{
lean_object* v___x_4688_; lean_object* v___x_4689_; lean_object* v___x_4690_; 
v___x_4688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4688_, 0, v_a_4679_);
v___x_4689_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4689_, 0, v___x_4688_);
v___x_4690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4690_, 0, v___x_4689_);
lean_ctor_set(v___x_4690_, 1, v___y_4686_);
return v___x_4690_;
}
}
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__1___lam__0___boxed(lean_object* v_a_4691_, lean_object* v_____r_4692_, lean_object* v___y_4693_, lean_object* v___y_4694_, lean_object* v___y_4695_, lean_object* v___y_4696_, lean_object* v___y_4697_, lean_object* v___y_4698_, lean_object* v___y_4699_){
_start:
{
lean_object* v_res_4700_; 
v_res_4700_ = l_Lake_getArtifactsUsingTrace_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__1___lam__0(v_a_4691_, v_____r_4692_, v___y_4693_, v___y_4694_, v___y_4695_, v___y_4696_, v___y_4697_, v___y_4698_);
lean_dec_ref(v___y_4697_);
lean_dec_ref(v___y_4696_);
lean_dec(v___y_4695_);
lean_dec(v___y_4694_);
lean_dec_ref(v___y_4693_);
return v_res_4700_;
}
}
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__1(uint8_t v_exe_4701_, lean_object* v___y_4702_, uint64_t v_inputHash_4703_, lean_object* v_savedTrace_4704_, lean_object* v_pkg_4705_, lean_object* v_a_4706_, lean_object* v_a_4707_, lean_object* v_a_4708_, lean_object* v_a_4709_, lean_object* v_a_4710_){
_start:
{
lean_object* v___y_4713_; lean_object* v_a_4717_; lean_object* v_a_4718_; lean_object* v___y_4734_; 
if (lean_obj_tag(v_savedTrace_4704_) == 2)
{
lean_object* v_data_4749_; uint64_t v_depHash_4750_; lean_object* v_outputs_x3f_4751_; uint8_t v___x_4752_; 
v_data_4749_ = lean_ctor_get(v_savedTrace_4704_, 0);
lean_inc_ref(v_data_4749_);
lean_dec_ref_known(v_savedTrace_4704_, 1);
v_depHash_4750_ = lean_ctor_get_uint64(v_data_4749_, sizeof(void*)*3);
v_outputs_x3f_4751_ = lean_ctor_get(v_data_4749_, 1);
lean_inc(v_outputs_x3f_4751_);
lean_dec_ref(v_data_4749_);
v___x_4752_ = lean_uint64_dec_eq(v_depHash_4750_, v_inputHash_4703_);
if (v___x_4752_ == 0)
{
lean_dec(v_outputs_x3f_4751_);
lean_dec_ref(v_pkg_4705_);
lean_dec_ref(v___y_4702_);
v___y_4713_ = v_a_4710_;
goto v___jp_4712_;
}
else
{
if (lean_obj_tag(v_outputs_x3f_4751_) == 1)
{
lean_object* v_val_4753_; lean_object* v___x_4754_; lean_object* v___x_4755_; lean_object* v___x_4756_; 
v_val_4753_ = lean_ctor_get(v_outputs_x3f_4751_, 0);
lean_inc_n(v_val_4753_, 2);
lean_dec_ref_known(v_outputs_x3f_4751_, 1);
v___x_4754_ = lean_box(0);
v___x_4755_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4755_, 0, v_val_4753_);
lean_ctor_set(v___x_4755_, 1, v___x_4754_);
lean_ctor_set(v___x_4755_, 2, v___x_4754_);
lean_inc_ref(v___y_4702_);
v___x_4756_ = l_Lake_resolveArtifactOutput(v___x_4755_, v_exe_4701_, v___y_4702_, v_a_4706_, v_a_4707_, v_a_4708_, v_a_4709_, v_a_4710_);
if (lean_ptr_tag(v___x_4756_) == 0)
{
lean_object* v_config_4757_; lean_object* v_a_4758_; lean_object* v_a_4759_; lean_object* v_enableArtifactCache_x3f_4760_; lean_object* v_a_4762_; uint8_t v_a_4766_; lean_object* v_a_4767_; 
v_config_4757_ = lean_ctor_get(v_pkg_4705_, 6);
v_a_4758_ = lean_ctor_get(v___x_4756_, 0);
lean_inc(v_a_4758_);
v_a_4759_ = lean_ctor_get(v___x_4756_, 1);
lean_inc(v_a_4759_);
lean_dec_ref_known(v___x_4756_, 2);
v_enableArtifactCache_x3f_4760_ = lean_ctor_get(v_config_4757_, 25);
if (!lean_is_scalar(v_enableArtifactCache_x3f_4760_))
{
lean_object* v_val_4812_; uint8_t v___x_4813_; 
v_val_4812_ = lean_ctor_get(v_enableArtifactCache_x3f_4760_, 0);
v___x_4813_ = lean_unbox(v_val_4812_);
v_a_4766_ = v___x_4813_;
v_a_4767_ = v_a_4759_;
goto v___jp_4765_;
}
else
{
lean_object* v_toContext_4800_; lean_object* v_lakeEnv_4801_; lean_object* v_enableArtifactCache_x3f_4802_; 
v_toContext_4800_ = lean_ctor_get(v_a_4709_, 1);
v_lakeEnv_4801_ = lean_ctor_get(v_toContext_4800_, 0);
v_enableArtifactCache_x3f_4802_ = lean_ctor_get(v_lakeEnv_4801_, 6);
if (!lean_is_scalar(v_enableArtifactCache_x3f_4802_))
{
lean_object* v_val_4810_; uint8_t v___x_4811_; 
v_val_4810_ = lean_ctor_get(v_enableArtifactCache_x3f_4802_, 0);
v___x_4811_ = lean_unbox(v_val_4810_);
v_a_4766_ = v___x_4811_;
v_a_4767_ = v_a_4759_;
goto v___jp_4765_;
}
else
{
lean_object* v_packages_4803_; lean_object* v___x_4804_; lean_object* v___x_4805_; lean_object* v_config_4806_; lean_object* v_enableArtifactCache_x3f_4807_; 
v_packages_4803_ = lean_ctor_get(v_toContext_4800_, 4);
v___x_4804_ = lean_unsigned_to_nat(0u);
v___x_4805_ = lean_array_fget_borrowed(v_packages_4803_, v___x_4804_);
v_config_4806_ = lean_ctor_get(v___x_4805_, 6);
v_enableArtifactCache_x3f_4807_ = lean_ctor_get(v_config_4806_, 25);
if (!lean_is_scalar(v_enableArtifactCache_x3f_4807_))
{
lean_object* v_val_4808_; uint8_t v___x_4809_; 
v_val_4808_ = lean_ctor_get(v_enableArtifactCache_x3f_4807_, 0);
v___x_4809_ = lean_unbox(v_val_4808_);
v_a_4766_ = v___x_4809_;
v_a_4767_ = v_a_4759_;
goto v___jp_4765_;
}
else
{
lean_dec(v_val_4753_);
lean_dec_ref(v_pkg_4705_);
v_a_4762_ = v_a_4759_;
goto v___jp_4761_;
}
}
}
v___jp_4761_:
{
lean_object* v___x_4763_; lean_object* v___x_4764_; 
v___x_4763_ = lean_box(0);
v___x_4764_ = l_Lake_getArtifactsUsingTrace_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__1___lam__0(v_a_4758_, v___x_4763_, v___y_4702_, v_a_4706_, v_a_4707_, v_a_4708_, v_a_4709_, v_a_4762_);
lean_dec_ref(v___y_4702_);
v___y_4734_ = v___x_4764_;
goto v___jp_4733_;
}
v___jp_4765_:
{
if (v_a_4766_ == 0)
{
lean_dec(v_val_4753_);
lean_dec_ref(v_pkg_4705_);
v_a_4762_ = v_a_4767_;
goto v___jp_4761_;
}
else
{
lean_object* v_toContext_4768_; lean_object* v_log_4769_; uint8_t v_action_4770_; uint8_t v_wantsRebuild_4771_; uint8_t v_canceled_4772_; lean_object* v_trace_4773_; lean_object* v_buildTime_4774_; lean_object* v_lakeCache_4775_; lean_object* v___x_4776_; uint8_t v___x_4777_; lean_object* v___y_4778_; uint8_t v___y_4779_; 
v_toContext_4768_ = lean_ctor_get(v_a_4709_, 1);
v_log_4769_ = lean_ctor_get(v_a_4767_, 0);
v_action_4770_ = lean_ctor_get_uint8(v_a_4767_, sizeof(void*)*3);
v_wantsRebuild_4771_ = lean_ctor_get_uint8(v_a_4767_, sizeof(void*)*3 + 1);
v_canceled_4772_ = lean_ctor_get_uint8(v_a_4767_, sizeof(void*)*3 + 2);
v_trace_4773_ = lean_ctor_get(v_a_4767_, 1);
v_buildTime_4774_ = lean_ctor_get(v_a_4767_, 2);
v_lakeCache_4775_ = lean_ctor_get(v_toContext_4768_, 2);
v___x_4776_ = l_Lake_Package_cacheScope(v_pkg_4705_);
v___x_4777_ = 0;
lean_inc_ref(v_lakeCache_4775_);
{
struct lean_results_1 _res = l___private_Lake_Config_Cache_0__Lake_Cache_writeOutputsCore(v_lakeCache_4775_, v___x_4776_, v_inputHash_4703_, v_val_4753_, v___x_4754_, v___x_4754_, v___x_4777_);
v___y_4778_ = _res.v0;
v___y_4779_ = _res.v1;
}
if (v___y_4779_ == 0)
{
lean_object* v___x_4780_; lean_object* v___x_4781_; 
lean_dec(v___y_4778_);
v___x_4780_ = lean_box(0);
v___x_4781_ = l_Lake_getArtifactsUsingTrace_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__1___lam__0(v_a_4758_, v___x_4780_, v___y_4702_, v_a_4706_, v_a_4707_, v_a_4708_, v_a_4709_, v_a_4767_);
lean_dec_ref(v___y_4702_);
v___y_4734_ = v___x_4781_;
goto v___jp_4733_;
}
else
{
lean_object* v___x_4783_; uint8_t v_isShared_4784_; uint8_t v_isSharedCheck_4796_; 
lean_inc(v_buildTime_4774_);
lean_inc_ref(v_trace_4773_);
lean_inc_ref(v_log_4769_);
v_isSharedCheck_4796_ = !lean_is_exclusive(v_a_4767_);
if (v_isSharedCheck_4796_ == 0)
{
lean_object* v_unused_4797_; lean_object* v_unused_4798_; lean_object* v_unused_4799_; 
v_unused_4797_ = lean_ctor_get(v_a_4767_, 2);
lean_dec(v_unused_4797_);
v_unused_4798_ = lean_ctor_get(v_a_4767_, 1);
lean_dec(v_unused_4798_);
v_unused_4799_ = lean_ctor_get(v_a_4767_, 0);
lean_dec(v_unused_4799_);
v___x_4783_ = v_a_4767_;
v_isShared_4784_ = v_isSharedCheck_4796_;
goto v_resetjp_4782_;
}
else
{
lean_dec(v_a_4767_);
v___x_4783_ = lean_box(0);
v_isShared_4784_ = v_isSharedCheck_4796_;
goto v_resetjp_4782_;
}
v_resetjp_4782_:
{
lean_object* v___x_4785_; lean_object* v___x_4786_; lean_object* v___x_4787_; uint8_t v___x_4788_; lean_object* v___x_4789_; lean_object* v___x_4790_; lean_object* v___x_4791_; lean_object* v___x_4793_; 
v___x_4785_ = ((lean_object*)(l_Lake_getArtifactsUsingTrace_x3f___redArg___closed__0));
v___x_4786_ = lean_io_error_to_string(v___y_4778_);
v___x_4787_ = lean_string_append(v___x_4785_, v___x_4786_);
lean_dec_ref(v___x_4786_);
v___x_4788_ = 2;
v___x_4789_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4789_, 0, v___x_4787_);
lean_ctor_set_uint8(v___x_4789_, sizeof(void*)*1, v___x_4788_);
v___x_4790_ = lean_box(0);
v___x_4791_ = lean_array_push(v_log_4769_, v___x_4789_);
if (v_isShared_4784_ == 0)
{
lean_ctor_set(v___x_4783_, 0, v___x_4791_);
v___x_4793_ = v___x_4783_;
goto v_reusejp_4792_;
}
else
{
lean_object* v_reuseFailAlloc_4795_; 
v_reuseFailAlloc_4795_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4795_, 0, v___x_4791_);
lean_ctor_set(v_reuseFailAlloc_4795_, 1, v_trace_4773_);
lean_ctor_set(v_reuseFailAlloc_4795_, 2, v_buildTime_4774_);
lean_ctor_set_uint8(v_reuseFailAlloc_4795_, sizeof(void*)*3, v_action_4770_);
lean_ctor_set_uint8(v_reuseFailAlloc_4795_, sizeof(void*)*3 + 1, v_wantsRebuild_4771_);
lean_ctor_set_uint8(v_reuseFailAlloc_4795_, sizeof(void*)*3 + 2, v_canceled_4772_);
v___x_4793_ = v_reuseFailAlloc_4795_;
goto v_reusejp_4792_;
}
v_reusejp_4792_:
{
lean_object* v___x_4794_; 
v___x_4794_ = l_Lake_getArtifactsUsingTrace_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__1___lam__0(v_a_4758_, v___x_4790_, v___y_4702_, v_a_4706_, v_a_4707_, v_a_4708_, v_a_4709_, v___x_4793_);
lean_dec_ref(v___y_4702_);
v___y_4734_ = v___x_4794_;
goto v___jp_4733_;
}
}
}
}
}
}
else
{
lean_object* v_a_4814_; lean_object* v_a_4815_; 
lean_dec(v_val_4753_);
lean_dec_ref(v_pkg_4705_);
lean_dec_ref(v___y_4702_);
v_a_4814_ = lean_ctor_get(v___x_4756_, 0);
lean_inc(v_a_4814_);
v_a_4815_ = lean_ctor_get(v___x_4756_, 1);
lean_inc(v_a_4815_);
lean_dec_ref_known(v___x_4756_, 2);
v_a_4717_ = v_a_4814_;
v_a_4718_ = v_a_4815_;
goto v___jp_4716_;
}
}
else
{
lean_dec(v_outputs_x3f_4751_);
lean_dec_ref(v_pkg_4705_);
lean_dec_ref(v___y_4702_);
v___y_4713_ = v_a_4710_;
goto v___jp_4712_;
}
}
}
else
{
lean_dec_ref(v_pkg_4705_);
lean_dec(v_savedTrace_4704_);
lean_dec_ref(v___y_4702_);
v___y_4713_ = v_a_4710_;
goto v___jp_4712_;
}
v___jp_4712_:
{
lean_object* v___x_4714_; lean_object* v___x_4715_; 
v___x_4714_ = lean_box(0);
v___x_4715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4715_, 0, v___x_4714_);
lean_ctor_set(v___x_4715_, 1, v___y_4713_);
return v___x_4715_;
}
v___jp_4716_:
{
lean_object* v_log_4719_; uint8_t v_action_4720_; uint8_t v_wantsRebuild_4721_; uint8_t v_canceled_4722_; lean_object* v_trace_4723_; lean_object* v_buildTime_4724_; lean_object* v___x_4726_; uint8_t v_isShared_4727_; uint8_t v_isSharedCheck_4732_; 
v_log_4719_ = lean_ctor_get(v_a_4718_, 0);
v_action_4720_ = lean_ctor_get_uint8(v_a_4718_, sizeof(void*)*3);
v_wantsRebuild_4721_ = lean_ctor_get_uint8(v_a_4718_, sizeof(void*)*3 + 1);
v_canceled_4722_ = lean_ctor_get_uint8(v_a_4718_, sizeof(void*)*3 + 2);
v_trace_4723_ = lean_ctor_get(v_a_4718_, 1);
v_buildTime_4724_ = lean_ctor_get(v_a_4718_, 2);
v_isSharedCheck_4732_ = !lean_is_exclusive(v_a_4718_);
if (v_isSharedCheck_4732_ == 0)
{
v___x_4726_ = v_a_4718_;
v_isShared_4727_ = v_isSharedCheck_4732_;
goto v_resetjp_4725_;
}
else
{
lean_inc(v_buildTime_4724_);
lean_inc(v_trace_4723_);
lean_inc(v_log_4719_);
lean_dec(v_a_4718_);
v___x_4726_ = lean_box(0);
v_isShared_4727_ = v_isSharedCheck_4732_;
goto v_resetjp_4725_;
}
v_resetjp_4725_:
{
lean_object* v___x_4728_; lean_object* v___x_4730_; 
v___x_4728_ = l_Array_shrink___redArg(v_log_4719_, v_a_4717_);
lean_dec(v_a_4717_);
if (v_isShared_4727_ == 0)
{
lean_ctor_set(v___x_4726_, 0, v___x_4728_);
v___x_4730_ = v___x_4726_;
goto v_reusejp_4729_;
}
else
{
lean_object* v_reuseFailAlloc_4731_; 
v_reuseFailAlloc_4731_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4731_, 0, v___x_4728_);
lean_ctor_set(v_reuseFailAlloc_4731_, 1, v_trace_4723_);
lean_ctor_set(v_reuseFailAlloc_4731_, 2, v_buildTime_4724_);
lean_ctor_set_uint8(v_reuseFailAlloc_4731_, sizeof(void*)*3, v_action_4720_);
lean_ctor_set_uint8(v_reuseFailAlloc_4731_, sizeof(void*)*3 + 1, v_wantsRebuild_4721_);
lean_ctor_set_uint8(v_reuseFailAlloc_4731_, sizeof(void*)*3 + 2, v_canceled_4722_);
v___x_4730_ = v_reuseFailAlloc_4731_;
goto v_reusejp_4729_;
}
v_reusejp_4729_:
{
v___y_4713_ = v___x_4730_;
goto v___jp_4712_;
}
}
}
v___jp_4733_:
{
if (lean_ptr_tag(v___y_4734_) == 0)
{
lean_object* v_a_4735_; 
v_a_4735_ = lean_ctor_get(v___y_4734_, 0);
if (lean_obj_tag(v_a_4735_) == 0)
{
lean_object* v_a_4736_; lean_object* v___x_4738_; uint8_t v_isShared_4739_; uint8_t v_isSharedCheck_4744_; 
lean_inc_ref(v_a_4735_);
v_a_4736_ = lean_ctor_get(v___y_4734_, 1);
v_isSharedCheck_4744_ = !lean_is_exclusive(v___y_4734_);
if (v_isSharedCheck_4744_ == 0)
{
lean_object* v_unused_4745_; 
v_unused_4745_ = lean_ctor_get(v___y_4734_, 0);
lean_dec(v_unused_4745_);
v___x_4738_ = v___y_4734_;
v_isShared_4739_ = v_isSharedCheck_4744_;
goto v_resetjp_4737_;
}
else
{
lean_inc(v_a_4736_);
lean_dec(v___y_4734_);
v___x_4738_ = lean_box(0);
v_isShared_4739_ = v_isSharedCheck_4744_;
goto v_resetjp_4737_;
}
v_resetjp_4737_:
{
lean_object* v_a_4740_; lean_object* v___x_4742_; 
v_a_4740_ = lean_ctor_get(v_a_4735_, 0);
lean_inc(v_a_4740_);
lean_dec_ref_known(v_a_4735_, 1);
if (v_isShared_4739_ == 0)
{
lean_ctor_set(v___x_4738_, 0, v_a_4740_);
v___x_4742_ = v___x_4738_;
goto v_reusejp_4741_;
}
else
{
lean_object* v_reuseFailAlloc_4743_; 
v_reuseFailAlloc_4743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4743_, 0, v_a_4740_);
lean_ctor_set(v_reuseFailAlloc_4743_, 1, v_a_4736_);
v___x_4742_ = v_reuseFailAlloc_4743_;
goto v_reusejp_4741_;
}
v_reusejp_4741_:
{
return v___x_4742_;
}
}
}
else
{
lean_object* v_a_4746_; 
v_a_4746_ = lean_ctor_get(v___y_4734_, 1);
lean_inc(v_a_4746_);
lean_dec_ref_known(v___y_4734_, 2);
v___y_4713_ = v_a_4746_;
goto v___jp_4712_;
}
}
else
{
lean_object* v_a_4747_; lean_object* v_a_4748_; 
v_a_4747_ = lean_ctor_get(v___y_4734_, 0);
lean_inc(v_a_4747_);
v_a_4748_ = lean_ctor_get(v___y_4734_, 1);
lean_inc(v_a_4748_);
lean_dec_ref_known(v___y_4734_, 2);
v_a_4717_ = v_a_4747_;
v_a_4718_ = v_a_4748_;
goto v___jp_4716_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_getArtifactsUsingTrace_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__1___boxed(lean_object* v_exe_4816_, lean_object* v___y_4817_, lean_object* v_inputHash_4818_, lean_object* v_savedTrace_4819_, lean_object* v_pkg_4820_, lean_object* v_a_4821_, lean_object* v_a_4822_, lean_object* v_a_4823_, lean_object* v_a_4824_, lean_object* v_a_4825_, lean_object* v_a_4826_){
_start:
{
uint8_t v_exe_boxed_4827_; uint64_t v_inputHash_boxed_4828_; lean_object* v_res_4829_; 
v_exe_boxed_4827_ = lean_unbox(v_exe_4816_);
v_inputHash_boxed_4828_ = lean_unbox_uint64(v_inputHash_4818_);
lean_dec_ref(v_inputHash_4818_);
v_res_4829_ = l_Lake_getArtifactsUsingTrace_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__1(v_exe_boxed_4827_, v___y_4817_, v_inputHash_boxed_4828_, v_savedTrace_4819_, v_pkg_4820_, v_a_4821_, v_a_4822_, v_a_4823_, v_a_4824_, v_a_4825_);
lean_dec_ref(v_a_4824_);
lean_dec_ref(v_a_4823_);
lean_dec(v_a_4822_);
lean_dec(v_a_4821_);
return v_res_4829_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__0(lean_object* v___y_4830_, lean_object* v___y_4831_, lean_object* v___y_4832_, lean_object* v___y_4833_, lean_object* v___y_4834_, lean_object* v___y_4835_){
_start:
{
lean_object* v___x_4837_; 
v___x_4837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4837_, 0, v___y_4834_);
lean_ctor_set(v___x_4837_, 1, v___y_4835_);
return v___x_4837_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__0___boxed(lean_object* v___y_4838_, lean_object* v___y_4839_, lean_object* v___y_4840_, lean_object* v___y_4841_, lean_object* v___y_4842_, lean_object* v___y_4843_, lean_object* v___y_4844_){
_start:
{
lean_object* v_res_4845_; 
v_res_4845_ = l_Lake_buildArtifactUnlessUpToDate___lam__0(v___y_4838_, v___y_4839_, v___y_4840_, v___y_4841_, v___y_4842_, v___y_4843_);
lean_dec_ref(v___y_4841_);
lean_dec(v___y_4840_);
lean_dec(v___y_4839_);
lean_dec_ref(v___y_4838_);
return v_res_4845_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__1(lean_object* v_wsIdx_4846_, lean_object* v_ctx_4847_){
_start:
{
lean_object* v_toBuildConfig_4848_; lean_object* v_outputsRef_x3f_4849_; lean_object* v_outputsIdx_4850_; uint8_t v___x_4851_; 
v_toBuildConfig_4848_ = lean_ctor_get(v_ctx_4847_, 0);
v_outputsRef_x3f_4849_ = lean_ctor_get(v_ctx_4847_, 5);
v_outputsIdx_4850_ = lean_ctor_get(v_toBuildConfig_4848_, 2);
v___x_4851_ = lean_nat_dec_eq(v_wsIdx_4846_, v_outputsIdx_4850_);
if (v___x_4851_ == 0)
{
lean_object* v___x_4852_; 
v___x_4852_ = lean_box(0);
return v___x_4852_;
}
else
{
lean_inc(v_outputsRef_x3f_4849_);
return v_outputsRef_x3f_4849_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__1___boxed(lean_object* v_wsIdx_4853_, lean_object* v_ctx_4854_){
_start:
{
lean_object* v_res_4855_; 
v_res_4855_ = l_Lake_buildArtifactUnlessUpToDate___lam__1(v_wsIdx_4853_, v_ctx_4854_);
lean_dec_ref(v_ctx_4854_);
lean_dec(v_wsIdx_4853_);
return v_res_4855_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__2_spec__2(lean_object* v_as_4856_, size_t v_i_4857_, size_t v_stop_4858_, lean_object* v_b_4859_){
_start:
{
uint8_t v___x_4860_; 
v___x_4860_ = lean_usize_dec_eq(v_i_4857_, v_stop_4858_);
if (v___x_4860_ == 0)
{
lean_object* v___x_4861_; lean_object* v_message_4862_; lean_object* v___x_4863_; lean_object* v___x_4864_; lean_object* v___x_4865_; size_t v___x_4866_; size_t v___x_4867_; 
v___x_4861_ = lean_array_uget_borrowed(v_as_4856_, v_i_4857_);
v_message_4862_ = lean_ctor_get(v___x_4861_, 0);
v___x_4863_ = ((lean_object*)(l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___lam__0___closed__0));
v___x_4864_ = lean_string_append(v_b_4859_, v___x_4863_);
v___x_4865_ = lean_string_append(v___x_4864_, v_message_4862_);
v___x_4866_ = ((size_t)1ULL);
v___x_4867_ = lean_usize_add(v_i_4857_, v___x_4866_);
v_i_4857_ = v___x_4867_;
v_b_4859_ = v___x_4865_;
goto _start;
}
else
{
return v_b_4859_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__2_spec__2___boxed(lean_object* v_as_4869_, lean_object* v_i_4870_, lean_object* v_stop_4871_, lean_object* v_b_4872_){
_start:
{
size_t v_i_boxed_4873_; size_t v_stop_boxed_4874_; lean_object* v_res_4875_; 
v_i_boxed_4873_ = lean_unbox_usize(v_i_4870_);
lean_dec(v_i_4870_);
v_stop_boxed_4874_ = lean_unbox_usize(v_stop_4871_);
lean_dec(v_stop_4871_);
v_res_4875_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__2_spec__2(v_as_4869_, v_i_boxed_4873_, v_stop_boxed_4874_, v_b_4872_);
lean_dec_ref(v_as_4869_);
return v_res_4875_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__2(uint8_t v_exe_4876_, lean_object* v___y_4877_, uint64_t v_inputHash_4878_, lean_object* v_pkg_4879_, lean_object* v_a_4880_, lean_object* v_a_4881_, lean_object* v_a_4882_, lean_object* v_a_4883_, lean_object* v_a_4884_){
_start:
{
lean_object* v_r_4887_; lean_object* v___y_4888_; uint8_t v___y_4891_; uint8_t v___y_4892_; lean_object* v___y_4893_; uint8_t v___y_4894_; lean_object* v___y_4895_; lean_object* v___y_4896_; lean_object* v___y_4897_; lean_object* v_a_4904_; lean_object* v_log_4905_; uint8_t v_action_4906_; uint8_t v_wantsRebuild_4907_; uint8_t v_canceled_4908_; lean_object* v_trace_4909_; lean_object* v_buildTime_4910_; lean_object* v_toContext_4931_; lean_object* v_log_4932_; uint8_t v_action_4933_; uint8_t v_wantsRebuild_4934_; uint8_t v_canceled_4935_; lean_object* v_trace_4936_; lean_object* v_buildTime_4937_; lean_object* v___x_4939_; uint8_t v_isShared_4940_; uint8_t v_isSharedCheck_4971_; 
v_toContext_4931_ = lean_ctor_get(v_a_4883_, 1);
v_log_4932_ = lean_ctor_get(v_a_4884_, 0);
v_action_4933_ = lean_ctor_get_uint8(v_a_4884_, sizeof(void*)*3);
v_wantsRebuild_4934_ = lean_ctor_get_uint8(v_a_4884_, sizeof(void*)*3 + 1);
v_canceled_4935_ = lean_ctor_get_uint8(v_a_4884_, sizeof(void*)*3 + 2);
v_trace_4936_ = lean_ctor_get(v_a_4884_, 1);
v_buildTime_4937_ = lean_ctor_get(v_a_4884_, 2);
v_isSharedCheck_4971_ = !lean_is_exclusive(v_a_4884_);
if (v_isSharedCheck_4971_ == 0)
{
v___x_4939_ = v_a_4884_;
v_isShared_4940_ = v_isSharedCheck_4971_;
goto v_resetjp_4938_;
}
else
{
lean_inc(v_buildTime_4937_);
lean_inc(v_trace_4936_);
lean_inc(v_log_4932_);
lean_dec(v_a_4884_);
v___x_4939_ = lean_box(0);
v_isShared_4940_ = v_isSharedCheck_4971_;
goto v_resetjp_4938_;
}
v___jp_4886_:
{
lean_object* v___x_4889_; 
v___x_4889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4889_, 0, v_r_4887_);
lean_ctor_set(v___x_4889_, 1, v___y_4888_);
return v___x_4889_;
}
v___jp_4890_:
{
uint8_t v___x_4898_; lean_object* v___x_4899_; lean_object* v___x_4900_; lean_object* v___x_4901_; lean_object* v___x_4902_; 
v___x_4898_ = 0;
v___x_4899_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4899_, 0, v___y_4897_);
lean_ctor_set_uint8(v___x_4899_, sizeof(void*)*1, v___x_4898_);
v___x_4900_ = lean_array_push(v___y_4896_, v___x_4899_);
v___x_4901_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_4901_, 0, v___x_4900_);
lean_ctor_set(v___x_4901_, 1, v___y_4895_);
lean_ctor_set(v___x_4901_, 2, v___y_4893_);
lean_ctor_set_uint8(v___x_4901_, sizeof(void*)*3, v___y_4894_);
lean_ctor_set_uint8(v___x_4901_, sizeof(void*)*3 + 1, v___y_4891_);
lean_ctor_set_uint8(v___x_4901_, sizeof(void*)*3 + 2, v___y_4892_);
v___x_4902_ = lean_box(0);
v_r_4887_ = v___x_4902_;
v___y_4888_ = v___x_4901_;
goto v___jp_4886_;
}
v___jp_4903_:
{
lean_object* v___x_4911_; lean_object* v___x_4912_; lean_object* v___x_4913_; lean_object* v___x_4914_; lean_object* v___x_4915_; lean_object* v___x_4916_; lean_object* v___x_4917_; lean_object* v___x_4918_; lean_object* v___x_4919_; lean_object* v___x_4920_; lean_object* v___x_4921_; lean_object* v___x_4922_; lean_object* v___x_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; uint8_t v___x_4927_; 
v___x_4911_ = lean_array_get_size(v_log_4905_);
lean_inc(v_a_4904_);
v___x_4912_ = l_Array_extract___redArg(v_log_4905_, v_a_4904_, v___x_4911_);
v___x_4913_ = l_Array_shrink___redArg(v_log_4905_, v_a_4904_);
lean_dec(v_a_4904_);
v___x_4914_ = ((lean_object*)(l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___closed__1));
v___x_4915_ = l_Lake_lowerHexUInt64(v_inputHash_4878_);
v___x_4916_ = lean_unsigned_to_nat(7u);
v___x_4917_ = lean_unsigned_to_nat(0u);
v___x_4918_ = lean_string_utf8_byte_size(v___x_4915_);
lean_inc_ref(v___x_4915_);
v___x_4919_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4919_, 0, v___x_4915_);
lean_ctor_set(v___x_4919_, 1, v___x_4917_);
lean_ctor_set(v___x_4919_, 2, v___x_4918_);
v___x_4920_ = l_String_Slice_Pos_nextn(v___x_4919_, v___x_4917_, v___x_4916_);
lean_dec_ref_known(v___x_4919_, 3);
v___x_4921_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4921_, 0, v___x_4915_);
lean_ctor_set(v___x_4921_, 1, v___x_4917_);
lean_ctor_set(v___x_4921_, 2, v___x_4920_);
v___x_4922_ = l_String_Slice_toString(v___x_4921_);
lean_dec_ref_known(v___x_4921_, 3);
v___x_4923_ = lean_string_append(v___x_4914_, v___x_4922_);
lean_dec_ref(v___x_4922_);
v___x_4924_ = ((lean_object*)(l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___redArg___closed__2));
v___x_4925_ = lean_string_append(v___x_4923_, v___x_4924_);
v___x_4926_ = lean_array_get_size(v___x_4912_);
v___x_4927_ = lean_nat_dec_lt(v___x_4917_, v___x_4926_);
if (v___x_4927_ == 0)
{
lean_dec_ref(v___x_4912_);
v___y_4891_ = v_wantsRebuild_4907_;
v___y_4892_ = v_canceled_4908_;
v___y_4893_ = v_buildTime_4910_;
v___y_4894_ = v_action_4906_;
v___y_4895_ = v_trace_4909_;
v___y_4896_ = v___x_4913_;
v___y_4897_ = v___x_4925_;
goto v___jp_4890_;
}
else
{
size_t v___x_4928_; size_t v___x_4929_; lean_object* v___x_4930_; 
v___x_4928_ = ((size_t)0ULL);
v___x_4929_ = lean_usize_of_nat(v___x_4926_);
v___x_4930_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__2_spec__2(v___x_4912_, v___x_4928_, v___x_4929_, v___x_4925_);
lean_dec_ref(v___x_4912_);
v___y_4891_ = v_wantsRebuild_4907_;
v___y_4892_ = v_canceled_4908_;
v___y_4893_ = v_buildTime_4910_;
v___y_4894_ = v_action_4906_;
v___y_4895_ = v_trace_4909_;
v___y_4896_ = v___x_4913_;
v___y_4897_ = v___x_4930_;
goto v___jp_4890_;
}
}
v_resetjp_4938_:
{
lean_object* v_lakeCache_4941_; lean_object* v___x_4942_; lean_object* v___x_4943_; 
v_lakeCache_4941_ = lean_ctor_get(v_toContext_4931_, 2);
v___x_4942_ = l_Lake_Package_cacheScope(v_pkg_4879_);
lean_inc_ref(v_lakeCache_4941_);
v___x_4943_ = l_Lake_Cache_readOutputs_x3f(v_lakeCache_4941_, v___x_4942_, v_inputHash_4878_, v_log_4932_);
if (lean_ptr_tag(v___x_4943_) == 0)
{
lean_object* v_a_4944_; lean_object* v_a_4945_; lean_object* v___x_4947_; 
v_a_4944_ = lean_ctor_get(v___x_4943_, 0);
lean_inc(v_a_4944_);
v_a_4945_ = lean_ctor_get(v___x_4943_, 1);
lean_inc(v_a_4945_);
lean_dec_ref_known(v___x_4943_, 2);
if (v_isShared_4940_ == 0)
{
lean_ctor_set(v___x_4939_, 0, v_a_4945_);
v___x_4947_ = v___x_4939_;
goto v_reusejp_4946_;
}
else
{
lean_object* v_reuseFailAlloc_4968_; 
v_reuseFailAlloc_4968_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4968_, 0, v_a_4945_);
lean_ctor_set(v_reuseFailAlloc_4968_, 1, v_trace_4936_);
lean_ctor_set(v_reuseFailAlloc_4968_, 2, v_buildTime_4937_);
lean_ctor_set_uint8(v_reuseFailAlloc_4968_, sizeof(void*)*3, v_action_4933_);
lean_ctor_set_uint8(v_reuseFailAlloc_4968_, sizeof(void*)*3 + 1, v_wantsRebuild_4934_);
lean_ctor_set_uint8(v_reuseFailAlloc_4968_, sizeof(void*)*3 + 2, v_canceled_4935_);
v___x_4947_ = v_reuseFailAlloc_4968_;
goto v_reusejp_4946_;
}
v_reusejp_4946_:
{
if (!lean_is_scalar(v_a_4944_))
{
lean_object* v_val_4949_; lean_object* v___x_4951_; uint8_t v_isShared_4952_; uint8_t v_isSharedCheck_4967_; 
v_val_4949_ = lean_ctor_get(v_a_4944_, 0);
v_isSharedCheck_4967_ = !lean_is_exclusive(v_a_4944_);
if (v_isSharedCheck_4967_ == 0)
{
v___x_4951_ = v_a_4944_;
v_isShared_4952_ = v_isSharedCheck_4967_;
goto v_resetjp_4950_;
}
else
{
lean_inc(v_val_4949_);
lean_dec(v_a_4944_);
v___x_4951_ = lean_box(0);
v_isShared_4952_ = v_isSharedCheck_4967_;
goto v_resetjp_4950_;
}
v_resetjp_4950_:
{
lean_object* v___x_4953_; 
v___x_4953_ = l_Lake_resolveArtifactOutput(v_val_4949_, v_exe_4876_, v___y_4877_, v_a_4880_, v_a_4881_, v_a_4882_, v_a_4883_, v___x_4947_);
if (lean_ptr_tag(v___x_4953_) == 0)
{
lean_object* v_a_4954_; lean_object* v_a_4955_; lean_object* v___x_4957_; 
v_a_4954_ = lean_ctor_get(v___x_4953_, 0);
lean_inc(v_a_4954_);
v_a_4955_ = lean_ctor_get(v___x_4953_, 1);
lean_inc(v_a_4955_);
lean_dec_ref_known(v___x_4953_, 2);
if (v_isShared_4952_ == 0)
{
lean_ctor_set(v___x_4951_, 0, v_a_4954_);
v___x_4957_ = v___x_4951_;
goto v_reusejp_4956_;
}
else
{
lean_object* v_reuseFailAlloc_4958_; 
v_reuseFailAlloc_4958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4958_, 0, v_a_4954_);
v___x_4957_ = v_reuseFailAlloc_4958_;
goto v_reusejp_4956_;
}
v_reusejp_4956_:
{
v_r_4887_ = v___x_4957_;
v___y_4888_ = v_a_4955_;
goto v___jp_4886_;
}
}
else
{
lean_object* v_a_4959_; lean_object* v_a_4960_; lean_object* v_log_4961_; uint8_t v_action_4962_; uint8_t v_wantsRebuild_4963_; uint8_t v_canceled_4964_; lean_object* v_trace_4965_; lean_object* v_buildTime_4966_; 
lean_del_object(v___x_4951_);
v_a_4959_ = lean_ctor_get(v___x_4953_, 1);
lean_inc(v_a_4959_);
v_a_4960_ = lean_ctor_get(v___x_4953_, 0);
lean_inc(v_a_4960_);
lean_dec_ref_known(v___x_4953_, 2);
v_log_4961_ = lean_ctor_get(v_a_4959_, 0);
lean_inc_ref(v_log_4961_);
v_action_4962_ = lean_ctor_get_uint8(v_a_4959_, sizeof(void*)*3);
v_wantsRebuild_4963_ = lean_ctor_get_uint8(v_a_4959_, sizeof(void*)*3 + 1);
v_canceled_4964_ = lean_ctor_get_uint8(v_a_4959_, sizeof(void*)*3 + 2);
v_trace_4965_ = lean_ctor_get(v_a_4959_, 1);
lean_inc_ref(v_trace_4965_);
v_buildTime_4966_ = lean_ctor_get(v_a_4959_, 2);
lean_inc(v_buildTime_4966_);
lean_dec(v_a_4959_);
v_a_4904_ = v_a_4960_;
v_log_4905_ = v_log_4961_;
v_action_4906_ = v_action_4962_;
v_wantsRebuild_4907_ = v_wantsRebuild_4963_;
v_canceled_4908_ = v_canceled_4964_;
v_trace_4909_ = v_trace_4965_;
v_buildTime_4910_ = v_buildTime_4966_;
goto v___jp_4903_;
}
}
}
else
{
lean_object* v___x_4948_; 
lean_dec_ref(v___y_4877_);
v___x_4948_ = lean_box(0);
v_r_4887_ = v___x_4948_;
v___y_4888_ = v___x_4947_;
goto v___jp_4886_;
}
}
}
else
{
lean_object* v_a_4969_; lean_object* v_a_4970_; 
lean_del_object(v___x_4939_);
lean_dec_ref(v___y_4877_);
v_a_4969_ = lean_ctor_get(v___x_4943_, 0);
lean_inc(v_a_4969_);
v_a_4970_ = lean_ctor_get(v___x_4943_, 1);
lean_inc(v_a_4970_);
lean_dec_ref_known(v___x_4943_, 2);
v_a_4904_ = v_a_4969_;
v_log_4905_ = v_a_4970_;
v_action_4906_ = v_action_4933_;
v_wantsRebuild_4907_ = v_wantsRebuild_4934_;
v_canceled_4908_ = v_canceled_4935_;
v_trace_4909_ = v_trace_4936_;
v_buildTime_4910_ = v_buildTime_4937_;
goto v___jp_4903_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__2___boxed(lean_object* v_exe_4972_, lean_object* v___y_4973_, lean_object* v_inputHash_4974_, lean_object* v_pkg_4975_, lean_object* v_a_4976_, lean_object* v_a_4977_, lean_object* v_a_4978_, lean_object* v_a_4979_, lean_object* v_a_4980_, lean_object* v_a_4981_){
_start:
{
uint8_t v_exe_boxed_4982_; uint64_t v_inputHash_boxed_4983_; lean_object* v_res_4984_; 
v_exe_boxed_4982_ = lean_unbox(v_exe_4972_);
v_inputHash_boxed_4983_ = lean_unbox_uint64(v_inputHash_4974_);
lean_dec_ref(v_inputHash_4974_);
v_res_4984_ = l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__2(v_exe_boxed_4982_, v___y_4973_, v_inputHash_boxed_4983_, v_pkg_4975_, v_a_4976_, v_a_4977_, v_a_4978_, v_a_4979_, v_a_4980_);
lean_dec_ref(v_a_4979_);
lean_dec_ref(v_a_4978_);
lean_dec(v_a_4977_);
lean_dec(v_a_4976_);
return v_res_4984_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__2(lean_object* v_file_4985_, uint8_t v_exe_4986_, uint64_t v_hash_4987_, lean_object* v___x_4988_, lean_object* v_a_4989_, lean_object* v_val_4990_, uint8_t v_restore_4991_, lean_object* v___y_4992_, lean_object* v___y_4993_, lean_object* v___y_4994_, lean_object* v___y_4995_, lean_object* v___y_4996_, lean_object* v___y_4997_){
_start:
{
lean_object* v___y_5000_; lean_object* v___y_5001_; lean_object* v___y_5002_; uint8_t v___y_5041_; lean_object* v___y_5042_; uint8_t v___y_5043_; lean_object* v___y_5044_; lean_object* v___y_5045_; uint8_t v___y_5046_; lean_object* v___y_5047_; lean_object* v___y_5048_; lean_object* v___y_5049_; lean_object* v_a_5063_; lean_object* v___y_5064_; lean_object* v___x_5119_; lean_object* v_a_5120_; 
lean_inc_ref(v_val_4990_);
lean_inc(v_a_4989_);
lean_inc_ref(v___y_4992_);
v___x_5119_ = l_Lake_getArtifactsUsingTrace_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__1(v_exe_4986_, v___y_4992_, v_hash_4987_, v_a_4989_, v_val_4990_, v___y_4993_, v___y_4994_, v___y_4995_, v___y_4996_, v___y_4997_);
v_a_5120_ = lean_ctor_get(v___x_5119_, 0);
if (lean_obj_tag(v_a_5120_) == 1)
{
lean_object* v_a_5121_; lean_object* v_val_5122_; 
lean_inc_ref(v_a_5120_);
lean_dec_ref(v___y_4992_);
lean_dec_ref(v_val_4990_);
v_a_5121_ = lean_ctor_get(v___x_5119_, 1);
lean_inc(v_a_5121_);
lean_dec_ref(v___x_5119_);
v_val_5122_ = lean_ctor_get(v_a_5120_, 0);
lean_inc(v_val_5122_);
lean_dec_ref_known(v_a_5120_, 1);
v_a_5063_ = v_val_5122_;
v___y_5064_ = v_a_5121_;
goto v___jp_5062_;
}
else
{
lean_object* v_a_5123_; lean_object* v___x_5124_; lean_object* v_a_5125_; 
v_a_5123_ = lean_ctor_get(v___x_5119_, 1);
lean_inc(v_a_5123_);
lean_dec_ref(v___x_5119_);
v___x_5124_ = l___private_Lake_Build_Common_0__Lake_getArtifactsUsingCache_x3f___at___00Lake_buildArtifactUnlessUpToDate_spec__2(v_exe_4986_, v___y_4992_, v_hash_4987_, v_val_4990_, v___y_4993_, v___y_4994_, v___y_4995_, v___y_4996_, v_a_5123_);
v_a_5125_ = lean_ctor_get(v___x_5124_, 0);
if (lean_obj_tag(v_a_5125_) == 1)
{
lean_object* v_a_5126_; lean_object* v_val_5127_; 
lean_inc_ref(v_a_5125_);
v_a_5126_ = lean_ctor_get(v___x_5124_, 1);
lean_inc(v_a_5126_);
lean_dec_ref(v___x_5124_);
v_val_5127_ = lean_ctor_get(v_a_5125_, 0);
lean_inc(v_val_5127_);
lean_dec_ref_known(v_a_5125_, 1);
v_a_5063_ = v_val_5127_;
v___y_5064_ = v_a_5126_;
goto v___jp_5062_;
}
else
{
lean_object* v_a_5128_; lean_object* v___x_5130_; uint8_t v_isShared_5131_; uint8_t v_isSharedCheck_5136_; 
lean_dec(v_a_4989_);
lean_dec_ref(v___x_4988_);
lean_dec_ref(v_file_4985_);
v_a_5128_ = lean_ctor_get(v___x_5124_, 1);
v_isSharedCheck_5136_ = !lean_is_exclusive(v___x_5124_);
if (v_isSharedCheck_5136_ == 0)
{
lean_object* v_unused_5137_; 
v_unused_5137_ = lean_ctor_get(v___x_5124_, 0);
lean_dec(v_unused_5137_);
v___x_5130_ = v___x_5124_;
v_isShared_5131_ = v_isSharedCheck_5136_;
goto v_resetjp_5129_;
}
else
{
lean_inc(v_a_5128_);
lean_dec(v___x_5124_);
v___x_5130_ = lean_box(0);
v_isShared_5131_ = v_isSharedCheck_5136_;
goto v_resetjp_5129_;
}
v_resetjp_5129_:
{
lean_object* v___x_5132_; lean_object* v___x_5134_; 
v___x_5132_ = lean_box(0);
if (v_isShared_5131_ == 0)
{
lean_ctor_set(v___x_5130_, 0, v___x_5132_);
v___x_5134_ = v___x_5130_;
goto v_reusejp_5133_;
}
else
{
lean_object* v_reuseFailAlloc_5135_; 
v_reuseFailAlloc_5135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5135_, 0, v___x_5132_);
lean_ctor_set(v_reuseFailAlloc_5135_, 1, v_a_5128_);
v___x_5134_ = v_reuseFailAlloc_5135_;
goto v_reusejp_5133_;
}
v_reusejp_5133_:
{
return v___x_5134_;
}
}
}
}
v___jp_4999_:
{
if (v_restore_4991_ == 0)
{
lean_object* v___x_5003_; 
lean_dec_ref(v___y_5000_);
lean_dec_ref(v_file_4985_);
v___x_5003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5003_, 0, v___y_5001_);
lean_ctor_set(v___x_5003_, 1, v___y_5002_);
return v___x_5003_;
}
else
{
lean_object* v_log_5004_; uint8_t v_action_5005_; uint8_t v_wantsRebuild_5006_; uint8_t v_canceled_5007_; lean_object* v_trace_5008_; lean_object* v_buildTime_5009_; lean_object* v___x_5011_; uint8_t v_isShared_5012_; uint8_t v_isSharedCheck_5039_; 
lean_dec(v___y_5001_);
v_log_5004_ = lean_ctor_get(v___y_5002_, 0);
v_action_5005_ = lean_ctor_get_uint8(v___y_5002_, sizeof(void*)*3);
v_wantsRebuild_5006_ = lean_ctor_get_uint8(v___y_5002_, sizeof(void*)*3 + 1);
v_canceled_5007_ = lean_ctor_get_uint8(v___y_5002_, sizeof(void*)*3 + 2);
v_trace_5008_ = lean_ctor_get(v___y_5002_, 1);
v_buildTime_5009_ = lean_ctor_get(v___y_5002_, 2);
v_isSharedCheck_5039_ = !lean_is_exclusive(v___y_5002_);
if (v_isSharedCheck_5039_ == 0)
{
v___x_5011_ = v___y_5002_;
v_isShared_5012_ = v_isSharedCheck_5039_;
goto v_resetjp_5010_;
}
else
{
lean_inc(v_buildTime_5009_);
lean_inc(v_trace_5008_);
lean_inc(v_log_5004_);
lean_dec(v___y_5002_);
v___x_5011_ = lean_box(0);
v_isShared_5012_ = v_isSharedCheck_5039_;
goto v_resetjp_5010_;
}
v_resetjp_5010_:
{
lean_object* v___x_5013_; 
v___x_5013_ = l_Lake_restoreArtifact(v_file_4985_, v___y_5000_, v_exe_4986_, v_log_5004_);
if (lean_ptr_tag(v___x_5013_) == 0)
{
lean_object* v_a_5014_; lean_object* v_a_5015_; lean_object* v___x_5017_; uint8_t v_isShared_5018_; uint8_t v_isSharedCheck_5026_; 
v_a_5014_ = lean_ctor_get(v___x_5013_, 0);
v_a_5015_ = lean_ctor_get(v___x_5013_, 1);
v_isSharedCheck_5026_ = !lean_is_exclusive(v___x_5013_);
if (v_isSharedCheck_5026_ == 0)
{
v___x_5017_ = v___x_5013_;
v_isShared_5018_ = v_isSharedCheck_5026_;
goto v_resetjp_5016_;
}
else
{
lean_inc(v_a_5015_);
lean_inc(v_a_5014_);
lean_dec(v___x_5013_);
v___x_5017_ = lean_box(0);
v_isShared_5018_ = v_isSharedCheck_5026_;
goto v_resetjp_5016_;
}
v_resetjp_5016_:
{
lean_object* v___x_5020_; 
if (v_isShared_5012_ == 0)
{
lean_ctor_set(v___x_5011_, 0, v_a_5015_);
v___x_5020_ = v___x_5011_;
goto v_reusejp_5019_;
}
else
{
lean_object* v_reuseFailAlloc_5025_; 
v_reuseFailAlloc_5025_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_5025_, 0, v_a_5015_);
lean_ctor_set(v_reuseFailAlloc_5025_, 1, v_trace_5008_);
lean_ctor_set(v_reuseFailAlloc_5025_, 2, v_buildTime_5009_);
lean_ctor_set_uint8(v_reuseFailAlloc_5025_, sizeof(void*)*3, v_action_5005_);
lean_ctor_set_uint8(v_reuseFailAlloc_5025_, sizeof(void*)*3 + 1, v_wantsRebuild_5006_);
lean_ctor_set_uint8(v_reuseFailAlloc_5025_, sizeof(void*)*3 + 2, v_canceled_5007_);
v___x_5020_ = v_reuseFailAlloc_5025_;
goto v_reusejp_5019_;
}
v_reusejp_5019_:
{
lean_object* v___x_5021_; lean_object* v___x_5023_; 
v___x_5021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5021_, 0, v_a_5014_);
if (v_isShared_5018_ == 0)
{
lean_ctor_set(v___x_5017_, 1, v___x_5020_);
lean_ctor_set(v___x_5017_, 0, v___x_5021_);
v___x_5023_ = v___x_5017_;
goto v_reusejp_5022_;
}
else
{
lean_object* v_reuseFailAlloc_5024_; 
v_reuseFailAlloc_5024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5024_, 0, v___x_5021_);
lean_ctor_set(v_reuseFailAlloc_5024_, 1, v___x_5020_);
v___x_5023_ = v_reuseFailAlloc_5024_;
goto v_reusejp_5022_;
}
v_reusejp_5022_:
{
return v___x_5023_;
}
}
}
}
else
{
lean_object* v_a_5027_; lean_object* v_a_5028_; lean_object* v___x_5030_; uint8_t v_isShared_5031_; uint8_t v_isSharedCheck_5038_; 
v_a_5027_ = lean_ctor_get(v___x_5013_, 0);
v_a_5028_ = lean_ctor_get(v___x_5013_, 1);
v_isSharedCheck_5038_ = !lean_is_exclusive(v___x_5013_);
if (v_isSharedCheck_5038_ == 0)
{
v___x_5030_ = v___x_5013_;
v_isShared_5031_ = v_isSharedCheck_5038_;
goto v_resetjp_5029_;
}
else
{
lean_inc(v_a_5028_);
lean_inc(v_a_5027_);
lean_dec(v___x_5013_);
v___x_5030_ = lean_box(0);
v_isShared_5031_ = v_isSharedCheck_5038_;
goto v_resetjp_5029_;
}
v_resetjp_5029_:
{
lean_object* v___x_5033_; 
if (v_isShared_5012_ == 0)
{
lean_ctor_set(v___x_5011_, 0, v_a_5028_);
v___x_5033_ = v___x_5011_;
goto v_reusejp_5032_;
}
else
{
lean_object* v_reuseFailAlloc_5037_; 
v_reuseFailAlloc_5037_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_5037_, 0, v_a_5028_);
lean_ctor_set(v_reuseFailAlloc_5037_, 1, v_trace_5008_);
lean_ctor_set(v_reuseFailAlloc_5037_, 2, v_buildTime_5009_);
lean_ctor_set_uint8(v_reuseFailAlloc_5037_, sizeof(void*)*3, v_action_5005_);
lean_ctor_set_uint8(v_reuseFailAlloc_5037_, sizeof(void*)*3 + 1, v_wantsRebuild_5006_);
lean_ctor_set_uint8(v_reuseFailAlloc_5037_, sizeof(void*)*3 + 2, v_canceled_5007_);
v___x_5033_ = v_reuseFailAlloc_5037_;
goto v_reusejp_5032_;
}
v_reusejp_5032_:
{
lean_object* v___x_5035_; 
if (v_isShared_5031_ == 0)
{
lean_ctor_set(v___x_5030_, 1, v___x_5033_);
v___x_5035_ = v___x_5030_;
goto v_reusejp_5034_;
}
else
{
lean_object* v_reuseFailAlloc_5036_; 
v_reuseFailAlloc_5036_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5036_, 0, v_a_5027_);
lean_ctor_set(v_reuseFailAlloc_5036_, 1, v___x_5033_);
v___x_5035_ = v_reuseFailAlloc_5036_;
goto v_reusejp_5034_;
}
v_reusejp_5034_:
{
return v___x_5035_;
}
}
}
}
}
}
}
v___jp_5040_:
{
lean_object* v___x_5050_; lean_object* v___x_5051_; lean_object* v___y_5052_; uint8_t v___y_5053_; 
v___x_5050_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5050_, 0, v___y_5049_);
v___x_5051_ = l_Lake_BuildMetadata_ofFetch(v_hash_4987_, v___x_5050_);
{
struct lean_results_1 _res = l_Lake_BuildMetadata_writeFile(v___x_4988_, v___x_5051_);
v___y_5052_ = _res.v0;
v___y_5053_ = _res.v1;
}
if (v___y_5053_ == 0)
{
lean_object* v___x_5054_; 
lean_dec(v___y_5052_);
v___x_5054_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_5054_, 0, v___y_5042_);
lean_ctor_set(v___x_5054_, 1, v___y_5044_);
lean_ctor_set(v___x_5054_, 2, v___y_5048_);
lean_ctor_set_uint8(v___x_5054_, sizeof(void*)*3, v___y_5046_);
lean_ctor_set_uint8(v___x_5054_, sizeof(void*)*3 + 1, v___y_5043_);
lean_ctor_set_uint8(v___x_5054_, sizeof(void*)*3 + 2, v___y_5041_);
v___y_5000_ = v___y_5045_;
v___y_5001_ = v___y_5047_;
v___y_5002_ = v___x_5054_;
goto v___jp_4999_;
}
else
{
lean_object* v___x_5055_; uint8_t v___x_5056_; lean_object* v___x_5057_; lean_object* v___x_5058_; lean_object* v___x_5059_; lean_object* v___x_5060_; lean_object* v___x_5061_; 
lean_dec(v___y_5047_);
lean_dec_ref(v___y_5045_);
lean_dec_ref(v_file_4985_);
v___x_5055_ = lean_io_error_to_string(v___y_5052_);
v___x_5056_ = 3;
v___x_5057_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5057_, 0, v___x_5055_);
lean_ctor_set_uint8(v___x_5057_, sizeof(void*)*1, v___x_5056_);
v___x_5058_ = lean_array_get_size(v___y_5042_);
v___x_5059_ = lean_array_push(v___y_5042_, v___x_5057_);
v___x_5060_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_5060_, 0, v___x_5059_);
lean_ctor_set(v___x_5060_, 1, v___y_5044_);
lean_ctor_set(v___x_5060_, 2, v___y_5048_);
lean_ctor_set_uint8(v___x_5060_, sizeof(void*)*3, v___y_5046_);
lean_ctor_set_uint8(v___x_5060_, sizeof(void*)*3 + 1, v___y_5043_);
lean_ctor_set_uint8(v___x_5060_, sizeof(void*)*3 + 2, v___y_5041_);
v___x_5061_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5061_, 0, v___x_5058_);
lean_ctor_set(v___x_5061_, 1, v___x_5060_);
return v___x_5061_;
}
}
v___jp_5062_:
{
lean_object* v___x_5065_; lean_object* v___x_5066_; 
lean_inc_ref(v_a_5063_);
v___x_5065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5065_, 0, v_a_5063_);
v___x_5066_ = l_Lake_SavedTrace_replayCachedIfUpToDate___redArg(v_hash_4987_, v_a_4989_, v___y_5064_);
lean_dec(v_a_4989_);
if (lean_ptr_tag(v___x_5066_) == 0)
{
lean_object* v_a_5067_; uint8_t v___x_5068_; 
v_a_5067_ = lean_ctor_get(v___x_5066_, 0);
v___x_5068_ = lean_unbox(v_a_5067_);
if (v___x_5068_ == 0)
{
lean_object* v_a_5069_; lean_object* v___x_5071_; uint8_t v_isShared_5072_; uint8_t v_isSharedCheck_5107_; 
v_a_5069_ = lean_ctor_get(v___x_5066_, 1);
v_isSharedCheck_5107_ = !lean_is_exclusive(v___x_5066_);
if (v_isSharedCheck_5107_ == 0)
{
lean_object* v_unused_5108_; 
v_unused_5108_ = lean_ctor_get(v___x_5066_, 0);
lean_dec(v_unused_5108_);
v___x_5071_ = v___x_5066_;
v_isShared_5072_ = v_isSharedCheck_5107_;
goto v_resetjp_5070_;
}
else
{
lean_inc(v_a_5069_);
lean_dec(v___x_5066_);
v___x_5071_ = lean_box(0);
v_isShared_5072_ = v_isSharedCheck_5107_;
goto v_resetjp_5070_;
}
v_resetjp_5070_:
{
lean_object* v_log_5073_; uint8_t v_action_5074_; uint8_t v_wantsRebuild_5075_; uint8_t v_canceled_5076_; lean_object* v_trace_5077_; lean_object* v_buildTime_5078_; lean_object* v___x_5080_; uint8_t v_isShared_5081_; uint8_t v_isSharedCheck_5106_; 
v_log_5073_ = lean_ctor_get(v_a_5069_, 0);
v_action_5074_ = lean_ctor_get_uint8(v_a_5069_, sizeof(void*)*3);
v_wantsRebuild_5075_ = lean_ctor_get_uint8(v_a_5069_, sizeof(void*)*3 + 1);
v_canceled_5076_ = lean_ctor_get_uint8(v_a_5069_, sizeof(void*)*3 + 2);
v_trace_5077_ = lean_ctor_get(v_a_5069_, 1);
v_buildTime_5078_ = lean_ctor_get(v_a_5069_, 2);
v_isSharedCheck_5106_ = !lean_is_exclusive(v_a_5069_);
if (v_isSharedCheck_5106_ == 0)
{
v___x_5080_ = v_a_5069_;
v_isShared_5081_ = v_isSharedCheck_5106_;
goto v_resetjp_5079_;
}
else
{
lean_inc(v_buildTime_5078_);
lean_inc(v_trace_5077_);
lean_inc(v_log_5073_);
lean_dec(v_a_5069_);
v___x_5080_ = lean_box(0);
v_isShared_5081_ = v_isSharedCheck_5106_;
goto v_resetjp_5079_;
}
v_resetjp_5079_:
{
lean_object* v___y_5082_; uint8_t v___y_5083_; 
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v_file_4985_);
v___y_5082_ = _res.v0;
v___y_5083_ = _res.v1;
}
if (v___y_5083_ == 0)
{
lean_object* v_descr_5084_; uint64_t v_hash_5085_; lean_object* v_ext_5086_; lean_object* v___x_5087_; lean_object* v___x_5088_; uint8_t v___x_5089_; 
lean_dec(v___y_5082_);
lean_del_object(v___x_5080_);
lean_del_object(v___x_5071_);
v_descr_5084_ = lean_ctor_get(v_a_5063_, 0);
v_hash_5085_ = lean_ctor_get_uint64(v_descr_5084_, sizeof(void*)*1);
v_ext_5086_ = lean_ctor_get(v_descr_5084_, 0);
v___x_5087_ = lean_string_utf8_byte_size(v_ext_5086_);
v___x_5088_ = lean_unsigned_to_nat(0u);
v___x_5089_ = lean_nat_dec_eq(v___x_5087_, v___x_5088_);
if (v___x_5089_ == 0)
{
lean_object* v___x_5090_; lean_object* v___x_5091_; lean_object* v___x_5092_; lean_object* v___x_5093_; 
v___x_5090_ = l_Lake_lowerHexUInt64(v_hash_5085_);
v___x_5091_ = ((lean_object*)(l_Lake_instToOutputJsonArtifact___lam__0___closed__0));
v___x_5092_ = lean_string_append(v___x_5090_, v___x_5091_);
v___x_5093_ = lean_string_append(v___x_5092_, v_ext_5086_);
v___y_5041_ = v_canceled_5076_;
v___y_5042_ = v_log_5073_;
v___y_5043_ = v_wantsRebuild_5075_;
v___y_5044_ = v_trace_5077_;
v___y_5045_ = v_a_5063_;
v___y_5046_ = v_action_5074_;
v___y_5047_ = v___x_5065_;
v___y_5048_ = v_buildTime_5078_;
v___y_5049_ = v___x_5093_;
goto v___jp_5040_;
}
else
{
lean_object* v___x_5094_; 
v___x_5094_ = l_Lake_lowerHexUInt64(v_hash_5085_);
v___y_5041_ = v_canceled_5076_;
v___y_5042_ = v_log_5073_;
v___y_5043_ = v_wantsRebuild_5075_;
v___y_5044_ = v_trace_5077_;
v___y_5045_ = v_a_5063_;
v___y_5046_ = v_action_5074_;
v___y_5047_ = v___x_5065_;
v___y_5048_ = v_buildTime_5078_;
v___y_5049_ = v___x_5094_;
goto v___jp_5040_;
}
}
else
{
lean_object* v___x_5095_; uint8_t v___x_5096_; lean_object* v___x_5097_; lean_object* v___x_5098_; lean_object* v___x_5099_; lean_object* v___x_5101_; 
lean_dec_ref_known(v___x_5065_, 1);
lean_dec_ref(v_a_5063_);
lean_dec_ref(v___x_4988_);
lean_dec_ref(v_file_4985_);
v___x_5095_ = lean_io_error_to_string(v___y_5082_);
v___x_5096_ = 3;
v___x_5097_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5097_, 0, v___x_5095_);
lean_ctor_set_uint8(v___x_5097_, sizeof(void*)*1, v___x_5096_);
v___x_5098_ = lean_array_get_size(v_log_5073_);
v___x_5099_ = lean_array_push(v_log_5073_, v___x_5097_);
if (v_isShared_5081_ == 0)
{
lean_ctor_set(v___x_5080_, 0, v___x_5099_);
v___x_5101_ = v___x_5080_;
goto v_reusejp_5100_;
}
else
{
lean_object* v_reuseFailAlloc_5105_; 
v_reuseFailAlloc_5105_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_5105_, 0, v___x_5099_);
lean_ctor_set(v_reuseFailAlloc_5105_, 1, v_trace_5077_);
lean_ctor_set(v_reuseFailAlloc_5105_, 2, v_buildTime_5078_);
lean_ctor_set_uint8(v_reuseFailAlloc_5105_, sizeof(void*)*3, v_action_5074_);
lean_ctor_set_uint8(v_reuseFailAlloc_5105_, sizeof(void*)*3 + 1, v_wantsRebuild_5075_);
lean_ctor_set_uint8(v_reuseFailAlloc_5105_, sizeof(void*)*3 + 2, v_canceled_5076_);
v___x_5101_ = v_reuseFailAlloc_5105_;
goto v_reusejp_5100_;
}
v_reusejp_5100_:
{
lean_object* v___x_5103_; 
if (v_isShared_5072_ == 0)
{
lean_ctor_set_tag(v___x_5071_, 1);
lean_ctor_set(v___x_5071_, 1, v___x_5101_);
lean_ctor_set(v___x_5071_, 0, v___x_5098_);
v___x_5103_ = v___x_5071_;
goto v_reusejp_5102_;
}
else
{
lean_object* v_reuseFailAlloc_5104_; 
v_reuseFailAlloc_5104_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5104_, 0, v___x_5098_);
lean_ctor_set(v_reuseFailAlloc_5104_, 1, v___x_5101_);
v___x_5103_ = v_reuseFailAlloc_5104_;
goto v_reusejp_5102_;
}
v_reusejp_5102_:
{
return v___x_5103_;
}
}
}
}
}
}
else
{
lean_object* v_a_5109_; 
lean_dec_ref(v___x_4988_);
v_a_5109_ = lean_ctor_get(v___x_5066_, 1);
lean_inc(v_a_5109_);
lean_dec_ref_known(v___x_5066_, 2);
v___y_5000_ = v_a_5063_;
v___y_5001_ = v___x_5065_;
v___y_5002_ = v_a_5109_;
goto v___jp_4999_;
}
}
else
{
lean_object* v_a_5110_; lean_object* v_a_5111_; lean_object* v___x_5113_; uint8_t v_isShared_5114_; uint8_t v_isSharedCheck_5118_; 
lean_dec_ref_known(v___x_5065_, 1);
lean_dec_ref(v_a_5063_);
lean_dec_ref(v___x_4988_);
lean_dec_ref(v_file_4985_);
v_a_5110_ = lean_ctor_get(v___x_5066_, 0);
v_a_5111_ = lean_ctor_get(v___x_5066_, 1);
v_isSharedCheck_5118_ = !lean_is_exclusive(v___x_5066_);
if (v_isSharedCheck_5118_ == 0)
{
v___x_5113_ = v___x_5066_;
v_isShared_5114_ = v_isSharedCheck_5118_;
goto v_resetjp_5112_;
}
else
{
lean_inc(v_a_5111_);
lean_inc(v_a_5110_);
lean_dec(v___x_5066_);
v___x_5113_ = lean_box(0);
v_isShared_5114_ = v_isSharedCheck_5118_;
goto v_resetjp_5112_;
}
v_resetjp_5112_:
{
lean_object* v___x_5116_; 
if (v_isShared_5114_ == 0)
{
v___x_5116_ = v___x_5113_;
goto v_reusejp_5115_;
}
else
{
lean_object* v_reuseFailAlloc_5117_; 
v_reuseFailAlloc_5117_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5117_, 0, v_a_5110_);
lean_ctor_set(v_reuseFailAlloc_5117_, 1, v_a_5111_);
v___x_5116_ = v_reuseFailAlloc_5117_;
goto v_reusejp_5115_;
}
v_reusejp_5115_:
{
return v___x_5116_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__2___boxed(lean_object* v_file_5138_, lean_object* v_exe_5139_, lean_object* v_hash_5140_, lean_object* v___x_5141_, lean_object* v_a_5142_, lean_object* v_val_5143_, lean_object* v_restore_5144_, lean_object* v___y_5145_, lean_object* v___y_5146_, lean_object* v___y_5147_, lean_object* v___y_5148_, lean_object* v___y_5149_, lean_object* v___y_5150_, lean_object* v___y_5151_){
_start:
{
uint8_t v_exe_boxed_5152_; uint64_t v_hash_boxed_5153_; uint8_t v_restore_boxed_5154_; lean_object* v_res_5155_; 
v_exe_boxed_5152_ = lean_unbox(v_exe_5139_);
v_hash_boxed_5153_ = lean_unbox_uint64(v_hash_5140_);
lean_dec_ref(v_hash_5140_);
v_restore_boxed_5154_ = lean_unbox(v_restore_5144_);
v_res_5155_ = l_Lake_buildArtifactUnlessUpToDate___lam__2(v_file_5138_, v_exe_boxed_5152_, v_hash_boxed_5153_, v___x_5141_, v_a_5142_, v_val_5143_, v_restore_boxed_5154_, v___y_5145_, v___y_5146_, v___y_5147_, v___y_5148_, v___y_5149_, v___y_5150_);
lean_dec_ref(v___y_5149_);
lean_dec_ref(v___y_5148_);
lean_dec(v___y_5147_);
lean_dec(v___y_5146_);
return v_res_5155_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__3(uint8_t v_a_5156_, lean_object* v_file_5157_, lean_object* v_ext_5158_, uint8_t v_text_5159_, uint8_t v_exe_5160_, uint8_t v___y_5161_, lean_object* v_val_5162_, uint64_t v_hash_5163_, uint8_t v_a_5164_, lean_object* v_____r_5165_, lean_object* v___y_5166_, lean_object* v___y_5167_, lean_object* v___y_5168_, lean_object* v___y_5169_, lean_object* v___y_5170_, lean_object* v___y_5171_){
_start:
{
lean_object* v___x_5173_; lean_object* v___x_5174_; lean_object* v___x_5175_; uint8_t v___x_5176_; 
v___x_5173_ = lean_box(v_a_5156_);
v___x_5174_ = lean_obj_tag_nat(v___x_5173_);
lean_dec(v___x_5173_);
v___x_5175_ = lean_unsigned_to_nat(1u);
v___x_5176_ = lean_nat_dec_eq(v___x_5174_, v___x_5175_);
if (v___x_5176_ == 0)
{
lean_object* v_toContext_5177_; lean_object* v_log_5178_; uint8_t v_action_5179_; uint8_t v_wantsRebuild_5180_; uint8_t v_canceled_5181_; lean_object* v_trace_5182_; lean_object* v_buildTime_5183_; lean_object* v_lakeCache_5184_; lean_object* v___y_5185_; uint8_t v___y_5186_; 
v_toContext_5177_ = lean_ctor_get(v___y_5170_, 1);
v_log_5178_ = lean_ctor_get(v___y_5171_, 0);
v_action_5179_ = lean_ctor_get_uint8(v___y_5171_, sizeof(void*)*3);
v_wantsRebuild_5180_ = lean_ctor_get_uint8(v___y_5171_, sizeof(void*)*3 + 1);
v_canceled_5181_ = lean_ctor_get_uint8(v___y_5171_, sizeof(void*)*3 + 2);
v_trace_5182_ = lean_ctor_get(v___y_5171_, 1);
v_buildTime_5183_ = lean_ctor_get(v___y_5171_, 2);
v_lakeCache_5184_ = lean_ctor_get(v_toContext_5177_, 2);
lean_inc_ref(v_lakeCache_5184_);
{
struct lean_results_1 _res = l_Lake_Cache_saveArtifact(v_lakeCache_5184_, v_file_5157_, v_ext_5158_, v_text_5159_, v_exe_5160_, v___y_5161_);
v___y_5185_ = _res.v0;
v___y_5186_ = _res.v1;
}
if (v___y_5186_ == 0)
{
lean_object* v_descr_5187_; uint64_t v_hash_5188_; lean_object* v_ext_5189_; lean_object* v___x_5190_; lean_object* v___x_5191_; lean_object* v___y_5193_; lean_object* v___x_5214_; lean_object* v___x_5215_; uint8_t v___x_5216_; 
v_descr_5187_ = lean_ctor_get(v___y_5185_, 0);
v_hash_5188_ = lean_ctor_get_uint64(v_descr_5187_, sizeof(void*)*1);
v_ext_5189_ = lean_ctor_get(v_descr_5187_, 0);
v___x_5190_ = l_Lake_Package_cacheScope(v_val_5162_);
v___x_5191_ = lean_box(0);
v___x_5214_ = lean_string_utf8_byte_size(v_ext_5189_);
v___x_5215_ = lean_unsigned_to_nat(0u);
v___x_5216_ = lean_nat_dec_eq(v___x_5214_, v___x_5215_);
if (v___x_5216_ == 0)
{
lean_object* v___x_5217_; lean_object* v___x_5218_; lean_object* v___x_5219_; lean_object* v___x_5220_; 
v___x_5217_ = l_Lake_lowerHexUInt64(v_hash_5188_);
v___x_5218_ = ((lean_object*)(l_Lake_instToOutputJsonArtifact___lam__0___closed__0));
v___x_5219_ = lean_string_append(v___x_5217_, v___x_5218_);
v___x_5220_ = lean_string_append(v___x_5219_, v_ext_5189_);
v___y_5193_ = v___x_5220_;
goto v___jp_5192_;
}
else
{
lean_object* v___x_5221_; 
v___x_5221_ = l_Lake_lowerHexUInt64(v_hash_5188_);
v___y_5193_ = v___x_5221_;
goto v___jp_5192_;
}
v___jp_5192_:
{
lean_object* v___x_5194_; lean_object* v___y_5195_; uint8_t v___y_5196_; 
v___x_5194_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5194_, 0, v___y_5193_);
lean_inc_ref(v_lakeCache_5184_);
{
struct lean_results_1 _res = l___private_Lake_Config_Cache_0__Lake_Cache_writeOutputsCore(v_lakeCache_5184_, v___x_5190_, v_hash_5163_, v___x_5194_, v___x_5191_, v___x_5191_, v_a_5164_);
v___y_5195_ = _res.v0;
v___y_5196_ = _res.v1;
}
if (v___y_5196_ == 0)
{
lean_object* v___x_5197_; 
lean_dec(v___y_5195_);
v___x_5197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5197_, 0, v___y_5185_);
lean_ctor_set(v___x_5197_, 1, v___y_5171_);
return v___x_5197_;
}
else
{
lean_object* v___x_5199_; uint8_t v_isShared_5200_; uint8_t v_isSharedCheck_5210_; 
lean_inc(v_buildTime_5183_);
lean_inc_ref(v_trace_5182_);
lean_inc_ref(v_log_5178_);
lean_dec(v___y_5185_);
v_isSharedCheck_5210_ = !lean_is_exclusive(v___y_5171_);
if (v_isSharedCheck_5210_ == 0)
{
lean_object* v_unused_5211_; lean_object* v_unused_5212_; lean_object* v_unused_5213_; 
v_unused_5211_ = lean_ctor_get(v___y_5171_, 2);
lean_dec(v_unused_5211_);
v_unused_5212_ = lean_ctor_get(v___y_5171_, 1);
lean_dec(v_unused_5212_);
v_unused_5213_ = lean_ctor_get(v___y_5171_, 0);
lean_dec(v_unused_5213_);
v___x_5199_ = v___y_5171_;
v_isShared_5200_ = v_isSharedCheck_5210_;
goto v_resetjp_5198_;
}
else
{
lean_dec(v___y_5171_);
v___x_5199_ = lean_box(0);
v_isShared_5200_ = v_isSharedCheck_5210_;
goto v_resetjp_5198_;
}
v_resetjp_5198_:
{
lean_object* v___x_5201_; uint8_t v___x_5202_; lean_object* v___x_5203_; lean_object* v___x_5204_; lean_object* v___x_5205_; lean_object* v___x_5207_; 
v___x_5201_ = lean_io_error_to_string(v___y_5195_);
v___x_5202_ = 3;
v___x_5203_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5203_, 0, v___x_5201_);
lean_ctor_set_uint8(v___x_5203_, sizeof(void*)*1, v___x_5202_);
v___x_5204_ = lean_array_get_size(v_log_5178_);
v___x_5205_ = lean_array_push(v_log_5178_, v___x_5203_);
if (v_isShared_5200_ == 0)
{
lean_ctor_set(v___x_5199_, 0, v___x_5205_);
v___x_5207_ = v___x_5199_;
goto v_reusejp_5206_;
}
else
{
lean_object* v_reuseFailAlloc_5209_; 
v_reuseFailAlloc_5209_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_5209_, 0, v___x_5205_);
lean_ctor_set(v_reuseFailAlloc_5209_, 1, v_trace_5182_);
lean_ctor_set(v_reuseFailAlloc_5209_, 2, v_buildTime_5183_);
lean_ctor_set_uint8(v_reuseFailAlloc_5209_, sizeof(void*)*3, v_action_5179_);
lean_ctor_set_uint8(v_reuseFailAlloc_5209_, sizeof(void*)*3 + 1, v_wantsRebuild_5180_);
lean_ctor_set_uint8(v_reuseFailAlloc_5209_, sizeof(void*)*3 + 2, v_canceled_5181_);
v___x_5207_ = v_reuseFailAlloc_5209_;
goto v_reusejp_5206_;
}
v_reusejp_5206_:
{
lean_object* v___x_5208_; 
v___x_5208_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5208_, 0, v___x_5204_);
lean_ctor_set(v___x_5208_, 1, v___x_5207_);
return v___x_5208_;
}
}
}
}
}
else
{
lean_object* v___x_5223_; uint8_t v_isShared_5224_; uint8_t v_isSharedCheck_5234_; 
lean_inc(v_buildTime_5183_);
lean_inc_ref(v_trace_5182_);
lean_inc_ref(v_log_5178_);
lean_dec_ref(v_val_5162_);
v_isSharedCheck_5234_ = !lean_is_exclusive(v___y_5171_);
if (v_isSharedCheck_5234_ == 0)
{
lean_object* v_unused_5235_; lean_object* v_unused_5236_; lean_object* v_unused_5237_; 
v_unused_5235_ = lean_ctor_get(v___y_5171_, 2);
lean_dec(v_unused_5235_);
v_unused_5236_ = lean_ctor_get(v___y_5171_, 1);
lean_dec(v_unused_5236_);
v_unused_5237_ = lean_ctor_get(v___y_5171_, 0);
lean_dec(v_unused_5237_);
v___x_5223_ = v___y_5171_;
v_isShared_5224_ = v_isSharedCheck_5234_;
goto v_resetjp_5222_;
}
else
{
lean_dec(v___y_5171_);
v___x_5223_ = lean_box(0);
v_isShared_5224_ = v_isSharedCheck_5234_;
goto v_resetjp_5222_;
}
v_resetjp_5222_:
{
lean_object* v___x_5225_; uint8_t v___x_5226_; lean_object* v___x_5227_; lean_object* v___x_5228_; lean_object* v___x_5229_; lean_object* v___x_5231_; 
v___x_5225_ = lean_io_error_to_string(v___y_5185_);
v___x_5226_ = 3;
v___x_5227_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5227_, 0, v___x_5225_);
lean_ctor_set_uint8(v___x_5227_, sizeof(void*)*1, v___x_5226_);
v___x_5228_ = lean_array_get_size(v_log_5178_);
v___x_5229_ = lean_array_push(v_log_5178_, v___x_5227_);
if (v_isShared_5224_ == 0)
{
lean_ctor_set(v___x_5223_, 0, v___x_5229_);
v___x_5231_ = v___x_5223_;
goto v_reusejp_5230_;
}
else
{
lean_object* v_reuseFailAlloc_5233_; 
v_reuseFailAlloc_5233_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_5233_, 0, v___x_5229_);
lean_ctor_set(v_reuseFailAlloc_5233_, 1, v_trace_5182_);
lean_ctor_set(v_reuseFailAlloc_5233_, 2, v_buildTime_5183_);
lean_ctor_set_uint8(v_reuseFailAlloc_5233_, sizeof(void*)*3, v_action_5179_);
lean_ctor_set_uint8(v_reuseFailAlloc_5233_, sizeof(void*)*3 + 1, v_wantsRebuild_5180_);
lean_ctor_set_uint8(v_reuseFailAlloc_5233_, sizeof(void*)*3 + 2, v_canceled_5181_);
v___x_5231_ = v_reuseFailAlloc_5233_;
goto v_reusejp_5230_;
}
v_reusejp_5230_:
{
lean_object* v___x_5232_; 
v___x_5232_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5232_, 0, v___x_5228_);
lean_ctor_set(v___x_5232_, 1, v___x_5231_);
return v___x_5232_;
}
}
}
}
else
{
lean_object* v___x_5238_; 
lean_dec_ref(v_val_5162_);
v___x_5238_ = l_Lake_computeArtifact___redArg(v_file_5157_, v_ext_5158_, v_text_5159_, v___y_5170_, v___y_5171_);
return v___x_5238_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___lam__3___boxed(lean_object** _args){
lean_object* v_a_5239_ = _args[0];
lean_object* v_file_5240_ = _args[1];
lean_object* v_ext_5241_ = _args[2];
lean_object* v_text_5242_ = _args[3];
lean_object* v_exe_5243_ = _args[4];
lean_object* v___y_5244_ = _args[5];
lean_object* v_val_5245_ = _args[6];
lean_object* v_hash_5246_ = _args[7];
lean_object* v_a_5247_ = _args[8];
lean_object* v_____r_5248_ = _args[9];
lean_object* v___y_5249_ = _args[10];
lean_object* v___y_5250_ = _args[11];
lean_object* v___y_5251_ = _args[12];
lean_object* v___y_5252_ = _args[13];
lean_object* v___y_5253_ = _args[14];
lean_object* v___y_5254_ = _args[15];
lean_object* v___y_5255_ = _args[16];
_start:
{
uint8_t v_a_259918__boxed_5256_; uint8_t v_text_boxed_5257_; uint8_t v_exe_boxed_5258_; uint8_t v___y_259919__boxed_5259_; uint64_t v_hash_boxed_5260_; uint8_t v_a_259921__boxed_5261_; lean_object* v_res_5262_; 
v_a_259918__boxed_5256_ = lean_unbox(v_a_5239_);
v_text_boxed_5257_ = lean_unbox(v_text_5242_);
v_exe_boxed_5258_ = lean_unbox(v_exe_5243_);
v___y_259919__boxed_5259_ = lean_unbox(v___y_5244_);
v_hash_boxed_5260_ = lean_unbox_uint64(v_hash_5246_);
lean_dec_ref(v_hash_5246_);
v_a_259921__boxed_5261_ = lean_unbox(v_a_5247_);
v_res_5262_ = l_Lake_buildArtifactUnlessUpToDate___lam__3(v_a_259918__boxed_5256_, v_file_5240_, v_ext_5241_, v_text_boxed_5257_, v_exe_boxed_5258_, v___y_259919__boxed_5259_, v_val_5245_, v_hash_boxed_5260_, v_a_259921__boxed_5261_, v_____r_5248_, v___y_5249_, v___y_5250_, v___y_5251_, v___y_5252_, v___y_5253_, v___y_5254_);
lean_dec_ref(v___y_5253_);
lean_dec_ref(v___y_5252_);
lean_dec(v___y_5251_);
lean_dec(v___y_5250_);
lean_dec_ref(v___y_5249_);
return v_res_5262_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate(lean_object* v_file_5264_, lean_object* v_build_5265_, uint8_t v_text_5266_, lean_object* v_ext_5267_, uint8_t v_restore_5268_, uint8_t v_exe_5269_, uint8_t v_platformIndependent_5270_, lean_object* v_a_5271_, lean_object* v_a_5272_, lean_object* v_a_5273_, lean_object* v_a_5274_, lean_object* v_a_5275_, lean_object* v_a_5276_){
_start:
{
lean_object* v_log_5278_; uint8_t v_action_5279_; uint8_t v_wantsRebuild_5280_; uint8_t v_canceled_5281_; lean_object* v_trace_5282_; lean_object* v_buildTime_5283_; lean_object* v___x_5285_; uint8_t v_isShared_5286_; uint8_t v_isSharedCheck_5558_; 
v_log_5278_ = lean_ctor_get(v_a_5276_, 0);
v_action_5279_ = lean_ctor_get_uint8(v_a_5276_, sizeof(void*)*3);
v_wantsRebuild_5280_ = lean_ctor_get_uint8(v_a_5276_, sizeof(void*)*3 + 1);
v_canceled_5281_ = lean_ctor_get_uint8(v_a_5276_, sizeof(void*)*3 + 2);
v_trace_5282_ = lean_ctor_get(v_a_5276_, 1);
v_buildTime_5283_ = lean_ctor_get(v_a_5276_, 2);
v_isSharedCheck_5558_ = !lean_is_exclusive(v_a_5276_);
if (v_isSharedCheck_5558_ == 0)
{
v___x_5285_ = v_a_5276_;
v_isShared_5286_ = v_isSharedCheck_5558_;
goto v_resetjp_5284_;
}
else
{
lean_inc(v_buildTime_5283_);
lean_inc(v_trace_5282_);
lean_inc(v_log_5278_);
lean_dec(v_a_5276_);
v___x_5285_ = lean_box(0);
v_isShared_5286_ = v_isSharedCheck_5558_;
goto v_resetjp_5284_;
}
v_resetjp_5284_:
{
lean_object* v___f_5287_; lean_object* v___x_5288_; lean_object* v___x_5289_; lean_object* v_art_5291_; lean_object* v___y_5292_; lean_object* v___y_5309_; lean_object* v_log_5310_; uint8_t v_action_5311_; uint8_t v_wantsRebuild_5312_; uint8_t v_canceled_5313_; lean_object* v_buildTime_5314_; lean_object* v___x_5320_; 
v___f_5287_ = ((lean_object*)(l_Lake_buildArtifactUnlessUpToDate___closed__0));
v___x_5288_ = ((lean_object*)(l_Lake_buildFileUnlessUpToDate_x27___closed__0));
lean_inc_ref(v_file_5264_);
v___x_5289_ = lean_string_append(v_file_5264_, v___x_5288_);
lean_inc_ref(v___x_5289_);
v___x_5320_ = l_Lake_readTraceFile(v___x_5289_, v_log_5278_);
if (lean_ptr_tag(v___x_5320_) == 0)
{
if (lean_obj_tag(v_a_5272_) == 1)
{
lean_object* v_a_5321_; lean_object* v_a_5322_; lean_object* v_val_5323_; uint64_t v_hash_5324_; lean_object* v_mtime_5325_; lean_object* v___y_5327_; uint8_t v___y_5328_; lean_object* v___y_5329_; lean_object* v___y_5330_; lean_object* v___y_5331_; lean_object* v___y_5332_; uint8_t v___y_5333_; uint8_t v___y_5334_; lean_object* v___y_5335_; lean_object* v___y_5336_; lean_object* v_config_5340_; lean_object* v_wsIdx_5341_; lean_object* v_enableArtifactCache_x3f_5342_; lean_object* v_restoreAllArtifacts_x3f_5343_; lean_object* v___f_5344_; lean_object* v_a_5346_; lean_object* v_a_5347_; lean_object* v___y_5386_; uint8_t v___y_5390_; lean_object* v___y_5391_; uint8_t v___y_5392_; uint8_t v___y_5431_; uint8_t v___y_5432_; uint8_t v_a_5433_; lean_object* v_a_5434_; uint8_t v___y_5436_; lean_object* v_a_5437_; uint8_t v___y_5454_; uint8_t v_a_5455_; lean_object* v_a_5456_; lean_object* v_a_5459_; uint8_t v_a_5491_; lean_object* v_a_5492_; lean_object* v___x_5508_; 
v_a_5321_ = lean_ctor_get(v___x_5320_, 0);
lean_inc(v_a_5321_);
v_a_5322_ = lean_ctor_get(v___x_5320_, 1);
lean_inc(v_a_5322_);
lean_dec_ref_known(v___x_5320_, 2);
v_val_5323_ = lean_ctor_get(v_a_5272_, 0);
v_hash_5324_ = lean_ctor_get_uint64(v_trace_5282_, sizeof(void*)*3);
v_mtime_5325_ = lean_ctor_get(v_trace_5282_, 2);
v_config_5340_ = lean_ctor_get(v_val_5323_, 6);
v_wsIdx_5341_ = lean_ctor_get(v_val_5323_, 0);
v_enableArtifactCache_x3f_5342_ = lean_ctor_get(v_config_5340_, 25);
v_restoreAllArtifacts_x3f_5343_ = lean_ctor_get(v_config_5340_, 26);
lean_inc(v_wsIdx_5341_);
v___f_5344_ = lean_alloc_closure((void*)(l_Lake_buildArtifactUnlessUpToDate___lam__1___boxed), 2, 1);
lean_closure_set(v___f_5344_, 0, v_wsIdx_5341_);
lean_inc_ref(v_trace_5282_);
v___x_5508_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_5508_, 0, v_a_5322_);
lean_ctor_set(v___x_5508_, 1, v_trace_5282_);
lean_ctor_set(v___x_5508_, 2, v_buildTime_5283_);
lean_ctor_set_uint8(v___x_5508_, sizeof(void*)*3, v_action_5279_);
lean_ctor_set_uint8(v___x_5508_, sizeof(void*)*3 + 1, v_wantsRebuild_5280_);
lean_ctor_set_uint8(v___x_5508_, sizeof(void*)*3 + 2, v_canceled_5281_);
if (!lean_is_scalar(v_enableArtifactCache_x3f_5342_))
{
lean_object* v_val_5521_; uint8_t v___x_5522_; 
v_val_5521_ = lean_ctor_get(v_enableArtifactCache_x3f_5342_, 0);
v___x_5522_ = lean_unbox(v_val_5521_);
v_a_5491_ = v___x_5522_;
v_a_5492_ = v___x_5508_;
goto v___jp_5490_;
}
else
{
lean_object* v_toContext_5509_; lean_object* v_lakeEnv_5510_; lean_object* v_enableArtifactCache_x3f_5511_; 
v_toContext_5509_ = lean_ctor_get(v_a_5275_, 1);
v_lakeEnv_5510_ = lean_ctor_get(v_toContext_5509_, 0);
v_enableArtifactCache_x3f_5511_ = lean_ctor_get(v_lakeEnv_5510_, 6);
if (!lean_is_scalar(v_enableArtifactCache_x3f_5511_))
{
lean_object* v_val_5519_; uint8_t v___x_5520_; 
v_val_5519_ = lean_ctor_get(v_enableArtifactCache_x3f_5511_, 0);
v___x_5520_ = lean_unbox(v_val_5519_);
v_a_5491_ = v___x_5520_;
v_a_5492_ = v___x_5508_;
goto v___jp_5490_;
}
else
{
lean_object* v_packages_5512_; lean_object* v___x_5513_; lean_object* v___x_5514_; lean_object* v_config_5515_; lean_object* v_enableArtifactCache_x3f_5516_; 
v_packages_5512_ = lean_ctor_get(v_toContext_5509_, 4);
v___x_5513_ = lean_unsigned_to_nat(0u);
v___x_5514_ = lean_array_fget_borrowed(v_packages_5512_, v___x_5513_);
v_config_5515_ = lean_ctor_get(v___x_5514_, 6);
v_enableArtifactCache_x3f_5516_ = lean_ctor_get(v_config_5515_, 25);
if (!lean_is_scalar(v_enableArtifactCache_x3f_5516_))
{
lean_object* v_val_5517_; uint8_t v___x_5518_; 
v_val_5517_ = lean_ctor_get(v_enableArtifactCache_x3f_5516_, 0);
v___x_5518_ = lean_unbox(v_val_5517_);
v_a_5491_ = v___x_5518_;
v_a_5492_ = v___x_5508_;
goto v___jp_5490_;
}
else
{
v_a_5459_ = v___x_5508_;
goto v___jp_5458_;
}
}
}
v___jp_5326_:
{
lean_object* v___x_5337_; lean_object* v___x_5338_; lean_object* v___x_5339_; 
lean_dec_ref(v___y_5331_);
v___x_5337_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5337_, 0, v___y_5336_);
v___x_5338_ = l___private_Lake_Config_Cache_0__Lake_CacheMap_insertCore(v_hash_5324_, v___x_5337_, v___y_5329_, v_platformIndependent_5270_);
v___x_5339_ = lean_st_ref_put(v___y_5332_, v___x_5338_);
lean_dec(v___y_5332_);
v___y_5309_ = v___y_5330_;
v_log_5310_ = v___y_5335_;
v_action_5311_ = v___y_5328_;
v_wantsRebuild_5312_ = v___y_5334_;
v_canceled_5313_ = v___y_5333_;
v_buildTime_5314_ = v___y_5327_;
goto v___jp_5308_;
}
v___jp_5345_:
{
lean_object* v___x_5348_; 
v___x_5348_ = l_Functor_mapRev___at___00Lake_buildArtifactUnlessUpToDate_spec__0___redArg(v___f_5287_, v___f_5344_, v_a_5271_, v_a_5272_, v_a_5273_, v_a_5274_, v_a_5275_, v_a_5347_);
if (lean_ptr_tag(v___x_5348_) == 0)
{
lean_object* v_a_5349_; 
v_a_5349_ = lean_ctor_get(v___x_5348_, 0);
if (lean_obj_tag(v_a_5349_) == 1)
{
lean_object* v_a_5350_; lean_object* v_val_5351_; lean_object* v_descr_5352_; lean_object* v_log_5353_; uint8_t v_action_5354_; uint8_t v_wantsRebuild_5355_; uint8_t v_canceled_5356_; lean_object* v_trace_5357_; lean_object* v_buildTime_5358_; lean_object* v___x_5359_; uint64_t v_hash_5360_; lean_object* v_ext_5361_; lean_object* v___x_5362_; lean_object* v___x_5363_; uint8_t v___x_5364_; 
lean_inc_ref(v_a_5349_);
v_a_5350_ = lean_ctor_get(v___x_5348_, 1);
lean_inc(v_a_5350_);
lean_dec_ref_known(v___x_5348_, 2);
v_val_5351_ = lean_ctor_get(v_a_5349_, 0);
lean_inc(v_val_5351_);
lean_dec_ref_known(v_a_5349_, 1);
v_descr_5352_ = lean_ctor_get(v_a_5346_, 0);
v_log_5353_ = lean_ctor_get(v_a_5350_, 0);
lean_inc_ref(v_log_5353_);
v_action_5354_ = lean_ctor_get_uint8(v_a_5350_, sizeof(void*)*3);
v_wantsRebuild_5355_ = lean_ctor_get_uint8(v_a_5350_, sizeof(void*)*3 + 1);
v_canceled_5356_ = lean_ctor_get_uint8(v_a_5350_, sizeof(void*)*3 + 2);
v_trace_5357_ = lean_ctor_get(v_a_5350_, 1);
lean_inc_ref(v_trace_5357_);
v_buildTime_5358_ = lean_ctor_get(v_a_5350_, 2);
lean_inc(v_buildTime_5358_);
lean_dec(v_a_5350_);
v___x_5359_ = lean_st_ref_take(v_val_5351_);
v_hash_5360_ = lean_ctor_get_uint64(v_descr_5352_, sizeof(void*)*1);
v_ext_5361_ = lean_ctor_get(v_descr_5352_, 0);
v___x_5362_ = lean_string_utf8_byte_size(v_ext_5361_);
v___x_5363_ = lean_unsigned_to_nat(0u);
v___x_5364_ = lean_nat_dec_eq(v___x_5362_, v___x_5363_);
if (v___x_5364_ == 0)
{
lean_object* v___x_5365_; lean_object* v___x_5366_; lean_object* v___x_5367_; lean_object* v___x_5368_; 
v___x_5365_ = l_Lake_lowerHexUInt64(v_hash_5360_);
v___x_5366_ = ((lean_object*)(l_Lake_instToOutputJsonArtifact___lam__0___closed__0));
v___x_5367_ = lean_string_append(v___x_5365_, v___x_5366_);
v___x_5368_ = lean_string_append(v___x_5367_, v_ext_5361_);
v___y_5327_ = v_buildTime_5358_;
v___y_5328_ = v_action_5354_;
v___y_5329_ = v___x_5359_;
v___y_5330_ = v_a_5346_;
v___y_5331_ = v_trace_5357_;
v___y_5332_ = v_val_5351_;
v___y_5333_ = v_canceled_5356_;
v___y_5334_ = v_wantsRebuild_5355_;
v___y_5335_ = v_log_5353_;
v___y_5336_ = v___x_5368_;
goto v___jp_5326_;
}
else
{
lean_object* v___x_5369_; 
v___x_5369_ = l_Lake_lowerHexUInt64(v_hash_5360_);
v___y_5327_ = v_buildTime_5358_;
v___y_5328_ = v_action_5354_;
v___y_5329_ = v___x_5359_;
v___y_5330_ = v_a_5346_;
v___y_5331_ = v_trace_5357_;
v___y_5332_ = v_val_5351_;
v___y_5333_ = v_canceled_5356_;
v___y_5334_ = v_wantsRebuild_5355_;
v___y_5335_ = v_log_5353_;
v___y_5336_ = v___x_5369_;
goto v___jp_5326_;
}
}
else
{
lean_object* v_a_5370_; lean_object* v_log_5371_; uint8_t v_action_5372_; uint8_t v_wantsRebuild_5373_; uint8_t v_canceled_5374_; lean_object* v_buildTime_5375_; 
v_a_5370_ = lean_ctor_get(v___x_5348_, 1);
lean_inc(v_a_5370_);
lean_dec_ref_known(v___x_5348_, 2);
v_log_5371_ = lean_ctor_get(v_a_5370_, 0);
lean_inc_ref(v_log_5371_);
v_action_5372_ = lean_ctor_get_uint8(v_a_5370_, sizeof(void*)*3);
v_wantsRebuild_5373_ = lean_ctor_get_uint8(v_a_5370_, sizeof(void*)*3 + 1);
v_canceled_5374_ = lean_ctor_get_uint8(v_a_5370_, sizeof(void*)*3 + 2);
v_buildTime_5375_ = lean_ctor_get(v_a_5370_, 2);
lean_inc(v_buildTime_5375_);
lean_dec(v_a_5370_);
v___y_5309_ = v_a_5346_;
v_log_5310_ = v_log_5371_;
v_action_5311_ = v_action_5372_;
v_wantsRebuild_5312_ = v_wantsRebuild_5373_;
v_canceled_5313_ = v_canceled_5374_;
v_buildTime_5314_ = v_buildTime_5375_;
goto v___jp_5308_;
}
}
else
{
lean_object* v_a_5376_; lean_object* v_a_5377_; lean_object* v___x_5379_; uint8_t v_isShared_5380_; uint8_t v_isSharedCheck_5384_; 
lean_dec_ref(v_a_5346_);
lean_dec_ref(v___x_5289_);
lean_del_object(v___x_5285_);
v_a_5376_ = lean_ctor_get(v___x_5348_, 0);
v_a_5377_ = lean_ctor_get(v___x_5348_, 1);
v_isSharedCheck_5384_ = !lean_is_exclusive(v___x_5348_);
if (v_isSharedCheck_5384_ == 0)
{
v___x_5379_ = v___x_5348_;
v_isShared_5380_ = v_isSharedCheck_5384_;
goto v_resetjp_5378_;
}
else
{
lean_inc(v_a_5377_);
lean_inc(v_a_5376_);
lean_dec(v___x_5348_);
v___x_5379_ = lean_box(0);
v_isShared_5380_ = v_isSharedCheck_5384_;
goto v_resetjp_5378_;
}
v_resetjp_5378_:
{
lean_object* v___x_5382_; 
if (v_isShared_5380_ == 0)
{
v___x_5382_ = v___x_5379_;
goto v_reusejp_5381_;
}
else
{
lean_object* v_reuseFailAlloc_5383_; 
v_reuseFailAlloc_5383_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5383_, 0, v_a_5376_);
lean_ctor_set(v_reuseFailAlloc_5383_, 1, v_a_5377_);
v___x_5382_ = v_reuseFailAlloc_5383_;
goto v_reusejp_5381_;
}
v_reusejp_5381_:
{
return v___x_5382_;
}
}
}
}
v___jp_5385_:
{
if (lean_ptr_tag(v___y_5386_) == 0)
{
lean_object* v_a_5387_; lean_object* v_a_5388_; 
v_a_5387_ = lean_ctor_get(v___y_5386_, 0);
lean_inc(v_a_5387_);
v_a_5388_ = lean_ctor_get(v___y_5386_, 1);
lean_inc(v_a_5388_);
lean_dec_ref_known(v___y_5386_, 2);
v_a_5346_ = v_a_5387_;
v_a_5347_ = v_a_5388_;
goto v___jp_5345_;
}
else
{
lean_dec_ref(v___f_5344_);
lean_dec_ref(v___x_5289_);
lean_del_object(v___x_5285_);
lean_dec_ref(v_a_5271_);
return v___y_5386_;
}
}
v___jp_5389_:
{
lean_object* v___x_5393_; 
lean_inc_ref(v_a_5271_);
lean_inc(v_val_5323_);
lean_inc(v_a_5321_);
lean_inc_ref(v___x_5289_);
lean_inc_ref(v_file_5264_);
v___x_5393_ = l_Lake_buildArtifactUnlessUpToDate___lam__2(v_file_5264_, v_exe_5269_, v_hash_5324_, v___x_5289_, v_a_5321_, v_val_5323_, v___y_5392_, v_a_5271_, v_a_5272_, v_a_5273_, v_a_5274_, v_a_5275_, v___y_5391_);
if (lean_ptr_tag(v___x_5393_) == 0)
{
lean_object* v_a_5394_; 
v_a_5394_ = lean_ctor_get(v___x_5393_, 0);
if (lean_obj_tag(v_a_5394_) == 1)
{
lean_object* v_a_5395_; lean_object* v_val_5396_; 
lean_inc_ref(v_a_5394_);
lean_dec(v_a_5321_);
lean_dec_ref(v_trace_5282_);
lean_dec_ref(v_ext_5267_);
lean_dec_ref(v_build_5265_);
lean_dec_ref(v_file_5264_);
v_a_5395_ = lean_ctor_get(v___x_5393_, 1);
lean_inc(v_a_5395_);
lean_dec_ref_known(v___x_5393_, 2);
v_val_5396_ = lean_ctor_get(v_a_5394_, 0);
lean_inc(v_val_5396_);
lean_dec_ref_known(v_a_5394_, 1);
v_a_5346_ = v_val_5396_;
v_a_5347_ = v_a_5395_;
goto v___jp_5345_;
}
else
{
lean_object* v_a_5397_; lean_object* v___x_5398_; 
v_a_5397_ = lean_ctor_get(v___x_5393_, 1);
lean_inc(v_a_5397_);
lean_dec_ref_known(v___x_5393_, 2);
v___x_5398_ = l_Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0(v_a_5271_, v_file_5264_, v_trace_5282_, v_a_5321_, v_mtime_5325_, v_a_5272_, v_a_5273_, v_a_5274_, v_a_5275_, v_a_5397_);
if (lean_ptr_tag(v___x_5398_) == 0)
{
lean_object* v_a_5399_; lean_object* v_a_5400_; lean_object* v___x_5401_; lean_object* v___x_5402_; uint8_t v___x_5403_; 
v_a_5399_ = lean_ctor_get(v___x_5398_, 0);
lean_inc(v_a_5399_);
v_a_5400_ = lean_ctor_get(v___x_5398_, 1);
lean_inc(v_a_5400_);
lean_dec_ref_known(v___x_5398_, 2);
v___x_5401_ = lean_obj_tag_nat(v_a_5399_);
v___x_5402_ = lean_unsigned_to_nat(0u);
v___x_5403_ = lean_nat_dec_eq(v___x_5401_, v___x_5402_);
if (v___x_5403_ == 0)
{
lean_object* v___x_5404_; uint8_t v___x_5405_; lean_object* v___x_5406_; 
lean_dec_ref(v_trace_5282_);
lean_dec_ref(v_build_5265_);
v___x_5404_ = lean_box(0);
v___x_5405_ = lean_unbox(v_a_5399_);
lean_dec(v_a_5399_);
lean_inc(v_val_5323_);
v___x_5406_ = l_Lake_buildArtifactUnlessUpToDate___lam__3(v___x_5405_, v_file_5264_, v_ext_5267_, v_text_5266_, v_exe_5269_, v___y_5392_, v_val_5323_, v_hash_5324_, v___y_5390_, v___x_5404_, v_a_5271_, v_a_5272_, v_a_5273_, v_a_5274_, v_a_5275_, v_a_5400_);
v___y_5386_ = v___x_5406_;
goto v___jp_5385_;
}
else
{
lean_object* v___x_5407_; lean_object* v___x_5408_; 
v___x_5407_ = lean_box(0);
lean_inc_ref(v_a_5271_);
lean_inc_ref(v___x_5289_);
lean_inc_ref(v_ext_5267_);
lean_inc_ref(v_file_5264_);
v___x_5408_ = l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild(v_file_5264_, v_build_5265_, v_text_5266_, v_ext_5267_, v_trace_5282_, v___x_5289_, v_a_5271_, v_a_5272_, v_a_5273_, v_a_5274_, v_a_5275_, v_a_5400_);
if (lean_ptr_tag(v___x_5408_) == 0)
{
lean_object* v_a_5409_; uint8_t v___x_5410_; lean_object* v___x_5411_; 
v_a_5409_ = lean_ctor_get(v___x_5408_, 1);
lean_inc(v_a_5409_);
lean_dec_ref_known(v___x_5408_, 2);
v___x_5410_ = lean_unbox(v_a_5399_);
lean_dec(v_a_5399_);
lean_inc(v_val_5323_);
v___x_5411_ = l_Lake_buildArtifactUnlessUpToDate___lam__3(v___x_5410_, v_file_5264_, v_ext_5267_, v_text_5266_, v_exe_5269_, v___y_5392_, v_val_5323_, v_hash_5324_, v___y_5390_, v___x_5407_, v_a_5271_, v_a_5272_, v_a_5273_, v_a_5274_, v_a_5275_, v_a_5409_);
v___y_5386_ = v___x_5411_;
goto v___jp_5385_;
}
else
{
lean_dec(v_a_5399_);
lean_dec_ref(v___f_5344_);
lean_dec_ref(v___x_5289_);
lean_del_object(v___x_5285_);
lean_dec_ref(v_a_5271_);
lean_dec_ref(v_ext_5267_);
lean_dec_ref(v_file_5264_);
return v___x_5408_;
}
}
}
else
{
lean_object* v_a_5412_; lean_object* v_a_5413_; lean_object* v___x_5415_; uint8_t v_isShared_5416_; uint8_t v_isSharedCheck_5420_; 
lean_dec_ref(v___f_5344_);
lean_dec_ref(v___x_5289_);
lean_del_object(v___x_5285_);
lean_dec_ref(v_trace_5282_);
lean_dec_ref(v_a_5271_);
lean_dec_ref(v_ext_5267_);
lean_dec_ref(v_build_5265_);
lean_dec_ref(v_file_5264_);
v_a_5412_ = lean_ctor_get(v___x_5398_, 0);
v_a_5413_ = lean_ctor_get(v___x_5398_, 1);
v_isSharedCheck_5420_ = !lean_is_exclusive(v___x_5398_);
if (v_isSharedCheck_5420_ == 0)
{
v___x_5415_ = v___x_5398_;
v_isShared_5416_ = v_isSharedCheck_5420_;
goto v_resetjp_5414_;
}
else
{
lean_inc(v_a_5413_);
lean_inc(v_a_5412_);
lean_dec(v___x_5398_);
v___x_5415_ = lean_box(0);
v_isShared_5416_ = v_isSharedCheck_5420_;
goto v_resetjp_5414_;
}
v_resetjp_5414_:
{
lean_object* v___x_5418_; 
if (v_isShared_5416_ == 0)
{
v___x_5418_ = v___x_5415_;
goto v_reusejp_5417_;
}
else
{
lean_object* v_reuseFailAlloc_5419_; 
v_reuseFailAlloc_5419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5419_, 0, v_a_5412_);
lean_ctor_set(v_reuseFailAlloc_5419_, 1, v_a_5413_);
v___x_5418_ = v_reuseFailAlloc_5419_;
goto v_reusejp_5417_;
}
v_reusejp_5417_:
{
return v___x_5418_;
}
}
}
}
}
else
{
lean_object* v_a_5421_; lean_object* v_a_5422_; lean_object* v___x_5424_; uint8_t v_isShared_5425_; uint8_t v_isSharedCheck_5429_; 
lean_dec_ref(v___f_5344_);
lean_dec(v_a_5321_);
lean_dec_ref(v___x_5289_);
lean_del_object(v___x_5285_);
lean_dec_ref(v_trace_5282_);
lean_dec_ref(v_a_5271_);
lean_dec_ref(v_ext_5267_);
lean_dec_ref(v_build_5265_);
lean_dec_ref(v_file_5264_);
v_a_5421_ = lean_ctor_get(v___x_5393_, 0);
v_a_5422_ = lean_ctor_get(v___x_5393_, 1);
v_isSharedCheck_5429_ = !lean_is_exclusive(v___x_5393_);
if (v_isSharedCheck_5429_ == 0)
{
v___x_5424_ = v___x_5393_;
v_isShared_5425_ = v_isSharedCheck_5429_;
goto v_resetjp_5423_;
}
else
{
lean_inc(v_a_5422_);
lean_inc(v_a_5421_);
lean_dec(v___x_5393_);
v___x_5424_ = lean_box(0);
v_isShared_5425_ = v_isSharedCheck_5429_;
goto v_resetjp_5423_;
}
v_resetjp_5423_:
{
lean_object* v___x_5427_; 
if (v_isShared_5425_ == 0)
{
v___x_5427_ = v___x_5424_;
goto v_reusejp_5426_;
}
else
{
lean_object* v_reuseFailAlloc_5428_; 
v_reuseFailAlloc_5428_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5428_, 0, v_a_5421_);
lean_ctor_set(v_reuseFailAlloc_5428_, 1, v_a_5422_);
v___x_5427_ = v_reuseFailAlloc_5428_;
goto v_reusejp_5426_;
}
v_reusejp_5426_:
{
return v___x_5427_;
}
}
}
}
v___jp_5430_:
{
if (v_restore_5268_ == 0)
{
v___y_5390_ = v___y_5431_;
v___y_5391_ = v_a_5434_;
v___y_5392_ = v_a_5433_;
goto v___jp_5389_;
}
else
{
v___y_5390_ = v___y_5431_;
v___y_5391_ = v_a_5434_;
v___y_5392_ = v___y_5432_;
goto v___jp_5389_;
}
}
v___jp_5435_:
{
lean_object* v___x_5438_; 
lean_inc_ref(v_a_5271_);
lean_inc(v_val_5323_);
lean_inc_ref(v___x_5289_);
lean_inc_ref(v_file_5264_);
v___x_5438_ = l_Lake_buildArtifactUnlessUpToDate___lam__2(v_file_5264_, v_exe_5269_, v_hash_5324_, v___x_5289_, v_a_5321_, v_val_5323_, v___y_5436_, v_a_5271_, v_a_5272_, v_a_5273_, v_a_5274_, v_a_5275_, v_a_5437_);
if (lean_ptr_tag(v___x_5438_) == 0)
{
lean_object* v_a_5439_; 
v_a_5439_ = lean_ctor_get(v___x_5438_, 0);
if (lean_obj_tag(v_a_5439_) == 1)
{
lean_object* v_a_5440_; lean_object* v_val_5441_; 
lean_inc_ref(v_a_5439_);
lean_dec_ref(v_trace_5282_);
lean_dec_ref(v_ext_5267_);
lean_dec_ref(v_build_5265_);
lean_dec_ref(v_file_5264_);
v_a_5440_ = lean_ctor_get(v___x_5438_, 1);
lean_inc(v_a_5440_);
lean_dec_ref_known(v___x_5438_, 2);
v_val_5441_ = lean_ctor_get(v_a_5439_, 0);
lean_inc(v_val_5441_);
lean_dec_ref_known(v_a_5439_, 1);
v_a_5346_ = v_val_5441_;
v_a_5347_ = v_a_5440_;
goto v___jp_5345_;
}
else
{
lean_object* v_a_5442_; lean_object* v___x_5443_; 
v_a_5442_ = lean_ctor_get(v___x_5438_, 1);
lean_inc(v_a_5442_);
lean_dec_ref_known(v___x_5438_, 2);
lean_inc_ref(v_a_5271_);
lean_inc_ref(v___x_5289_);
v___x_5443_ = l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild(v_file_5264_, v_build_5265_, v_text_5266_, v_ext_5267_, v_trace_5282_, v___x_5289_, v_a_5271_, v_a_5272_, v_a_5273_, v_a_5274_, v_a_5275_, v_a_5442_);
v___y_5386_ = v___x_5443_;
goto v___jp_5385_;
}
}
else
{
lean_object* v_a_5444_; lean_object* v_a_5445_; lean_object* v___x_5447_; uint8_t v_isShared_5448_; uint8_t v_isSharedCheck_5452_; 
lean_dec_ref(v___f_5344_);
lean_dec_ref(v___x_5289_);
lean_del_object(v___x_5285_);
lean_dec_ref(v_trace_5282_);
lean_dec_ref(v_a_5271_);
lean_dec_ref(v_ext_5267_);
lean_dec_ref(v_build_5265_);
lean_dec_ref(v_file_5264_);
v_a_5444_ = lean_ctor_get(v___x_5438_, 0);
v_a_5445_ = lean_ctor_get(v___x_5438_, 1);
v_isSharedCheck_5452_ = !lean_is_exclusive(v___x_5438_);
if (v_isSharedCheck_5452_ == 0)
{
v___x_5447_ = v___x_5438_;
v_isShared_5448_ = v_isSharedCheck_5452_;
goto v_resetjp_5446_;
}
else
{
lean_inc(v_a_5445_);
lean_inc(v_a_5444_);
lean_dec(v___x_5438_);
v___x_5447_ = lean_box(0);
v_isShared_5448_ = v_isSharedCheck_5452_;
goto v_resetjp_5446_;
}
v_resetjp_5446_:
{
lean_object* v___x_5450_; 
if (v_isShared_5448_ == 0)
{
v___x_5450_ = v___x_5447_;
goto v_reusejp_5449_;
}
else
{
lean_object* v_reuseFailAlloc_5451_; 
v_reuseFailAlloc_5451_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5451_, 0, v_a_5444_);
lean_ctor_set(v_reuseFailAlloc_5451_, 1, v_a_5445_);
v___x_5450_ = v_reuseFailAlloc_5451_;
goto v_reusejp_5449_;
}
v_reusejp_5449_:
{
return v___x_5450_;
}
}
}
}
v___jp_5453_:
{
if (v_a_5455_ == 0)
{
lean_object* v___x_5457_; 
lean_dec(v_a_5321_);
lean_inc_ref(v_a_5271_);
lean_inc_ref(v___x_5289_);
v___x_5457_ = l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild(v_file_5264_, v_build_5265_, v_text_5266_, v_ext_5267_, v_trace_5282_, v___x_5289_, v_a_5271_, v_a_5272_, v_a_5273_, v_a_5274_, v_a_5275_, v_a_5456_);
v___y_5386_ = v___x_5457_;
goto v___jp_5385_;
}
else
{
v___y_5436_ = v___y_5454_;
v_a_5437_ = v_a_5456_;
goto v___jp_5435_;
}
}
v___jp_5458_:
{
uint8_t v___x_5460_; lean_object* v___x_5461_; 
v___x_5460_ = 1;
lean_inc(v_a_5321_);
v___x_5461_ = l_Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0(v_a_5271_, v_file_5264_, v_trace_5282_, v_a_5321_, v_mtime_5325_, v_a_5272_, v_a_5273_, v_a_5274_, v_a_5275_, v_a_5459_);
if (lean_ptr_tag(v___x_5461_) == 0)
{
lean_object* v_a_5462_; lean_object* v_a_5463_; lean_object* v___x_5464_; lean_object* v___x_5465_; uint8_t v___x_5466_; 
v_a_5462_ = lean_ctor_get(v___x_5461_, 0);
lean_inc(v_a_5462_);
v_a_5463_ = lean_ctor_get(v___x_5461_, 1);
lean_inc(v_a_5463_);
lean_dec_ref_known(v___x_5461_, 2);
v___x_5464_ = lean_obj_tag_nat(v_a_5462_);
lean_dec(v_a_5462_);
v___x_5465_ = lean_unsigned_to_nat(0u);
v___x_5466_ = lean_nat_dec_eq(v___x_5464_, v___x_5465_);
if (v___x_5466_ == 0)
{
lean_object* v___x_5467_; 
lean_dec(v_a_5321_);
lean_dec_ref(v_trace_5282_);
lean_dec_ref(v_build_5265_);
v___x_5467_ = l_Lake_computeArtifact___redArg(v_file_5264_, v_ext_5267_, v_text_5266_, v_a_5275_, v_a_5463_);
v___y_5386_ = v___x_5467_;
goto v___jp_5385_;
}
else
{
if (!lean_is_scalar(v_enableArtifactCache_x3f_5342_))
{
lean_object* v_val_5479_; uint8_t v___x_5480_; 
v_val_5479_ = lean_ctor_get(v_enableArtifactCache_x3f_5342_, 0);
v___x_5480_ = lean_unbox(v_val_5479_);
v___y_5454_ = v___x_5460_;
v_a_5455_ = v___x_5480_;
v_a_5456_ = v_a_5463_;
goto v___jp_5453_;
}
else
{
lean_object* v_toContext_5468_; lean_object* v_lakeEnv_5469_; lean_object* v_enableArtifactCache_x3f_5470_; 
v_toContext_5468_ = lean_ctor_get(v_a_5275_, 1);
v_lakeEnv_5469_ = lean_ctor_get(v_toContext_5468_, 0);
v_enableArtifactCache_x3f_5470_ = lean_ctor_get(v_lakeEnv_5469_, 6);
if (!lean_is_scalar(v_enableArtifactCache_x3f_5470_))
{
lean_object* v_val_5477_; uint8_t v___x_5478_; 
v_val_5477_ = lean_ctor_get(v_enableArtifactCache_x3f_5470_, 0);
v___x_5478_ = lean_unbox(v_val_5477_);
v___y_5454_ = v___x_5460_;
v_a_5455_ = v___x_5478_;
v_a_5456_ = v_a_5463_;
goto v___jp_5453_;
}
else
{
lean_object* v_packages_5471_; lean_object* v___x_5472_; lean_object* v_config_5473_; lean_object* v_enableArtifactCache_x3f_5474_; 
v_packages_5471_ = lean_ctor_get(v_toContext_5468_, 4);
v___x_5472_ = lean_array_fget_borrowed(v_packages_5471_, v___x_5465_);
v_config_5473_ = lean_ctor_get(v___x_5472_, 6);
v_enableArtifactCache_x3f_5474_ = lean_ctor_get(v_config_5473_, 25);
if (!lean_is_scalar(v_enableArtifactCache_x3f_5474_))
{
lean_object* v_val_5475_; uint8_t v___x_5476_; 
v_val_5475_ = lean_ctor_get(v_enableArtifactCache_x3f_5474_, 0);
v___x_5476_ = lean_unbox(v_val_5475_);
v___y_5454_ = v___x_5460_;
v_a_5455_ = v___x_5476_;
v_a_5456_ = v_a_5463_;
goto v___jp_5453_;
}
else
{
v___y_5436_ = v___x_5460_;
v_a_5437_ = v_a_5463_;
goto v___jp_5435_;
}
}
}
}
}
else
{
lean_object* v_a_5481_; lean_object* v_a_5482_; lean_object* v___x_5484_; uint8_t v_isShared_5485_; uint8_t v_isSharedCheck_5489_; 
lean_dec_ref(v___f_5344_);
lean_dec(v_a_5321_);
lean_dec_ref(v___x_5289_);
lean_del_object(v___x_5285_);
lean_dec_ref(v_trace_5282_);
lean_dec_ref(v_a_5271_);
lean_dec_ref(v_ext_5267_);
lean_dec_ref(v_build_5265_);
lean_dec_ref(v_file_5264_);
v_a_5481_ = lean_ctor_get(v___x_5461_, 0);
v_a_5482_ = lean_ctor_get(v___x_5461_, 1);
v_isSharedCheck_5489_ = !lean_is_exclusive(v___x_5461_);
if (v_isSharedCheck_5489_ == 0)
{
v___x_5484_ = v___x_5461_;
v_isShared_5485_ = v_isSharedCheck_5489_;
goto v_resetjp_5483_;
}
else
{
lean_inc(v_a_5482_);
lean_inc(v_a_5481_);
lean_dec(v___x_5461_);
v___x_5484_ = lean_box(0);
v_isShared_5485_ = v_isSharedCheck_5489_;
goto v_resetjp_5483_;
}
v_resetjp_5483_:
{
lean_object* v___x_5487_; 
if (v_isShared_5485_ == 0)
{
v___x_5487_ = v___x_5484_;
goto v_reusejp_5486_;
}
else
{
lean_object* v_reuseFailAlloc_5488_; 
v_reuseFailAlloc_5488_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5488_, 0, v_a_5481_);
lean_ctor_set(v_reuseFailAlloc_5488_, 1, v_a_5482_);
v___x_5487_ = v_reuseFailAlloc_5488_;
goto v_reusejp_5486_;
}
v_reusejp_5486_:
{
return v___x_5487_;
}
}
}
}
v___jp_5490_:
{
if (v_a_5491_ == 0)
{
v_a_5459_ = v_a_5492_;
goto v___jp_5458_;
}
else
{
if (!lean_is_scalar(v_restoreAllArtifacts_x3f_5343_))
{
lean_object* v_val_5506_; uint8_t v___x_5507_; 
v_val_5506_ = lean_ctor_get(v_restoreAllArtifacts_x3f_5343_, 0);
v___x_5507_ = lean_unbox(v_val_5506_);
v___y_5431_ = v_a_5491_;
v___y_5432_ = v_a_5491_;
v_a_5433_ = v___x_5507_;
v_a_5434_ = v_a_5492_;
goto v___jp_5430_;
}
else
{
lean_object* v_toContext_5493_; lean_object* v_lakeEnv_5494_; lean_object* v_restoreAllArtifacts_x3f_5495_; 
v_toContext_5493_ = lean_ctor_get(v_a_5275_, 1);
v_lakeEnv_5494_ = lean_ctor_get(v_toContext_5493_, 0);
v_restoreAllArtifacts_x3f_5495_ = lean_ctor_get(v_lakeEnv_5494_, 7);
if (!lean_is_scalar(v_restoreAllArtifacts_x3f_5495_))
{
lean_object* v_val_5504_; uint8_t v___x_5505_; 
v_val_5504_ = lean_ctor_get(v_restoreAllArtifacts_x3f_5495_, 0);
v___x_5505_ = lean_unbox(v_val_5504_);
v___y_5431_ = v_a_5491_;
v___y_5432_ = v_a_5491_;
v_a_5433_ = v___x_5505_;
v_a_5434_ = v_a_5492_;
goto v___jp_5430_;
}
else
{
lean_object* v_packages_5496_; lean_object* v___x_5497_; lean_object* v___x_5498_; lean_object* v_config_5499_; lean_object* v_restoreAllArtifacts_x3f_5500_; 
v_packages_5496_ = lean_ctor_get(v_toContext_5493_, 4);
v___x_5497_ = lean_unsigned_to_nat(0u);
v___x_5498_ = lean_array_fget_borrowed(v_packages_5496_, v___x_5497_);
v_config_5499_ = lean_ctor_get(v___x_5498_, 6);
v_restoreAllArtifacts_x3f_5500_ = lean_ctor_get(v_config_5499_, 26);
if (!lean_is_scalar(v_restoreAllArtifacts_x3f_5500_))
{
lean_object* v_val_5502_; uint8_t v___x_5503_; 
v_val_5502_ = lean_ctor_get(v_restoreAllArtifacts_x3f_5500_, 0);
v___x_5503_ = lean_unbox(v_val_5502_);
v___y_5431_ = v_a_5491_;
v___y_5432_ = v_a_5491_;
v_a_5433_ = v___x_5503_;
v_a_5434_ = v_a_5492_;
goto v___jp_5430_;
}
else
{
uint8_t v___x_5501_; 
v___x_5501_ = 0;
v___y_5431_ = v_a_5491_;
v___y_5432_ = v_a_5491_;
v_a_5433_ = v___x_5501_;
v_a_5434_ = v_a_5492_;
goto v___jp_5430_;
}
}
}
}
}
}
else
{
lean_object* v_a_5523_; lean_object* v_a_5524_; lean_object* v_mtime_5525_; lean_object* v___x_5526_; lean_object* v___x_5527_; 
lean_del_object(v___x_5285_);
v_a_5523_ = lean_ctor_get(v___x_5320_, 0);
lean_inc(v_a_5523_);
v_a_5524_ = lean_ctor_get(v___x_5320_, 1);
lean_inc(v_a_5524_);
lean_dec_ref_known(v___x_5320_, 2);
v_mtime_5525_ = lean_ctor_get(v_trace_5282_, 2);
lean_inc_ref(v_trace_5282_);
v___x_5526_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_5526_, 0, v_a_5524_);
lean_ctor_set(v___x_5526_, 1, v_trace_5282_);
lean_ctor_set(v___x_5526_, 2, v_buildTime_5283_);
lean_ctor_set_uint8(v___x_5526_, sizeof(void*)*3, v_action_5279_);
lean_ctor_set_uint8(v___x_5526_, sizeof(void*)*3 + 1, v_wantsRebuild_5280_);
lean_ctor_set_uint8(v___x_5526_, sizeof(void*)*3 + 2, v_canceled_5281_);
v___x_5527_ = l_Lake_SavedTrace_replayIfUpToDate_x27___at___00Lake_buildFileUnlessUpToDate_x27_spec__0(v_a_5271_, v_file_5264_, v_trace_5282_, v_a_5523_, v_mtime_5525_, v_a_5272_, v_a_5273_, v_a_5274_, v_a_5275_, v___x_5526_);
if (lean_ptr_tag(v___x_5527_) == 0)
{
lean_object* v_a_5528_; lean_object* v_a_5529_; lean_object* v___x_5530_; lean_object* v___x_5531_; uint8_t v___x_5532_; 
v_a_5528_ = lean_ctor_get(v___x_5527_, 0);
lean_inc(v_a_5528_);
v_a_5529_ = lean_ctor_get(v___x_5527_, 1);
lean_inc(v_a_5529_);
lean_dec_ref_known(v___x_5527_, 2);
v___x_5530_ = lean_obj_tag_nat(v_a_5528_);
lean_dec(v_a_5528_);
v___x_5531_ = lean_unsigned_to_nat(0u);
v___x_5532_ = lean_nat_dec_eq(v___x_5530_, v___x_5531_);
if (v___x_5532_ == 0)
{
lean_object* v___x_5533_; 
lean_dec_ref(v_trace_5282_);
lean_dec_ref(v_a_5271_);
lean_dec_ref(v_build_5265_);
v___x_5533_ = l_Lake_computeArtifact___redArg(v_file_5264_, v_ext_5267_, v_text_5266_, v_a_5275_, v_a_5529_);
if (lean_ptr_tag(v___x_5533_) == 0)
{
lean_object* v_a_5534_; lean_object* v_a_5535_; 
v_a_5534_ = lean_ctor_get(v___x_5533_, 0);
lean_inc(v_a_5534_);
v_a_5535_ = lean_ctor_get(v___x_5533_, 1);
lean_inc(v_a_5535_);
lean_dec_ref_known(v___x_5533_, 2);
v_art_5291_ = v_a_5534_;
v___y_5292_ = v_a_5535_;
goto v___jp_5290_;
}
else
{
lean_dec_ref(v___x_5289_);
return v___x_5533_;
}
}
else
{
lean_object* v___x_5536_; 
lean_inc_ref(v___x_5289_);
v___x_5536_ = l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_doBuild(v_file_5264_, v_build_5265_, v_text_5266_, v_ext_5267_, v_trace_5282_, v___x_5289_, v_a_5271_, v_a_5272_, v_a_5273_, v_a_5274_, v_a_5275_, v_a_5529_);
if (lean_ptr_tag(v___x_5536_) == 0)
{
lean_object* v_a_5537_; lean_object* v_a_5538_; 
v_a_5537_ = lean_ctor_get(v___x_5536_, 0);
lean_inc(v_a_5537_);
v_a_5538_ = lean_ctor_get(v___x_5536_, 1);
lean_inc(v_a_5538_);
lean_dec_ref_known(v___x_5536_, 2);
v_art_5291_ = v_a_5537_;
v___y_5292_ = v_a_5538_;
goto v___jp_5290_;
}
else
{
lean_dec_ref(v___x_5289_);
return v___x_5536_;
}
}
}
else
{
lean_object* v_a_5539_; lean_object* v_a_5540_; lean_object* v___x_5542_; uint8_t v_isShared_5543_; uint8_t v_isSharedCheck_5547_; 
lean_dec_ref(v___x_5289_);
lean_dec_ref(v_trace_5282_);
lean_dec_ref(v_a_5271_);
lean_dec_ref(v_ext_5267_);
lean_dec_ref(v_build_5265_);
lean_dec_ref(v_file_5264_);
v_a_5539_ = lean_ctor_get(v___x_5527_, 0);
v_a_5540_ = lean_ctor_get(v___x_5527_, 1);
v_isSharedCheck_5547_ = !lean_is_exclusive(v___x_5527_);
if (v_isSharedCheck_5547_ == 0)
{
v___x_5542_ = v___x_5527_;
v_isShared_5543_ = v_isSharedCheck_5547_;
goto v_resetjp_5541_;
}
else
{
lean_inc(v_a_5540_);
lean_inc(v_a_5539_);
lean_dec(v___x_5527_);
v___x_5542_ = lean_box(0);
v_isShared_5543_ = v_isSharedCheck_5547_;
goto v_resetjp_5541_;
}
v_resetjp_5541_:
{
lean_object* v___x_5545_; 
if (v_isShared_5543_ == 0)
{
v___x_5545_ = v___x_5542_;
goto v_reusejp_5544_;
}
else
{
lean_object* v_reuseFailAlloc_5546_; 
v_reuseFailAlloc_5546_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5546_, 0, v_a_5539_);
lean_ctor_set(v_reuseFailAlloc_5546_, 1, v_a_5540_);
v___x_5545_ = v_reuseFailAlloc_5546_;
goto v_reusejp_5544_;
}
v_reusejp_5544_:
{
return v___x_5545_;
}
}
}
}
}
else
{
lean_object* v_a_5548_; lean_object* v_a_5549_; lean_object* v___x_5551_; uint8_t v_isShared_5552_; uint8_t v_isSharedCheck_5557_; 
lean_dec_ref(v___x_5289_);
lean_del_object(v___x_5285_);
lean_dec_ref(v_a_5271_);
lean_dec_ref(v_ext_5267_);
lean_dec_ref(v_build_5265_);
lean_dec_ref(v_file_5264_);
v_a_5548_ = lean_ctor_get(v___x_5320_, 0);
v_a_5549_ = lean_ctor_get(v___x_5320_, 1);
v_isSharedCheck_5557_ = !lean_is_exclusive(v___x_5320_);
if (v_isSharedCheck_5557_ == 0)
{
v___x_5551_ = v___x_5320_;
v_isShared_5552_ = v_isSharedCheck_5557_;
goto v_resetjp_5550_;
}
else
{
lean_inc(v_a_5549_);
lean_inc(v_a_5548_);
lean_dec(v___x_5320_);
v___x_5551_ = lean_box(0);
v_isShared_5552_ = v_isSharedCheck_5557_;
goto v_resetjp_5550_;
}
v_resetjp_5550_:
{
lean_object* v___x_5553_; lean_object* v___x_5555_; 
v___x_5553_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_5553_, 0, v_a_5549_);
lean_ctor_set(v___x_5553_, 1, v_trace_5282_);
lean_ctor_set(v___x_5553_, 2, v_buildTime_5283_);
lean_ctor_set_uint8(v___x_5553_, sizeof(void*)*3, v_action_5279_);
lean_ctor_set_uint8(v___x_5553_, sizeof(void*)*3 + 1, v_wantsRebuild_5280_);
lean_ctor_set_uint8(v___x_5553_, sizeof(void*)*3 + 2, v_canceled_5281_);
if (v_isShared_5552_ == 0)
{
lean_ctor_set(v___x_5551_, 1, v___x_5553_);
v___x_5555_ = v___x_5551_;
goto v_reusejp_5554_;
}
else
{
lean_object* v_reuseFailAlloc_5556_; 
v_reuseFailAlloc_5556_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5556_, 0, v_a_5548_);
lean_ctor_set(v_reuseFailAlloc_5556_, 1, v___x_5553_);
v___x_5555_ = v_reuseFailAlloc_5556_;
goto v_reusejp_5554_;
}
v_reusejp_5554_:
{
return v___x_5555_;
}
}
}
v___jp_5290_:
{
lean_object* v_log_5293_; uint8_t v_action_5294_; uint8_t v_wantsRebuild_5295_; uint8_t v_canceled_5296_; lean_object* v_buildTime_5297_; lean_object* v___x_5299_; uint8_t v_isShared_5300_; uint8_t v_isSharedCheck_5306_; 
v_log_5293_ = lean_ctor_get(v___y_5292_, 0);
v_action_5294_ = lean_ctor_get_uint8(v___y_5292_, sizeof(void*)*3);
v_wantsRebuild_5295_ = lean_ctor_get_uint8(v___y_5292_, sizeof(void*)*3 + 1);
v_canceled_5296_ = lean_ctor_get_uint8(v___y_5292_, sizeof(void*)*3 + 2);
v_buildTime_5297_ = lean_ctor_get(v___y_5292_, 2);
v_isSharedCheck_5306_ = !lean_is_exclusive(v___y_5292_);
if (v_isSharedCheck_5306_ == 0)
{
lean_object* v_unused_5307_; 
v_unused_5307_ = lean_ctor_get(v___y_5292_, 1);
lean_dec(v_unused_5307_);
v___x_5299_ = v___y_5292_;
v_isShared_5300_ = v_isSharedCheck_5306_;
goto v_resetjp_5298_;
}
else
{
lean_inc(v_buildTime_5297_);
lean_inc(v_log_5293_);
lean_dec(v___y_5292_);
v___x_5299_ = lean_box(0);
v_isShared_5300_ = v_isSharedCheck_5306_;
goto v_resetjp_5298_;
}
v_resetjp_5298_:
{
lean_object* v___x_5301_; lean_object* v___x_5303_; 
v___x_5301_ = l_Lake_Artifact_trace(v_art_5291_);
if (v_isShared_5300_ == 0)
{
lean_ctor_set(v___x_5299_, 1, v___x_5301_);
v___x_5303_ = v___x_5299_;
goto v_reusejp_5302_;
}
else
{
lean_object* v_reuseFailAlloc_5305_; 
v_reuseFailAlloc_5305_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_5305_, 0, v_log_5293_);
lean_ctor_set(v_reuseFailAlloc_5305_, 1, v___x_5301_);
lean_ctor_set(v_reuseFailAlloc_5305_, 2, v_buildTime_5297_);
lean_ctor_set_uint8(v_reuseFailAlloc_5305_, sizeof(void*)*3, v_action_5294_);
lean_ctor_set_uint8(v_reuseFailAlloc_5305_, sizeof(void*)*3 + 1, v_wantsRebuild_5295_);
lean_ctor_set_uint8(v_reuseFailAlloc_5305_, sizeof(void*)*3 + 2, v_canceled_5296_);
v___x_5303_ = v_reuseFailAlloc_5305_;
goto v_reusejp_5302_;
}
v_reusejp_5302_:
{
lean_object* v___x_5304_; 
v___x_5304_ = l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime___redArg(v_art_5291_, v___x_5289_, v___x_5303_);
lean_dec_ref(v___x_5289_);
return v___x_5304_;
}
}
}
v___jp_5308_:
{
lean_object* v___x_5315_; lean_object* v___x_5317_; 
v___x_5315_ = l_Lake_Artifact_trace(v___y_5309_);
if (v_isShared_5286_ == 0)
{
lean_ctor_set(v___x_5285_, 2, v_buildTime_5314_);
lean_ctor_set(v___x_5285_, 1, v___x_5315_);
lean_ctor_set(v___x_5285_, 0, v_log_5310_);
v___x_5317_ = v___x_5285_;
goto v_reusejp_5316_;
}
else
{
lean_object* v_reuseFailAlloc_5319_; 
v_reuseFailAlloc_5319_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_5319_, 0, v_log_5310_);
lean_ctor_set(v_reuseFailAlloc_5319_, 1, v___x_5315_);
lean_ctor_set(v_reuseFailAlloc_5319_, 2, v_buildTime_5314_);
v___x_5317_ = v_reuseFailAlloc_5319_;
goto v_reusejp_5316_;
}
v_reusejp_5316_:
{
lean_object* v___x_5318_; 
lean_ctor_set_uint8(v___x_5317_, sizeof(void*)*3, v_action_5311_);
lean_ctor_set_uint8(v___x_5317_, sizeof(void*)*3 + 1, v_wantsRebuild_5312_);
lean_ctor_set_uint8(v___x_5317_, sizeof(void*)*3 + 2, v_canceled_5313_);
v___x_5318_ = l___private_Lake_Build_Common_0__Lake_buildArtifactUnlessUpToDate_setMTime___redArg(v___y_5309_, v___x_5289_, v___x_5317_);
lean_dec_ref(v___x_5289_);
return v___x_5318_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildArtifactUnlessUpToDate___boxed(lean_object* v_file_5559_, lean_object* v_build_5560_, lean_object* v_text_5561_, lean_object* v_ext_5562_, lean_object* v_restore_5563_, lean_object* v_exe_5564_, lean_object* v_platformIndependent_5565_, lean_object* v_a_5566_, lean_object* v_a_5567_, lean_object* v_a_5568_, lean_object* v_a_5569_, lean_object* v_a_5570_, lean_object* v_a_5571_, lean_object* v_a_5572_){
_start:
{
uint8_t v_text_boxed_5573_; uint8_t v_restore_boxed_5574_; uint8_t v_exe_boxed_5575_; uint8_t v_platformIndependent_boxed_5576_; lean_object* v_res_5577_; 
v_text_boxed_5573_ = lean_unbox(v_text_5561_);
v_restore_boxed_5574_ = lean_unbox(v_restore_5563_);
v_exe_boxed_5575_ = lean_unbox(v_exe_5564_);
v_platformIndependent_boxed_5576_ = lean_unbox(v_platformIndependent_5565_);
v_res_5577_ = l_Lake_buildArtifactUnlessUpToDate(v_file_5559_, v_build_5560_, v_text_boxed_5573_, v_ext_5562_, v_restore_boxed_5574_, v_exe_boxed_5575_, v_platformIndependent_boxed_5576_, v_a_5566_, v_a_5567_, v_a_5568_, v_a_5569_, v_a_5570_, v_a_5571_);
lean_dec_ref(v_a_5570_);
lean_dec_ref(v_a_5569_);
lean_dec(v_a_5568_);
lean_dec(v_a_5567_);
return v_res_5577_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildFileAfterDep___redArg___lam__0(lean_object* v_extraDepTrace_5579_, lean_object* v_build_5580_, lean_object* v_file_5581_, uint8_t v_text_5582_, lean_object* v_depInfo_5583_, lean_object* v___y_5584_, lean_object* v___y_5585_, lean_object* v___y_5586_, lean_object* v___y_5587_, lean_object* v___y_5588_, lean_object* v___y_5589_){
_start:
{
lean_object* v___x_5591_; 
lean_inc_ref(v___y_5588_);
lean_inc_ref(v___y_5587_);
lean_inc(v___y_5586_);
lean_inc(v___y_5585_);
lean_inc_ref(v___y_5584_);
v___x_5591_ = lean_apply_7(v_extraDepTrace_5579_, v___y_5584_, v___y_5585_, v___y_5586_, v___y_5587_, v___y_5588_, v___y_5589_, lean_box(0));
if (lean_ptr_tag(v___x_5591_) == 0)
{
lean_object* v_a_5592_; lean_object* v_a_5593_; lean_object* v_log_5594_; uint8_t v_action_5595_; uint8_t v_wantsRebuild_5596_; uint8_t v_canceled_5597_; lean_object* v_trace_5598_; lean_object* v_buildTime_5599_; lean_object* v___x_5601_; uint8_t v_isShared_5602_; uint8_t v_isSharedCheck_5630_; 
v_a_5592_ = lean_ctor_get(v___x_5591_, 1);
lean_inc(v_a_5592_);
v_a_5593_ = lean_ctor_get(v___x_5591_, 0);
lean_inc(v_a_5593_);
lean_dec_ref_known(v___x_5591_, 2);
v_log_5594_ = lean_ctor_get(v_a_5592_, 0);
v_action_5595_ = lean_ctor_get_uint8(v_a_5592_, sizeof(void*)*3);
v_wantsRebuild_5596_ = lean_ctor_get_uint8(v_a_5592_, sizeof(void*)*3 + 1);
v_canceled_5597_ = lean_ctor_get_uint8(v_a_5592_, sizeof(void*)*3 + 2);
v_trace_5598_ = lean_ctor_get(v_a_5592_, 1);
v_buildTime_5599_ = lean_ctor_get(v_a_5592_, 2);
v_isSharedCheck_5630_ = !lean_is_exclusive(v_a_5592_);
if (v_isSharedCheck_5630_ == 0)
{
v___x_5601_ = v_a_5592_;
v_isShared_5602_ = v_isSharedCheck_5630_;
goto v_resetjp_5600_;
}
else
{
lean_inc(v_buildTime_5599_);
lean_inc(v_trace_5598_);
lean_inc(v_log_5594_);
lean_dec(v_a_5592_);
v___x_5601_ = lean_box(0);
v_isShared_5602_ = v_isSharedCheck_5630_;
goto v_resetjp_5600_;
}
v_resetjp_5600_:
{
lean_object* v___x_5603_; lean_object* v___x_5605_; 
v___x_5603_ = l_Lake_BuildTrace_mix(v_trace_5598_, v_a_5593_);
if (v_isShared_5602_ == 0)
{
lean_ctor_set(v___x_5601_, 1, v___x_5603_);
v___x_5605_ = v___x_5601_;
goto v_reusejp_5604_;
}
else
{
lean_object* v_reuseFailAlloc_5629_; 
v_reuseFailAlloc_5629_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_5629_, 0, v_log_5594_);
lean_ctor_set(v_reuseFailAlloc_5629_, 1, v___x_5603_);
lean_ctor_set(v_reuseFailAlloc_5629_, 2, v_buildTime_5599_);
lean_ctor_set_uint8(v_reuseFailAlloc_5629_, sizeof(void*)*3, v_action_5595_);
lean_ctor_set_uint8(v_reuseFailAlloc_5629_, sizeof(void*)*3 + 1, v_wantsRebuild_5596_);
lean_ctor_set_uint8(v_reuseFailAlloc_5629_, sizeof(void*)*3 + 2, v_canceled_5597_);
v___x_5605_ = v_reuseFailAlloc_5629_;
goto v_reusejp_5604_;
}
v_reusejp_5604_:
{
lean_object* v___x_5606_; lean_object* v___x_5607_; uint8_t v___x_5608_; lean_object* v___x_5609_; 
v___x_5606_ = lean_apply_1(v_build_5580_, v_depInfo_5583_);
v___x_5607_ = ((lean_object*)(l_Lake_buildFileAfterDep___redArg___lam__0___closed__0));
v___x_5608_ = 0;
v___x_5609_ = l_Lake_buildArtifactUnlessUpToDate(v_file_5581_, v___x_5606_, v_text_5582_, v___x_5607_, v___x_5608_, v___x_5608_, v___x_5608_, v___y_5584_, v___y_5585_, v___y_5586_, v___y_5587_, v___y_5588_, v___x_5605_);
if (lean_ptr_tag(v___x_5609_) == 0)
{
lean_object* v_a_5610_; lean_object* v_a_5611_; lean_object* v___x_5613_; uint8_t v_isShared_5614_; uint8_t v_isSharedCheck_5619_; 
v_a_5610_ = lean_ctor_get(v___x_5609_, 0);
v_a_5611_ = lean_ctor_get(v___x_5609_, 1);
v_isSharedCheck_5619_ = !lean_is_exclusive(v___x_5609_);
if (v_isSharedCheck_5619_ == 0)
{
v___x_5613_ = v___x_5609_;
v_isShared_5614_ = v_isSharedCheck_5619_;
goto v_resetjp_5612_;
}
else
{
lean_inc(v_a_5611_);
lean_inc(v_a_5610_);
lean_dec(v___x_5609_);
v___x_5613_ = lean_box(0);
v_isShared_5614_ = v_isSharedCheck_5619_;
goto v_resetjp_5612_;
}
v_resetjp_5612_:
{
lean_object* v_path_5615_; lean_object* v___x_5617_; 
v_path_5615_ = lean_ctor_get(v_a_5610_, 1);
lean_inc_ref(v_path_5615_);
lean_dec(v_a_5610_);
if (v_isShared_5614_ == 0)
{
lean_ctor_set(v___x_5613_, 0, v_path_5615_);
v___x_5617_ = v___x_5613_;
goto v_reusejp_5616_;
}
else
{
lean_object* v_reuseFailAlloc_5618_; 
v_reuseFailAlloc_5618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5618_, 0, v_path_5615_);
lean_ctor_set(v_reuseFailAlloc_5618_, 1, v_a_5611_);
v___x_5617_ = v_reuseFailAlloc_5618_;
goto v_reusejp_5616_;
}
v_reusejp_5616_:
{
return v___x_5617_;
}
}
}
else
{
lean_object* v_a_5620_; lean_object* v_a_5621_; lean_object* v___x_5623_; uint8_t v_isShared_5624_; uint8_t v_isSharedCheck_5628_; 
v_a_5620_ = lean_ctor_get(v___x_5609_, 0);
v_a_5621_ = lean_ctor_get(v___x_5609_, 1);
v_isSharedCheck_5628_ = !lean_is_exclusive(v___x_5609_);
if (v_isSharedCheck_5628_ == 0)
{
v___x_5623_ = v___x_5609_;
v_isShared_5624_ = v_isSharedCheck_5628_;
goto v_resetjp_5622_;
}
else
{
lean_inc(v_a_5621_);
lean_inc(v_a_5620_);
lean_dec(v___x_5609_);
v___x_5623_ = lean_box(0);
v_isShared_5624_ = v_isSharedCheck_5628_;
goto v_resetjp_5622_;
}
v_resetjp_5622_:
{
lean_object* v___x_5626_; 
if (v_isShared_5624_ == 0)
{
v___x_5626_ = v___x_5623_;
goto v_reusejp_5625_;
}
else
{
lean_object* v_reuseFailAlloc_5627_; 
v_reuseFailAlloc_5627_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5627_, 0, v_a_5620_);
lean_ctor_set(v_reuseFailAlloc_5627_, 1, v_a_5621_);
v___x_5626_ = v_reuseFailAlloc_5627_;
goto v_reusejp_5625_;
}
v_reusejp_5625_:
{
return v___x_5626_;
}
}
}
}
}
}
else
{
lean_object* v_a_5631_; lean_object* v_a_5632_; lean_object* v___x_5634_; uint8_t v_isShared_5635_; uint8_t v_isSharedCheck_5639_; 
lean_dec_ref(v___y_5584_);
lean_dec(v_depInfo_5583_);
lean_dec_ref(v_file_5581_);
lean_dec_ref(v_build_5580_);
v_a_5631_ = lean_ctor_get(v___x_5591_, 0);
v_a_5632_ = lean_ctor_get(v___x_5591_, 1);
v_isSharedCheck_5639_ = !lean_is_exclusive(v___x_5591_);
if (v_isSharedCheck_5639_ == 0)
{
v___x_5634_ = v___x_5591_;
v_isShared_5635_ = v_isSharedCheck_5639_;
goto v_resetjp_5633_;
}
else
{
lean_inc(v_a_5632_);
lean_inc(v_a_5631_);
lean_dec(v___x_5591_);
v___x_5634_ = lean_box(0);
v_isShared_5635_ = v_isSharedCheck_5639_;
goto v_resetjp_5633_;
}
v_resetjp_5633_:
{
lean_object* v___x_5637_; 
if (v_isShared_5635_ == 0)
{
v___x_5637_ = v___x_5634_;
goto v_reusejp_5636_;
}
else
{
lean_object* v_reuseFailAlloc_5638_; 
v_reuseFailAlloc_5638_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5638_, 0, v_a_5631_);
lean_ctor_set(v_reuseFailAlloc_5638_, 1, v_a_5632_);
v___x_5637_ = v_reuseFailAlloc_5638_;
goto v_reusejp_5636_;
}
v_reusejp_5636_:
{
return v___x_5637_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildFileAfterDep___redArg___lam__0___boxed(lean_object* v_extraDepTrace_5640_, lean_object* v_build_5641_, lean_object* v_file_5642_, lean_object* v_text_5643_, lean_object* v_depInfo_5644_, lean_object* v___y_5645_, lean_object* v___y_5646_, lean_object* v___y_5647_, lean_object* v___y_5648_, lean_object* v___y_5649_, lean_object* v___y_5650_, lean_object* v___y_5651_){
_start:
{
uint8_t v_text_boxed_5652_; lean_object* v_res_5653_; 
v_text_boxed_5652_ = lean_unbox(v_text_5643_);
v_res_5653_ = l_Lake_buildFileAfterDep___redArg___lam__0(v_extraDepTrace_5640_, v_build_5641_, v_file_5642_, v_text_boxed_5652_, v_depInfo_5644_, v___y_5645_, v___y_5646_, v___y_5647_, v___y_5648_, v___y_5649_, v___y_5650_);
lean_dec_ref(v___y_5649_);
lean_dec_ref(v___y_5648_);
lean_dec(v___y_5647_);
lean_dec(v___y_5646_);
return v_res_5653_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildFileAfterDep___redArg(lean_object* v_file_5654_, lean_object* v_dep_5655_, lean_object* v_build_5656_, lean_object* v_extraDepTrace_5657_, uint8_t v_text_5658_, lean_object* v_a_5659_, lean_object* v_a_5660_, lean_object* v_a_5661_, lean_object* v_a_5662_, lean_object* v_a_5663_, lean_object* v_a_5664_){
_start:
{
lean_object* v___x_5666_; lean_object* v___f_5667_; lean_object* v___x_5668_; lean_object* v___x_5669_; uint8_t v___x_5670_; lean_object* v___x_5671_; 
v___x_5666_ = lean_box(v_text_5658_);
v___f_5667_ = lean_alloc_closure((void*)(l_Lake_buildFileAfterDep___redArg___lam__0___boxed), 12, 4);
lean_closure_set(v___f_5667_, 0, v_extraDepTrace_5657_);
lean_closure_set(v___f_5667_, 1, v_build_5656_);
lean_closure_set(v___f_5667_, 2, v_file_5654_);
lean_closure_set(v___f_5667_, 3, v___x_5666_);
v___x_5668_ = l_Lake_instDataKindFilePath;
v___x_5669_ = lean_unsigned_to_nat(0u);
v___x_5670_ = 0;
v___x_5671_ = l_Lake_Job_mapM___redArg(v___x_5668_, v_dep_5655_, v___f_5667_, v___x_5669_, v___x_5670_, v_a_5659_, v_a_5660_, v_a_5661_, v_a_5662_, v_a_5663_, v_a_5664_);
return v___x_5671_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildFileAfterDep___redArg___boxed(lean_object* v_file_5672_, lean_object* v_dep_5673_, lean_object* v_build_5674_, lean_object* v_extraDepTrace_5675_, lean_object* v_text_5676_, lean_object* v_a_5677_, lean_object* v_a_5678_, lean_object* v_a_5679_, lean_object* v_a_5680_, lean_object* v_a_5681_, lean_object* v_a_5682_, lean_object* v_a_5683_){
_start:
{
uint8_t v_text_boxed_5684_; lean_object* v_res_5685_; 
v_text_boxed_5684_ = lean_unbox(v_text_5676_);
v_res_5685_ = l_Lake_buildFileAfterDep___redArg(v_file_5672_, v_dep_5673_, v_build_5674_, v_extraDepTrace_5675_, v_text_boxed_5684_, v_a_5677_, v_a_5678_, v_a_5679_, v_a_5680_, v_a_5681_, v_a_5682_);
lean_dec_ref(v_a_5682_);
lean_dec_ref(v_a_5681_);
lean_dec_ref(v_a_5680_);
lean_dec(v_a_5679_);
lean_dec(v_a_5678_);
return v_res_5685_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildFileAfterDep(lean_object* v_00_u03b1_5686_, lean_object* v_file_5687_, lean_object* v_dep_5688_, lean_object* v_build_5689_, lean_object* v_extraDepTrace_5690_, uint8_t v_text_5691_, lean_object* v_a_5692_, lean_object* v_a_5693_, lean_object* v_a_5694_, lean_object* v_a_5695_, lean_object* v_a_5696_, lean_object* v_a_5697_){
_start:
{
lean_object* v___x_5699_; lean_object* v___f_5700_; lean_object* v___x_5701_; lean_object* v___x_5702_; uint8_t v___x_5703_; lean_object* v___x_5704_; 
v___x_5699_ = lean_box(v_text_5691_);
v___f_5700_ = lean_alloc_closure((void*)(l_Lake_buildFileAfterDep___redArg___lam__0___boxed), 12, 4);
lean_closure_set(v___f_5700_, 0, v_extraDepTrace_5690_);
lean_closure_set(v___f_5700_, 1, v_build_5689_);
lean_closure_set(v___f_5700_, 2, v_file_5687_);
lean_closure_set(v___f_5700_, 3, v___x_5699_);
v___x_5701_ = l_Lake_instDataKindFilePath;
v___x_5702_ = lean_unsigned_to_nat(0u);
v___x_5703_ = 0;
v___x_5704_ = l_Lake_Job_mapM___redArg(v___x_5701_, v_dep_5688_, v___f_5700_, v___x_5702_, v___x_5703_, v_a_5692_, v_a_5693_, v_a_5694_, v_a_5695_, v_a_5696_, v_a_5697_);
return v___x_5704_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildFileAfterDep___boxed(lean_object* v_00_u03b1_5705_, lean_object* v_file_5706_, lean_object* v_dep_5707_, lean_object* v_build_5708_, lean_object* v_extraDepTrace_5709_, lean_object* v_text_5710_, lean_object* v_a_5711_, lean_object* v_a_5712_, lean_object* v_a_5713_, lean_object* v_a_5714_, lean_object* v_a_5715_, lean_object* v_a_5716_, lean_object* v_a_5717_){
_start:
{
uint8_t v_text_boxed_5718_; lean_object* v_res_5719_; 
v_text_boxed_5718_ = lean_unbox(v_text_5710_);
v_res_5719_ = l_Lake_buildFileAfterDep(v_00_u03b1_5705_, v_file_5706_, v_dep_5707_, v_build_5708_, v_extraDepTrace_5709_, v_text_boxed_5718_, v_a_5711_, v_a_5712_, v_a_5713_, v_a_5714_, v_a_5715_, v_a_5716_);
lean_dec_ref(v_a_5716_);
lean_dec_ref(v_a_5715_);
lean_dec_ref(v_a_5714_);
lean_dec(v_a_5713_);
lean_dec(v_a_5712_);
return v_res_5719_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_BuildTrace_compute___at___00Lake_inputBinFile_spec__0(lean_object* v_info_5720_){
_start:
{
lean_object* v___y_5722_; uint8_t v___y_5723_; 
{
struct lean_results_1 _res = l_Lake_computeBinFileHash(v_info_5720_);
v___y_5722_ = _res.v0;
v___y_5723_ = _res.v1;
}
if (v___y_5723_ == 0)
{
lean_object* v___x_5724_; 
v___x_5724_ = lean_io_metadata(v_info_5720_);
if (lean_ptr_tag(v___x_5724_) == 0)
{
lean_object* v_a_5725_; lean_object* v_modified_5726_; lean_object* v___x_5727_; lean_object* v___x_5728_; uint64_t v___x_5729_; uint8_t v_tag_5730_; 
v_a_5725_ = lean_ctor_get(v___x_5724_, 0);
lean_inc(v_a_5725_);
lean_dec_ref_known(v___x_5724_, 1);
v_modified_5726_ = lean_ctor_get(v_a_5725_, 1);
lean_inc_ref(v_modified_5726_);
lean_dec(v_a_5725_);
v___x_5727_ = lean_box(0);
v___x_5728_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_5728_, 0, v_info_5720_);
lean_ctor_set(v___x_5728_, 1, v___x_5727_);
lean_ctor_set(v___x_5728_, 2, v_modified_5726_);
v___x_5729_ = lean_unbox_uint64(v___y_5722_);
lean_dec(v___y_5722_);
lean_ctor_set_uint64(v___x_5728_, sizeof(void*)*3, v___x_5729_);
v_tag_5730_ = 0;
struct lean_results_1 _res = {v___x_5728_, v_tag_5730_};
return _res;
}
else
{
lean_object* v_a_5731_; uint8_t v_tag_5732_; 
lean_dec(v___y_5722_);
lean_dec_ref(v_info_5720_);
v_a_5731_ = lean_ctor_get(v___x_5724_, 0);
lean_inc(v_a_5731_);
lean_dec_ref_known(v___x_5724_, 1);
v_tag_5732_ = 1;
struct lean_results_1 _res = {v_a_5731_, v_tag_5732_};
return _res;
}
}
else
{
uint8_t v_tag_5733_; 
lean_dec_ref(v_info_5720_);
v_tag_5733_ = 1;
struct lean_results_1 _res = {v___y_5722_, v_tag_5733_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_compute___at___00Lake_inputBinFile_spec__0___boxed(lean_object* v_info_5734_, lean_object* v_a_5735_){
_start:
{
lean_object* v_res_5736_; 
{
struct lean_results_1 _res = l_Lake_BuildTrace_compute___at___00Lake_inputBinFile_spec__0(v_info_5734_);
v_res_5736_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5736_, 0, _res.v0);
}
return v_res_5736_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputBinFile___redArg___lam__0(lean_object* v_path_5737_, lean_object* v___y_5738_, lean_object* v___y_5739_, lean_object* v___y_5740_, lean_object* v___y_5741_, lean_object* v___y_5742_, lean_object* v___y_5743_){
_start:
{
lean_object* v_log_5745_; uint8_t v_action_5746_; uint8_t v_wantsRebuild_5747_; uint8_t v_canceled_5748_; lean_object* v_trace_5749_; lean_object* v_buildTime_5750_; lean_object* v___x_5752_; uint8_t v_isShared_5753_; uint8_t v_isSharedCheck_5769_; 
v_log_5745_ = lean_ctor_get(v___y_5743_, 0);
v_action_5746_ = lean_ctor_get_uint8(v___y_5743_, sizeof(void*)*3);
v_wantsRebuild_5747_ = lean_ctor_get_uint8(v___y_5743_, sizeof(void*)*3 + 1);
v_canceled_5748_ = lean_ctor_get_uint8(v___y_5743_, sizeof(void*)*3 + 2);
v_trace_5749_ = lean_ctor_get(v___y_5743_, 1);
v_buildTime_5750_ = lean_ctor_get(v___y_5743_, 2);
v_isSharedCheck_5769_ = !lean_is_exclusive(v___y_5743_);
if (v_isSharedCheck_5769_ == 0)
{
v___x_5752_ = v___y_5743_;
v_isShared_5753_ = v_isSharedCheck_5769_;
goto v_resetjp_5751_;
}
else
{
lean_inc(v_buildTime_5750_);
lean_inc(v_trace_5749_);
lean_inc(v_log_5745_);
lean_dec(v___y_5743_);
v___x_5752_ = lean_box(0);
v_isShared_5753_ = v_isSharedCheck_5769_;
goto v_resetjp_5751_;
}
v_resetjp_5751_:
{
lean_object* v___y_5754_; uint8_t v___y_5755_; 
lean_inc_ref(v_path_5737_);
{
struct lean_results_1 _res = l_Lake_BuildTrace_compute___at___00Lake_inputBinFile_spec__0(v_path_5737_);
v___y_5754_ = _res.v0;
v___y_5755_ = _res.v1;
}
if (v___y_5755_ == 0)
{
lean_object* v___x_5757_; 
lean_dec_ref(v_trace_5749_);
if (v_isShared_5753_ == 0)
{
lean_ctor_set(v___x_5752_, 1, v___y_5754_);
v___x_5757_ = v___x_5752_;
goto v_reusejp_5756_;
}
else
{
lean_object* v_reuseFailAlloc_5759_; 
v_reuseFailAlloc_5759_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_5759_, 0, v_log_5745_);
lean_ctor_set(v_reuseFailAlloc_5759_, 1, v___y_5754_);
lean_ctor_set(v_reuseFailAlloc_5759_, 2, v_buildTime_5750_);
lean_ctor_set_uint8(v_reuseFailAlloc_5759_, sizeof(void*)*3, v_action_5746_);
lean_ctor_set_uint8(v_reuseFailAlloc_5759_, sizeof(void*)*3 + 1, v_wantsRebuild_5747_);
lean_ctor_set_uint8(v_reuseFailAlloc_5759_, sizeof(void*)*3 + 2, v_canceled_5748_);
v___x_5757_ = v_reuseFailAlloc_5759_;
goto v_reusejp_5756_;
}
v_reusejp_5756_:
{
lean_object* v___x_5758_; 
v___x_5758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5758_, 0, v_path_5737_);
lean_ctor_set(v___x_5758_, 1, v___x_5757_);
return v___x_5758_;
}
}
else
{
lean_object* v___x_5760_; uint8_t v___x_5761_; lean_object* v___x_5762_; lean_object* v___x_5763_; lean_object* v___x_5764_; lean_object* v___x_5766_; 
lean_dec_ref(v_path_5737_);
v___x_5760_ = lean_io_error_to_string(v___y_5754_);
v___x_5761_ = 3;
v___x_5762_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5762_, 0, v___x_5760_);
lean_ctor_set_uint8(v___x_5762_, sizeof(void*)*1, v___x_5761_);
v___x_5763_ = lean_array_get_size(v_log_5745_);
v___x_5764_ = lean_array_push(v_log_5745_, v___x_5762_);
if (v_isShared_5753_ == 0)
{
lean_ctor_set(v___x_5752_, 0, v___x_5764_);
v___x_5766_ = v___x_5752_;
goto v_reusejp_5765_;
}
else
{
lean_object* v_reuseFailAlloc_5768_; 
v_reuseFailAlloc_5768_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_5768_, 0, v___x_5764_);
lean_ctor_set(v_reuseFailAlloc_5768_, 1, v_trace_5749_);
lean_ctor_set(v_reuseFailAlloc_5768_, 2, v_buildTime_5750_);
lean_ctor_set_uint8(v_reuseFailAlloc_5768_, sizeof(void*)*3, v_action_5746_);
lean_ctor_set_uint8(v_reuseFailAlloc_5768_, sizeof(void*)*3 + 1, v_wantsRebuild_5747_);
lean_ctor_set_uint8(v_reuseFailAlloc_5768_, sizeof(void*)*3 + 2, v_canceled_5748_);
v___x_5766_ = v_reuseFailAlloc_5768_;
goto v_reusejp_5765_;
}
v_reusejp_5765_:
{
lean_object* v___x_5767_; 
v___x_5767_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5767_, 0, v___x_5763_);
lean_ctor_set(v___x_5767_, 1, v___x_5766_);
return v___x_5767_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_inputBinFile___redArg___lam__0___boxed(lean_object* v_path_5770_, lean_object* v___y_5771_, lean_object* v___y_5772_, lean_object* v___y_5773_, lean_object* v___y_5774_, lean_object* v___y_5775_, lean_object* v___y_5776_, lean_object* v___y_5777_){
_start:
{
lean_object* v_res_5778_; 
v_res_5778_ = l_Lake_inputBinFile___redArg___lam__0(v_path_5770_, v___y_5771_, v___y_5772_, v___y_5773_, v___y_5774_, v___y_5775_, v___y_5776_);
lean_dec_ref(v___y_5775_);
lean_dec_ref(v___y_5774_);
lean_dec(v___y_5773_);
lean_dec(v___y_5772_);
lean_dec_ref(v___y_5771_);
return v_res_5778_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputBinFile___redArg(lean_object* v_path_5780_, lean_object* v_a_5781_, lean_object* v_a_5782_, lean_object* v_a_5783_, lean_object* v_a_5784_, lean_object* v_a_5785_){
_start:
{
lean_object* v___f_5787_; lean_object* v___x_5788_; lean_object* v___x_5789_; lean_object* v___x_5790_; lean_object* v___x_5791_; 
v___f_5787_ = lean_alloc_closure((void*)(l_Lake_inputBinFile___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_5787_, 0, v_path_5780_);
v___x_5788_ = l_Lake_instDataKindFilePath;
v___x_5789_ = lean_unsigned_to_nat(0u);
v___x_5790_ = ((lean_object*)(l_Lake_inputBinFile___redArg___closed__0));
v___x_5791_ = l_Lake_Job_async___redArg(v___x_5788_, v___f_5787_, v___x_5789_, v___x_5790_, v_a_5781_, v_a_5782_, v_a_5783_, v_a_5784_, v_a_5785_);
return v___x_5791_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputBinFile___redArg___boxed(lean_object* v_path_5792_, lean_object* v_a_5793_, lean_object* v_a_5794_, lean_object* v_a_5795_, lean_object* v_a_5796_, lean_object* v_a_5797_, lean_object* v_a_5798_){
_start:
{
lean_object* v_res_5799_; 
v_res_5799_ = l_Lake_inputBinFile___redArg(v_path_5792_, v_a_5793_, v_a_5794_, v_a_5795_, v_a_5796_, v_a_5797_);
lean_dec_ref(v_a_5797_);
lean_dec_ref(v_a_5796_);
lean_dec(v_a_5795_);
lean_dec(v_a_5794_);
return v_res_5799_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputBinFile(lean_object* v_path_5800_, lean_object* v_a_5801_, lean_object* v_a_5802_, lean_object* v_a_5803_, lean_object* v_a_5804_, lean_object* v_a_5805_, lean_object* v_a_5806_){
_start:
{
lean_object* v___x_5808_; 
v___x_5808_ = l_Lake_inputBinFile___redArg(v_path_5800_, v_a_5801_, v_a_5802_, v_a_5803_, v_a_5804_, v_a_5805_);
return v___x_5808_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputBinFile___boxed(lean_object* v_path_5809_, lean_object* v_a_5810_, lean_object* v_a_5811_, lean_object* v_a_5812_, lean_object* v_a_5813_, lean_object* v_a_5814_, lean_object* v_a_5815_, lean_object* v_a_5816_){
_start:
{
lean_object* v_res_5817_; 
v_res_5817_ = l_Lake_inputBinFile(v_path_5809_, v_a_5810_, v_a_5811_, v_a_5812_, v_a_5813_, v_a_5814_, v_a_5815_);
lean_dec_ref(v_a_5815_);
lean_dec_ref(v_a_5814_);
lean_dec_ref(v_a_5813_);
lean_dec(v_a_5812_);
lean_dec(v_a_5811_);
return v_res_5817_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_BuildTrace_compute___at___00Lake_inputTextFile_spec__0(lean_object* v_info_5818_){
_start:
{
lean_object* v___y_5820_; uint8_t v___y_5821_; 
{
struct lean_results_1 _res = l_Lake_computeTextFileHash(v_info_5818_);
v___y_5820_ = _res.v0;
v___y_5821_ = _res.v1;
}
if (v___y_5821_ == 0)
{
lean_object* v___x_5822_; 
v___x_5822_ = lean_io_metadata(v_info_5818_);
if (lean_ptr_tag(v___x_5822_) == 0)
{
lean_object* v_a_5823_; lean_object* v_modified_5824_; lean_object* v___x_5825_; lean_object* v___x_5826_; uint64_t v___x_5827_; uint8_t v_tag_5828_; 
v_a_5823_ = lean_ctor_get(v___x_5822_, 0);
lean_inc(v_a_5823_);
lean_dec_ref_known(v___x_5822_, 1);
v_modified_5824_ = lean_ctor_get(v_a_5823_, 1);
lean_inc_ref(v_modified_5824_);
lean_dec(v_a_5823_);
v___x_5825_ = lean_box(0);
v___x_5826_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_5826_, 0, v_info_5818_);
lean_ctor_set(v___x_5826_, 1, v___x_5825_);
lean_ctor_set(v___x_5826_, 2, v_modified_5824_);
v___x_5827_ = lean_unbox_uint64(v___y_5820_);
lean_dec(v___y_5820_);
lean_ctor_set_uint64(v___x_5826_, sizeof(void*)*3, v___x_5827_);
v_tag_5828_ = 0;
struct lean_results_1 _res = {v___x_5826_, v_tag_5828_};
return _res;
}
else
{
lean_object* v_a_5829_; uint8_t v_tag_5830_; 
lean_dec(v___y_5820_);
lean_dec_ref(v_info_5818_);
v_a_5829_ = lean_ctor_get(v___x_5822_, 0);
lean_inc(v_a_5829_);
lean_dec_ref_known(v___x_5822_, 1);
v_tag_5830_ = 1;
struct lean_results_1 _res = {v_a_5829_, v_tag_5830_};
return _res;
}
}
else
{
uint8_t v_tag_5831_; 
lean_dec_ref(v_info_5818_);
v_tag_5831_ = 1;
struct lean_results_1 _res = {v___y_5820_, v_tag_5831_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_compute___at___00Lake_inputTextFile_spec__0___boxed(lean_object* v_info_5832_, lean_object* v_a_5833_){
_start:
{
lean_object* v_res_5834_; 
{
struct lean_results_1 _res = l_Lake_BuildTrace_compute___at___00Lake_inputTextFile_spec__0(v_info_5832_);
v_res_5834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5834_, 0, _res.v0);
}
return v_res_5834_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputTextFile___redArg___lam__0(lean_object* v_path_5835_, lean_object* v___y_5836_, lean_object* v___y_5837_, lean_object* v___y_5838_, lean_object* v___y_5839_, lean_object* v___y_5840_, lean_object* v___y_5841_){
_start:
{
lean_object* v_log_5843_; uint8_t v_action_5844_; uint8_t v_wantsRebuild_5845_; uint8_t v_canceled_5846_; lean_object* v_trace_5847_; lean_object* v_buildTime_5848_; lean_object* v___x_5850_; uint8_t v_isShared_5851_; uint8_t v_isSharedCheck_5867_; 
v_log_5843_ = lean_ctor_get(v___y_5841_, 0);
v_action_5844_ = lean_ctor_get_uint8(v___y_5841_, sizeof(void*)*3);
v_wantsRebuild_5845_ = lean_ctor_get_uint8(v___y_5841_, sizeof(void*)*3 + 1);
v_canceled_5846_ = lean_ctor_get_uint8(v___y_5841_, sizeof(void*)*3 + 2);
v_trace_5847_ = lean_ctor_get(v___y_5841_, 1);
v_buildTime_5848_ = lean_ctor_get(v___y_5841_, 2);
v_isSharedCheck_5867_ = !lean_is_exclusive(v___y_5841_);
if (v_isSharedCheck_5867_ == 0)
{
v___x_5850_ = v___y_5841_;
v_isShared_5851_ = v_isSharedCheck_5867_;
goto v_resetjp_5849_;
}
else
{
lean_inc(v_buildTime_5848_);
lean_inc(v_trace_5847_);
lean_inc(v_log_5843_);
lean_dec(v___y_5841_);
v___x_5850_ = lean_box(0);
v_isShared_5851_ = v_isSharedCheck_5867_;
goto v_resetjp_5849_;
}
v_resetjp_5849_:
{
lean_object* v___y_5852_; uint8_t v___y_5853_; 
lean_inc_ref(v_path_5835_);
{
struct lean_results_1 _res = l_Lake_BuildTrace_compute___at___00Lake_inputTextFile_spec__0(v_path_5835_);
v___y_5852_ = _res.v0;
v___y_5853_ = _res.v1;
}
if (v___y_5853_ == 0)
{
lean_object* v___x_5855_; 
lean_dec_ref(v_trace_5847_);
if (v_isShared_5851_ == 0)
{
lean_ctor_set(v___x_5850_, 1, v___y_5852_);
v___x_5855_ = v___x_5850_;
goto v_reusejp_5854_;
}
else
{
lean_object* v_reuseFailAlloc_5857_; 
v_reuseFailAlloc_5857_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_5857_, 0, v_log_5843_);
lean_ctor_set(v_reuseFailAlloc_5857_, 1, v___y_5852_);
lean_ctor_set(v_reuseFailAlloc_5857_, 2, v_buildTime_5848_);
lean_ctor_set_uint8(v_reuseFailAlloc_5857_, sizeof(void*)*3, v_action_5844_);
lean_ctor_set_uint8(v_reuseFailAlloc_5857_, sizeof(void*)*3 + 1, v_wantsRebuild_5845_);
lean_ctor_set_uint8(v_reuseFailAlloc_5857_, sizeof(void*)*3 + 2, v_canceled_5846_);
v___x_5855_ = v_reuseFailAlloc_5857_;
goto v_reusejp_5854_;
}
v_reusejp_5854_:
{
lean_object* v___x_5856_; 
v___x_5856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5856_, 0, v_path_5835_);
lean_ctor_set(v___x_5856_, 1, v___x_5855_);
return v___x_5856_;
}
}
else
{
lean_object* v___x_5858_; uint8_t v___x_5859_; lean_object* v___x_5860_; lean_object* v___x_5861_; lean_object* v___x_5862_; lean_object* v___x_5864_; 
lean_dec_ref(v_path_5835_);
v___x_5858_ = lean_io_error_to_string(v___y_5852_);
v___x_5859_ = 3;
v___x_5860_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5860_, 0, v___x_5858_);
lean_ctor_set_uint8(v___x_5860_, sizeof(void*)*1, v___x_5859_);
v___x_5861_ = lean_array_get_size(v_log_5843_);
v___x_5862_ = lean_array_push(v_log_5843_, v___x_5860_);
if (v_isShared_5851_ == 0)
{
lean_ctor_set(v___x_5850_, 0, v___x_5862_);
v___x_5864_ = v___x_5850_;
goto v_reusejp_5863_;
}
else
{
lean_object* v_reuseFailAlloc_5866_; 
v_reuseFailAlloc_5866_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_5866_, 0, v___x_5862_);
lean_ctor_set(v_reuseFailAlloc_5866_, 1, v_trace_5847_);
lean_ctor_set(v_reuseFailAlloc_5866_, 2, v_buildTime_5848_);
lean_ctor_set_uint8(v_reuseFailAlloc_5866_, sizeof(void*)*3, v_action_5844_);
lean_ctor_set_uint8(v_reuseFailAlloc_5866_, sizeof(void*)*3 + 1, v_wantsRebuild_5845_);
lean_ctor_set_uint8(v_reuseFailAlloc_5866_, sizeof(void*)*3 + 2, v_canceled_5846_);
v___x_5864_ = v_reuseFailAlloc_5866_;
goto v_reusejp_5863_;
}
v_reusejp_5863_:
{
lean_object* v___x_5865_; 
v___x_5865_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5865_, 0, v___x_5861_);
lean_ctor_set(v___x_5865_, 1, v___x_5864_);
return v___x_5865_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_inputTextFile___redArg___lam__0___boxed(lean_object* v_path_5868_, lean_object* v___y_5869_, lean_object* v___y_5870_, lean_object* v___y_5871_, lean_object* v___y_5872_, lean_object* v___y_5873_, lean_object* v___y_5874_, lean_object* v___y_5875_){
_start:
{
lean_object* v_res_5876_; 
v_res_5876_ = l_Lake_inputTextFile___redArg___lam__0(v_path_5868_, v___y_5869_, v___y_5870_, v___y_5871_, v___y_5872_, v___y_5873_, v___y_5874_);
lean_dec_ref(v___y_5873_);
lean_dec_ref(v___y_5872_);
lean_dec(v___y_5871_);
lean_dec(v___y_5870_);
lean_dec_ref(v___y_5869_);
return v_res_5876_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputTextFile___redArg(lean_object* v_path_5877_, lean_object* v_a_5878_, lean_object* v_a_5879_, lean_object* v_a_5880_, lean_object* v_a_5881_, lean_object* v_a_5882_){
_start:
{
lean_object* v___f_5884_; lean_object* v___x_5885_; lean_object* v___x_5886_; lean_object* v___x_5887_; lean_object* v___x_5888_; 
v___f_5884_ = lean_alloc_closure((void*)(l_Lake_inputTextFile___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_5884_, 0, v_path_5877_);
v___x_5885_ = l_Lake_instDataKindFilePath;
v___x_5886_ = lean_unsigned_to_nat(0u);
v___x_5887_ = ((lean_object*)(l_Lake_inputBinFile___redArg___closed__0));
v___x_5888_ = l_Lake_Job_async___redArg(v___x_5885_, v___f_5884_, v___x_5886_, v___x_5887_, v_a_5878_, v_a_5879_, v_a_5880_, v_a_5881_, v_a_5882_);
return v___x_5888_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputTextFile___redArg___boxed(lean_object* v_path_5889_, lean_object* v_a_5890_, lean_object* v_a_5891_, lean_object* v_a_5892_, lean_object* v_a_5893_, lean_object* v_a_5894_, lean_object* v_a_5895_){
_start:
{
lean_object* v_res_5896_; 
v_res_5896_ = l_Lake_inputTextFile___redArg(v_path_5889_, v_a_5890_, v_a_5891_, v_a_5892_, v_a_5893_, v_a_5894_);
lean_dec_ref(v_a_5894_);
lean_dec_ref(v_a_5893_);
lean_dec(v_a_5892_);
lean_dec(v_a_5891_);
return v_res_5896_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputTextFile(lean_object* v_path_5897_, lean_object* v_a_5898_, lean_object* v_a_5899_, lean_object* v_a_5900_, lean_object* v_a_5901_, lean_object* v_a_5902_, lean_object* v_a_5903_){
_start:
{
lean_object* v___x_5905_; 
v___x_5905_ = l_Lake_inputTextFile___redArg(v_path_5897_, v_a_5898_, v_a_5899_, v_a_5900_, v_a_5901_, v_a_5902_);
return v___x_5905_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputTextFile___boxed(lean_object* v_path_5906_, lean_object* v_a_5907_, lean_object* v_a_5908_, lean_object* v_a_5909_, lean_object* v_a_5910_, lean_object* v_a_5911_, lean_object* v_a_5912_, lean_object* v_a_5913_){
_start:
{
lean_object* v_res_5914_; 
v_res_5914_ = l_Lake_inputTextFile(v_path_5906_, v_a_5907_, v_a_5908_, v_a_5909_, v_a_5910_, v_a_5911_, v_a_5912_);
lean_dec_ref(v_a_5912_);
lean_dec_ref(v_a_5911_);
lean_dec_ref(v_a_5910_);
lean_dec(v_a_5909_);
lean_dec(v_a_5908_);
return v_res_5914_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputFile___redArg(lean_object* v_path_5915_, uint8_t v_text_5916_, lean_object* v_a_5917_, lean_object* v_a_5918_, lean_object* v_a_5919_, lean_object* v_a_5920_, lean_object* v_a_5921_){
_start:
{
if (v_text_5916_ == 0)
{
lean_object* v___x_5923_; 
v___x_5923_ = l_Lake_inputBinFile___redArg(v_path_5915_, v_a_5917_, v_a_5918_, v_a_5919_, v_a_5920_, v_a_5921_);
return v___x_5923_;
}
else
{
lean_object* v___x_5924_; 
v___x_5924_ = l_Lake_inputTextFile___redArg(v_path_5915_, v_a_5917_, v_a_5918_, v_a_5919_, v_a_5920_, v_a_5921_);
return v___x_5924_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_inputFile___redArg___boxed(lean_object* v_path_5925_, lean_object* v_text_5926_, lean_object* v_a_5927_, lean_object* v_a_5928_, lean_object* v_a_5929_, lean_object* v_a_5930_, lean_object* v_a_5931_, lean_object* v_a_5932_){
_start:
{
uint8_t v_text_boxed_5933_; lean_object* v_res_5934_; 
v_text_boxed_5933_ = lean_unbox(v_text_5926_);
v_res_5934_ = l_Lake_inputFile___redArg(v_path_5925_, v_text_boxed_5933_, v_a_5927_, v_a_5928_, v_a_5929_, v_a_5930_, v_a_5931_);
lean_dec_ref(v_a_5931_);
lean_dec_ref(v_a_5930_);
lean_dec(v_a_5929_);
lean_dec(v_a_5928_);
return v_res_5934_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputFile(lean_object* v_path_5935_, uint8_t v_text_5936_, lean_object* v_a_5937_, lean_object* v_a_5938_, lean_object* v_a_5939_, lean_object* v_a_5940_, lean_object* v_a_5941_, lean_object* v_a_5942_){
_start:
{
if (v_text_5936_ == 0)
{
lean_object* v___x_5944_; 
v___x_5944_ = l_Lake_inputBinFile___redArg(v_path_5935_, v_a_5937_, v_a_5938_, v_a_5939_, v_a_5940_, v_a_5941_);
return v___x_5944_;
}
else
{
lean_object* v___x_5945_; 
v___x_5945_ = l_Lake_inputTextFile___redArg(v_path_5935_, v_a_5937_, v_a_5938_, v_a_5939_, v_a_5940_, v_a_5941_);
return v___x_5945_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_inputFile___boxed(lean_object* v_path_5946_, lean_object* v_text_5947_, lean_object* v_a_5948_, lean_object* v_a_5949_, lean_object* v_a_5950_, lean_object* v_a_5951_, lean_object* v_a_5952_, lean_object* v_a_5953_, lean_object* v_a_5954_){
_start:
{
uint8_t v_text_boxed_5955_; lean_object* v_res_5956_; 
v_text_boxed_5955_ = lean_unbox(v_text_5947_);
v_res_5956_ = l_Lake_inputFile(v_path_5946_, v_text_boxed_5955_, v_a_5948_, v_a_5949_, v_a_5950_, v_a_5951_, v_a_5952_, v_a_5953_);
lean_dec_ref(v_a_5953_);
lean_dec_ref(v_a_5952_);
lean_dec_ref(v_a_5951_);
lean_dec(v_a_5950_);
lean_dec(v_a_5949_);
return v_res_5956_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_inputDir___lam__0(lean_object* v_x_5957_){
_start:
{
uint8_t v___x_5959_; uint8_t v_tag_5960_; lean_object* v___x_5961_; 
v___x_5959_ = 1;
v_tag_5960_ = 0;
v___x_5961_ = lean_box(v___x_5959_);
struct lean_results_1 _res = {v___x_5961_, v_tag_5960_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_inputDir___lam__0___boxed(lean_object* v_x_5962_, lean_object* v___y_5963_){
_start:
{
lean_object* v_res_5964_; 
{
struct lean_results_1 _res = l_Lake_inputDir___lam__0(v_x_5962_);
v_res_5964_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5964_, 0, _res.v0);
}
lean_dec_ref(v_x_5962_);
return v_res_5964_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_inputDir_spec__0(uint8_t v_text_5965_, size_t v_sz_5966_, size_t v_i_5967_, lean_object* v_bs_5968_, lean_object* v___y_5969_, lean_object* v___y_5970_, lean_object* v___y_5971_, lean_object* v___y_5972_, lean_object* v___y_5973_, lean_object* v___y_5974_){
_start:
{
uint8_t v___x_5976_; 
v___x_5976_ = lean_usize_dec_lt(v_i_5967_, v_sz_5966_);
if (v___x_5976_ == 0)
{
lean_object* v___x_5977_; 
lean_dec_ref(v___y_5969_);
v___x_5977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5977_, 0, v_bs_5968_);
lean_ctor_set(v___x_5977_, 1, v___y_5974_);
return v___x_5977_;
}
else
{
lean_object* v_v_5978_; lean_object* v___x_5979_; lean_object* v_bs_x27_5980_; lean_object* v___y_5982_; 
v_v_5978_ = lean_array_uget(v_bs_5968_, v_i_5967_);
v___x_5979_ = lean_unsigned_to_nat(0u);
v_bs_x27_5980_ = lean_array_uset(v_bs_5968_, v_i_5967_, v___x_5979_);
if (v_text_5965_ == 0)
{
lean_object* v___x_5987_; 
lean_inc_ref(v___y_5969_);
v___x_5987_ = l_Lake_inputBinFile___redArg(v_v_5978_, v___y_5969_, v___y_5970_, v___y_5971_, v___y_5972_, v___y_5973_);
v___y_5982_ = v___x_5987_;
goto v___jp_5981_;
}
else
{
lean_object* v___x_5988_; 
lean_inc_ref(v___y_5969_);
v___x_5988_ = l_Lake_inputTextFile___redArg(v_v_5978_, v___y_5969_, v___y_5970_, v___y_5971_, v___y_5972_, v___y_5973_);
v___y_5982_ = v___x_5988_;
goto v___jp_5981_;
}
v___jp_5981_:
{
size_t v___x_5983_; size_t v___x_5984_; lean_object* v___x_5985_; 
v___x_5983_ = ((size_t)1ULL);
v___x_5984_ = lean_usize_add(v_i_5967_, v___x_5983_);
v___x_5985_ = lean_array_uset(v_bs_x27_5980_, v_i_5967_, v___y_5982_);
v_i_5967_ = v___x_5984_;
v_bs_5968_ = v___x_5985_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_inputDir_spec__0___boxed(lean_object* v_text_5989_, lean_object* v_sz_5990_, lean_object* v_i_5991_, lean_object* v_bs_5992_, lean_object* v___y_5993_, lean_object* v___y_5994_, lean_object* v___y_5995_, lean_object* v___y_5996_, lean_object* v___y_5997_, lean_object* v___y_5998_, lean_object* v___y_5999_){
_start:
{
uint8_t v_text_boxed_6000_; size_t v_sz_boxed_6001_; size_t v_i_boxed_6002_; lean_object* v_res_6003_; 
v_text_boxed_6000_ = lean_unbox(v_text_5989_);
v_sz_boxed_6001_ = lean_unbox_usize(v_sz_5990_);
lean_dec(v_sz_5990_);
v_i_boxed_6002_ = lean_unbox_usize(v_i_5991_);
lean_dec(v_i_5991_);
v_res_6003_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_inputDir_spec__0(v_text_boxed_6000_, v_sz_boxed_6001_, v_i_boxed_6002_, v_bs_5992_, v___y_5993_, v___y_5994_, v___y_5995_, v___y_5996_, v___y_5997_, v___y_5998_);
lean_dec_ref(v___y_5997_);
lean_dec_ref(v___y_5996_);
lean_dec(v___y_5995_);
lean_dec(v___y_5994_);
return v_res_6003_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputDir___lam__1(uint8_t v_text_6004_, lean_object* v_path_6005_, lean_object* v_ps_6006_, lean_object* v___y_6007_, lean_object* v___y_6008_, lean_object* v___y_6009_, lean_object* v___y_6010_, lean_object* v___y_6011_, lean_object* v___y_6012_){
_start:
{
size_t v_sz_6014_; size_t v___x_6015_; lean_object* v___x_6016_; 
v_sz_6014_ = lean_array_size(v_ps_6006_);
v___x_6015_ = ((size_t)0ULL);
v___x_6016_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_inputDir_spec__0(v_text_6004_, v_sz_6014_, v___x_6015_, v_ps_6006_, v___y_6007_, v___y_6008_, v___y_6009_, v___y_6010_, v___y_6011_, v___y_6012_);
if (lean_ptr_tag(v___x_6016_) == 0)
{
lean_object* v_a_6017_; lean_object* v_a_6018_; lean_object* v___x_6020_; uint8_t v_isShared_6021_; uint8_t v_isSharedCheck_6026_; 
v_a_6017_ = lean_ctor_get(v___x_6016_, 0);
v_a_6018_ = lean_ctor_get(v___x_6016_, 1);
v_isSharedCheck_6026_ = !lean_is_exclusive(v___x_6016_);
if (v_isSharedCheck_6026_ == 0)
{
v___x_6020_ = v___x_6016_;
v_isShared_6021_ = v_isSharedCheck_6026_;
goto v_resetjp_6019_;
}
else
{
lean_inc(v_a_6018_);
lean_inc(v_a_6017_);
lean_dec(v___x_6016_);
v___x_6020_ = lean_box(0);
v_isShared_6021_ = v_isSharedCheck_6026_;
goto v_resetjp_6019_;
}
v_resetjp_6019_:
{
lean_object* v___x_6022_; lean_object* v___x_6024_; 
v___x_6022_ = l_Lake_Job_collectArray___redArg(v_a_6017_, v_path_6005_);
lean_dec(v_a_6017_);
if (v_isShared_6021_ == 0)
{
lean_ctor_set(v___x_6020_, 0, v___x_6022_);
v___x_6024_ = v___x_6020_;
goto v_reusejp_6023_;
}
else
{
lean_object* v_reuseFailAlloc_6025_; 
v_reuseFailAlloc_6025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6025_, 0, v___x_6022_);
lean_ctor_set(v_reuseFailAlloc_6025_, 1, v_a_6018_);
v___x_6024_ = v_reuseFailAlloc_6025_;
goto v_reusejp_6023_;
}
v_reusejp_6023_:
{
return v___x_6024_;
}
}
}
else
{
lean_object* v_a_6027_; lean_object* v_a_6028_; lean_object* v___x_6030_; uint8_t v_isShared_6031_; uint8_t v_isSharedCheck_6035_; 
lean_dec_ref(v_path_6005_);
v_a_6027_ = lean_ctor_get(v___x_6016_, 0);
v_a_6028_ = lean_ctor_get(v___x_6016_, 1);
v_isSharedCheck_6035_ = !lean_is_exclusive(v___x_6016_);
if (v_isSharedCheck_6035_ == 0)
{
v___x_6030_ = v___x_6016_;
v_isShared_6031_ = v_isSharedCheck_6035_;
goto v_resetjp_6029_;
}
else
{
lean_inc(v_a_6028_);
lean_inc(v_a_6027_);
lean_dec(v___x_6016_);
v___x_6030_ = lean_box(0);
v_isShared_6031_ = v_isSharedCheck_6035_;
goto v_resetjp_6029_;
}
v_resetjp_6029_:
{
lean_object* v___x_6033_; 
if (v_isShared_6031_ == 0)
{
v___x_6033_ = v___x_6030_;
goto v_reusejp_6032_;
}
else
{
lean_object* v_reuseFailAlloc_6034_; 
v_reuseFailAlloc_6034_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6034_, 0, v_a_6027_);
lean_ctor_set(v_reuseFailAlloc_6034_, 1, v_a_6028_);
v___x_6033_ = v_reuseFailAlloc_6034_;
goto v_reusejp_6032_;
}
v_reusejp_6032_:
{
return v___x_6033_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_inputDir___lam__1___boxed(lean_object* v_text_6036_, lean_object* v_path_6037_, lean_object* v_ps_6038_, lean_object* v___y_6039_, lean_object* v___y_6040_, lean_object* v___y_6041_, lean_object* v___y_6042_, lean_object* v___y_6043_, lean_object* v___y_6044_, lean_object* v___y_6045_){
_start:
{
uint8_t v_text_boxed_6046_; lean_object* v_res_6047_; 
v_text_boxed_6046_ = lean_unbox(v_text_6036_);
v_res_6047_ = l_Lake_inputDir___lam__1(v_text_boxed_6046_, v_path_6037_, v_ps_6038_, v___y_6039_, v___y_6040_, v___y_6041_, v___y_6042_, v___y_6043_, v___y_6044_);
lean_dec_ref(v___y_6043_);
lean_dec_ref(v___y_6042_);
lean_dec(v___y_6041_);
lean_dec(v___y_6040_);
return v_res_6047_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_inputDir_spec__1___redArg(lean_object* v_as_6048_, size_t v_lo_6049_, size_t v_hi_6050_, size_t v_i_6051_, size_t v_k_6052_){
_start:
{
lean_object* v___y_6054_; uint8_t v___x_6066_; 
v___x_6066_ = lean_usize_dec_lt(v_k_6052_, v_hi_6050_);
if (v___x_6066_ == 0)
{
uint8_t v___x_6067_; 
v___x_6067_ = lean_usize_dec_eq(v_lo_6049_, v_hi_6050_);
if (v___x_6067_ == 0)
{
lean_object* v_as_6068_; uint8_t v___x_6069_; 
v_as_6068_ = lean_array_uswap(v_as_6048_, v_i_6051_, v_hi_6050_);
v___x_6069_ = lean_usize_dec_le(v_hi_6050_, v_i_6051_);
if (v___x_6069_ == 0)
{
lean_object* v___x_6070_; size_t v___x_6071_; size_t v___x_6072_; 
v___x_6070_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_inputDir_spec__1___redArg(v_as_6068_, v_lo_6049_, v_i_6051_, v_lo_6049_, v_lo_6049_);
v___x_6071_ = ((size_t)1ULL);
v___x_6072_ = lean_usize_add(v_i_6051_, v___x_6071_);
v_as_6048_ = v___x_6070_;
v_lo_6049_ = v___x_6072_;
v_i_6051_ = v___x_6072_;
v_k_6052_ = v___x_6072_;
goto _start;
}
else
{
return v_as_6068_;
}
}
else
{
return v_as_6048_;
}
}
else
{
uint8_t v___x_6074_; 
v___x_6074_ = lean_usize_dec_eq(v_k_6052_, v_lo_6049_);
if (v___x_6074_ == 0)
{
v___y_6054_ = v_as_6048_;
goto v___jp_6053_;
}
else
{
size_t v___x_6075_; size_t v___x_6076_; size_t v___x_6077_; size_t v_mid_6078_; lean_object* v___y_6080_; lean_object* v___y_6086_; lean_object* v___x_6091_; lean_object* v___x_6092_; uint8_t v___x_6093_; 
v___x_6075_ = lean_usize_sub(v_hi_6050_, v_lo_6049_);
v___x_6076_ = ((size_t)1ULL);
v___x_6077_ = lean_usize_shift_right(v___x_6075_, v___x_6076_);
v_mid_6078_ = lean_usize_add(v_lo_6049_, v___x_6077_);
v___x_6091_ = lean_array_uget_borrowed(v_as_6048_, v_mid_6078_);
v___x_6092_ = lean_array_uget_borrowed(v_as_6048_, v_lo_6049_);
v___x_6093_ = lean_string_dec_lt(v___x_6091_, v___x_6092_);
if (v___x_6093_ == 0)
{
v___y_6086_ = v_as_6048_;
goto v___jp_6085_;
}
else
{
lean_object* v___x_6094_; 
v___x_6094_ = lean_array_uswap(v_as_6048_, v_lo_6049_, v_mid_6078_);
v___y_6086_ = v___x_6094_;
goto v___jp_6085_;
}
v___jp_6079_:
{
lean_object* v___x_6081_; lean_object* v___x_6082_; uint8_t v___x_6083_; 
v___x_6081_ = lean_array_uget_borrowed(v___y_6080_, v_mid_6078_);
v___x_6082_ = lean_array_uget_borrowed(v___y_6080_, v_hi_6050_);
v___x_6083_ = lean_string_dec_lt(v___x_6081_, v___x_6082_);
if (v___x_6083_ == 0)
{
v___y_6054_ = v___y_6080_;
goto v___jp_6053_;
}
else
{
lean_object* v___x_6084_; 
v___x_6084_ = lean_array_uswap(v___y_6080_, v_mid_6078_, v_hi_6050_);
v___y_6054_ = v___x_6084_;
goto v___jp_6053_;
}
}
v___jp_6085_:
{
lean_object* v___x_6087_; lean_object* v___x_6088_; uint8_t v___x_6089_; 
v___x_6087_ = lean_array_uget_borrowed(v___y_6086_, v_hi_6050_);
v___x_6088_ = lean_array_uget_borrowed(v___y_6086_, v_lo_6049_);
v___x_6089_ = lean_string_dec_lt(v___x_6087_, v___x_6088_);
if (v___x_6089_ == 0)
{
v___y_6080_ = v___y_6086_;
goto v___jp_6079_;
}
else
{
lean_object* v___x_6090_; 
v___x_6090_ = lean_array_uswap(v___y_6086_, v_lo_6049_, v_hi_6050_);
v___y_6080_ = v___x_6090_;
goto v___jp_6079_;
}
}
}
}
v___jp_6053_:
{
lean_object* v___x_6055_; lean_object* v___x_6056_; uint8_t v___x_6057_; 
v___x_6055_ = lean_array_uget_borrowed(v___y_6054_, v_k_6052_);
v___x_6056_ = lean_array_uget_borrowed(v___y_6054_, v_hi_6050_);
v___x_6057_ = lean_string_dec_lt(v___x_6055_, v___x_6056_);
if (v___x_6057_ == 0)
{
size_t v___x_6058_; size_t v___x_6059_; 
v___x_6058_ = ((size_t)1ULL);
v___x_6059_ = lean_usize_add(v_k_6052_, v___x_6058_);
v_as_6048_ = v___y_6054_;
v_k_6052_ = v___x_6059_;
goto _start;
}
else
{
lean_object* v___x_6061_; size_t v___x_6062_; size_t v___x_6063_; size_t v___x_6064_; 
v___x_6061_ = lean_array_uswap(v___y_6054_, v_i_6051_, v_k_6052_);
v___x_6062_ = ((size_t)1ULL);
v___x_6063_ = lean_usize_add(v_i_6051_, v___x_6062_);
v___x_6064_ = lean_usize_add(v_k_6052_, v___x_6062_);
v_as_6048_ = v___x_6061_;
v_i_6051_ = v___x_6063_;
v_k_6052_ = v___x_6064_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_inputDir_spec__1___redArg___boxed(lean_object* v_as_6095_, lean_object* v_lo_6096_, lean_object* v_hi_6097_, lean_object* v_i_6098_, lean_object* v_k_6099_){
_start:
{
size_t v_lo_boxed_6100_; size_t v_hi_boxed_6101_; size_t v_i_boxed_6102_; size_t v_k_boxed_6103_; lean_object* v_res_6104_; 
v_lo_boxed_6100_ = lean_unbox_usize(v_lo_6096_);
lean_dec(v_lo_6096_);
v_hi_boxed_6101_ = lean_unbox_usize(v_hi_6097_);
lean_dec(v_hi_6097_);
v_i_boxed_6102_ = lean_unbox_usize(v_i_6098_);
lean_dec(v_i_6098_);
v_k_boxed_6103_ = lean_unbox_usize(v_k_6099_);
lean_dec(v_k_6099_);
v_res_6104_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_inputDir_spec__1___redArg(v_as_6095_, v_lo_boxed_6100_, v_hi_boxed_6101_, v_i_boxed_6102_, v_k_boxed_6103_);
return v_res_6104_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_inputDir_spec__2___redArg(lean_object* v_filter_6105_, lean_object* v_as_6106_, size_t v_i_6107_, size_t v_stop_6108_, lean_object* v_b_6109_, lean_object* v___y_6110_){
_start:
{
lean_object* v_a_6113_; lean_object* v_a_6114_; uint8_t v___x_6118_; 
v___x_6118_ = lean_usize_dec_eq(v_i_6107_, v_stop_6108_);
if (v___x_6118_ == 0)
{
lean_object* v___x_6119_; uint8_t v___x_6120_; 
v___x_6119_ = lean_array_uget_borrowed(v_as_6106_, v_i_6107_);
v___x_6120_ = l_System_FilePath_isDir(v___x_6119_);
if (v___x_6120_ == 0)
{
lean_object* v___x_6121_; uint8_t v___x_6122_; 
lean_inc_ref(v_filter_6105_);
lean_inc(v___x_6119_);
v___x_6121_ = lean_apply_1(v_filter_6105_, v___x_6119_);
v___x_6122_ = lean_unbox(v___x_6121_);
if (v___x_6122_ == 0)
{
v_a_6113_ = v_b_6109_;
v_a_6114_ = v___y_6110_;
goto v___jp_6112_;
}
else
{
lean_object* v___x_6123_; 
lean_inc(v___x_6119_);
v___x_6123_ = lean_array_push(v_b_6109_, v___x_6119_);
v_a_6113_ = v___x_6123_;
v_a_6114_ = v___y_6110_;
goto v___jp_6112_;
}
}
else
{
v_a_6113_ = v_b_6109_;
v_a_6114_ = v___y_6110_;
goto v___jp_6112_;
}
}
else
{
lean_object* v___x_6124_; 
lean_dec_ref(v_filter_6105_);
v___x_6124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6124_, 0, v_b_6109_);
lean_ctor_set(v___x_6124_, 1, v___y_6110_);
return v___x_6124_;
}
v___jp_6112_:
{
size_t v___x_6115_; size_t v___x_6116_; 
v___x_6115_ = ((size_t)1ULL);
v___x_6116_ = lean_usize_add(v_i_6107_, v___x_6115_);
v_i_6107_ = v___x_6116_;
v_b_6109_ = v_a_6113_;
v___y_6110_ = v_a_6114_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_inputDir_spec__2___redArg___boxed(lean_object* v_filter_6125_, lean_object* v_as_6126_, lean_object* v_i_6127_, lean_object* v_stop_6128_, lean_object* v_b_6129_, lean_object* v___y_6130_, lean_object* v___y_6131_){
_start:
{
size_t v_i_boxed_6132_; size_t v_stop_boxed_6133_; lean_object* v_res_6134_; 
v_i_boxed_6132_ = lean_unbox_usize(v_i_6127_);
lean_dec(v_i_6127_);
v_stop_boxed_6133_ = lean_unbox_usize(v_stop_6128_);
lean_dec(v_stop_6128_);
v_res_6134_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_inputDir_spec__2___redArg(v_filter_6125_, v_as_6126_, v_i_boxed_6132_, v_stop_boxed_6133_, v_b_6129_, v___y_6130_);
lean_dec_ref(v_as_6126_);
return v_res_6134_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputDir___lam__2(lean_object* v___f_6137_, lean_object* v_path_6138_, lean_object* v___f_6139_, lean_object* v_filter_6140_, lean_object* v___y_6141_, lean_object* v___y_6142_, lean_object* v___y_6143_, lean_object* v___y_6144_, lean_object* v___y_6145_, lean_object* v___y_6146_){
_start:
{
lean_object* v___y_6149_; lean_object* v___y_6150_; lean_object* v___y_6153_; lean_object* v___y_6154_; lean_object* v___y_6155_; lean_object* v___y_6156_; lean_object* v___y_6157_; lean_object* v___y_6166_; lean_object* v___y_6167_; lean_object* v___y_6168_; lean_object* v___y_6169_; lean_object* v___y_6170_; lean_object* v_log_6172_; uint8_t v_action_6173_; uint8_t v_wantsRebuild_6174_; uint8_t v_canceled_6175_; lean_object* v_trace_6176_; lean_object* v_buildTime_6177_; lean_object* v___y_6178_; uint8_t v___y_6179_; 
v_log_6172_ = lean_ctor_get(v___y_6146_, 0);
v_action_6173_ = lean_ctor_get_uint8(v___y_6146_, sizeof(void*)*3);
v_wantsRebuild_6174_ = lean_ctor_get_uint8(v___y_6146_, sizeof(void*)*3 + 1);
v_canceled_6175_ = lean_ctor_get_uint8(v___y_6146_, sizeof(void*)*3 + 2);
v_trace_6176_ = lean_ctor_get(v___y_6146_, 1);
v_buildTime_6177_ = lean_ctor_get(v___y_6146_, 2);
{
struct lean_results_1 _res = l_System_FilePath_walkDir(v_path_6138_, v___f_6139_);
v___y_6178_ = _res.v0;
v___y_6179_ = _res.v1;
}
if (v___y_6179_ == 0)
{
lean_object* v___x_6180_; lean_object* v_a_6182_; lean_object* v_a_6183_; lean_object* v___x_6189_; lean_object* v___x_6190_; uint8_t v___x_6191_; 
v___x_6180_ = lean_unsigned_to_nat(0u);
v___x_6189_ = lean_array_get_size(v___y_6178_);
v___x_6190_ = ((lean_object*)(l_Lake_inputDir___lam__2___closed__0));
v___x_6191_ = lean_nat_dec_lt(v___x_6180_, v___x_6189_);
if (v___x_6191_ == 0)
{
lean_dec(v___y_6178_);
lean_dec_ref(v_filter_6140_);
v_a_6182_ = v___x_6190_;
v_a_6183_ = v___y_6146_;
goto v___jp_6181_;
}
else
{
size_t v___x_6192_; size_t v___x_6193_; lean_object* v___x_6194_; 
v___x_6192_ = ((size_t)0ULL);
v___x_6193_ = lean_usize_of_nat(v___x_6189_);
v___x_6194_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_inputDir_spec__2___redArg(v_filter_6140_, v___y_6178_, v___x_6192_, v___x_6193_, v___x_6190_, v___y_6146_);
lean_dec(v___y_6178_);
if (lean_ptr_tag(v___x_6194_) == 0)
{
lean_object* v_a_6195_; lean_object* v_a_6196_; 
v_a_6195_ = lean_ctor_get(v___x_6194_, 0);
lean_inc(v_a_6195_);
v_a_6196_ = lean_ctor_get(v___x_6194_, 1);
lean_inc(v_a_6196_);
lean_dec_ref_known(v___x_6194_, 2);
v_a_6182_ = v_a_6195_;
v_a_6183_ = v_a_6196_;
goto v___jp_6181_;
}
else
{
lean_dec_ref(v___f_6137_);
return v___x_6194_;
}
}
v___jp_6181_:
{
lean_object* v___x_6184_; uint8_t v___x_6185_; 
v___x_6184_ = lean_array_get_size(v_a_6182_);
v___x_6185_ = lean_nat_dec_eq(v___x_6184_, v___x_6180_);
if (v___x_6185_ == 0)
{
lean_object* v___x_6186_; lean_object* v___x_6187_; uint8_t v___x_6188_; 
v___x_6186_ = lean_unsigned_to_nat(1u);
v___x_6187_ = lean_nat_sub(v___x_6184_, v___x_6186_);
v___x_6188_ = lean_nat_dec_le(v___x_6180_, v___x_6187_);
if (v___x_6188_ == 0)
{
lean_inc(v___x_6187_);
v___y_6166_ = v___x_6187_;
v___y_6167_ = v_a_6182_;
v___y_6168_ = v___x_6184_;
v___y_6169_ = v_a_6183_;
v___y_6170_ = v___x_6187_;
goto v___jp_6165_;
}
else
{
v___y_6166_ = v___x_6187_;
v___y_6167_ = v_a_6182_;
v___y_6168_ = v___x_6184_;
v___y_6169_ = v_a_6183_;
v___y_6170_ = v___x_6180_;
goto v___jp_6165_;
}
}
else
{
lean_dec_ref(v___f_6137_);
v___y_6149_ = v_a_6183_;
v___y_6150_ = v_a_6182_;
goto v___jp_6148_;
}
}
}
else
{
lean_object* v___x_6198_; uint8_t v_isShared_6199_; uint8_t v_isSharedCheck_6209_; 
lean_inc(v_buildTime_6177_);
lean_inc_ref(v_trace_6176_);
lean_inc_ref(v_log_6172_);
lean_dec_ref(v_filter_6140_);
lean_dec_ref(v___f_6137_);
v_isSharedCheck_6209_ = !lean_is_exclusive(v___y_6146_);
if (v_isSharedCheck_6209_ == 0)
{
lean_object* v_unused_6210_; lean_object* v_unused_6211_; lean_object* v_unused_6212_; 
v_unused_6210_ = lean_ctor_get(v___y_6146_, 2);
lean_dec(v_unused_6210_);
v_unused_6211_ = lean_ctor_get(v___y_6146_, 1);
lean_dec(v_unused_6211_);
v_unused_6212_ = lean_ctor_get(v___y_6146_, 0);
lean_dec(v_unused_6212_);
v___x_6198_ = v___y_6146_;
v_isShared_6199_ = v_isSharedCheck_6209_;
goto v_resetjp_6197_;
}
else
{
lean_dec(v___y_6146_);
v___x_6198_ = lean_box(0);
v_isShared_6199_ = v_isSharedCheck_6209_;
goto v_resetjp_6197_;
}
v_resetjp_6197_:
{
lean_object* v___x_6200_; uint8_t v___x_6201_; lean_object* v___x_6202_; lean_object* v___x_6203_; lean_object* v___x_6204_; lean_object* v___x_6206_; 
v___x_6200_ = lean_io_error_to_string(v___y_6178_);
v___x_6201_ = 3;
v___x_6202_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_6202_, 0, v___x_6200_);
lean_ctor_set_uint8(v___x_6202_, sizeof(void*)*1, v___x_6201_);
v___x_6203_ = lean_array_get_size(v_log_6172_);
v___x_6204_ = lean_array_push(v_log_6172_, v___x_6202_);
if (v_isShared_6199_ == 0)
{
lean_ctor_set(v___x_6198_, 0, v___x_6204_);
v___x_6206_ = v___x_6198_;
goto v_reusejp_6205_;
}
else
{
lean_object* v_reuseFailAlloc_6208_; 
v_reuseFailAlloc_6208_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_6208_, 0, v___x_6204_);
lean_ctor_set(v_reuseFailAlloc_6208_, 1, v_trace_6176_);
lean_ctor_set(v_reuseFailAlloc_6208_, 2, v_buildTime_6177_);
lean_ctor_set_uint8(v_reuseFailAlloc_6208_, sizeof(void*)*3, v_action_6173_);
lean_ctor_set_uint8(v_reuseFailAlloc_6208_, sizeof(void*)*3 + 1, v_wantsRebuild_6174_);
lean_ctor_set_uint8(v_reuseFailAlloc_6208_, sizeof(void*)*3 + 2, v_canceled_6175_);
v___x_6206_ = v_reuseFailAlloc_6208_;
goto v_reusejp_6205_;
}
v_reusejp_6205_:
{
lean_object* v___x_6207_; 
v___x_6207_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6207_, 0, v___x_6203_);
lean_ctor_set(v___x_6207_, 1, v___x_6206_);
return v___x_6207_;
}
}
}
v___jp_6148_:
{
lean_object* v___x_6151_; 
v___x_6151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6151_, 0, v___y_6150_);
lean_ctor_set(v___x_6151_, 1, v___y_6149_);
return v___x_6151_;
}
v___jp_6152_:
{
size_t v___x_6158_; lean_object* v___x_6159_; uint8_t v___x_6160_; 
v___x_6158_ = lean_usize_of_nat(v___y_6155_);
v___x_6159_ = lean_usize_to_nat(v___x_6158_);
v___x_6160_ = lean_nat_dec_eq(v___x_6159_, v___y_6155_);
lean_dec(v___x_6159_);
if (v___x_6160_ == 0)
{
lean_object* v___x_6161_; 
v___x_6161_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_6137_, v___y_6155_, v___y_6153_, v___y_6156_, v___y_6157_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_6157_);
lean_dec(v___y_6155_);
v___y_6149_ = v___y_6154_;
v___y_6150_ = v___x_6161_;
goto v___jp_6148_;
}
else
{
size_t v_lo_6162_; size_t v_hi_6163_; lean_object* v___x_6164_; 
lean_dec(v___y_6155_);
lean_dec_ref(v___f_6137_);
v_lo_6162_ = lean_usize_of_nat(v___y_6156_);
lean_dec(v___y_6156_);
v_hi_6163_ = lean_usize_of_nat(v___y_6157_);
lean_dec(v___y_6157_);
v___x_6164_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_inputDir_spec__1___redArg(v___y_6153_, v_lo_6162_, v_hi_6163_, v_lo_6162_, v_lo_6162_);
v___y_6149_ = v___y_6154_;
v___y_6150_ = v___x_6164_;
goto v___jp_6148_;
}
}
v___jp_6165_:
{
uint8_t v___x_6171_; 
v___x_6171_ = lean_nat_dec_le(v___y_6170_, v___y_6166_);
if (v___x_6171_ == 0)
{
lean_dec(v___y_6166_);
lean_inc(v___y_6170_);
v___y_6153_ = v___y_6167_;
v___y_6154_ = v___y_6169_;
v___y_6155_ = v___y_6168_;
v___y_6156_ = v___y_6170_;
v___y_6157_ = v___y_6170_;
goto v___jp_6152_;
}
else
{
v___y_6153_ = v___y_6167_;
v___y_6154_ = v___y_6169_;
v___y_6155_ = v___y_6168_;
v___y_6156_ = v___y_6170_;
v___y_6157_ = v___y_6166_;
goto v___jp_6152_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_inputDir___lam__2___boxed(lean_object* v___f_6213_, lean_object* v_path_6214_, lean_object* v___f_6215_, lean_object* v_filter_6216_, lean_object* v___y_6217_, lean_object* v___y_6218_, lean_object* v___y_6219_, lean_object* v___y_6220_, lean_object* v___y_6221_, lean_object* v___y_6222_, lean_object* v___y_6223_){
_start:
{
lean_object* v_res_6224_; 
v_res_6224_ = l_Lake_inputDir___lam__2(v___f_6213_, v_path_6214_, v___f_6215_, v_filter_6216_, v___y_6217_, v___y_6218_, v___y_6219_, v___y_6220_, v___y_6221_, v___y_6222_);
lean_dec_ref(v___y_6221_);
lean_dec_ref(v___y_6220_);
lean_dec(v___y_6219_);
lean_dec(v___y_6218_);
lean_dec_ref(v___y_6217_);
return v_res_6224_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputDir(lean_object* v_path_6227_, uint8_t v_text_6228_, lean_object* v_filter_6229_, lean_object* v_a_6230_, lean_object* v_a_6231_, lean_object* v_a_6232_, lean_object* v_a_6233_, lean_object* v_a_6234_, lean_object* v_a_6235_){
_start:
{
lean_object* v___f_6237_; lean_object* v___f_6238_; lean_object* v___x_6239_; lean_object* v___f_6240_; lean_object* v___f_6241_; lean_object* v___x_6242_; lean_object* v___x_6243_; lean_object* v___x_6244_; lean_object* v___x_6245_; uint8_t v___x_6246_; lean_object* v___x_6247_; 
v___f_6237_ = ((lean_object*)(l_Lake_inputDir___closed__0));
v___f_6238_ = ((lean_object*)(l_Lake_inputDir___closed__1));
v___x_6239_ = lean_box(v_text_6228_);
lean_inc_ref(v_path_6227_);
v___f_6240_ = lean_alloc_closure((void*)(l_Lake_inputDir___lam__1___boxed), 10, 2);
lean_closure_set(v___f_6240_, 0, v___x_6239_);
lean_closure_set(v___f_6240_, 1, v_path_6227_);
v___f_6241_ = lean_alloc_closure((void*)(l_Lake_inputDir___lam__2___boxed), 11, 4);
lean_closure_set(v___f_6241_, 0, v___f_6237_);
lean_closure_set(v___f_6241_, 1, v_path_6227_);
lean_closure_set(v___f_6241_, 2, v___f_6238_);
lean_closure_set(v___f_6241_, 3, v_filter_6229_);
v___x_6242_ = lean_box(0);
v___x_6243_ = lean_unsigned_to_nat(0u);
v___x_6244_ = ((lean_object*)(l_Lake_inputBinFile___redArg___closed__0));
lean_inc_ref(v_a_6230_);
v___x_6245_ = l_Lake_Job_async___redArg(v___x_6242_, v___f_6241_, v___x_6243_, v___x_6244_, v_a_6230_, v_a_6231_, v_a_6232_, v_a_6233_, v_a_6234_);
v___x_6246_ = 0;
v___x_6247_ = l_Lake_Job_bindM___redArg(v___x_6242_, v___x_6245_, v___f_6240_, v___x_6243_, v___x_6246_, v_a_6230_, v_a_6231_, v_a_6232_, v_a_6233_, v_a_6234_, v_a_6235_);
return v___x_6247_;
}
}
LEAN_EXPORT lean_object* l_Lake_inputDir___boxed(lean_object* v_path_6248_, lean_object* v_text_6249_, lean_object* v_filter_6250_, lean_object* v_a_6251_, lean_object* v_a_6252_, lean_object* v_a_6253_, lean_object* v_a_6254_, lean_object* v_a_6255_, lean_object* v_a_6256_, lean_object* v_a_6257_){
_start:
{
uint8_t v_text_boxed_6258_; lean_object* v_res_6259_; 
v_text_boxed_6258_ = lean_unbox(v_text_6249_);
v_res_6259_ = l_Lake_inputDir(v_path_6248_, v_text_boxed_6258_, v_filter_6250_, v_a_6251_, v_a_6252_, v_a_6253_, v_a_6254_, v_a_6255_, v_a_6256_);
lean_dec_ref(v_a_6256_);
lean_dec_ref(v_a_6255_);
lean_dec_ref(v_a_6254_);
lean_dec(v_a_6253_);
lean_dec(v_a_6252_);
return v_res_6259_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_inputDir_spec__1(lean_object* v_n_6260_, lean_object* v_as_6261_, size_t v_lo_6262_, size_t v_hi_6263_, size_t v_i_6264_, size_t v_k_6265_, lean_object* v_hli_6266_, lean_object* v_hik_6267_, lean_object* v_hkh_6268_, lean_object* v_hhn_6269_){
_start:
{
lean_object* v___x_6270_; 
v___x_6270_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_inputDir_spec__1___redArg(v_as_6261_, v_lo_6262_, v_hi_6263_, v_i_6264_, v_k_6265_);
return v___x_6270_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_inputDir_spec__1___boxed(lean_object* v_n_6271_, lean_object* v_as_6272_, lean_object* v_lo_6273_, lean_object* v_hi_6274_, lean_object* v_i_6275_, lean_object* v_k_6276_, lean_object* v_hli_6277_, lean_object* v_hik_6278_, lean_object* v_hkh_6279_, lean_object* v_hhn_6280_){
_start:
{
size_t v_lo_boxed_6281_; size_t v_hi_boxed_6282_; size_t v_i_boxed_6283_; size_t v_k_boxed_6284_; lean_object* v_res_6285_; 
v_lo_boxed_6281_ = lean_unbox_usize(v_lo_6273_);
lean_dec(v_lo_6273_);
v_hi_boxed_6282_ = lean_unbox_usize(v_hi_6274_);
lean_dec(v_hi_6274_);
v_i_boxed_6283_ = lean_unbox_usize(v_i_6275_);
lean_dec(v_i_6275_);
v_k_boxed_6284_ = lean_unbox_usize(v_k_6276_);
lean_dec(v_k_6276_);
v_res_6285_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_inputDir_spec__1(v_n_6271_, v_as_6272_, v_lo_boxed_6281_, v_hi_boxed_6282_, v_i_boxed_6283_, v_k_boxed_6284_, v_hli_6277_, v_hik_6278_, v_hkh_6279_, v_hhn_6280_);
lean_dec(v_n_6271_);
return v_res_6285_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_inputDir_spec__2(lean_object* v_filter_6286_, lean_object* v_as_6287_, size_t v_i_6288_, size_t v_stop_6289_, lean_object* v_b_6290_, lean_object* v___y_6291_, lean_object* v___y_6292_, lean_object* v___y_6293_, lean_object* v___y_6294_, lean_object* v___y_6295_, lean_object* v___y_6296_){
_start:
{
lean_object* v___x_6298_; 
v___x_6298_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_inputDir_spec__2___redArg(v_filter_6286_, v_as_6287_, v_i_6288_, v_stop_6289_, v_b_6290_, v___y_6296_);
return v___x_6298_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_inputDir_spec__2___boxed(lean_object* v_filter_6299_, lean_object* v_as_6300_, lean_object* v_i_6301_, lean_object* v_stop_6302_, lean_object* v_b_6303_, lean_object* v___y_6304_, lean_object* v___y_6305_, lean_object* v___y_6306_, lean_object* v___y_6307_, lean_object* v___y_6308_, lean_object* v___y_6309_, lean_object* v___y_6310_){
_start:
{
size_t v_i_boxed_6311_; size_t v_stop_boxed_6312_; lean_object* v_res_6313_; 
v_i_boxed_6311_ = lean_unbox_usize(v_i_6301_);
lean_dec(v_i_6301_);
v_stop_boxed_6312_ = lean_unbox_usize(v_stop_6302_);
lean_dec(v_stop_6302_);
v_res_6313_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_inputDir_spec__2(v_filter_6299_, v_as_6300_, v_i_boxed_6311_, v_stop_boxed_6312_, v_b_6303_, v___y_6304_, v___y_6305_, v___y_6306_, v___y_6307_, v___y_6308_, v___y_6309_);
lean_dec_ref(v___y_6308_);
lean_dec_ref(v___y_6307_);
lean_dec(v___y_6306_);
lean_dec(v___y_6305_);
lean_dec_ref(v___y_6304_);
lean_dec_ref(v_as_6300_);
return v_res_6313_;
}
}
LEAN_EXPORT uint64_t l_Lake_buildO___lam__0(uint64_t v_ts_6314_, lean_object* v_t_6315_){
_start:
{
uint64_t v___x_6316_; uint64_t v___x_6317_; uint64_t v___x_6318_; uint64_t v___x_6319_; 
v___x_6316_ = l_Lake_Hash_nil;
v___x_6317_ = lean_string_hash(v_t_6315_);
v___x_6318_ = lean_uint64_mix_hash(v___x_6316_, v___x_6317_);
v___x_6319_ = lean_uint64_mix_hash(v_ts_6314_, v___x_6318_);
return v___x_6319_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildO___lam__0___boxed(lean_object* v_ts_6320_, lean_object* v_t_6321_){
_start:
{
uint64_t v_ts_boxed_6322_; uint64_t v_res_6323_; lean_object* v_r_6324_; 
v_ts_boxed_6322_ = lean_unbox_uint64(v_ts_6320_);
lean_dec_ref(v_ts_6320_);
v_res_6323_ = l_Lake_buildO___lam__0(v_ts_boxed_6322_, v_t_6321_);
lean_dec_ref(v_t_6321_);
v_r_6324_ = lean_box_uint64(v_res_6323_);
return v_r_6324_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildO___lam__1(lean_object* v_oFile_6325_, lean_object* v_srcFile_6326_, lean_object* v___x_6327_, lean_object* v_compiler_6328_, lean_object* v___y_6329_, lean_object* v___y_6330_, lean_object* v___y_6331_, lean_object* v___y_6332_, lean_object* v___y_6333_, lean_object* v___y_6334_){
_start:
{
lean_object* v_log_6336_; uint8_t v_action_6337_; uint8_t v_wantsRebuild_6338_; uint8_t v_canceled_6339_; lean_object* v_trace_6340_; lean_object* v_buildTime_6341_; lean_object* v___x_6343_; uint8_t v_isShared_6344_; uint8_t v_isSharedCheck_6370_; 
v_log_6336_ = lean_ctor_get(v___y_6334_, 0);
v_action_6337_ = lean_ctor_get_uint8(v___y_6334_, sizeof(void*)*3);
v_wantsRebuild_6338_ = lean_ctor_get_uint8(v___y_6334_, sizeof(void*)*3 + 1);
v_canceled_6339_ = lean_ctor_get_uint8(v___y_6334_, sizeof(void*)*3 + 2);
v_trace_6340_ = lean_ctor_get(v___y_6334_, 1);
v_buildTime_6341_ = lean_ctor_get(v___y_6334_, 2);
v_isSharedCheck_6370_ = !lean_is_exclusive(v___y_6334_);
if (v_isSharedCheck_6370_ == 0)
{
v___x_6343_ = v___y_6334_;
v_isShared_6344_ = v_isSharedCheck_6370_;
goto v_resetjp_6342_;
}
else
{
lean_inc(v_buildTime_6341_);
lean_inc(v_trace_6340_);
lean_inc(v_log_6336_);
lean_dec(v___y_6334_);
v___x_6343_ = lean_box(0);
v_isShared_6344_ = v_isSharedCheck_6370_;
goto v_resetjp_6342_;
}
v_resetjp_6342_:
{
lean_object* v___x_6345_; 
v___x_6345_ = l_Lake_compileO(v_oFile_6325_, v_srcFile_6326_, v___x_6327_, v_compiler_6328_, v_log_6336_);
if (lean_ptr_tag(v___x_6345_) == 0)
{
lean_object* v_a_6346_; lean_object* v_a_6347_; lean_object* v___x_6349_; uint8_t v_isShared_6350_; uint8_t v_isSharedCheck_6357_; 
v_a_6346_ = lean_ctor_get(v___x_6345_, 0);
v_a_6347_ = lean_ctor_get(v___x_6345_, 1);
v_isSharedCheck_6357_ = !lean_is_exclusive(v___x_6345_);
if (v_isSharedCheck_6357_ == 0)
{
v___x_6349_ = v___x_6345_;
v_isShared_6350_ = v_isSharedCheck_6357_;
goto v_resetjp_6348_;
}
else
{
lean_inc(v_a_6347_);
lean_inc(v_a_6346_);
lean_dec(v___x_6345_);
v___x_6349_ = lean_box(0);
v_isShared_6350_ = v_isSharedCheck_6357_;
goto v_resetjp_6348_;
}
v_resetjp_6348_:
{
lean_object* v___x_6352_; 
if (v_isShared_6344_ == 0)
{
lean_ctor_set(v___x_6343_, 0, v_a_6347_);
v___x_6352_ = v___x_6343_;
goto v_reusejp_6351_;
}
else
{
lean_object* v_reuseFailAlloc_6356_; 
v_reuseFailAlloc_6356_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_6356_, 0, v_a_6347_);
lean_ctor_set(v_reuseFailAlloc_6356_, 1, v_trace_6340_);
lean_ctor_set(v_reuseFailAlloc_6356_, 2, v_buildTime_6341_);
lean_ctor_set_uint8(v_reuseFailAlloc_6356_, sizeof(void*)*3, v_action_6337_);
lean_ctor_set_uint8(v_reuseFailAlloc_6356_, sizeof(void*)*3 + 1, v_wantsRebuild_6338_);
lean_ctor_set_uint8(v_reuseFailAlloc_6356_, sizeof(void*)*3 + 2, v_canceled_6339_);
v___x_6352_ = v_reuseFailAlloc_6356_;
goto v_reusejp_6351_;
}
v_reusejp_6351_:
{
lean_object* v___x_6354_; 
if (v_isShared_6350_ == 0)
{
lean_ctor_set(v___x_6349_, 1, v___x_6352_);
v___x_6354_ = v___x_6349_;
goto v_reusejp_6353_;
}
else
{
lean_object* v_reuseFailAlloc_6355_; 
v_reuseFailAlloc_6355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6355_, 0, v_a_6346_);
lean_ctor_set(v_reuseFailAlloc_6355_, 1, v___x_6352_);
v___x_6354_ = v_reuseFailAlloc_6355_;
goto v_reusejp_6353_;
}
v_reusejp_6353_:
{
return v___x_6354_;
}
}
}
}
else
{
lean_object* v_a_6358_; lean_object* v_a_6359_; lean_object* v___x_6361_; uint8_t v_isShared_6362_; uint8_t v_isSharedCheck_6369_; 
v_a_6358_ = lean_ctor_get(v___x_6345_, 0);
v_a_6359_ = lean_ctor_get(v___x_6345_, 1);
v_isSharedCheck_6369_ = !lean_is_exclusive(v___x_6345_);
if (v_isSharedCheck_6369_ == 0)
{
v___x_6361_ = v___x_6345_;
v_isShared_6362_ = v_isSharedCheck_6369_;
goto v_resetjp_6360_;
}
else
{
lean_inc(v_a_6359_);
lean_inc(v_a_6358_);
lean_dec(v___x_6345_);
v___x_6361_ = lean_box(0);
v_isShared_6362_ = v_isSharedCheck_6369_;
goto v_resetjp_6360_;
}
v_resetjp_6360_:
{
lean_object* v___x_6364_; 
if (v_isShared_6344_ == 0)
{
lean_ctor_set(v___x_6343_, 0, v_a_6359_);
v___x_6364_ = v___x_6343_;
goto v_reusejp_6363_;
}
else
{
lean_object* v_reuseFailAlloc_6368_; 
v_reuseFailAlloc_6368_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_6368_, 0, v_a_6359_);
lean_ctor_set(v_reuseFailAlloc_6368_, 1, v_trace_6340_);
lean_ctor_set(v_reuseFailAlloc_6368_, 2, v_buildTime_6341_);
lean_ctor_set_uint8(v_reuseFailAlloc_6368_, sizeof(void*)*3, v_action_6337_);
lean_ctor_set_uint8(v_reuseFailAlloc_6368_, sizeof(void*)*3 + 1, v_wantsRebuild_6338_);
lean_ctor_set_uint8(v_reuseFailAlloc_6368_, sizeof(void*)*3 + 2, v_canceled_6339_);
v___x_6364_ = v_reuseFailAlloc_6368_;
goto v_reusejp_6363_;
}
v_reusejp_6363_:
{
lean_object* v___x_6366_; 
if (v_isShared_6362_ == 0)
{
lean_ctor_set(v___x_6361_, 1, v___x_6364_);
v___x_6366_ = v___x_6361_;
goto v_reusejp_6365_;
}
else
{
lean_object* v_reuseFailAlloc_6367_; 
v_reuseFailAlloc_6367_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6367_, 0, v_a_6358_);
lean_ctor_set(v_reuseFailAlloc_6367_, 1, v___x_6364_);
v___x_6366_ = v_reuseFailAlloc_6367_;
goto v_reusejp_6365_;
}
v_reusejp_6365_:
{
return v___x_6366_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildO___lam__1___boxed(lean_object* v_oFile_6371_, lean_object* v_srcFile_6372_, lean_object* v___x_6373_, lean_object* v_compiler_6374_, lean_object* v___y_6375_, lean_object* v___y_6376_, lean_object* v___y_6377_, lean_object* v___y_6378_, lean_object* v___y_6379_, lean_object* v___y_6380_, lean_object* v___y_6381_){
_start:
{
lean_object* v_res_6382_; 
v_res_6382_ = l_Lake_buildO___lam__1(v_oFile_6371_, v_srcFile_6372_, v___x_6373_, v_compiler_6374_, v___y_6375_, v___y_6376_, v___y_6377_, v___y_6378_, v___y_6379_, v___y_6380_);
lean_dec_ref(v___y_6379_);
lean_dec_ref(v___y_6378_);
lean_dec(v___y_6377_);
lean_dec(v___y_6376_);
lean_dec_ref(v___y_6375_);
lean_dec_ref(v___x_6373_);
return v_res_6382_;
}
}
static lean_object* _init_l_Lake_buildO___lam__2___boxed__const__1(void){
_start:
{
uint64_t v___x_6386_; lean_object* v___x_6387_; 
v___x_6386_ = l_Lake_Hash_nil;
v___x_6387_ = lean_box_uint64(v___x_6386_);
return v___x_6387_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildO___lam__2(lean_object* v_traceArgs_6388_, lean_object* v___f_6389_, lean_object* v_extraDepTrace_6390_, lean_object* v_weakArgs_6391_, lean_object* v_oFile_6392_, lean_object* v_compiler_6393_, lean_object* v___x_6394_, lean_object* v___f_6395_, lean_object* v_srcFile_6396_, lean_object* v___y_6397_, lean_object* v___y_6398_, lean_object* v___y_6399_, lean_object* v___y_6400_, lean_object* v___y_6401_, lean_object* v___y_6402_){
_start:
{
lean_object* v_log_6404_; uint8_t v_action_6405_; uint8_t v_wantsRebuild_6406_; uint8_t v_canceled_6407_; lean_object* v_trace_6408_; lean_object* v_buildTime_6409_; lean_object* v___x_6411_; uint8_t v_isShared_6412_; uint8_t v_isSharedCheck_6489_; 
v_log_6404_ = lean_ctor_get(v___y_6402_, 0);
v_action_6405_ = lean_ctor_get_uint8(v___y_6402_, sizeof(void*)*3);
v_wantsRebuild_6406_ = lean_ctor_get_uint8(v___y_6402_, sizeof(void*)*3 + 1);
v_canceled_6407_ = lean_ctor_get_uint8(v___y_6402_, sizeof(void*)*3 + 2);
v_trace_6408_ = lean_ctor_get(v___y_6402_, 1);
v_buildTime_6409_ = lean_ctor_get(v___y_6402_, 2);
v_isSharedCheck_6489_ = !lean_is_exclusive(v___y_6402_);
if (v_isSharedCheck_6489_ == 0)
{
v___x_6411_ = v___y_6402_;
v_isShared_6412_ = v_isSharedCheck_6489_;
goto v_resetjp_6410_;
}
else
{
lean_inc(v_buildTime_6409_);
lean_inc(v_trace_6408_);
lean_inc(v_log_6404_);
lean_dec(v___y_6402_);
v___x_6411_ = lean_box(0);
v_isShared_6412_ = v_isSharedCheck_6489_;
goto v_resetjp_6410_;
}
v_resetjp_6410_:
{
lean_object* v___x_6413_; lean_object* v___x_6414_; uint64_t v___y_6416_; uint64_t v___x_6480_; lean_object* v___x_6481_; lean_object* v___x_6482_; uint8_t v___x_6483_; 
v___x_6413_ = l_Lake_platformTrace;
v___x_6414_ = l_Lake_BuildTrace_mix(v_trace_6408_, v___x_6413_);
v___x_6480_ = l_Lake_Hash_nil;
v___x_6481_ = lean_unsigned_to_nat(0u);
v___x_6482_ = lean_array_get_size(v_traceArgs_6388_);
v___x_6483_ = lean_nat_dec_lt(v___x_6481_, v___x_6482_);
if (v___x_6483_ == 0)
{
lean_dec_ref(v___f_6395_);
lean_dec_ref(v___x_6394_);
v___y_6416_ = v___x_6480_;
goto v___jp_6415_;
}
else
{
size_t v___x_6484_; size_t v___x_6485_; lean_object* v___x_6486_; lean_object* v___x_6487_; uint64_t v___x_6488_; 
v___x_6484_ = ((size_t)0ULL);
v___x_6485_ = lean_usize_of_nat(v___x_6482_);
v___x_6486_ = l_Lake_buildO___lam__2___boxed__const__1;
lean_inc_ref(v_traceArgs_6388_);
v___x_6487_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_6394_, v___f_6395_, v_traceArgs_6388_, v___x_6484_, v___x_6485_, v___x_6486_);
v___x_6488_ = lean_unbox_uint64(v___x_6487_);
lean_dec(v___x_6487_);
v___y_6416_ = v___x_6488_;
goto v___jp_6415_;
}
v___jp_6415_:
{
lean_object* v___x_6417_; lean_object* v___x_6418_; lean_object* v___x_6419_; lean_object* v___x_6420_; lean_object* v___x_6421_; lean_object* v___x_6422_; lean_object* v___x_6423_; lean_object* v___x_6424_; lean_object* v___x_6425_; lean_object* v___x_6426_; lean_object* v___x_6428_; 
v___x_6417_ = ((lean_object*)(l_Lake_buildO___lam__2___closed__0));
v___x_6418_ = ((lean_object*)(l_Lake_buildO___lam__2___closed__1));
lean_inc_ref(v_traceArgs_6388_);
v___x_6419_ = lean_array_to_list(v_traceArgs_6388_);
v___x_6420_ = l_List_toString___redArg(v___f_6389_, v___x_6419_);
v___x_6421_ = lean_string_append(v___x_6418_, v___x_6420_);
lean_dec_ref(v___x_6420_);
v___x_6422_ = lean_string_append(v___x_6417_, v___x_6421_);
lean_dec_ref(v___x_6421_);
v___x_6423_ = lean_box(0);
v___x_6424_ = lean_obj_once(&l_Lake_platformTrace___closed__3, &l_Lake_platformTrace___closed__3_once, _init_l_Lake_platformTrace___closed__3);
v___x_6425_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_6425_, 0, v___x_6422_);
lean_ctor_set(v___x_6425_, 1, v___x_6423_);
lean_ctor_set(v___x_6425_, 2, v___x_6424_);
lean_ctor_set_uint64(v___x_6425_, sizeof(void*)*3, v___y_6416_);
v___x_6426_ = l_Lake_BuildTrace_mix(v___x_6414_, v___x_6425_);
if (v_isShared_6412_ == 0)
{
lean_ctor_set(v___x_6411_, 1, v___x_6426_);
v___x_6428_ = v___x_6411_;
goto v_reusejp_6427_;
}
else
{
lean_object* v_reuseFailAlloc_6479_; 
v_reuseFailAlloc_6479_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_6479_, 0, v_log_6404_);
lean_ctor_set(v_reuseFailAlloc_6479_, 1, v___x_6426_);
lean_ctor_set(v_reuseFailAlloc_6479_, 2, v_buildTime_6409_);
lean_ctor_set_uint8(v_reuseFailAlloc_6479_, sizeof(void*)*3, v_action_6405_);
lean_ctor_set_uint8(v_reuseFailAlloc_6479_, sizeof(void*)*3 + 1, v_wantsRebuild_6406_);
lean_ctor_set_uint8(v_reuseFailAlloc_6479_, sizeof(void*)*3 + 2, v_canceled_6407_);
v___x_6428_ = v_reuseFailAlloc_6479_;
goto v_reusejp_6427_;
}
v_reusejp_6427_:
{
lean_object* v___x_6429_; 
lean_inc_ref(v___y_6401_);
lean_inc_ref(v___y_6400_);
lean_inc(v___y_6399_);
lean_inc(v___y_6398_);
lean_inc_ref(v___y_6397_);
v___x_6429_ = lean_apply_7(v_extraDepTrace_6390_, v___y_6397_, v___y_6398_, v___y_6399_, v___y_6400_, v___y_6401_, v___x_6428_, lean_box(0));
if (lean_ptr_tag(v___x_6429_) == 0)
{
lean_object* v_a_6430_; lean_object* v_a_6431_; lean_object* v_log_6432_; uint8_t v_action_6433_; uint8_t v_wantsRebuild_6434_; uint8_t v_canceled_6435_; lean_object* v_trace_6436_; lean_object* v_buildTime_6437_; lean_object* v___x_6439_; uint8_t v_isShared_6440_; uint8_t v_isSharedCheck_6469_; 
v_a_6430_ = lean_ctor_get(v___x_6429_, 1);
lean_inc(v_a_6430_);
v_a_6431_ = lean_ctor_get(v___x_6429_, 0);
lean_inc(v_a_6431_);
lean_dec_ref_known(v___x_6429_, 2);
v_log_6432_ = lean_ctor_get(v_a_6430_, 0);
v_action_6433_ = lean_ctor_get_uint8(v_a_6430_, sizeof(void*)*3);
v_wantsRebuild_6434_ = lean_ctor_get_uint8(v_a_6430_, sizeof(void*)*3 + 1);
v_canceled_6435_ = lean_ctor_get_uint8(v_a_6430_, sizeof(void*)*3 + 2);
v_trace_6436_ = lean_ctor_get(v_a_6430_, 1);
v_buildTime_6437_ = lean_ctor_get(v_a_6430_, 2);
v_isSharedCheck_6469_ = !lean_is_exclusive(v_a_6430_);
if (v_isSharedCheck_6469_ == 0)
{
v___x_6439_ = v_a_6430_;
v_isShared_6440_ = v_isSharedCheck_6469_;
goto v_resetjp_6438_;
}
else
{
lean_inc(v_buildTime_6437_);
lean_inc(v_trace_6436_);
lean_inc(v_log_6432_);
lean_dec(v_a_6430_);
v___x_6439_ = lean_box(0);
v_isShared_6440_ = v_isSharedCheck_6469_;
goto v_resetjp_6438_;
}
v_resetjp_6438_:
{
lean_object* v___x_6441_; lean_object* v___x_6443_; 
v___x_6441_ = l_Lake_BuildTrace_mix(v_trace_6436_, v_a_6431_);
if (v_isShared_6440_ == 0)
{
lean_ctor_set(v___x_6439_, 1, v___x_6441_);
v___x_6443_ = v___x_6439_;
goto v_reusejp_6442_;
}
else
{
lean_object* v_reuseFailAlloc_6468_; 
v_reuseFailAlloc_6468_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_6468_, 0, v_log_6432_);
lean_ctor_set(v_reuseFailAlloc_6468_, 1, v___x_6441_);
lean_ctor_set(v_reuseFailAlloc_6468_, 2, v_buildTime_6437_);
lean_ctor_set_uint8(v_reuseFailAlloc_6468_, sizeof(void*)*3, v_action_6433_);
lean_ctor_set_uint8(v_reuseFailAlloc_6468_, sizeof(void*)*3 + 1, v_wantsRebuild_6434_);
lean_ctor_set_uint8(v_reuseFailAlloc_6468_, sizeof(void*)*3 + 2, v_canceled_6435_);
v___x_6443_ = v_reuseFailAlloc_6468_;
goto v_reusejp_6442_;
}
v_reusejp_6442_:
{
lean_object* v___x_6444_; lean_object* v___f_6445_; uint8_t v___x_6446_; lean_object* v___x_6447_; lean_object* v___x_6448_; 
v___x_6444_ = l_Array_append___redArg(v_weakArgs_6391_, v_traceArgs_6388_);
lean_dec_ref(v_traceArgs_6388_);
lean_inc_ref(v_oFile_6392_);
v___f_6445_ = lean_alloc_closure((void*)(l_Lake_buildO___lam__1___boxed), 11, 4);
lean_closure_set(v___f_6445_, 0, v_oFile_6392_);
lean_closure_set(v___f_6445_, 1, v_srcFile_6396_);
lean_closure_set(v___f_6445_, 2, v___x_6444_);
lean_closure_set(v___f_6445_, 3, v_compiler_6393_);
v___x_6446_ = 0;
v___x_6447_ = ((lean_object*)(l_Lake_buildO___lam__2___closed__2));
v___x_6448_ = l_Lake_buildArtifactUnlessUpToDate(v_oFile_6392_, v___f_6445_, v___x_6446_, v___x_6447_, v___x_6446_, v___x_6446_, v___x_6446_, v___y_6397_, v___y_6398_, v___y_6399_, v___y_6400_, v___y_6401_, v___x_6443_);
if (lean_ptr_tag(v___x_6448_) == 0)
{
lean_object* v_a_6449_; lean_object* v_a_6450_; lean_object* v___x_6452_; uint8_t v_isShared_6453_; uint8_t v_isSharedCheck_6458_; 
v_a_6449_ = lean_ctor_get(v___x_6448_, 0);
v_a_6450_ = lean_ctor_get(v___x_6448_, 1);
v_isSharedCheck_6458_ = !lean_is_exclusive(v___x_6448_);
if (v_isSharedCheck_6458_ == 0)
{
v___x_6452_ = v___x_6448_;
v_isShared_6453_ = v_isSharedCheck_6458_;
goto v_resetjp_6451_;
}
else
{
lean_inc(v_a_6450_);
lean_inc(v_a_6449_);
lean_dec(v___x_6448_);
v___x_6452_ = lean_box(0);
v_isShared_6453_ = v_isSharedCheck_6458_;
goto v_resetjp_6451_;
}
v_resetjp_6451_:
{
lean_object* v_path_6454_; lean_object* v___x_6456_; 
v_path_6454_ = lean_ctor_get(v_a_6449_, 1);
lean_inc_ref(v_path_6454_);
lean_dec(v_a_6449_);
if (v_isShared_6453_ == 0)
{
lean_ctor_set(v___x_6452_, 0, v_path_6454_);
v___x_6456_ = v___x_6452_;
goto v_reusejp_6455_;
}
else
{
lean_object* v_reuseFailAlloc_6457_; 
v_reuseFailAlloc_6457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6457_, 0, v_path_6454_);
lean_ctor_set(v_reuseFailAlloc_6457_, 1, v_a_6450_);
v___x_6456_ = v_reuseFailAlloc_6457_;
goto v_reusejp_6455_;
}
v_reusejp_6455_:
{
return v___x_6456_;
}
}
}
else
{
lean_object* v_a_6459_; lean_object* v_a_6460_; lean_object* v___x_6462_; uint8_t v_isShared_6463_; uint8_t v_isSharedCheck_6467_; 
v_a_6459_ = lean_ctor_get(v___x_6448_, 0);
v_a_6460_ = lean_ctor_get(v___x_6448_, 1);
v_isSharedCheck_6467_ = !lean_is_exclusive(v___x_6448_);
if (v_isSharedCheck_6467_ == 0)
{
v___x_6462_ = v___x_6448_;
v_isShared_6463_ = v_isSharedCheck_6467_;
goto v_resetjp_6461_;
}
else
{
lean_inc(v_a_6460_);
lean_inc(v_a_6459_);
lean_dec(v___x_6448_);
v___x_6462_ = lean_box(0);
v_isShared_6463_ = v_isSharedCheck_6467_;
goto v_resetjp_6461_;
}
v_resetjp_6461_:
{
lean_object* v___x_6465_; 
if (v_isShared_6463_ == 0)
{
v___x_6465_ = v___x_6462_;
goto v_reusejp_6464_;
}
else
{
lean_object* v_reuseFailAlloc_6466_; 
v_reuseFailAlloc_6466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6466_, 0, v_a_6459_);
lean_ctor_set(v_reuseFailAlloc_6466_, 1, v_a_6460_);
v___x_6465_ = v_reuseFailAlloc_6466_;
goto v_reusejp_6464_;
}
v_reusejp_6464_:
{
return v___x_6465_;
}
}
}
}
}
}
else
{
lean_object* v_a_6470_; lean_object* v_a_6471_; lean_object* v___x_6473_; uint8_t v_isShared_6474_; uint8_t v_isSharedCheck_6478_; 
lean_dec_ref(v___y_6397_);
lean_dec_ref(v_srcFile_6396_);
lean_dec_ref(v_compiler_6393_);
lean_dec_ref(v_oFile_6392_);
lean_dec_ref(v_weakArgs_6391_);
lean_dec_ref(v_traceArgs_6388_);
v_a_6470_ = lean_ctor_get(v___x_6429_, 0);
v_a_6471_ = lean_ctor_get(v___x_6429_, 1);
v_isSharedCheck_6478_ = !lean_is_exclusive(v___x_6429_);
if (v_isSharedCheck_6478_ == 0)
{
v___x_6473_ = v___x_6429_;
v_isShared_6474_ = v_isSharedCheck_6478_;
goto v_resetjp_6472_;
}
else
{
lean_inc(v_a_6471_);
lean_inc(v_a_6470_);
lean_dec(v___x_6429_);
v___x_6473_ = lean_box(0);
v_isShared_6474_ = v_isSharedCheck_6478_;
goto v_resetjp_6472_;
}
v_resetjp_6472_:
{
lean_object* v___x_6476_; 
if (v_isShared_6474_ == 0)
{
v___x_6476_ = v___x_6473_;
goto v_reusejp_6475_;
}
else
{
lean_object* v_reuseFailAlloc_6477_; 
v_reuseFailAlloc_6477_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6477_, 0, v_a_6470_);
lean_ctor_set(v_reuseFailAlloc_6477_, 1, v_a_6471_);
v___x_6476_ = v_reuseFailAlloc_6477_;
goto v_reusejp_6475_;
}
v_reusejp_6475_:
{
return v___x_6476_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildO___lam__2___boxed(lean_object* v_traceArgs_6490_, lean_object* v___f_6491_, lean_object* v_extraDepTrace_6492_, lean_object* v_weakArgs_6493_, lean_object* v_oFile_6494_, lean_object* v_compiler_6495_, lean_object* v___x_6496_, lean_object* v___f_6497_, lean_object* v_srcFile_6498_, lean_object* v___y_6499_, lean_object* v___y_6500_, lean_object* v___y_6501_, lean_object* v___y_6502_, lean_object* v___y_6503_, lean_object* v___y_6504_, lean_object* v___y_6505_){
_start:
{
lean_object* v_res_6506_; 
v_res_6506_ = l_Lake_buildO___lam__2(v_traceArgs_6490_, v___f_6491_, v_extraDepTrace_6492_, v_weakArgs_6493_, v_oFile_6494_, v_compiler_6495_, v___x_6496_, v___f_6497_, v_srcFile_6498_, v___y_6499_, v___y_6500_, v___y_6501_, v___y_6502_, v___y_6503_, v___y_6504_);
lean_dec_ref(v___y_6503_);
lean_dec_ref(v___y_6502_);
lean_dec(v___y_6501_);
lean_dec(v___y_6500_);
return v_res_6506_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildO(lean_object* v_oFile_6509_, lean_object* v_srcJob_6510_, lean_object* v_weakArgs_6511_, lean_object* v_traceArgs_6512_, lean_object* v_compiler_6513_, lean_object* v_extraDepTrace_6514_, lean_object* v_a_6515_, lean_object* v_a_6516_, lean_object* v_a_6517_, lean_object* v_a_6518_, lean_object* v_a_6519_, lean_object* v_a_6520_){
_start:
{
lean_object* v___f_6522_; lean_object* v___x_6523_; lean_object* v___f_6524_; lean_object* v___x_6525_; lean_object* v___f_6526_; lean_object* v___x_6527_; uint8_t v___x_6528_; lean_object* v___x_6529_; 
v___f_6522_ = ((lean_object*)(l_Lake_buildO___closed__0));
v___x_6523_ = l_Lake_instDataKindFilePath;
v___f_6524_ = ((lean_object*)(l_Lake_buildO___closed__1));
v___x_6525_ = ((lean_object*)(l_Lake_instMonadWorkspaceJobM___closed__9));
v___f_6526_ = lean_alloc_closure((void*)(l_Lake_buildO___lam__2___boxed), 16, 8);
lean_closure_set(v___f_6526_, 0, v_traceArgs_6512_);
lean_closure_set(v___f_6526_, 1, v___f_6524_);
lean_closure_set(v___f_6526_, 2, v_extraDepTrace_6514_);
lean_closure_set(v___f_6526_, 3, v_weakArgs_6511_);
lean_closure_set(v___f_6526_, 4, v_oFile_6509_);
lean_closure_set(v___f_6526_, 5, v_compiler_6513_);
lean_closure_set(v___f_6526_, 6, v___x_6525_);
lean_closure_set(v___f_6526_, 7, v___f_6522_);
v___x_6527_ = lean_unsigned_to_nat(0u);
v___x_6528_ = 0;
v___x_6529_ = l_Lake_Job_mapM___redArg(v___x_6523_, v_srcJob_6510_, v___f_6526_, v___x_6527_, v___x_6528_, v_a_6515_, v_a_6516_, v_a_6517_, v_a_6518_, v_a_6519_, v_a_6520_);
return v___x_6529_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildO___boxed(lean_object* v_oFile_6530_, lean_object* v_srcJob_6531_, lean_object* v_weakArgs_6532_, lean_object* v_traceArgs_6533_, lean_object* v_compiler_6534_, lean_object* v_extraDepTrace_6535_, lean_object* v_a_6536_, lean_object* v_a_6537_, lean_object* v_a_6538_, lean_object* v_a_6539_, lean_object* v_a_6540_, lean_object* v_a_6541_, lean_object* v_a_6542_){
_start:
{
lean_object* v_res_6543_; 
v_res_6543_ = l_Lake_buildO(v_oFile_6530_, v_srcJob_6531_, v_weakArgs_6532_, v_traceArgs_6533_, v_compiler_6534_, v_extraDepTrace_6535_, v_a_6536_, v_a_6537_, v_a_6538_, v_a_6539_, v_a_6540_, v_a_6541_);
lean_dec_ref(v_a_6541_);
lean_dec_ref(v_a_6540_);
lean_dec_ref(v_a_6539_);
lean_dec(v_a_6538_);
lean_dec(v_a_6537_);
return v_res_6543_;
}
}
static lean_object* _init_l_Lake_Internal_buildLeanO___lam__0___closed__1(void){
_start:
{
lean_object* v___x_6545_; lean_object* v___x_6546_; lean_object* v___x_6547_; lean_object* v___x_6548_; 
v___x_6545_ = ((lean_object*)(l_Lake_Internal_buildLeanO___lam__0___closed__0));
v___x_6546_ = lean_unsigned_to_nat(2u);
v___x_6547_ = lean_mk_empty_array_with_capacity(v___x_6546_);
v___x_6548_ = lean_array_push(v___x_6547_, v___x_6545_);
return v___x_6548_;
}
}
LEAN_EXPORT lean_object* l_Lake_Internal_buildLeanO___lam__0(lean_object* v_weakArgs_6549_, lean_object* v_traceArgs_6550_, lean_object* v_oFile_6551_, lean_object* v_srcFile_6552_, lean_object* v_leanIncludeDir_x3f_6553_, lean_object* v___y_6554_, lean_object* v___y_6555_, lean_object* v___y_6556_, lean_object* v___y_6557_, lean_object* v___y_6558_, lean_object* v___y_6559_){
_start:
{
lean_object* v_toContext_6561_; lean_object* v_lakeEnv_6562_; lean_object* v_log_6563_; uint8_t v_action_6564_; uint8_t v_wantsRebuild_6565_; uint8_t v_canceled_6566_; lean_object* v_trace_6567_; lean_object* v_buildTime_6568_; lean_object* v___x_6570_; uint8_t v_isShared_6571_; uint8_t v_isSharedCheck_6610_; 
v_toContext_6561_ = lean_ctor_get(v___y_6558_, 1);
v_lakeEnv_6562_ = lean_ctor_get(v_toContext_6561_, 0);
v_log_6563_ = lean_ctor_get(v___y_6559_, 0);
v_action_6564_ = lean_ctor_get_uint8(v___y_6559_, sizeof(void*)*3);
v_wantsRebuild_6565_ = lean_ctor_get_uint8(v___y_6559_, sizeof(void*)*3 + 1);
v_canceled_6566_ = lean_ctor_get_uint8(v___y_6559_, sizeof(void*)*3 + 2);
v_trace_6567_ = lean_ctor_get(v___y_6559_, 1);
v_buildTime_6568_ = lean_ctor_get(v___y_6559_, 2);
v_isSharedCheck_6610_ = !lean_is_exclusive(v___y_6559_);
if (v_isSharedCheck_6610_ == 0)
{
v___x_6570_ = v___y_6559_;
v_isShared_6571_ = v_isSharedCheck_6610_;
goto v_resetjp_6569_;
}
else
{
lean_inc(v_buildTime_6568_);
lean_inc(v_trace_6567_);
lean_inc(v_log_6563_);
lean_dec(v___y_6559_);
v___x_6570_ = lean_box(0);
v_isShared_6571_ = v_isSharedCheck_6610_;
goto v_resetjp_6569_;
}
v_resetjp_6569_:
{
lean_object* v_lean_6572_; lean_object* v___y_6574_; 
v_lean_6572_ = lean_ctor_get(v_lakeEnv_6562_, 1);
if (!lean_is_scalar(v_leanIncludeDir_x3f_6553_))
{
lean_object* v_val_6608_; lean_object* v_fst_6609_; 
v_val_6608_ = lean_ctor_get(v_leanIncludeDir_x3f_6553_, 0);
lean_inc(v_val_6608_);
lean_dec_ref_known(v_leanIncludeDir_x3f_6553_, 1);
v_fst_6609_ = lean_ctor_get(v_val_6608_, 0);
lean_inc(v_fst_6609_);
lean_dec(v_val_6608_);
v___y_6574_ = v_fst_6609_;
goto v___jp_6573_;
}
else
{
lean_object* v_includeDir_6607_; 
v_includeDir_6607_ = lean_ctor_get(v_lean_6572_, 4);
lean_inc_ref(v_includeDir_6607_);
v___y_6574_ = v_includeDir_6607_;
goto v___jp_6573_;
}
v___jp_6573_:
{
lean_object* v_cc_6575_; lean_object* v_ccFlags_6576_; lean_object* v___x_6577_; lean_object* v___x_6578_; lean_object* v___x_6579_; lean_object* v___x_6580_; lean_object* v___x_6581_; lean_object* v___x_6582_; 
v_cc_6575_ = lean_ctor_get(v_lean_6572_, 14);
v_ccFlags_6576_ = lean_ctor_get(v_lean_6572_, 18);
v___x_6577_ = lean_obj_once(&l_Lake_Internal_buildLeanO___lam__0___closed__1, &l_Lake_Internal_buildLeanO___lam__0___closed__1_once, _init_l_Lake_Internal_buildLeanO___lam__0___closed__1);
v___x_6578_ = lean_array_push(v___x_6577_, v___y_6574_);
v___x_6579_ = l_Array_append___redArg(v___x_6578_, v_ccFlags_6576_);
v___x_6580_ = l_Array_append___redArg(v___x_6579_, v_weakArgs_6549_);
v___x_6581_ = l_Array_append___redArg(v___x_6580_, v_traceArgs_6550_);
lean_inc_ref(v_cc_6575_);
v___x_6582_ = l_Lake_compileO(v_oFile_6551_, v_srcFile_6552_, v___x_6581_, v_cc_6575_, v_log_6563_);
lean_dec_ref(v___x_6581_);
if (lean_ptr_tag(v___x_6582_) == 0)
{
lean_object* v_a_6583_; lean_object* v_a_6584_; lean_object* v___x_6586_; uint8_t v_isShared_6587_; uint8_t v_isSharedCheck_6594_; 
v_a_6583_ = lean_ctor_get(v___x_6582_, 0);
v_a_6584_ = lean_ctor_get(v___x_6582_, 1);
v_isSharedCheck_6594_ = !lean_is_exclusive(v___x_6582_);
if (v_isSharedCheck_6594_ == 0)
{
v___x_6586_ = v___x_6582_;
v_isShared_6587_ = v_isSharedCheck_6594_;
goto v_resetjp_6585_;
}
else
{
lean_inc(v_a_6584_);
lean_inc(v_a_6583_);
lean_dec(v___x_6582_);
v___x_6586_ = lean_box(0);
v_isShared_6587_ = v_isSharedCheck_6594_;
goto v_resetjp_6585_;
}
v_resetjp_6585_:
{
lean_object* v___x_6589_; 
if (v_isShared_6571_ == 0)
{
lean_ctor_set(v___x_6570_, 0, v_a_6584_);
v___x_6589_ = v___x_6570_;
goto v_reusejp_6588_;
}
else
{
lean_object* v_reuseFailAlloc_6593_; 
v_reuseFailAlloc_6593_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_6593_, 0, v_a_6584_);
lean_ctor_set(v_reuseFailAlloc_6593_, 1, v_trace_6567_);
lean_ctor_set(v_reuseFailAlloc_6593_, 2, v_buildTime_6568_);
lean_ctor_set_uint8(v_reuseFailAlloc_6593_, sizeof(void*)*3, v_action_6564_);
lean_ctor_set_uint8(v_reuseFailAlloc_6593_, sizeof(void*)*3 + 1, v_wantsRebuild_6565_);
lean_ctor_set_uint8(v_reuseFailAlloc_6593_, sizeof(void*)*3 + 2, v_canceled_6566_);
v___x_6589_ = v_reuseFailAlloc_6593_;
goto v_reusejp_6588_;
}
v_reusejp_6588_:
{
lean_object* v___x_6591_; 
if (v_isShared_6587_ == 0)
{
lean_ctor_set(v___x_6586_, 1, v___x_6589_);
v___x_6591_ = v___x_6586_;
goto v_reusejp_6590_;
}
else
{
lean_object* v_reuseFailAlloc_6592_; 
v_reuseFailAlloc_6592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6592_, 0, v_a_6583_);
lean_ctor_set(v_reuseFailAlloc_6592_, 1, v___x_6589_);
v___x_6591_ = v_reuseFailAlloc_6592_;
goto v_reusejp_6590_;
}
v_reusejp_6590_:
{
return v___x_6591_;
}
}
}
}
else
{
lean_object* v_a_6595_; lean_object* v_a_6596_; lean_object* v___x_6598_; uint8_t v_isShared_6599_; uint8_t v_isSharedCheck_6606_; 
v_a_6595_ = lean_ctor_get(v___x_6582_, 0);
v_a_6596_ = lean_ctor_get(v___x_6582_, 1);
v_isSharedCheck_6606_ = !lean_is_exclusive(v___x_6582_);
if (v_isSharedCheck_6606_ == 0)
{
v___x_6598_ = v___x_6582_;
v_isShared_6599_ = v_isSharedCheck_6606_;
goto v_resetjp_6597_;
}
else
{
lean_inc(v_a_6596_);
lean_inc(v_a_6595_);
lean_dec(v___x_6582_);
v___x_6598_ = lean_box(0);
v_isShared_6599_ = v_isSharedCheck_6606_;
goto v_resetjp_6597_;
}
v_resetjp_6597_:
{
lean_object* v___x_6601_; 
if (v_isShared_6571_ == 0)
{
lean_ctor_set(v___x_6570_, 0, v_a_6596_);
v___x_6601_ = v___x_6570_;
goto v_reusejp_6600_;
}
else
{
lean_object* v_reuseFailAlloc_6605_; 
v_reuseFailAlloc_6605_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_6605_, 0, v_a_6596_);
lean_ctor_set(v_reuseFailAlloc_6605_, 1, v_trace_6567_);
lean_ctor_set(v_reuseFailAlloc_6605_, 2, v_buildTime_6568_);
lean_ctor_set_uint8(v_reuseFailAlloc_6605_, sizeof(void*)*3, v_action_6564_);
lean_ctor_set_uint8(v_reuseFailAlloc_6605_, sizeof(void*)*3 + 1, v_wantsRebuild_6565_);
lean_ctor_set_uint8(v_reuseFailAlloc_6605_, sizeof(void*)*3 + 2, v_canceled_6566_);
v___x_6601_ = v_reuseFailAlloc_6605_;
goto v_reusejp_6600_;
}
v_reusejp_6600_:
{
lean_object* v___x_6603_; 
if (v_isShared_6599_ == 0)
{
lean_ctor_set(v___x_6598_, 1, v___x_6601_);
v___x_6603_ = v___x_6598_;
goto v_reusejp_6602_;
}
else
{
lean_object* v_reuseFailAlloc_6604_; 
v_reuseFailAlloc_6604_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6604_, 0, v_a_6595_);
lean_ctor_set(v_reuseFailAlloc_6604_, 1, v___x_6601_);
v___x_6603_ = v_reuseFailAlloc_6604_;
goto v_reusejp_6602_;
}
v_reusejp_6602_:
{
return v___x_6603_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Internal_buildLeanO___lam__0___boxed(lean_object* v_weakArgs_6611_, lean_object* v_traceArgs_6612_, lean_object* v_oFile_6613_, lean_object* v_srcFile_6614_, lean_object* v_leanIncludeDir_x3f_6615_, lean_object* v___y_6616_, lean_object* v___y_6617_, lean_object* v___y_6618_, lean_object* v___y_6619_, lean_object* v___y_6620_, lean_object* v___y_6621_, lean_object* v___y_6622_){
_start:
{
lean_object* v_res_6623_; 
v_res_6623_ = l_Lake_Internal_buildLeanO___lam__0(v_weakArgs_6611_, v_traceArgs_6612_, v_oFile_6613_, v_srcFile_6614_, v_leanIncludeDir_x3f_6615_, v___y_6616_, v___y_6617_, v___y_6618_, v___y_6619_, v___y_6620_, v___y_6621_);
lean_dec_ref(v___y_6620_);
lean_dec_ref(v___y_6619_);
lean_dec(v___y_6618_);
lean_dec(v___y_6617_);
lean_dec_ref(v___y_6616_);
lean_dec_ref(v_traceArgs_6612_);
lean_dec_ref(v_weakArgs_6611_);
return v_res_6623_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lake_Internal_buildLeanO_spec__0_spec__0(lean_object* v_x_6625_, lean_object* v_x_6626_){
_start:
{
if (!lean_is_scalar(v_x_6626_))
{
lean_object* v_head_6627_; lean_object* v_tail_6628_; lean_object* v___x_6629_; lean_object* v___x_6630_; lean_object* v___x_6631_; 
v_head_6627_ = lean_ctor_get(v_x_6626_, 0);
v_tail_6628_ = lean_ctor_get(v_x_6626_, 1);
v___x_6629_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lake_Internal_buildLeanO_spec__0_spec__0___closed__0));
v___x_6630_ = lean_string_append(v_x_6625_, v___x_6629_);
v___x_6631_ = lean_string_append(v___x_6630_, v_head_6627_);
v_x_6625_ = v___x_6631_;
v_x_6626_ = v_tail_6628_;
goto _start;
}
else
{
return v_x_6625_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lake_Internal_buildLeanO_spec__0_spec__0___boxed(lean_object* v_x_6633_, lean_object* v_x_6634_){
_start:
{
lean_object* v_res_6635_; 
v_res_6635_ = l_List_foldl___at___00List_toString___at___00Lake_Internal_buildLeanO_spec__0_spec__0(v_x_6633_, v_x_6634_);
lean_dec(v_x_6634_);
return v_res_6635_;
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lake_Internal_buildLeanO_spec__0(lean_object* v_x_6639_){
_start:
{
if (!lean_is_scalar(v_x_6639_))
{
lean_object* v_tail_6641_; 
v_tail_6641_ = lean_ctor_get(v_x_6639_, 1);
if (!lean_is_scalar(v_tail_6641_))
{
lean_object* v_head_6647_; lean_object* v___x_6648_; lean_object* v___x_6649_; lean_object* v___x_6650_; uint32_t v___x_6651_; lean_object* v___x_6652_; 
v_head_6647_ = lean_ctor_get(v_x_6639_, 0);
v___x_6648_ = ((lean_object*)(l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___closed__1));
v___x_6649_ = lean_string_append(v___x_6648_, v_head_6647_);
v___x_6650_ = l_List_foldl___at___00List_toString___at___00Lake_Internal_buildLeanO_spec__0_spec__0(v___x_6649_, v_tail_6641_);
v___x_6651_ = 93;
v___x_6652_ = lean_string_push(v___x_6650_, v___x_6651_);
return v___x_6652_;
}
else
{
lean_object* v_head_6642_; lean_object* v___x_6643_; lean_object* v___x_6644_; lean_object* v___x_6645_; lean_object* v___x_6646_; 
v_head_6642_ = lean_ctor_get(v_x_6639_, 0);
v___x_6643_ = ((lean_object*)(l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___closed__1));
v___x_6644_ = lean_string_append(v___x_6643_, v_head_6642_);
v___x_6645_ = ((lean_object*)(l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___closed__2));
v___x_6646_ = lean_string_append(v___x_6644_, v___x_6645_);
return v___x_6646_;
}
}
else
{
lean_object* v___x_6640_; 
v___x_6640_ = ((lean_object*)(l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___closed__0));
return v___x_6640_;
}
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lake_Internal_buildLeanO_spec__0___boxed(lean_object* v_x_6653_){
_start:
{
lean_object* v_res_6654_; 
v_res_6654_ = l_List_toString___at___00Lake_Internal_buildLeanO_spec__0(v_x_6653_);
lean_dec(v_x_6653_);
return v_res_6654_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Internal_buildLeanO_spec__1(lean_object* v_as_6655_, size_t v_i_6656_, size_t v_stop_6657_, uint64_t v_b_6658_){
_start:
{
uint8_t v___x_6659_; 
v___x_6659_ = lean_usize_dec_eq(v_i_6656_, v_stop_6657_);
if (v___x_6659_ == 0)
{
lean_object* v___x_6660_; uint64_t v___x_6661_; uint64_t v___x_6662_; uint64_t v___x_6663_; uint64_t v___x_6664_; size_t v___x_6665_; size_t v___x_6666_; 
v___x_6660_ = lean_array_uget_borrowed(v_as_6655_, v_i_6656_);
v___x_6661_ = l_Lake_Hash_nil;
v___x_6662_ = lean_string_hash(v___x_6660_);
v___x_6663_ = lean_uint64_mix_hash(v___x_6661_, v___x_6662_);
v___x_6664_ = lean_uint64_mix_hash(v_b_6658_, v___x_6663_);
v___x_6665_ = ((size_t)1ULL);
v___x_6666_ = lean_usize_add(v_i_6656_, v___x_6665_);
v_i_6656_ = v___x_6666_;
v_b_6658_ = v___x_6664_;
goto _start;
}
else
{
return v_b_6658_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Internal_buildLeanO_spec__1___boxed(lean_object* v_as_6668_, lean_object* v_i_6669_, lean_object* v_stop_6670_, lean_object* v_b_6671_){
_start:
{
size_t v_i_boxed_6672_; size_t v_stop_boxed_6673_; uint64_t v_b_boxed_6674_; uint64_t v_res_6675_; lean_object* v_r_6676_; 
v_i_boxed_6672_ = lean_unbox_usize(v_i_6669_);
lean_dec(v_i_6669_);
v_stop_boxed_6673_ = lean_unbox_usize(v_stop_6670_);
lean_dec(v_stop_6670_);
v_b_boxed_6674_ = lean_unbox_uint64(v_b_6671_);
lean_dec_ref(v_b_6671_);
v_res_6675_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Internal_buildLeanO_spec__1(v_as_6668_, v_i_boxed_6672_, v_stop_boxed_6673_, v_b_boxed_6674_);
lean_dec_ref(v_as_6668_);
v_r_6676_ = lean_box_uint64(v_res_6675_);
return v_r_6676_;
}
}
LEAN_EXPORT lean_object* l_Lake_Internal_buildLeanO___lam__1(lean_object* v_weakArgs_6677_, lean_object* v_traceArgs_6678_, lean_object* v_oFile_6679_, lean_object* v_leanIncludeDir_x3f_6680_, lean_object* v_srcFile_6681_, lean_object* v___y_6682_, lean_object* v___y_6683_, lean_object* v___y_6684_, lean_object* v___y_6685_, lean_object* v___y_6686_, lean_object* v___y_6687_){
_start:
{
lean_object* v_log_6689_; uint8_t v_action_6690_; uint8_t v_wantsRebuild_6691_; uint8_t v_canceled_6692_; lean_object* v_trace_6693_; lean_object* v_buildTime_6694_; lean_object* v___x_6696_; uint8_t v_isShared_6697_; uint8_t v_isSharedCheck_6779_; 
v_log_6689_ = lean_ctor_get(v___y_6687_, 0);
v_action_6690_ = lean_ctor_get_uint8(v___y_6687_, sizeof(void*)*3);
v_wantsRebuild_6691_ = lean_ctor_get_uint8(v___y_6687_, sizeof(void*)*3 + 1);
v_canceled_6692_ = lean_ctor_get_uint8(v___y_6687_, sizeof(void*)*3 + 2);
v_trace_6693_ = lean_ctor_get(v___y_6687_, 1);
v_buildTime_6694_ = lean_ctor_get(v___y_6687_, 2);
v_isSharedCheck_6779_ = !lean_is_exclusive(v___y_6687_);
if (v_isSharedCheck_6779_ == 0)
{
v___x_6696_ = v___y_6687_;
v_isShared_6697_ = v_isSharedCheck_6779_;
goto v_resetjp_6695_;
}
else
{
lean_inc(v_buildTime_6694_);
lean_inc(v_trace_6693_);
lean_inc(v_log_6689_);
lean_dec(v___y_6687_);
v___x_6696_ = lean_box(0);
v_isShared_6697_ = v_isSharedCheck_6779_;
goto v_resetjp_6695_;
}
v_resetjp_6695_:
{
lean_object* v_leanTrace_6698_; lean_object* v___f_6699_; lean_object* v___y_6701_; lean_object* v___y_6702_; lean_object* v___y_6703_; lean_object* v___y_6704_; lean_object* v___y_6705_; lean_object* v___y_6706_; uint64_t v___y_6707_; lean_object* v___y_6756_; lean_object* v___y_6757_; lean_object* v___y_6758_; lean_object* v___y_6759_; lean_object* v___y_6760_; lean_object* v___y_6761_; lean_object* v___x_6769_; 
v_leanTrace_6698_ = lean_ctor_get(v___y_6686_, 2);
lean_inc(v_leanIncludeDir_x3f_6680_);
lean_inc_ref(v_oFile_6679_);
lean_inc_ref(v_traceArgs_6678_);
v___f_6699_ = lean_alloc_closure((void*)(l_Lake_Internal_buildLeanO___lam__0___boxed), 12, 5);
lean_closure_set(v___f_6699_, 0, v_weakArgs_6677_);
lean_closure_set(v___f_6699_, 1, v_traceArgs_6678_);
lean_closure_set(v___f_6699_, 2, v_oFile_6679_);
lean_closure_set(v___f_6699_, 3, v_srcFile_6681_);
lean_closure_set(v___f_6699_, 4, v_leanIncludeDir_x3f_6680_);
lean_inc_ref(v_leanTrace_6698_);
v___x_6769_ = l_Lake_BuildTrace_mix(v_trace_6693_, v_leanTrace_6698_);
if (lean_obj_tag(v_leanIncludeDir_x3f_6680_) == 1)
{
lean_object* v_val_6770_; lean_object* v_snd_6771_; lean_object* v___x_6772_; lean_object* v___x_6774_; 
v_val_6770_ = lean_ctor_get(v_leanIncludeDir_x3f_6680_, 0);
lean_inc(v_val_6770_);
lean_dec_ref_known(v_leanIncludeDir_x3f_6680_, 1);
v_snd_6771_ = lean_ctor_get(v_val_6770_, 1);
lean_inc(v_snd_6771_);
lean_dec(v_val_6770_);
v___x_6772_ = l_Lake_BuildTrace_mix(v___x_6769_, v_snd_6771_);
if (v_isShared_6697_ == 0)
{
lean_ctor_set(v___x_6696_, 1, v___x_6772_);
v___x_6774_ = v___x_6696_;
goto v_reusejp_6773_;
}
else
{
lean_object* v_reuseFailAlloc_6775_; 
v_reuseFailAlloc_6775_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_6775_, 0, v_log_6689_);
lean_ctor_set(v_reuseFailAlloc_6775_, 1, v___x_6772_);
lean_ctor_set(v_reuseFailAlloc_6775_, 2, v_buildTime_6694_);
lean_ctor_set_uint8(v_reuseFailAlloc_6775_, sizeof(void*)*3, v_action_6690_);
lean_ctor_set_uint8(v_reuseFailAlloc_6775_, sizeof(void*)*3 + 1, v_wantsRebuild_6691_);
lean_ctor_set_uint8(v_reuseFailAlloc_6775_, sizeof(void*)*3 + 2, v_canceled_6692_);
v___x_6774_ = v_reuseFailAlloc_6775_;
goto v_reusejp_6773_;
}
v_reusejp_6773_:
{
v___y_6756_ = v___y_6682_;
v___y_6757_ = v___y_6683_;
v___y_6758_ = v___y_6684_;
v___y_6759_ = v___y_6685_;
v___y_6760_ = v___y_6686_;
v___y_6761_ = v___x_6774_;
goto v___jp_6755_;
}
}
else
{
lean_object* v___x_6777_; 
lean_dec(v_leanIncludeDir_x3f_6680_);
if (v_isShared_6697_ == 0)
{
lean_ctor_set(v___x_6696_, 1, v___x_6769_);
v___x_6777_ = v___x_6696_;
goto v_reusejp_6776_;
}
else
{
lean_object* v_reuseFailAlloc_6778_; 
v_reuseFailAlloc_6778_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_6778_, 0, v_log_6689_);
lean_ctor_set(v_reuseFailAlloc_6778_, 1, v___x_6769_);
lean_ctor_set(v_reuseFailAlloc_6778_, 2, v_buildTime_6694_);
lean_ctor_set_uint8(v_reuseFailAlloc_6778_, sizeof(void*)*3, v_action_6690_);
lean_ctor_set_uint8(v_reuseFailAlloc_6778_, sizeof(void*)*3 + 1, v_wantsRebuild_6691_);
lean_ctor_set_uint8(v_reuseFailAlloc_6778_, sizeof(void*)*3 + 2, v_canceled_6692_);
v___x_6777_ = v_reuseFailAlloc_6778_;
goto v_reusejp_6776_;
}
v_reusejp_6776_:
{
v___y_6756_ = v___y_6682_;
v___y_6757_ = v___y_6683_;
v___y_6758_ = v___y_6684_;
v___y_6759_ = v___y_6685_;
v___y_6760_ = v___y_6686_;
v___y_6761_ = v___x_6777_;
goto v___jp_6755_;
}
}
v___jp_6700_:
{
lean_object* v_log_6708_; uint8_t v_action_6709_; uint8_t v_wantsRebuild_6710_; uint8_t v_canceled_6711_; lean_object* v_trace_6712_; lean_object* v_buildTime_6713_; lean_object* v___x_6715_; uint8_t v_isShared_6716_; uint8_t v_isSharedCheck_6754_; 
v_log_6708_ = lean_ctor_get(v___y_6701_, 0);
v_action_6709_ = lean_ctor_get_uint8(v___y_6701_, sizeof(void*)*3);
v_wantsRebuild_6710_ = lean_ctor_get_uint8(v___y_6701_, sizeof(void*)*3 + 1);
v_canceled_6711_ = lean_ctor_get_uint8(v___y_6701_, sizeof(void*)*3 + 2);
v_trace_6712_ = lean_ctor_get(v___y_6701_, 1);
v_buildTime_6713_ = lean_ctor_get(v___y_6701_, 2);
v_isSharedCheck_6754_ = !lean_is_exclusive(v___y_6701_);
if (v_isSharedCheck_6754_ == 0)
{
v___x_6715_ = v___y_6701_;
v_isShared_6716_ = v_isSharedCheck_6754_;
goto v_resetjp_6714_;
}
else
{
lean_inc(v_buildTime_6713_);
lean_inc(v_trace_6712_);
lean_inc(v_log_6708_);
lean_dec(v___y_6701_);
v___x_6715_ = lean_box(0);
v_isShared_6716_ = v_isSharedCheck_6754_;
goto v_resetjp_6714_;
}
v_resetjp_6714_:
{
lean_object* v___x_6717_; lean_object* v___x_6718_; lean_object* v___x_6719_; lean_object* v___x_6720_; lean_object* v___x_6721_; lean_object* v___x_6722_; lean_object* v___x_6723_; lean_object* v___x_6724_; lean_object* v___x_6725_; lean_object* v___x_6726_; lean_object* v___x_6727_; lean_object* v___x_6728_; lean_object* v___x_6730_; 
v___x_6717_ = ((lean_object*)(l_Lake_buildO___lam__2___closed__0));
v___x_6718_ = ((lean_object*)(l_Lake_buildO___lam__2___closed__1));
v___x_6719_ = lean_array_to_list(v_traceArgs_6678_);
v___x_6720_ = l_List_toString___at___00Lake_Internal_buildLeanO_spec__0(v___x_6719_);
lean_dec(v___x_6719_);
v___x_6721_ = lean_string_append(v___x_6718_, v___x_6720_);
lean_dec_ref(v___x_6720_);
v___x_6722_ = lean_string_append(v___x_6717_, v___x_6721_);
lean_dec_ref(v___x_6721_);
v___x_6723_ = lean_box(0);
v___x_6724_ = lean_obj_once(&l_Lake_platformTrace___closed__3, &l_Lake_platformTrace___closed__3_once, _init_l_Lake_platformTrace___closed__3);
v___x_6725_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_6725_, 0, v___x_6722_);
lean_ctor_set(v___x_6725_, 1, v___x_6723_);
lean_ctor_set(v___x_6725_, 2, v___x_6724_);
lean_ctor_set_uint64(v___x_6725_, sizeof(void*)*3, v___y_6707_);
v___x_6726_ = l_Lake_BuildTrace_mix(v_trace_6712_, v___x_6725_);
v___x_6727_ = l_Lake_platformTrace;
v___x_6728_ = l_Lake_BuildTrace_mix(v___x_6726_, v___x_6727_);
if (v_isShared_6716_ == 0)
{
lean_ctor_set(v___x_6715_, 1, v___x_6728_);
v___x_6730_ = v___x_6715_;
goto v_reusejp_6729_;
}
else
{
lean_object* v_reuseFailAlloc_6753_; 
v_reuseFailAlloc_6753_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_6753_, 0, v_log_6708_);
lean_ctor_set(v_reuseFailAlloc_6753_, 1, v___x_6728_);
lean_ctor_set(v_reuseFailAlloc_6753_, 2, v_buildTime_6713_);
lean_ctor_set_uint8(v_reuseFailAlloc_6753_, sizeof(void*)*3, v_action_6709_);
lean_ctor_set_uint8(v_reuseFailAlloc_6753_, sizeof(void*)*3 + 1, v_wantsRebuild_6710_);
lean_ctor_set_uint8(v_reuseFailAlloc_6753_, sizeof(void*)*3 + 2, v_canceled_6711_);
v___x_6730_ = v_reuseFailAlloc_6753_;
goto v_reusejp_6729_;
}
v_reusejp_6729_:
{
uint8_t v___x_6731_; lean_object* v___x_6732_; lean_object* v___x_6733_; 
v___x_6731_ = 0;
v___x_6732_ = ((lean_object*)(l_Lake_buildO___lam__2___closed__2));
v___x_6733_ = l_Lake_buildArtifactUnlessUpToDate(v_oFile_6679_, v___f_6699_, v___x_6731_, v___x_6732_, v___x_6731_, v___x_6731_, v___x_6731_, v___y_6704_, v___y_6702_, v___y_6706_, v___y_6703_, v___y_6705_, v___x_6730_);
if (lean_ptr_tag(v___x_6733_) == 0)
{
lean_object* v_a_6734_; lean_object* v_a_6735_; lean_object* v___x_6737_; uint8_t v_isShared_6738_; uint8_t v_isSharedCheck_6743_; 
v_a_6734_ = lean_ctor_get(v___x_6733_, 0);
v_a_6735_ = lean_ctor_get(v___x_6733_, 1);
v_isSharedCheck_6743_ = !lean_is_exclusive(v___x_6733_);
if (v_isSharedCheck_6743_ == 0)
{
v___x_6737_ = v___x_6733_;
v_isShared_6738_ = v_isSharedCheck_6743_;
goto v_resetjp_6736_;
}
else
{
lean_inc(v_a_6735_);
lean_inc(v_a_6734_);
lean_dec(v___x_6733_);
v___x_6737_ = lean_box(0);
v_isShared_6738_ = v_isSharedCheck_6743_;
goto v_resetjp_6736_;
}
v_resetjp_6736_:
{
lean_object* v_path_6739_; lean_object* v___x_6741_; 
v_path_6739_ = lean_ctor_get(v_a_6734_, 1);
lean_inc_ref(v_path_6739_);
lean_dec(v_a_6734_);
if (v_isShared_6738_ == 0)
{
lean_ctor_set(v___x_6737_, 0, v_path_6739_);
v___x_6741_ = v___x_6737_;
goto v_reusejp_6740_;
}
else
{
lean_object* v_reuseFailAlloc_6742_; 
v_reuseFailAlloc_6742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6742_, 0, v_path_6739_);
lean_ctor_set(v_reuseFailAlloc_6742_, 1, v_a_6735_);
v___x_6741_ = v_reuseFailAlloc_6742_;
goto v_reusejp_6740_;
}
v_reusejp_6740_:
{
return v___x_6741_;
}
}
}
else
{
lean_object* v_a_6744_; lean_object* v_a_6745_; lean_object* v___x_6747_; uint8_t v_isShared_6748_; uint8_t v_isSharedCheck_6752_; 
v_a_6744_ = lean_ctor_get(v___x_6733_, 0);
v_a_6745_ = lean_ctor_get(v___x_6733_, 1);
v_isSharedCheck_6752_ = !lean_is_exclusive(v___x_6733_);
if (v_isSharedCheck_6752_ == 0)
{
v___x_6747_ = v___x_6733_;
v_isShared_6748_ = v_isSharedCheck_6752_;
goto v_resetjp_6746_;
}
else
{
lean_inc(v_a_6745_);
lean_inc(v_a_6744_);
lean_dec(v___x_6733_);
v___x_6747_ = lean_box(0);
v_isShared_6748_ = v_isSharedCheck_6752_;
goto v_resetjp_6746_;
}
v_resetjp_6746_:
{
lean_object* v___x_6750_; 
if (v_isShared_6748_ == 0)
{
v___x_6750_ = v___x_6747_;
goto v_reusejp_6749_;
}
else
{
lean_object* v_reuseFailAlloc_6751_; 
v_reuseFailAlloc_6751_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6751_, 0, v_a_6744_);
lean_ctor_set(v_reuseFailAlloc_6751_, 1, v_a_6745_);
v___x_6750_ = v_reuseFailAlloc_6751_;
goto v_reusejp_6749_;
}
v_reusejp_6749_:
{
return v___x_6750_;
}
}
}
}
}
}
v___jp_6755_:
{
uint64_t v___x_6762_; lean_object* v___x_6763_; lean_object* v___x_6764_; uint8_t v___x_6765_; 
v___x_6762_ = l_Lake_Hash_nil;
v___x_6763_ = lean_unsigned_to_nat(0u);
v___x_6764_ = lean_array_get_size(v_traceArgs_6678_);
v___x_6765_ = lean_nat_dec_lt(v___x_6763_, v___x_6764_);
if (v___x_6765_ == 0)
{
v___y_6701_ = v___y_6761_;
v___y_6702_ = v___y_6757_;
v___y_6703_ = v___y_6759_;
v___y_6704_ = v___y_6756_;
v___y_6705_ = v___y_6760_;
v___y_6706_ = v___y_6758_;
v___y_6707_ = v___x_6762_;
goto v___jp_6700_;
}
else
{
size_t v___x_6766_; size_t v___x_6767_; uint64_t v___x_6768_; 
v___x_6766_ = ((size_t)0ULL);
v___x_6767_ = lean_usize_of_nat(v___x_6764_);
v___x_6768_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Internal_buildLeanO_spec__1(v_traceArgs_6678_, v___x_6766_, v___x_6767_, v___x_6762_);
v___y_6701_ = v___y_6761_;
v___y_6702_ = v___y_6757_;
v___y_6703_ = v___y_6759_;
v___y_6704_ = v___y_6756_;
v___y_6705_ = v___y_6760_;
v___y_6706_ = v___y_6758_;
v___y_6707_ = v___x_6768_;
goto v___jp_6700_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Internal_buildLeanO___lam__1___boxed(lean_object* v_weakArgs_6780_, lean_object* v_traceArgs_6781_, lean_object* v_oFile_6782_, lean_object* v_leanIncludeDir_x3f_6783_, lean_object* v_srcFile_6784_, lean_object* v___y_6785_, lean_object* v___y_6786_, lean_object* v___y_6787_, lean_object* v___y_6788_, lean_object* v___y_6789_, lean_object* v___y_6790_, lean_object* v___y_6791_){
_start:
{
lean_object* v_res_6792_; 
v_res_6792_ = l_Lake_Internal_buildLeanO___lam__1(v_weakArgs_6780_, v_traceArgs_6781_, v_oFile_6782_, v_leanIncludeDir_x3f_6783_, v_srcFile_6784_, v___y_6785_, v___y_6786_, v___y_6787_, v___y_6788_, v___y_6789_, v___y_6790_);
lean_dec_ref(v___y_6789_);
lean_dec_ref(v___y_6788_);
lean_dec(v___y_6787_);
lean_dec(v___y_6786_);
return v_res_6792_;
}
}
LEAN_EXPORT lean_object* l_Lake_Internal_buildLeanO(lean_object* v_oFile_6793_, lean_object* v_srcJob_6794_, lean_object* v_weakArgs_6795_, lean_object* v_traceArgs_6796_, lean_object* v_leanIncludeDir_x3f_6797_, lean_object* v_a_6798_, lean_object* v_a_6799_, lean_object* v_a_6800_, lean_object* v_a_6801_, lean_object* v_a_6802_, lean_object* v_a_6803_){
_start:
{
lean_object* v___f_6805_; lean_object* v___x_6806_; lean_object* v___x_6807_; uint8_t v___x_6808_; lean_object* v___x_6809_; 
v___f_6805_ = lean_alloc_closure((void*)(l_Lake_Internal_buildLeanO___lam__1___boxed), 12, 4);
lean_closure_set(v___f_6805_, 0, v_weakArgs_6795_);
lean_closure_set(v___f_6805_, 1, v_traceArgs_6796_);
lean_closure_set(v___f_6805_, 2, v_oFile_6793_);
lean_closure_set(v___f_6805_, 3, v_leanIncludeDir_x3f_6797_);
v___x_6806_ = l_Lake_instDataKindFilePath;
v___x_6807_ = lean_unsigned_to_nat(0u);
v___x_6808_ = 0;
v___x_6809_ = l_Lake_Job_mapM___redArg(v___x_6806_, v_srcJob_6794_, v___f_6805_, v___x_6807_, v___x_6808_, v_a_6798_, v_a_6799_, v_a_6800_, v_a_6801_, v_a_6802_, v_a_6803_);
return v___x_6809_;
}
}
LEAN_EXPORT lean_object* l_Lake_Internal_buildLeanO___boxed(lean_object* v_oFile_6810_, lean_object* v_srcJob_6811_, lean_object* v_weakArgs_6812_, lean_object* v_traceArgs_6813_, lean_object* v_leanIncludeDir_x3f_6814_, lean_object* v_a_6815_, lean_object* v_a_6816_, lean_object* v_a_6817_, lean_object* v_a_6818_, lean_object* v_a_6819_, lean_object* v_a_6820_, lean_object* v_a_6821_){
_start:
{
lean_object* v_res_6822_; 
v_res_6822_ = l_Lake_Internal_buildLeanO(v_oFile_6810_, v_srcJob_6811_, v_weakArgs_6812_, v_traceArgs_6813_, v_leanIncludeDir_x3f_6814_, v_a_6815_, v_a_6816_, v_a_6817_, v_a_6818_, v_a_6819_, v_a_6820_);
lean_dec_ref(v_a_6820_);
lean_dec_ref(v_a_6819_);
lean_dec_ref(v_a_6818_);
lean_dec(v_a_6817_);
lean_dec(v_a_6816_);
return v_res_6822_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanO(lean_object* v_oFile_6823_, lean_object* v_srcJob_6824_, lean_object* v_weakArgs_6825_, lean_object* v_traceArgs_6826_, lean_object* v_a_6827_, lean_object* v_a_6828_, lean_object* v_a_6829_, lean_object* v_a_6830_, lean_object* v_a_6831_, lean_object* v_a_6832_){
_start:
{
lean_object* v___x_6834_; lean_object* v___x_6835_; 
v___x_6834_ = lean_box(0);
v___x_6835_ = l_Lake_Internal_buildLeanO(v_oFile_6823_, v_srcJob_6824_, v_weakArgs_6825_, v_traceArgs_6826_, v___x_6834_, v_a_6827_, v_a_6828_, v_a_6829_, v_a_6830_, v_a_6831_, v_a_6832_);
return v___x_6835_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanO___boxed(lean_object* v_oFile_6836_, lean_object* v_srcJob_6837_, lean_object* v_weakArgs_6838_, lean_object* v_traceArgs_6839_, lean_object* v_a_6840_, lean_object* v_a_6841_, lean_object* v_a_6842_, lean_object* v_a_6843_, lean_object* v_a_6844_, lean_object* v_a_6845_, lean_object* v_a_6846_){
_start:
{
lean_object* v_res_6847_; 
v_res_6847_ = l_Lake_buildLeanO(v_oFile_6836_, v_srcJob_6837_, v_weakArgs_6838_, v_traceArgs_6839_, v_a_6840_, v_a_6841_, v_a_6842_, v_a_6843_, v_a_6844_, v_a_6845_);
lean_dec_ref(v_a_6845_);
lean_dec_ref(v_a_6844_);
lean_dec_ref(v_a_6843_);
lean_dec(v_a_6842_);
lean_dec(v_a_6841_);
return v_res_6847_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildStaticLib___lam__0(lean_object* v_libFile_6848_, lean_object* v_oFiles_6849_, uint8_t v_thin_6850_, lean_object* v___y_6851_, lean_object* v___y_6852_, lean_object* v___y_6853_, lean_object* v___y_6854_, lean_object* v___y_6855_, lean_object* v___y_6856_){
_start:
{
lean_object* v_toContext_6858_; lean_object* v_lakeEnv_6859_; lean_object* v_lean_6860_; lean_object* v_log_6861_; uint8_t v_action_6862_; uint8_t v_wantsRebuild_6863_; uint8_t v_canceled_6864_; lean_object* v_trace_6865_; lean_object* v_buildTime_6866_; lean_object* v___x_6868_; uint8_t v_isShared_6869_; uint8_t v_isSharedCheck_6896_; 
v_toContext_6858_ = lean_ctor_get(v___y_6855_, 1);
v_lakeEnv_6859_ = lean_ctor_get(v_toContext_6858_, 0);
v_lean_6860_ = lean_ctor_get(v_lakeEnv_6859_, 1);
v_log_6861_ = lean_ctor_get(v___y_6856_, 0);
v_action_6862_ = lean_ctor_get_uint8(v___y_6856_, sizeof(void*)*3);
v_wantsRebuild_6863_ = lean_ctor_get_uint8(v___y_6856_, sizeof(void*)*3 + 1);
v_canceled_6864_ = lean_ctor_get_uint8(v___y_6856_, sizeof(void*)*3 + 2);
v_trace_6865_ = lean_ctor_get(v___y_6856_, 1);
v_buildTime_6866_ = lean_ctor_get(v___y_6856_, 2);
v_isSharedCheck_6896_ = !lean_is_exclusive(v___y_6856_);
if (v_isSharedCheck_6896_ == 0)
{
v___x_6868_ = v___y_6856_;
v_isShared_6869_ = v_isSharedCheck_6896_;
goto v_resetjp_6867_;
}
else
{
lean_inc(v_buildTime_6866_);
lean_inc(v_trace_6865_);
lean_inc(v_log_6861_);
lean_dec(v___y_6856_);
v___x_6868_ = lean_box(0);
v_isShared_6869_ = v_isSharedCheck_6896_;
goto v_resetjp_6867_;
}
v_resetjp_6867_:
{
lean_object* v_ar_6870_; lean_object* v___x_6871_; 
v_ar_6870_ = lean_ctor_get(v_lean_6860_, 13);
lean_inc_ref(v_ar_6870_);
v___x_6871_ = l_Lake_compileStaticLib(v_libFile_6848_, v_oFiles_6849_, v_ar_6870_, v_thin_6850_, v_log_6861_);
if (lean_ptr_tag(v___x_6871_) == 0)
{
lean_object* v_a_6872_; lean_object* v_a_6873_; lean_object* v___x_6875_; uint8_t v_isShared_6876_; uint8_t v_isSharedCheck_6883_; 
v_a_6872_ = lean_ctor_get(v___x_6871_, 0);
v_a_6873_ = lean_ctor_get(v___x_6871_, 1);
v_isSharedCheck_6883_ = !lean_is_exclusive(v___x_6871_);
if (v_isSharedCheck_6883_ == 0)
{
v___x_6875_ = v___x_6871_;
v_isShared_6876_ = v_isSharedCheck_6883_;
goto v_resetjp_6874_;
}
else
{
lean_inc(v_a_6873_);
lean_inc(v_a_6872_);
lean_dec(v___x_6871_);
v___x_6875_ = lean_box(0);
v_isShared_6876_ = v_isSharedCheck_6883_;
goto v_resetjp_6874_;
}
v_resetjp_6874_:
{
lean_object* v___x_6878_; 
if (v_isShared_6869_ == 0)
{
lean_ctor_set(v___x_6868_, 0, v_a_6873_);
v___x_6878_ = v___x_6868_;
goto v_reusejp_6877_;
}
else
{
lean_object* v_reuseFailAlloc_6882_; 
v_reuseFailAlloc_6882_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_6882_, 0, v_a_6873_);
lean_ctor_set(v_reuseFailAlloc_6882_, 1, v_trace_6865_);
lean_ctor_set(v_reuseFailAlloc_6882_, 2, v_buildTime_6866_);
lean_ctor_set_uint8(v_reuseFailAlloc_6882_, sizeof(void*)*3, v_action_6862_);
lean_ctor_set_uint8(v_reuseFailAlloc_6882_, sizeof(void*)*3 + 1, v_wantsRebuild_6863_);
lean_ctor_set_uint8(v_reuseFailAlloc_6882_, sizeof(void*)*3 + 2, v_canceled_6864_);
v___x_6878_ = v_reuseFailAlloc_6882_;
goto v_reusejp_6877_;
}
v_reusejp_6877_:
{
lean_object* v___x_6880_; 
if (v_isShared_6876_ == 0)
{
lean_ctor_set(v___x_6875_, 1, v___x_6878_);
v___x_6880_ = v___x_6875_;
goto v_reusejp_6879_;
}
else
{
lean_object* v_reuseFailAlloc_6881_; 
v_reuseFailAlloc_6881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6881_, 0, v_a_6872_);
lean_ctor_set(v_reuseFailAlloc_6881_, 1, v___x_6878_);
v___x_6880_ = v_reuseFailAlloc_6881_;
goto v_reusejp_6879_;
}
v_reusejp_6879_:
{
return v___x_6880_;
}
}
}
}
else
{
lean_object* v_a_6884_; lean_object* v_a_6885_; lean_object* v___x_6887_; uint8_t v_isShared_6888_; uint8_t v_isSharedCheck_6895_; 
v_a_6884_ = lean_ctor_get(v___x_6871_, 0);
v_a_6885_ = lean_ctor_get(v___x_6871_, 1);
v_isSharedCheck_6895_ = !lean_is_exclusive(v___x_6871_);
if (v_isSharedCheck_6895_ == 0)
{
v___x_6887_ = v___x_6871_;
v_isShared_6888_ = v_isSharedCheck_6895_;
goto v_resetjp_6886_;
}
else
{
lean_inc(v_a_6885_);
lean_inc(v_a_6884_);
lean_dec(v___x_6871_);
v___x_6887_ = lean_box(0);
v_isShared_6888_ = v_isSharedCheck_6895_;
goto v_resetjp_6886_;
}
v_resetjp_6886_:
{
lean_object* v___x_6890_; 
if (v_isShared_6869_ == 0)
{
lean_ctor_set(v___x_6868_, 0, v_a_6885_);
v___x_6890_ = v___x_6868_;
goto v_reusejp_6889_;
}
else
{
lean_object* v_reuseFailAlloc_6894_; 
v_reuseFailAlloc_6894_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_6894_, 0, v_a_6885_);
lean_ctor_set(v_reuseFailAlloc_6894_, 1, v_trace_6865_);
lean_ctor_set(v_reuseFailAlloc_6894_, 2, v_buildTime_6866_);
lean_ctor_set_uint8(v_reuseFailAlloc_6894_, sizeof(void*)*3, v_action_6862_);
lean_ctor_set_uint8(v_reuseFailAlloc_6894_, sizeof(void*)*3 + 1, v_wantsRebuild_6863_);
lean_ctor_set_uint8(v_reuseFailAlloc_6894_, sizeof(void*)*3 + 2, v_canceled_6864_);
v___x_6890_ = v_reuseFailAlloc_6894_;
goto v_reusejp_6889_;
}
v_reusejp_6889_:
{
lean_object* v___x_6892_; 
if (v_isShared_6888_ == 0)
{
lean_ctor_set(v___x_6887_, 1, v___x_6890_);
v___x_6892_ = v___x_6887_;
goto v_reusejp_6891_;
}
else
{
lean_object* v_reuseFailAlloc_6893_; 
v_reuseFailAlloc_6893_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6893_, 0, v_a_6884_);
lean_ctor_set(v_reuseFailAlloc_6893_, 1, v___x_6890_);
v___x_6892_ = v_reuseFailAlloc_6893_;
goto v_reusejp_6891_;
}
v_reusejp_6891_:
{
return v___x_6892_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildStaticLib___lam__0___boxed(lean_object* v_libFile_6897_, lean_object* v_oFiles_6898_, lean_object* v_thin_6899_, lean_object* v___y_6900_, lean_object* v___y_6901_, lean_object* v___y_6902_, lean_object* v___y_6903_, lean_object* v___y_6904_, lean_object* v___y_6905_, lean_object* v___y_6906_){
_start:
{
uint8_t v_thin_boxed_6907_; lean_object* v_res_6908_; 
v_thin_boxed_6907_ = lean_unbox(v_thin_6899_);
v_res_6908_ = l_Lake_buildStaticLib___lam__0(v_libFile_6897_, v_oFiles_6898_, v_thin_boxed_6907_, v___y_6900_, v___y_6901_, v___y_6902_, v___y_6903_, v___y_6904_, v___y_6905_);
lean_dec_ref(v___y_6904_);
lean_dec_ref(v___y_6903_);
lean_dec(v___y_6902_);
lean_dec(v___y_6901_);
lean_dec_ref(v___y_6900_);
return v_res_6908_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildStaticLib___lam__1(lean_object* v_libFile_6910_, uint8_t v_thin_6911_, lean_object* v_oFiles_6912_, lean_object* v___y_6913_, lean_object* v___y_6914_, lean_object* v___y_6915_, lean_object* v___y_6916_, lean_object* v___y_6917_, lean_object* v___y_6918_){
_start:
{
lean_object* v___x_6920_; lean_object* v___f_6921_; uint8_t v___x_6922_; lean_object* v___x_6923_; uint8_t v___x_6924_; lean_object* v___x_6925_; 
v___x_6920_ = lean_box(v_thin_6911_);
lean_inc_ref(v_libFile_6910_);
v___f_6921_ = lean_alloc_closure((void*)(l_Lake_buildStaticLib___lam__0___boxed), 10, 3);
lean_closure_set(v___f_6921_, 0, v_libFile_6910_);
lean_closure_set(v___f_6921_, 1, v_oFiles_6912_);
lean_closure_set(v___f_6921_, 2, v___x_6920_);
v___x_6922_ = 0;
v___x_6923_ = ((lean_object*)(l_Lake_buildStaticLib___lam__1___closed__0));
v___x_6924_ = 1;
v___x_6925_ = l_Lake_buildArtifactUnlessUpToDate(v_libFile_6910_, v___f_6921_, v___x_6922_, v___x_6923_, v___x_6924_, v___x_6922_, v___x_6922_, v___y_6913_, v___y_6914_, v___y_6915_, v___y_6916_, v___y_6917_, v___y_6918_);
if (lean_ptr_tag(v___x_6925_) == 0)
{
lean_object* v_a_6926_; lean_object* v_a_6927_; lean_object* v___x_6929_; uint8_t v_isShared_6930_; uint8_t v_isSharedCheck_6935_; 
v_a_6926_ = lean_ctor_get(v___x_6925_, 0);
v_a_6927_ = lean_ctor_get(v___x_6925_, 1);
v_isSharedCheck_6935_ = !lean_is_exclusive(v___x_6925_);
if (v_isSharedCheck_6935_ == 0)
{
v___x_6929_ = v___x_6925_;
v_isShared_6930_ = v_isSharedCheck_6935_;
goto v_resetjp_6928_;
}
else
{
lean_inc(v_a_6927_);
lean_inc(v_a_6926_);
lean_dec(v___x_6925_);
v___x_6929_ = lean_box(0);
v_isShared_6930_ = v_isSharedCheck_6935_;
goto v_resetjp_6928_;
}
v_resetjp_6928_:
{
lean_object* v_path_6931_; lean_object* v___x_6933_; 
v_path_6931_ = lean_ctor_get(v_a_6926_, 1);
lean_inc_ref(v_path_6931_);
lean_dec(v_a_6926_);
if (v_isShared_6930_ == 0)
{
lean_ctor_set(v___x_6929_, 0, v_path_6931_);
v___x_6933_ = v___x_6929_;
goto v_reusejp_6932_;
}
else
{
lean_object* v_reuseFailAlloc_6934_; 
v_reuseFailAlloc_6934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6934_, 0, v_path_6931_);
lean_ctor_set(v_reuseFailAlloc_6934_, 1, v_a_6927_);
v___x_6933_ = v_reuseFailAlloc_6934_;
goto v_reusejp_6932_;
}
v_reusejp_6932_:
{
return v___x_6933_;
}
}
}
else
{
lean_object* v_a_6936_; lean_object* v_a_6937_; lean_object* v___x_6939_; uint8_t v_isShared_6940_; uint8_t v_isSharedCheck_6944_; 
v_a_6936_ = lean_ctor_get(v___x_6925_, 0);
v_a_6937_ = lean_ctor_get(v___x_6925_, 1);
v_isSharedCheck_6944_ = !lean_is_exclusive(v___x_6925_);
if (v_isSharedCheck_6944_ == 0)
{
v___x_6939_ = v___x_6925_;
v_isShared_6940_ = v_isSharedCheck_6944_;
goto v_resetjp_6938_;
}
else
{
lean_inc(v_a_6937_);
lean_inc(v_a_6936_);
lean_dec(v___x_6925_);
v___x_6939_ = lean_box(0);
v_isShared_6940_ = v_isSharedCheck_6944_;
goto v_resetjp_6938_;
}
v_resetjp_6938_:
{
lean_object* v___x_6942_; 
if (v_isShared_6940_ == 0)
{
v___x_6942_ = v___x_6939_;
goto v_reusejp_6941_;
}
else
{
lean_object* v_reuseFailAlloc_6943_; 
v_reuseFailAlloc_6943_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6943_, 0, v_a_6936_);
lean_ctor_set(v_reuseFailAlloc_6943_, 1, v_a_6937_);
v___x_6942_ = v_reuseFailAlloc_6943_;
goto v_reusejp_6941_;
}
v_reusejp_6941_:
{
return v___x_6942_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildStaticLib___lam__1___boxed(lean_object* v_libFile_6945_, lean_object* v_thin_6946_, lean_object* v_oFiles_6947_, lean_object* v___y_6948_, lean_object* v___y_6949_, lean_object* v___y_6950_, lean_object* v___y_6951_, lean_object* v___y_6952_, lean_object* v___y_6953_, lean_object* v___y_6954_){
_start:
{
uint8_t v_thin_boxed_6955_; lean_object* v_res_6956_; 
v_thin_boxed_6955_ = lean_unbox(v_thin_6946_);
v_res_6956_ = l_Lake_buildStaticLib___lam__1(v_libFile_6945_, v_thin_boxed_6955_, v_oFiles_6947_, v___y_6948_, v___y_6949_, v___y_6950_, v___y_6951_, v___y_6952_, v___y_6953_);
lean_dec_ref(v___y_6952_);
lean_dec_ref(v___y_6951_);
lean_dec(v___y_6950_);
lean_dec(v___y_6949_);
return v_res_6956_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildStaticLib(lean_object* v_libFile_6958_, lean_object* v_oFileJobs_6959_, uint8_t v_thin_6960_, lean_object* v_a_6961_, lean_object* v_a_6962_, lean_object* v_a_6963_, lean_object* v_a_6964_, lean_object* v_a_6965_, lean_object* v_a_6966_){
_start:
{
lean_object* v___x_6968_; lean_object* v___f_6969_; lean_object* v___x_6970_; lean_object* v___x_6971_; lean_object* v___x_6972_; lean_object* v___x_6973_; uint8_t v___x_6974_; lean_object* v___x_6975_; 
v___x_6968_ = lean_box(v_thin_6960_);
v___f_6969_ = lean_alloc_closure((void*)(l_Lake_buildStaticLib___lam__1___boxed), 10, 2);
lean_closure_set(v___f_6969_, 0, v_libFile_6958_);
lean_closure_set(v___f_6969_, 1, v___x_6968_);
v___x_6970_ = l_Lake_instDataKindFilePath;
v___x_6971_ = ((lean_object*)(l_Lake_buildStaticLib___closed__0));
v___x_6972_ = l_Lake_Job_collectArray___redArg(v_oFileJobs_6959_, v___x_6971_);
v___x_6973_ = lean_unsigned_to_nat(0u);
v___x_6974_ = 0;
v___x_6975_ = l_Lake_Job_mapM___redArg(v___x_6970_, v___x_6972_, v___f_6969_, v___x_6973_, v___x_6974_, v_a_6961_, v_a_6962_, v_a_6963_, v_a_6964_, v_a_6965_, v_a_6966_);
return v___x_6975_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildStaticLib___boxed(lean_object* v_libFile_6976_, lean_object* v_oFileJobs_6977_, lean_object* v_thin_6978_, lean_object* v_a_6979_, lean_object* v_a_6980_, lean_object* v_a_6981_, lean_object* v_a_6982_, lean_object* v_a_6983_, lean_object* v_a_6984_, lean_object* v_a_6985_){
_start:
{
uint8_t v_thin_boxed_6986_; lean_object* v_res_6987_; 
v_thin_boxed_6986_ = lean_unbox(v_thin_6978_);
v_res_6987_ = l_Lake_buildStaticLib(v_libFile_6976_, v_oFileJobs_6977_, v_thin_boxed_6986_, v_a_6979_, v_a_6980_, v_a_6981_, v_a_6982_, v_a_6983_, v_a_6984_);
lean_dec_ref(v_a_6984_);
lean_dec_ref(v_a_6983_);
lean_dec_ref(v_a_6982_);
lean_dec(v_a_6981_);
lean_dec(v_a_6980_);
lean_dec_ref(v_oFileJobs_6977_);
return v_res_6987_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__0(lean_object* v_as_6988_, size_t v_sz_6989_, size_t v_i_6990_, lean_object* v_b_6991_){
_start:
{
uint8_t v___x_6992_; 
v___x_6992_ = lean_usize_dec_lt(v_i_6990_, v_sz_6989_);
if (v___x_6992_ == 0)
{
return v_b_6991_;
}
else
{
lean_object* v_a_6993_; lean_object* v___x_6994_; size_t v___x_6995_; size_t v___x_6996_; 
v_a_6993_ = lean_array_uget_borrowed(v_as_6988_, v_i_6990_);
lean_inc(v_a_6993_);
v___x_6994_ = lean_array_push(v_b_6991_, v_a_6993_);
v___x_6995_ = ((size_t)1ULL);
v___x_6996_ = lean_usize_add(v_i_6990_, v___x_6995_);
v_i_6990_ = v___x_6996_;
v_b_6991_ = v___x_6994_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__0___boxed(lean_object* v_as_6998_, lean_object* v_sz_6999_, lean_object* v_i_7000_, lean_object* v_b_7001_){
_start:
{
size_t v_sz_boxed_7002_; size_t v_i_boxed_7003_; lean_object* v_res_7004_; 
v_sz_boxed_7002_ = lean_unbox_usize(v_sz_6999_);
lean_dec(v_sz_6999_);
v_i_boxed_7003_ = lean_unbox_usize(v_i_7000_);
lean_dec(v_i_7000_);
v_res_7004_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__0(v_as_6998_, v_sz_boxed_7002_, v_i_boxed_7003_, v_b_7001_);
lean_dec_ref(v_as_6998_);
return v_res_7004_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1(lean_object* v_as_7007_, size_t v_sz_7008_, size_t v_i_7009_, lean_object* v_b_7010_){
_start:
{
uint8_t v___x_7011_; 
v___x_7011_ = lean_usize_dec_lt(v_i_7009_, v_sz_7008_);
if (v___x_7011_ == 0)
{
return v_b_7010_;
}
else
{
lean_object* v_a_7012_; lean_object* v_args_7014_; lean_object* v___x_7022_; 
v_a_7012_ = lean_array_uget_borrowed(v_as_7007_, v_i_7009_);
lean_inc(v_a_7012_);
v___x_7022_ = l_Lake_Dynlib_dir_x3f(v_a_7012_);
if (lean_obj_tag(v___x_7022_) == 1)
{
lean_object* v_val_7023_; lean_object* v___x_7024_; lean_object* v___x_7025_; lean_object* v___x_7026_; 
v_val_7023_ = lean_ctor_get(v___x_7022_, 0);
lean_inc(v_val_7023_);
lean_dec_ref_known(v___x_7022_, 1);
v___x_7024_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1___closed__1));
v___x_7025_ = lean_string_append(v___x_7024_, v_val_7023_);
lean_dec(v_val_7023_);
v___x_7026_ = lean_array_push(v_b_7010_, v___x_7025_);
v_args_7014_ = v___x_7026_;
goto v___jp_7013_;
}
else
{
lean_dec(v___x_7022_);
v_args_7014_ = v_b_7010_;
goto v___jp_7013_;
}
v___jp_7013_:
{
lean_object* v_name_7015_; lean_object* v___x_7016_; lean_object* v___x_7017_; lean_object* v___x_7018_; size_t v___x_7019_; size_t v___x_7020_; 
v_name_7015_ = lean_ctor_get(v_a_7012_, 1);
v___x_7016_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1___closed__0));
v___x_7017_ = lean_string_append(v___x_7016_, v_name_7015_);
v___x_7018_ = lean_array_push(v_args_7014_, v___x_7017_);
v___x_7019_ = ((size_t)1ULL);
v___x_7020_ = lean_usize_add(v_i_7009_, v___x_7019_);
v_i_7009_ = v___x_7020_;
v_b_7010_ = v___x_7018_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1___boxed(lean_object* v_as_7027_, lean_object* v_sz_7028_, lean_object* v_i_7029_, lean_object* v_b_7030_){
_start:
{
size_t v_sz_boxed_7031_; size_t v_i_boxed_7032_; lean_object* v_res_7033_; 
v_sz_boxed_7031_ = lean_unbox_usize(v_sz_7028_);
lean_dec(v_sz_7028_);
v_i_boxed_7032_ = lean_unbox_usize(v_i_7029_);
lean_dec(v_i_7029_);
v_res_7033_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1(v_as_7027_, v_sz_boxed_7031_, v_i_boxed_7032_, v_b_7030_);
lean_dec_ref(v_as_7027_);
return v_res_7033_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_mkLinkObjArgs(lean_object* v_objs_7034_, lean_object* v_libs_7035_){
_start:
{
lean_object* v_args_7036_; size_t v_sz_7037_; size_t v___x_7038_; lean_object* v___x_7039_; size_t v_sz_7040_; lean_object* v___x_7041_; 
v_args_7036_ = ((lean_object*)(l_Lake_inputDir___lam__2___closed__0));
v_sz_7037_ = lean_array_size(v_objs_7034_);
v___x_7038_ = ((size_t)0ULL);
v___x_7039_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__0(v_objs_7034_, v_sz_7037_, v___x_7038_, v_args_7036_);
v_sz_7040_ = lean_array_size(v_libs_7035_);
v___x_7041_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1(v_libs_7035_, v_sz_7040_, v___x_7038_, v___x_7039_);
return v___x_7041_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_mkLinkObjArgs___boxed(lean_object* v_objs_7042_, lean_object* v_libs_7043_){
_start:
{
lean_object* v_res_7044_; 
v_res_7044_ = l___private_Lake_Build_Common_0__Lake_mkLinkObjArgs(v_objs_7042_, v_libs_7043_);
lean_dec_ref(v_libs_7043_);
lean_dec_ref(v_objs_7042_);
return v_res_7044_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__0___redArg(lean_object* v_k_7045_, lean_object* v_t_7046_){
_start:
{
if (!lean_is_scalar(v_t_7046_))
{
lean_object* v_k_7047_; lean_object* v_l_7048_; lean_object* v_r_7049_; uint8_t v___x_7050_; 
v_k_7047_ = lean_ctor_get(v_t_7046_, 1);
v_l_7048_ = lean_ctor_get(v_t_7046_, 3);
v_r_7049_ = lean_ctor_get(v_t_7046_, 4);
v___x_7050_ = lean_string_compare(v_k_7045_, v_k_7047_);
switch(v___x_7050_)
{
case 0:
{
v_t_7046_ = v_l_7048_;
goto _start;
}
case 1:
{
uint8_t v___x_7052_; 
v___x_7052_ = 1;
return v___x_7052_;
}
case 2:
{
v_t_7046_ = v_r_7049_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_7054_; 
v___x_7054_ = 0;
return v___x_7054_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__0___redArg___boxed(lean_object* v_k_7055_, lean_object* v_t_7056_){
_start:
{
uint8_t v_res_7057_; lean_object* v_r_7058_; 
v_res_7057_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__0___redArg(v_k_7055_, v_t_7056_);
lean_dec(v_t_7056_);
lean_dec_ref(v_k_7055_);
v_r_7058_ = lean_box(v_res_7057_);
return v_r_7058_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__1(lean_object* v_a_7059_, lean_object* v_x_7060_){
_start:
{
if (!lean_is_scalar(v_x_7060_))
{
lean_object* v_head_7062_; lean_object* v_tail_7063_; uint8_t v___x_7064_; 
v_head_7062_ = lean_ctor_get(v_x_7060_, 0);
v_tail_7063_ = lean_ctor_get(v_x_7060_, 1);
v___x_7064_ = lean_string_dec_eq(v_a_7059_, v_head_7062_);
if (v___x_7064_ == 0)
{
v_x_7060_ = v_tail_7063_;
goto _start;
}
else
{
return v___x_7064_;
}
}
else
{
uint8_t v___x_7061_; 
v___x_7061_ = 0;
return v___x_7061_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__1___boxed(lean_object* v_a_7066_, lean_object* v_x_7067_){
_start:
{
uint8_t v_res_7068_; lean_object* v_r_7069_; 
v_res_7068_ = l_List_elem___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__1(v_a_7066_, v_x_7067_);
lean_dec(v_x_7067_);
lean_dec_ref(v_a_7066_);
v_r_7069_ = lean_box(v_res_7068_);
return v_r_7069_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__3___redArg(lean_object* v_k_7070_, lean_object* v_v_7071_, lean_object* v_t_7072_){
_start:
{
if (!lean_is_scalar(v_t_7072_))
{
lean_object* v_size_7073_; lean_object* v_k_7074_; lean_object* v_v_7075_; lean_object* v_l_7076_; lean_object* v_r_7077_; lean_object* v___x_7079_; uint8_t v_isShared_7080_; uint8_t v_isSharedCheck_7339_; 
v_size_7073_ = lean_ctor_get(v_t_7072_, 0);
v_k_7074_ = lean_ctor_get(v_t_7072_, 1);
v_v_7075_ = lean_ctor_get(v_t_7072_, 2);
v_l_7076_ = lean_ctor_get(v_t_7072_, 3);
v_r_7077_ = lean_ctor_get(v_t_7072_, 4);
v_isSharedCheck_7339_ = !lean_is_exclusive(v_t_7072_);
if (v_isSharedCheck_7339_ == 0)
{
v___x_7079_ = v_t_7072_;
v_isShared_7080_ = v_isSharedCheck_7339_;
goto v_resetjp_7078_;
}
else
{
lean_inc(v_r_7077_);
lean_inc(v_l_7076_);
lean_inc(v_v_7075_);
lean_inc(v_k_7074_);
lean_inc(v_size_7073_);
lean_dec(v_t_7072_);
v___x_7079_ = lean_box(0);
v_isShared_7080_ = v_isSharedCheck_7339_;
goto v_resetjp_7078_;
}
v_resetjp_7078_:
{
uint8_t v___x_7081_; 
v___x_7081_ = lean_string_compare(v_k_7070_, v_k_7074_);
switch(v___x_7081_)
{
case 0:
{
lean_object* v_impl_7082_; lean_object* v___x_7083_; 
lean_dec(v_size_7073_);
v_impl_7082_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__3___redArg(v_k_7070_, v_v_7071_, v_l_7076_);
v___x_7083_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_7077_))
{
lean_object* v_size_7084_; lean_object* v_size_7085_; lean_object* v_k_7086_; lean_object* v_v_7087_; lean_object* v_l_7088_; lean_object* v_r_7089_; lean_object* v___x_7090_; lean_object* v___x_7091_; uint8_t v___x_7092_; 
v_size_7084_ = lean_ctor_get(v_r_7077_, 0);
v_size_7085_ = lean_ctor_get(v_impl_7082_, 0);
v_k_7086_ = lean_ctor_get(v_impl_7082_, 1);
v_v_7087_ = lean_ctor_get(v_impl_7082_, 2);
v_l_7088_ = lean_ctor_get(v_impl_7082_, 3);
v_r_7089_ = lean_ctor_get(v_impl_7082_, 4);
lean_inc(v_r_7089_);
v___x_7090_ = lean_unsigned_to_nat(3u);
v___x_7091_ = lean_nat_mul(v___x_7090_, v_size_7084_);
v___x_7092_ = lean_nat_dec_lt(v___x_7091_, v_size_7085_);
lean_dec(v___x_7091_);
if (v___x_7092_ == 0)
{
lean_object* v___x_7093_; lean_object* v___x_7094_; lean_object* v___x_7096_; 
lean_dec(v_r_7089_);
v___x_7093_ = lean_nat_add(v___x_7083_, v_size_7085_);
v___x_7094_ = lean_nat_add(v___x_7093_, v_size_7084_);
lean_dec(v___x_7093_);
if (v_isShared_7080_ == 0)
{
lean_ctor_set(v___x_7079_, 3, v_impl_7082_);
lean_ctor_set(v___x_7079_, 0, v___x_7094_);
v___x_7096_ = v___x_7079_;
goto v_reusejp_7095_;
}
else
{
lean_object* v_reuseFailAlloc_7097_; 
v_reuseFailAlloc_7097_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7097_, 0, v___x_7094_);
lean_ctor_set(v_reuseFailAlloc_7097_, 1, v_k_7074_);
lean_ctor_set(v_reuseFailAlloc_7097_, 2, v_v_7075_);
lean_ctor_set(v_reuseFailAlloc_7097_, 3, v_impl_7082_);
lean_ctor_set(v_reuseFailAlloc_7097_, 4, v_r_7077_);
v___x_7096_ = v_reuseFailAlloc_7097_;
goto v_reusejp_7095_;
}
v_reusejp_7095_:
{
return v___x_7096_;
}
}
else
{
lean_object* v___x_7099_; uint8_t v_isShared_7100_; uint8_t v_isSharedCheck_7154_; 
lean_inc(v_l_7088_);
lean_inc(v_v_7087_);
lean_inc(v_k_7086_);
lean_inc(v_size_7085_);
v_isSharedCheck_7154_ = !lean_is_exclusive(v_impl_7082_);
if (v_isSharedCheck_7154_ == 0)
{
lean_object* v_unused_7155_; lean_object* v_unused_7156_; lean_object* v_unused_7157_; lean_object* v_unused_7158_; lean_object* v_unused_7159_; 
v_unused_7155_ = lean_ctor_get(v_impl_7082_, 4);
lean_dec(v_unused_7155_);
v_unused_7156_ = lean_ctor_get(v_impl_7082_, 3);
lean_dec(v_unused_7156_);
v_unused_7157_ = lean_ctor_get(v_impl_7082_, 2);
lean_dec(v_unused_7157_);
v_unused_7158_ = lean_ctor_get(v_impl_7082_, 1);
lean_dec(v_unused_7158_);
v_unused_7159_ = lean_ctor_get(v_impl_7082_, 0);
lean_dec(v_unused_7159_);
v___x_7099_ = v_impl_7082_;
v_isShared_7100_ = v_isSharedCheck_7154_;
goto v_resetjp_7098_;
}
else
{
lean_dec(v_impl_7082_);
v___x_7099_ = lean_box(0);
v_isShared_7100_ = v_isSharedCheck_7154_;
goto v_resetjp_7098_;
}
v_resetjp_7098_:
{
lean_object* v_size_7101_; lean_object* v_size_7102_; lean_object* v_k_7103_; lean_object* v_v_7104_; lean_object* v_l_7105_; lean_object* v_r_7106_; lean_object* v___x_7107_; lean_object* v___x_7108_; uint8_t v___x_7109_; 
v_size_7101_ = lean_ctor_get(v_l_7088_, 0);
v_size_7102_ = lean_ctor_get(v_r_7089_, 0);
v_k_7103_ = lean_ctor_get(v_r_7089_, 1);
v_v_7104_ = lean_ctor_get(v_r_7089_, 2);
v_l_7105_ = lean_ctor_get(v_r_7089_, 3);
v_r_7106_ = lean_ctor_get(v_r_7089_, 4);
v___x_7107_ = lean_unsigned_to_nat(2u);
v___x_7108_ = lean_nat_mul(v___x_7107_, v_size_7101_);
v___x_7109_ = lean_nat_dec_lt(v_size_7102_, v___x_7108_);
lean_dec(v___x_7108_);
if (v___x_7109_ == 0)
{
lean_object* v___x_7111_; uint8_t v_isShared_7112_; uint8_t v_isSharedCheck_7138_; 
lean_inc(v_r_7106_);
lean_inc(v_l_7105_);
lean_inc(v_v_7104_);
lean_inc(v_k_7103_);
v_isSharedCheck_7138_ = !lean_is_exclusive(v_r_7089_);
if (v_isSharedCheck_7138_ == 0)
{
lean_object* v_unused_7139_; lean_object* v_unused_7140_; lean_object* v_unused_7141_; lean_object* v_unused_7142_; lean_object* v_unused_7143_; 
v_unused_7139_ = lean_ctor_get(v_r_7089_, 4);
lean_dec(v_unused_7139_);
v_unused_7140_ = lean_ctor_get(v_r_7089_, 3);
lean_dec(v_unused_7140_);
v_unused_7141_ = lean_ctor_get(v_r_7089_, 2);
lean_dec(v_unused_7141_);
v_unused_7142_ = lean_ctor_get(v_r_7089_, 1);
lean_dec(v_unused_7142_);
v_unused_7143_ = lean_ctor_get(v_r_7089_, 0);
lean_dec(v_unused_7143_);
v___x_7111_ = v_r_7089_;
v_isShared_7112_ = v_isSharedCheck_7138_;
goto v_resetjp_7110_;
}
else
{
lean_dec(v_r_7089_);
v___x_7111_ = lean_box(0);
v_isShared_7112_ = v_isSharedCheck_7138_;
goto v_resetjp_7110_;
}
v_resetjp_7110_:
{
lean_object* v___x_7113_; lean_object* v___x_7114_; lean_object* v___y_7116_; lean_object* v___y_7117_; lean_object* v___y_7118_; lean_object* v___x_7126_; lean_object* v___y_7128_; 
v___x_7113_ = lean_nat_add(v___x_7083_, v_size_7085_);
lean_dec(v_size_7085_);
v___x_7114_ = lean_nat_add(v___x_7113_, v_size_7084_);
lean_dec(v___x_7113_);
v___x_7126_ = lean_nat_add(v___x_7083_, v_size_7101_);
if (!lean_is_scalar(v_l_7105_))
{
lean_object* v_size_7136_; 
v_size_7136_ = lean_ctor_get(v_l_7105_, 0);
lean_inc(v_size_7136_);
v___y_7128_ = v_size_7136_;
goto v___jp_7127_;
}
else
{
lean_object* v___x_7137_; 
v___x_7137_ = lean_unsigned_to_nat(0u);
v___y_7128_ = v___x_7137_;
goto v___jp_7127_;
}
v___jp_7115_:
{
lean_object* v___x_7119_; lean_object* v___x_7121_; 
v___x_7119_ = lean_nat_add(v___y_7117_, v___y_7118_);
lean_dec(v___y_7118_);
lean_dec(v___y_7117_);
if (v_isShared_7112_ == 0)
{
lean_ctor_set(v___x_7111_, 4, v_r_7077_);
lean_ctor_set(v___x_7111_, 3, v_r_7106_);
lean_ctor_set(v___x_7111_, 2, v_v_7075_);
lean_ctor_set(v___x_7111_, 1, v_k_7074_);
lean_ctor_set(v___x_7111_, 0, v___x_7119_);
v___x_7121_ = v___x_7111_;
goto v_reusejp_7120_;
}
else
{
lean_object* v_reuseFailAlloc_7125_; 
v_reuseFailAlloc_7125_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7125_, 0, v___x_7119_);
lean_ctor_set(v_reuseFailAlloc_7125_, 1, v_k_7074_);
lean_ctor_set(v_reuseFailAlloc_7125_, 2, v_v_7075_);
lean_ctor_set(v_reuseFailAlloc_7125_, 3, v_r_7106_);
lean_ctor_set(v_reuseFailAlloc_7125_, 4, v_r_7077_);
v___x_7121_ = v_reuseFailAlloc_7125_;
goto v_reusejp_7120_;
}
v_reusejp_7120_:
{
lean_object* v___x_7123_; 
if (v_isShared_7100_ == 0)
{
lean_ctor_set(v___x_7099_, 4, v___x_7121_);
lean_ctor_set(v___x_7099_, 3, v___y_7116_);
lean_ctor_set(v___x_7099_, 2, v_v_7104_);
lean_ctor_set(v___x_7099_, 1, v_k_7103_);
lean_ctor_set(v___x_7099_, 0, v___x_7114_);
v___x_7123_ = v___x_7099_;
goto v_reusejp_7122_;
}
else
{
lean_object* v_reuseFailAlloc_7124_; 
v_reuseFailAlloc_7124_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7124_, 0, v___x_7114_);
lean_ctor_set(v_reuseFailAlloc_7124_, 1, v_k_7103_);
lean_ctor_set(v_reuseFailAlloc_7124_, 2, v_v_7104_);
lean_ctor_set(v_reuseFailAlloc_7124_, 3, v___y_7116_);
lean_ctor_set(v_reuseFailAlloc_7124_, 4, v___x_7121_);
v___x_7123_ = v_reuseFailAlloc_7124_;
goto v_reusejp_7122_;
}
v_reusejp_7122_:
{
return v___x_7123_;
}
}
}
v___jp_7127_:
{
lean_object* v___x_7129_; lean_object* v___x_7131_; 
v___x_7129_ = lean_nat_add(v___x_7126_, v___y_7128_);
lean_dec(v___y_7128_);
lean_dec(v___x_7126_);
if (v_isShared_7080_ == 0)
{
lean_ctor_set(v___x_7079_, 4, v_l_7105_);
lean_ctor_set(v___x_7079_, 3, v_l_7088_);
lean_ctor_set(v___x_7079_, 2, v_v_7087_);
lean_ctor_set(v___x_7079_, 1, v_k_7086_);
lean_ctor_set(v___x_7079_, 0, v___x_7129_);
v___x_7131_ = v___x_7079_;
goto v_reusejp_7130_;
}
else
{
lean_object* v_reuseFailAlloc_7135_; 
v_reuseFailAlloc_7135_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7135_, 0, v___x_7129_);
lean_ctor_set(v_reuseFailAlloc_7135_, 1, v_k_7086_);
lean_ctor_set(v_reuseFailAlloc_7135_, 2, v_v_7087_);
lean_ctor_set(v_reuseFailAlloc_7135_, 3, v_l_7088_);
lean_ctor_set(v_reuseFailAlloc_7135_, 4, v_l_7105_);
v___x_7131_ = v_reuseFailAlloc_7135_;
goto v_reusejp_7130_;
}
v_reusejp_7130_:
{
lean_object* v___x_7132_; 
v___x_7132_ = lean_nat_add(v___x_7083_, v_size_7084_);
if (!lean_is_scalar(v_r_7106_))
{
lean_object* v_size_7133_; 
v_size_7133_ = lean_ctor_get(v_r_7106_, 0);
lean_inc(v_size_7133_);
v___y_7116_ = v___x_7131_;
v___y_7117_ = v___x_7132_;
v___y_7118_ = v_size_7133_;
goto v___jp_7115_;
}
else
{
lean_object* v___x_7134_; 
v___x_7134_ = lean_unsigned_to_nat(0u);
v___y_7116_ = v___x_7131_;
v___y_7117_ = v___x_7132_;
v___y_7118_ = v___x_7134_;
goto v___jp_7115_;
}
}
}
}
}
else
{
lean_object* v___x_7144_; lean_object* v___x_7145_; lean_object* v___x_7146_; lean_object* v___x_7147_; lean_object* v___x_7149_; 
v___x_7144_ = lean_nat_add(v___x_7083_, v_size_7085_);
lean_dec(v_size_7085_);
v___x_7145_ = lean_nat_add(v___x_7144_, v_size_7084_);
lean_dec(v___x_7144_);
v___x_7146_ = lean_nat_add(v___x_7083_, v_size_7084_);
v___x_7147_ = lean_nat_add(v___x_7146_, v_size_7102_);
lean_dec(v___x_7146_);
if (v_isShared_7100_ == 0)
{
lean_ctor_set(v___x_7099_, 4, v_r_7077_);
lean_ctor_set(v___x_7099_, 3, v_r_7089_);
lean_ctor_set(v___x_7099_, 2, v_v_7075_);
lean_ctor_set(v___x_7099_, 1, v_k_7074_);
lean_ctor_set(v___x_7099_, 0, v___x_7147_);
v___x_7149_ = v___x_7099_;
goto v_reusejp_7148_;
}
else
{
lean_object* v_reuseFailAlloc_7153_; 
v_reuseFailAlloc_7153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7153_, 0, v___x_7147_);
lean_ctor_set(v_reuseFailAlloc_7153_, 1, v_k_7074_);
lean_ctor_set(v_reuseFailAlloc_7153_, 2, v_v_7075_);
lean_ctor_set(v_reuseFailAlloc_7153_, 3, v_r_7089_);
lean_ctor_set(v_reuseFailAlloc_7153_, 4, v_r_7077_);
v___x_7149_ = v_reuseFailAlloc_7153_;
goto v_reusejp_7148_;
}
v_reusejp_7148_:
{
lean_object* v___x_7151_; 
if (v_isShared_7080_ == 0)
{
lean_ctor_set(v___x_7079_, 4, v___x_7149_);
lean_ctor_set(v___x_7079_, 3, v_l_7088_);
lean_ctor_set(v___x_7079_, 2, v_v_7087_);
lean_ctor_set(v___x_7079_, 1, v_k_7086_);
lean_ctor_set(v___x_7079_, 0, v___x_7145_);
v___x_7151_ = v___x_7079_;
goto v_reusejp_7150_;
}
else
{
lean_object* v_reuseFailAlloc_7152_; 
v_reuseFailAlloc_7152_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7152_, 0, v___x_7145_);
lean_ctor_set(v_reuseFailAlloc_7152_, 1, v_k_7086_);
lean_ctor_set(v_reuseFailAlloc_7152_, 2, v_v_7087_);
lean_ctor_set(v_reuseFailAlloc_7152_, 3, v_l_7088_);
lean_ctor_set(v_reuseFailAlloc_7152_, 4, v___x_7149_);
v___x_7151_ = v_reuseFailAlloc_7152_;
goto v_reusejp_7150_;
}
v_reusejp_7150_:
{
return v___x_7151_;
}
}
}
}
}
}
else
{
lean_object* v_l_7160_; 
v_l_7160_ = lean_ctor_get(v_impl_7082_, 3);
if (!lean_is_scalar(v_l_7160_))
{
lean_object* v_r_7161_; lean_object* v_k_7162_; lean_object* v_v_7163_; lean_object* v___x_7165_; uint8_t v_isShared_7166_; uint8_t v_isSharedCheck_7174_; 
lean_inc_ref(v_l_7160_);
v_r_7161_ = lean_ctor_get(v_impl_7082_, 4);
v_k_7162_ = lean_ctor_get(v_impl_7082_, 1);
v_v_7163_ = lean_ctor_get(v_impl_7082_, 2);
v_isSharedCheck_7174_ = !lean_is_exclusive(v_impl_7082_);
if (v_isSharedCheck_7174_ == 0)
{
lean_object* v_unused_7175_; lean_object* v_unused_7176_; 
v_unused_7175_ = lean_ctor_get(v_impl_7082_, 3);
lean_dec(v_unused_7175_);
v_unused_7176_ = lean_ctor_get(v_impl_7082_, 0);
lean_dec(v_unused_7176_);
v___x_7165_ = v_impl_7082_;
v_isShared_7166_ = v_isSharedCheck_7174_;
goto v_resetjp_7164_;
}
else
{
lean_inc(v_r_7161_);
lean_inc(v_v_7163_);
lean_inc(v_k_7162_);
lean_dec(v_impl_7082_);
v___x_7165_ = lean_box(0);
v_isShared_7166_ = v_isSharedCheck_7174_;
goto v_resetjp_7164_;
}
v_resetjp_7164_:
{
lean_object* v___x_7167_; lean_object* v___x_7169_; 
v___x_7167_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_7161_);
if (v_isShared_7166_ == 0)
{
lean_ctor_set(v___x_7165_, 3, v_r_7161_);
lean_ctor_set(v___x_7165_, 2, v_v_7075_);
lean_ctor_set(v___x_7165_, 1, v_k_7074_);
lean_ctor_set(v___x_7165_, 0, v___x_7083_);
v___x_7169_ = v___x_7165_;
goto v_reusejp_7168_;
}
else
{
lean_object* v_reuseFailAlloc_7173_; 
v_reuseFailAlloc_7173_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7173_, 0, v___x_7083_);
lean_ctor_set(v_reuseFailAlloc_7173_, 1, v_k_7074_);
lean_ctor_set(v_reuseFailAlloc_7173_, 2, v_v_7075_);
lean_ctor_set(v_reuseFailAlloc_7173_, 3, v_r_7161_);
lean_ctor_set(v_reuseFailAlloc_7173_, 4, v_r_7161_);
v___x_7169_ = v_reuseFailAlloc_7173_;
goto v_reusejp_7168_;
}
v_reusejp_7168_:
{
lean_object* v___x_7171_; 
if (v_isShared_7080_ == 0)
{
lean_ctor_set(v___x_7079_, 4, v___x_7169_);
lean_ctor_set(v___x_7079_, 3, v_l_7160_);
lean_ctor_set(v___x_7079_, 2, v_v_7163_);
lean_ctor_set(v___x_7079_, 1, v_k_7162_);
lean_ctor_set(v___x_7079_, 0, v___x_7167_);
v___x_7171_ = v___x_7079_;
goto v_reusejp_7170_;
}
else
{
lean_object* v_reuseFailAlloc_7172_; 
v_reuseFailAlloc_7172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7172_, 0, v___x_7167_);
lean_ctor_set(v_reuseFailAlloc_7172_, 1, v_k_7162_);
lean_ctor_set(v_reuseFailAlloc_7172_, 2, v_v_7163_);
lean_ctor_set(v_reuseFailAlloc_7172_, 3, v_l_7160_);
lean_ctor_set(v_reuseFailAlloc_7172_, 4, v___x_7169_);
v___x_7171_ = v_reuseFailAlloc_7172_;
goto v_reusejp_7170_;
}
v_reusejp_7170_:
{
return v___x_7171_;
}
}
}
}
else
{
lean_object* v_r_7177_; 
v_r_7177_ = lean_ctor_get(v_impl_7082_, 4);
lean_inc(v_r_7177_);
if (!lean_is_scalar(v_r_7177_))
{
lean_object* v_k_7178_; lean_object* v_v_7179_; lean_object* v___x_7181_; uint8_t v_isShared_7182_; uint8_t v_isSharedCheck_7202_; 
lean_inc(v_l_7160_);
v_k_7178_ = lean_ctor_get(v_impl_7082_, 1);
v_v_7179_ = lean_ctor_get(v_impl_7082_, 2);
v_isSharedCheck_7202_ = !lean_is_exclusive(v_impl_7082_);
if (v_isSharedCheck_7202_ == 0)
{
lean_object* v_unused_7203_; lean_object* v_unused_7204_; lean_object* v_unused_7205_; 
v_unused_7203_ = lean_ctor_get(v_impl_7082_, 4);
lean_dec(v_unused_7203_);
v_unused_7204_ = lean_ctor_get(v_impl_7082_, 3);
lean_dec(v_unused_7204_);
v_unused_7205_ = lean_ctor_get(v_impl_7082_, 0);
lean_dec(v_unused_7205_);
v___x_7181_ = v_impl_7082_;
v_isShared_7182_ = v_isSharedCheck_7202_;
goto v_resetjp_7180_;
}
else
{
lean_inc(v_v_7179_);
lean_inc(v_k_7178_);
lean_dec(v_impl_7082_);
v___x_7181_ = lean_box(0);
v_isShared_7182_ = v_isSharedCheck_7202_;
goto v_resetjp_7180_;
}
v_resetjp_7180_:
{
lean_object* v_k_7183_; lean_object* v_v_7184_; lean_object* v___x_7186_; uint8_t v_isShared_7187_; uint8_t v_isSharedCheck_7198_; 
v_k_7183_ = lean_ctor_get(v_r_7177_, 1);
v_v_7184_ = lean_ctor_get(v_r_7177_, 2);
v_isSharedCheck_7198_ = !lean_is_exclusive(v_r_7177_);
if (v_isSharedCheck_7198_ == 0)
{
lean_object* v_unused_7199_; lean_object* v_unused_7200_; lean_object* v_unused_7201_; 
v_unused_7199_ = lean_ctor_get(v_r_7177_, 4);
lean_dec(v_unused_7199_);
v_unused_7200_ = lean_ctor_get(v_r_7177_, 3);
lean_dec(v_unused_7200_);
v_unused_7201_ = lean_ctor_get(v_r_7177_, 0);
lean_dec(v_unused_7201_);
v___x_7186_ = v_r_7177_;
v_isShared_7187_ = v_isSharedCheck_7198_;
goto v_resetjp_7185_;
}
else
{
lean_inc(v_v_7184_);
lean_inc(v_k_7183_);
lean_dec(v_r_7177_);
v___x_7186_ = lean_box(0);
v_isShared_7187_ = v_isSharedCheck_7198_;
goto v_resetjp_7185_;
}
v_resetjp_7185_:
{
lean_object* v___x_7188_; lean_object* v___x_7190_; 
v___x_7188_ = lean_unsigned_to_nat(3u);
if (v_isShared_7187_ == 0)
{
lean_ctor_set(v___x_7186_, 4, v_l_7160_);
lean_ctor_set(v___x_7186_, 3, v_l_7160_);
lean_ctor_set(v___x_7186_, 2, v_v_7179_);
lean_ctor_set(v___x_7186_, 1, v_k_7178_);
lean_ctor_set(v___x_7186_, 0, v___x_7083_);
v___x_7190_ = v___x_7186_;
goto v_reusejp_7189_;
}
else
{
lean_object* v_reuseFailAlloc_7197_; 
v_reuseFailAlloc_7197_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7197_, 0, v___x_7083_);
lean_ctor_set(v_reuseFailAlloc_7197_, 1, v_k_7178_);
lean_ctor_set(v_reuseFailAlloc_7197_, 2, v_v_7179_);
lean_ctor_set(v_reuseFailAlloc_7197_, 3, v_l_7160_);
lean_ctor_set(v_reuseFailAlloc_7197_, 4, v_l_7160_);
v___x_7190_ = v_reuseFailAlloc_7197_;
goto v_reusejp_7189_;
}
v_reusejp_7189_:
{
lean_object* v___x_7192_; 
if (v_isShared_7182_ == 0)
{
lean_ctor_set(v___x_7181_, 4, v_l_7160_);
lean_ctor_set(v___x_7181_, 2, v_v_7075_);
lean_ctor_set(v___x_7181_, 1, v_k_7074_);
lean_ctor_set(v___x_7181_, 0, v___x_7083_);
v___x_7192_ = v___x_7181_;
goto v_reusejp_7191_;
}
else
{
lean_object* v_reuseFailAlloc_7196_; 
v_reuseFailAlloc_7196_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7196_, 0, v___x_7083_);
lean_ctor_set(v_reuseFailAlloc_7196_, 1, v_k_7074_);
lean_ctor_set(v_reuseFailAlloc_7196_, 2, v_v_7075_);
lean_ctor_set(v_reuseFailAlloc_7196_, 3, v_l_7160_);
lean_ctor_set(v_reuseFailAlloc_7196_, 4, v_l_7160_);
v___x_7192_ = v_reuseFailAlloc_7196_;
goto v_reusejp_7191_;
}
v_reusejp_7191_:
{
lean_object* v___x_7194_; 
if (v_isShared_7080_ == 0)
{
lean_ctor_set(v___x_7079_, 4, v___x_7192_);
lean_ctor_set(v___x_7079_, 3, v___x_7190_);
lean_ctor_set(v___x_7079_, 2, v_v_7184_);
lean_ctor_set(v___x_7079_, 1, v_k_7183_);
lean_ctor_set(v___x_7079_, 0, v___x_7188_);
v___x_7194_ = v___x_7079_;
goto v_reusejp_7193_;
}
else
{
lean_object* v_reuseFailAlloc_7195_; 
v_reuseFailAlloc_7195_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7195_, 0, v___x_7188_);
lean_ctor_set(v_reuseFailAlloc_7195_, 1, v_k_7183_);
lean_ctor_set(v_reuseFailAlloc_7195_, 2, v_v_7184_);
lean_ctor_set(v_reuseFailAlloc_7195_, 3, v___x_7190_);
lean_ctor_set(v_reuseFailAlloc_7195_, 4, v___x_7192_);
v___x_7194_ = v_reuseFailAlloc_7195_;
goto v_reusejp_7193_;
}
v_reusejp_7193_:
{
return v___x_7194_;
}
}
}
}
}
}
else
{
lean_object* v___x_7206_; lean_object* v___x_7208_; 
v___x_7206_ = lean_unsigned_to_nat(2u);
if (v_isShared_7080_ == 0)
{
lean_ctor_set(v___x_7079_, 4, v_r_7177_);
lean_ctor_set(v___x_7079_, 3, v_impl_7082_);
lean_ctor_set(v___x_7079_, 0, v___x_7206_);
v___x_7208_ = v___x_7079_;
goto v_reusejp_7207_;
}
else
{
lean_object* v_reuseFailAlloc_7209_; 
v_reuseFailAlloc_7209_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7209_, 0, v___x_7206_);
lean_ctor_set(v_reuseFailAlloc_7209_, 1, v_k_7074_);
lean_ctor_set(v_reuseFailAlloc_7209_, 2, v_v_7075_);
lean_ctor_set(v_reuseFailAlloc_7209_, 3, v_impl_7082_);
lean_ctor_set(v_reuseFailAlloc_7209_, 4, v_r_7177_);
v___x_7208_ = v_reuseFailAlloc_7209_;
goto v_reusejp_7207_;
}
v_reusejp_7207_:
{
return v___x_7208_;
}
}
}
}
}
case 1:
{
lean_object* v___x_7211_; 
lean_dec(v_v_7075_);
lean_dec(v_k_7074_);
if (v_isShared_7080_ == 0)
{
lean_ctor_set(v___x_7079_, 2, v_v_7071_);
lean_ctor_set(v___x_7079_, 1, v_k_7070_);
v___x_7211_ = v___x_7079_;
goto v_reusejp_7210_;
}
else
{
lean_object* v_reuseFailAlloc_7212_; 
v_reuseFailAlloc_7212_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7212_, 0, v_size_7073_);
lean_ctor_set(v_reuseFailAlloc_7212_, 1, v_k_7070_);
lean_ctor_set(v_reuseFailAlloc_7212_, 2, v_v_7071_);
lean_ctor_set(v_reuseFailAlloc_7212_, 3, v_l_7076_);
lean_ctor_set(v_reuseFailAlloc_7212_, 4, v_r_7077_);
v___x_7211_ = v_reuseFailAlloc_7212_;
goto v_reusejp_7210_;
}
v_reusejp_7210_:
{
return v___x_7211_;
}
}
case 2:
{
lean_object* v_impl_7213_; lean_object* v___x_7214_; 
lean_dec(v_size_7073_);
v_impl_7213_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__3___redArg(v_k_7070_, v_v_7071_, v_r_7077_);
v___x_7214_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_7076_))
{
lean_object* v_size_7215_; lean_object* v_size_7216_; lean_object* v_k_7217_; lean_object* v_v_7218_; lean_object* v_l_7219_; lean_object* v_r_7220_; lean_object* v___x_7221_; lean_object* v___x_7222_; uint8_t v___x_7223_; 
v_size_7215_ = lean_ctor_get(v_l_7076_, 0);
v_size_7216_ = lean_ctor_get(v_impl_7213_, 0);
v_k_7217_ = lean_ctor_get(v_impl_7213_, 1);
v_v_7218_ = lean_ctor_get(v_impl_7213_, 2);
v_l_7219_ = lean_ctor_get(v_impl_7213_, 3);
lean_inc(v_l_7219_);
v_r_7220_ = lean_ctor_get(v_impl_7213_, 4);
v___x_7221_ = lean_unsigned_to_nat(3u);
v___x_7222_ = lean_nat_mul(v___x_7221_, v_size_7215_);
v___x_7223_ = lean_nat_dec_lt(v___x_7222_, v_size_7216_);
lean_dec(v___x_7222_);
if (v___x_7223_ == 0)
{
lean_object* v___x_7224_; lean_object* v___x_7225_; lean_object* v___x_7227_; 
lean_dec(v_l_7219_);
v___x_7224_ = lean_nat_add(v___x_7214_, v_size_7215_);
v___x_7225_ = lean_nat_add(v___x_7224_, v_size_7216_);
lean_dec(v___x_7224_);
if (v_isShared_7080_ == 0)
{
lean_ctor_set(v___x_7079_, 4, v_impl_7213_);
lean_ctor_set(v___x_7079_, 0, v___x_7225_);
v___x_7227_ = v___x_7079_;
goto v_reusejp_7226_;
}
else
{
lean_object* v_reuseFailAlloc_7228_; 
v_reuseFailAlloc_7228_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7228_, 0, v___x_7225_);
lean_ctor_set(v_reuseFailAlloc_7228_, 1, v_k_7074_);
lean_ctor_set(v_reuseFailAlloc_7228_, 2, v_v_7075_);
lean_ctor_set(v_reuseFailAlloc_7228_, 3, v_l_7076_);
lean_ctor_set(v_reuseFailAlloc_7228_, 4, v_impl_7213_);
v___x_7227_ = v_reuseFailAlloc_7228_;
goto v_reusejp_7226_;
}
v_reusejp_7226_:
{
return v___x_7227_;
}
}
else
{
lean_object* v___x_7230_; uint8_t v_isShared_7231_; uint8_t v_isSharedCheck_7283_; 
lean_inc(v_r_7220_);
lean_inc(v_v_7218_);
lean_inc(v_k_7217_);
lean_inc(v_size_7216_);
v_isSharedCheck_7283_ = !lean_is_exclusive(v_impl_7213_);
if (v_isSharedCheck_7283_ == 0)
{
lean_object* v_unused_7284_; lean_object* v_unused_7285_; lean_object* v_unused_7286_; lean_object* v_unused_7287_; lean_object* v_unused_7288_; 
v_unused_7284_ = lean_ctor_get(v_impl_7213_, 4);
lean_dec(v_unused_7284_);
v_unused_7285_ = lean_ctor_get(v_impl_7213_, 3);
lean_dec(v_unused_7285_);
v_unused_7286_ = lean_ctor_get(v_impl_7213_, 2);
lean_dec(v_unused_7286_);
v_unused_7287_ = lean_ctor_get(v_impl_7213_, 1);
lean_dec(v_unused_7287_);
v_unused_7288_ = lean_ctor_get(v_impl_7213_, 0);
lean_dec(v_unused_7288_);
v___x_7230_ = v_impl_7213_;
v_isShared_7231_ = v_isSharedCheck_7283_;
goto v_resetjp_7229_;
}
else
{
lean_dec(v_impl_7213_);
v___x_7230_ = lean_box(0);
v_isShared_7231_ = v_isSharedCheck_7283_;
goto v_resetjp_7229_;
}
v_resetjp_7229_:
{
lean_object* v_size_7232_; lean_object* v_k_7233_; lean_object* v_v_7234_; lean_object* v_l_7235_; lean_object* v_r_7236_; lean_object* v_size_7237_; lean_object* v___x_7238_; lean_object* v___x_7239_; uint8_t v___x_7240_; 
v_size_7232_ = lean_ctor_get(v_l_7219_, 0);
v_k_7233_ = lean_ctor_get(v_l_7219_, 1);
v_v_7234_ = lean_ctor_get(v_l_7219_, 2);
v_l_7235_ = lean_ctor_get(v_l_7219_, 3);
v_r_7236_ = lean_ctor_get(v_l_7219_, 4);
v_size_7237_ = lean_ctor_get(v_r_7220_, 0);
v___x_7238_ = lean_unsigned_to_nat(2u);
v___x_7239_ = lean_nat_mul(v___x_7238_, v_size_7237_);
v___x_7240_ = lean_nat_dec_lt(v_size_7232_, v___x_7239_);
lean_dec(v___x_7239_);
if (v___x_7240_ == 0)
{
lean_object* v___x_7242_; uint8_t v_isShared_7243_; uint8_t v_isSharedCheck_7268_; 
lean_inc(v_r_7236_);
lean_inc(v_l_7235_);
lean_inc(v_v_7234_);
lean_inc(v_k_7233_);
v_isSharedCheck_7268_ = !lean_is_exclusive(v_l_7219_);
if (v_isSharedCheck_7268_ == 0)
{
lean_object* v_unused_7269_; lean_object* v_unused_7270_; lean_object* v_unused_7271_; lean_object* v_unused_7272_; lean_object* v_unused_7273_; 
v_unused_7269_ = lean_ctor_get(v_l_7219_, 4);
lean_dec(v_unused_7269_);
v_unused_7270_ = lean_ctor_get(v_l_7219_, 3);
lean_dec(v_unused_7270_);
v_unused_7271_ = lean_ctor_get(v_l_7219_, 2);
lean_dec(v_unused_7271_);
v_unused_7272_ = lean_ctor_get(v_l_7219_, 1);
lean_dec(v_unused_7272_);
v_unused_7273_ = lean_ctor_get(v_l_7219_, 0);
lean_dec(v_unused_7273_);
v___x_7242_ = v_l_7219_;
v_isShared_7243_ = v_isSharedCheck_7268_;
goto v_resetjp_7241_;
}
else
{
lean_dec(v_l_7219_);
v___x_7242_ = lean_box(0);
v_isShared_7243_ = v_isSharedCheck_7268_;
goto v_resetjp_7241_;
}
v_resetjp_7241_:
{
lean_object* v___x_7244_; lean_object* v___x_7245_; lean_object* v___y_7247_; lean_object* v___y_7248_; lean_object* v___y_7249_; lean_object* v___y_7258_; 
v___x_7244_ = lean_nat_add(v___x_7214_, v_size_7215_);
v___x_7245_ = lean_nat_add(v___x_7244_, v_size_7216_);
lean_dec(v_size_7216_);
if (!lean_is_scalar(v_l_7235_))
{
lean_object* v_size_7266_; 
v_size_7266_ = lean_ctor_get(v_l_7235_, 0);
lean_inc(v_size_7266_);
v___y_7258_ = v_size_7266_;
goto v___jp_7257_;
}
else
{
lean_object* v___x_7267_; 
v___x_7267_ = lean_unsigned_to_nat(0u);
v___y_7258_ = v___x_7267_;
goto v___jp_7257_;
}
v___jp_7246_:
{
lean_object* v___x_7250_; lean_object* v___x_7252_; 
v___x_7250_ = lean_nat_add(v___y_7247_, v___y_7249_);
lean_dec(v___y_7249_);
lean_dec(v___y_7247_);
if (v_isShared_7243_ == 0)
{
lean_ctor_set(v___x_7242_, 4, v_r_7220_);
lean_ctor_set(v___x_7242_, 3, v_r_7236_);
lean_ctor_set(v___x_7242_, 2, v_v_7218_);
lean_ctor_set(v___x_7242_, 1, v_k_7217_);
lean_ctor_set(v___x_7242_, 0, v___x_7250_);
v___x_7252_ = v___x_7242_;
goto v_reusejp_7251_;
}
else
{
lean_object* v_reuseFailAlloc_7256_; 
v_reuseFailAlloc_7256_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7256_, 0, v___x_7250_);
lean_ctor_set(v_reuseFailAlloc_7256_, 1, v_k_7217_);
lean_ctor_set(v_reuseFailAlloc_7256_, 2, v_v_7218_);
lean_ctor_set(v_reuseFailAlloc_7256_, 3, v_r_7236_);
lean_ctor_set(v_reuseFailAlloc_7256_, 4, v_r_7220_);
v___x_7252_ = v_reuseFailAlloc_7256_;
goto v_reusejp_7251_;
}
v_reusejp_7251_:
{
lean_object* v___x_7254_; 
if (v_isShared_7231_ == 0)
{
lean_ctor_set(v___x_7230_, 4, v___x_7252_);
lean_ctor_set(v___x_7230_, 3, v___y_7248_);
lean_ctor_set(v___x_7230_, 2, v_v_7234_);
lean_ctor_set(v___x_7230_, 1, v_k_7233_);
lean_ctor_set(v___x_7230_, 0, v___x_7245_);
v___x_7254_ = v___x_7230_;
goto v_reusejp_7253_;
}
else
{
lean_object* v_reuseFailAlloc_7255_; 
v_reuseFailAlloc_7255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7255_, 0, v___x_7245_);
lean_ctor_set(v_reuseFailAlloc_7255_, 1, v_k_7233_);
lean_ctor_set(v_reuseFailAlloc_7255_, 2, v_v_7234_);
lean_ctor_set(v_reuseFailAlloc_7255_, 3, v___y_7248_);
lean_ctor_set(v_reuseFailAlloc_7255_, 4, v___x_7252_);
v___x_7254_ = v_reuseFailAlloc_7255_;
goto v_reusejp_7253_;
}
v_reusejp_7253_:
{
return v___x_7254_;
}
}
}
v___jp_7257_:
{
lean_object* v___x_7259_; lean_object* v___x_7261_; 
v___x_7259_ = lean_nat_add(v___x_7244_, v___y_7258_);
lean_dec(v___y_7258_);
lean_dec(v___x_7244_);
if (v_isShared_7080_ == 0)
{
lean_ctor_set(v___x_7079_, 4, v_l_7235_);
lean_ctor_set(v___x_7079_, 0, v___x_7259_);
v___x_7261_ = v___x_7079_;
goto v_reusejp_7260_;
}
else
{
lean_object* v_reuseFailAlloc_7265_; 
v_reuseFailAlloc_7265_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7265_, 0, v___x_7259_);
lean_ctor_set(v_reuseFailAlloc_7265_, 1, v_k_7074_);
lean_ctor_set(v_reuseFailAlloc_7265_, 2, v_v_7075_);
lean_ctor_set(v_reuseFailAlloc_7265_, 3, v_l_7076_);
lean_ctor_set(v_reuseFailAlloc_7265_, 4, v_l_7235_);
v___x_7261_ = v_reuseFailAlloc_7265_;
goto v_reusejp_7260_;
}
v_reusejp_7260_:
{
lean_object* v___x_7262_; 
v___x_7262_ = lean_nat_add(v___x_7214_, v_size_7237_);
if (!lean_is_scalar(v_r_7236_))
{
lean_object* v_size_7263_; 
v_size_7263_ = lean_ctor_get(v_r_7236_, 0);
lean_inc(v_size_7263_);
v___y_7247_ = v___x_7262_;
v___y_7248_ = v___x_7261_;
v___y_7249_ = v_size_7263_;
goto v___jp_7246_;
}
else
{
lean_object* v___x_7264_; 
v___x_7264_ = lean_unsigned_to_nat(0u);
v___y_7247_ = v___x_7262_;
v___y_7248_ = v___x_7261_;
v___y_7249_ = v___x_7264_;
goto v___jp_7246_;
}
}
}
}
}
else
{
lean_object* v___x_7274_; lean_object* v___x_7275_; lean_object* v___x_7276_; lean_object* v___x_7278_; 
v___x_7274_ = lean_nat_add(v___x_7214_, v_size_7215_);
v___x_7275_ = lean_nat_add(v___x_7274_, v_size_7216_);
lean_dec(v_size_7216_);
v___x_7276_ = lean_nat_add(v___x_7274_, v_size_7232_);
lean_dec(v___x_7274_);
if (v_isShared_7231_ == 0)
{
lean_ctor_set(v___x_7230_, 4, v_l_7219_);
lean_ctor_set(v___x_7230_, 3, v_l_7076_);
lean_ctor_set(v___x_7230_, 2, v_v_7075_);
lean_ctor_set(v___x_7230_, 1, v_k_7074_);
lean_ctor_set(v___x_7230_, 0, v___x_7276_);
v___x_7278_ = v___x_7230_;
goto v_reusejp_7277_;
}
else
{
lean_object* v_reuseFailAlloc_7282_; 
v_reuseFailAlloc_7282_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7282_, 0, v___x_7276_);
lean_ctor_set(v_reuseFailAlloc_7282_, 1, v_k_7074_);
lean_ctor_set(v_reuseFailAlloc_7282_, 2, v_v_7075_);
lean_ctor_set(v_reuseFailAlloc_7282_, 3, v_l_7076_);
lean_ctor_set(v_reuseFailAlloc_7282_, 4, v_l_7219_);
v___x_7278_ = v_reuseFailAlloc_7282_;
goto v_reusejp_7277_;
}
v_reusejp_7277_:
{
lean_object* v___x_7280_; 
if (v_isShared_7080_ == 0)
{
lean_ctor_set(v___x_7079_, 4, v_r_7220_);
lean_ctor_set(v___x_7079_, 3, v___x_7278_);
lean_ctor_set(v___x_7079_, 2, v_v_7218_);
lean_ctor_set(v___x_7079_, 1, v_k_7217_);
lean_ctor_set(v___x_7079_, 0, v___x_7275_);
v___x_7280_ = v___x_7079_;
goto v_reusejp_7279_;
}
else
{
lean_object* v_reuseFailAlloc_7281_; 
v_reuseFailAlloc_7281_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7281_, 0, v___x_7275_);
lean_ctor_set(v_reuseFailAlloc_7281_, 1, v_k_7217_);
lean_ctor_set(v_reuseFailAlloc_7281_, 2, v_v_7218_);
lean_ctor_set(v_reuseFailAlloc_7281_, 3, v___x_7278_);
lean_ctor_set(v_reuseFailAlloc_7281_, 4, v_r_7220_);
v___x_7280_ = v_reuseFailAlloc_7281_;
goto v_reusejp_7279_;
}
v_reusejp_7279_:
{
return v___x_7280_;
}
}
}
}
}
}
else
{
lean_object* v_l_7289_; 
v_l_7289_ = lean_ctor_get(v_impl_7213_, 3);
lean_inc(v_l_7289_);
if (!lean_is_scalar(v_l_7289_))
{
lean_object* v_r_7290_; lean_object* v_k_7291_; lean_object* v_v_7292_; lean_object* v___x_7294_; uint8_t v_isShared_7295_; uint8_t v_isSharedCheck_7315_; 
v_r_7290_ = lean_ctor_get(v_impl_7213_, 4);
v_k_7291_ = lean_ctor_get(v_impl_7213_, 1);
v_v_7292_ = lean_ctor_get(v_impl_7213_, 2);
v_isSharedCheck_7315_ = !lean_is_exclusive(v_impl_7213_);
if (v_isSharedCheck_7315_ == 0)
{
lean_object* v_unused_7316_; lean_object* v_unused_7317_; 
v_unused_7316_ = lean_ctor_get(v_impl_7213_, 3);
lean_dec(v_unused_7316_);
v_unused_7317_ = lean_ctor_get(v_impl_7213_, 0);
lean_dec(v_unused_7317_);
v___x_7294_ = v_impl_7213_;
v_isShared_7295_ = v_isSharedCheck_7315_;
goto v_resetjp_7293_;
}
else
{
lean_inc(v_r_7290_);
lean_inc(v_v_7292_);
lean_inc(v_k_7291_);
lean_dec(v_impl_7213_);
v___x_7294_ = lean_box(0);
v_isShared_7295_ = v_isSharedCheck_7315_;
goto v_resetjp_7293_;
}
v_resetjp_7293_:
{
lean_object* v_k_7296_; lean_object* v_v_7297_; lean_object* v___x_7299_; uint8_t v_isShared_7300_; uint8_t v_isSharedCheck_7311_; 
v_k_7296_ = lean_ctor_get(v_l_7289_, 1);
v_v_7297_ = lean_ctor_get(v_l_7289_, 2);
v_isSharedCheck_7311_ = !lean_is_exclusive(v_l_7289_);
if (v_isSharedCheck_7311_ == 0)
{
lean_object* v_unused_7312_; lean_object* v_unused_7313_; lean_object* v_unused_7314_; 
v_unused_7312_ = lean_ctor_get(v_l_7289_, 4);
lean_dec(v_unused_7312_);
v_unused_7313_ = lean_ctor_get(v_l_7289_, 3);
lean_dec(v_unused_7313_);
v_unused_7314_ = lean_ctor_get(v_l_7289_, 0);
lean_dec(v_unused_7314_);
v___x_7299_ = v_l_7289_;
v_isShared_7300_ = v_isSharedCheck_7311_;
goto v_resetjp_7298_;
}
else
{
lean_inc(v_v_7297_);
lean_inc(v_k_7296_);
lean_dec(v_l_7289_);
v___x_7299_ = lean_box(0);
v_isShared_7300_ = v_isSharedCheck_7311_;
goto v_resetjp_7298_;
}
v_resetjp_7298_:
{
lean_object* v___x_7301_; lean_object* v___x_7303_; 
v___x_7301_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_7290_, 2);
if (v_isShared_7300_ == 0)
{
lean_ctor_set(v___x_7299_, 4, v_r_7290_);
lean_ctor_set(v___x_7299_, 3, v_r_7290_);
lean_ctor_set(v___x_7299_, 2, v_v_7075_);
lean_ctor_set(v___x_7299_, 1, v_k_7074_);
lean_ctor_set(v___x_7299_, 0, v___x_7214_);
v___x_7303_ = v___x_7299_;
goto v_reusejp_7302_;
}
else
{
lean_object* v_reuseFailAlloc_7310_; 
v_reuseFailAlloc_7310_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7310_, 0, v___x_7214_);
lean_ctor_set(v_reuseFailAlloc_7310_, 1, v_k_7074_);
lean_ctor_set(v_reuseFailAlloc_7310_, 2, v_v_7075_);
lean_ctor_set(v_reuseFailAlloc_7310_, 3, v_r_7290_);
lean_ctor_set(v_reuseFailAlloc_7310_, 4, v_r_7290_);
v___x_7303_ = v_reuseFailAlloc_7310_;
goto v_reusejp_7302_;
}
v_reusejp_7302_:
{
lean_object* v___x_7305_; 
lean_inc(v_r_7290_);
if (v_isShared_7295_ == 0)
{
lean_ctor_set(v___x_7294_, 3, v_r_7290_);
lean_ctor_set(v___x_7294_, 0, v___x_7214_);
v___x_7305_ = v___x_7294_;
goto v_reusejp_7304_;
}
else
{
lean_object* v_reuseFailAlloc_7309_; 
v_reuseFailAlloc_7309_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7309_, 0, v___x_7214_);
lean_ctor_set(v_reuseFailAlloc_7309_, 1, v_k_7291_);
lean_ctor_set(v_reuseFailAlloc_7309_, 2, v_v_7292_);
lean_ctor_set(v_reuseFailAlloc_7309_, 3, v_r_7290_);
lean_ctor_set(v_reuseFailAlloc_7309_, 4, v_r_7290_);
v___x_7305_ = v_reuseFailAlloc_7309_;
goto v_reusejp_7304_;
}
v_reusejp_7304_:
{
lean_object* v___x_7307_; 
if (v_isShared_7080_ == 0)
{
lean_ctor_set(v___x_7079_, 4, v___x_7305_);
lean_ctor_set(v___x_7079_, 3, v___x_7303_);
lean_ctor_set(v___x_7079_, 2, v_v_7297_);
lean_ctor_set(v___x_7079_, 1, v_k_7296_);
lean_ctor_set(v___x_7079_, 0, v___x_7301_);
v___x_7307_ = v___x_7079_;
goto v_reusejp_7306_;
}
else
{
lean_object* v_reuseFailAlloc_7308_; 
v_reuseFailAlloc_7308_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7308_, 0, v___x_7301_);
lean_ctor_set(v_reuseFailAlloc_7308_, 1, v_k_7296_);
lean_ctor_set(v_reuseFailAlloc_7308_, 2, v_v_7297_);
lean_ctor_set(v_reuseFailAlloc_7308_, 3, v___x_7303_);
lean_ctor_set(v_reuseFailAlloc_7308_, 4, v___x_7305_);
v___x_7307_ = v_reuseFailAlloc_7308_;
goto v_reusejp_7306_;
}
v_reusejp_7306_:
{
return v___x_7307_;
}
}
}
}
}
}
else
{
lean_object* v_r_7318_; 
v_r_7318_ = lean_ctor_get(v_impl_7213_, 4);
lean_inc(v_r_7318_);
if (!lean_is_scalar(v_r_7318_))
{
lean_object* v_k_7319_; lean_object* v_v_7320_; lean_object* v___x_7322_; uint8_t v_isShared_7323_; uint8_t v_isSharedCheck_7331_; 
v_k_7319_ = lean_ctor_get(v_impl_7213_, 1);
v_v_7320_ = lean_ctor_get(v_impl_7213_, 2);
v_isSharedCheck_7331_ = !lean_is_exclusive(v_impl_7213_);
if (v_isSharedCheck_7331_ == 0)
{
lean_object* v_unused_7332_; lean_object* v_unused_7333_; lean_object* v_unused_7334_; 
v_unused_7332_ = lean_ctor_get(v_impl_7213_, 4);
lean_dec(v_unused_7332_);
v_unused_7333_ = lean_ctor_get(v_impl_7213_, 3);
lean_dec(v_unused_7333_);
v_unused_7334_ = lean_ctor_get(v_impl_7213_, 0);
lean_dec(v_unused_7334_);
v___x_7322_ = v_impl_7213_;
v_isShared_7323_ = v_isSharedCheck_7331_;
goto v_resetjp_7321_;
}
else
{
lean_inc(v_v_7320_);
lean_inc(v_k_7319_);
lean_dec(v_impl_7213_);
v___x_7322_ = lean_box(0);
v_isShared_7323_ = v_isSharedCheck_7331_;
goto v_resetjp_7321_;
}
v_resetjp_7321_:
{
lean_object* v___x_7324_; lean_object* v___x_7326_; 
v___x_7324_ = lean_unsigned_to_nat(3u);
if (v_isShared_7323_ == 0)
{
lean_ctor_set(v___x_7322_, 4, v_l_7289_);
lean_ctor_set(v___x_7322_, 2, v_v_7075_);
lean_ctor_set(v___x_7322_, 1, v_k_7074_);
lean_ctor_set(v___x_7322_, 0, v___x_7214_);
v___x_7326_ = v___x_7322_;
goto v_reusejp_7325_;
}
else
{
lean_object* v_reuseFailAlloc_7330_; 
v_reuseFailAlloc_7330_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7330_, 0, v___x_7214_);
lean_ctor_set(v_reuseFailAlloc_7330_, 1, v_k_7074_);
lean_ctor_set(v_reuseFailAlloc_7330_, 2, v_v_7075_);
lean_ctor_set(v_reuseFailAlloc_7330_, 3, v_l_7289_);
lean_ctor_set(v_reuseFailAlloc_7330_, 4, v_l_7289_);
v___x_7326_ = v_reuseFailAlloc_7330_;
goto v_reusejp_7325_;
}
v_reusejp_7325_:
{
lean_object* v___x_7328_; 
if (v_isShared_7080_ == 0)
{
lean_ctor_set(v___x_7079_, 4, v_r_7318_);
lean_ctor_set(v___x_7079_, 3, v___x_7326_);
lean_ctor_set(v___x_7079_, 2, v_v_7320_);
lean_ctor_set(v___x_7079_, 1, v_k_7319_);
lean_ctor_set(v___x_7079_, 0, v___x_7324_);
v___x_7328_ = v___x_7079_;
goto v_reusejp_7327_;
}
else
{
lean_object* v_reuseFailAlloc_7329_; 
v_reuseFailAlloc_7329_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7329_, 0, v___x_7324_);
lean_ctor_set(v_reuseFailAlloc_7329_, 1, v_k_7319_);
lean_ctor_set(v_reuseFailAlloc_7329_, 2, v_v_7320_);
lean_ctor_set(v_reuseFailAlloc_7329_, 3, v___x_7326_);
lean_ctor_set(v_reuseFailAlloc_7329_, 4, v_r_7318_);
v___x_7328_ = v_reuseFailAlloc_7329_;
goto v_reusejp_7327_;
}
v_reusejp_7327_:
{
return v___x_7328_;
}
}
}
}
else
{
lean_object* v___x_7335_; lean_object* v___x_7337_; 
v___x_7335_ = lean_unsigned_to_nat(2u);
if (v_isShared_7080_ == 0)
{
lean_ctor_set(v___x_7079_, 4, v_impl_7213_);
lean_ctor_set(v___x_7079_, 3, v_r_7318_);
lean_ctor_set(v___x_7079_, 0, v___x_7335_);
v___x_7337_ = v___x_7079_;
goto v_reusejp_7336_;
}
else
{
lean_object* v_reuseFailAlloc_7338_; 
v_reuseFailAlloc_7338_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7338_, 0, v___x_7335_);
lean_ctor_set(v_reuseFailAlloc_7338_, 1, v_k_7074_);
lean_ctor_set(v_reuseFailAlloc_7338_, 2, v_v_7075_);
lean_ctor_set(v_reuseFailAlloc_7338_, 3, v_r_7318_);
lean_ctor_set(v_reuseFailAlloc_7338_, 4, v_impl_7213_);
v___x_7337_ = v_reuseFailAlloc_7338_;
goto v_reusejp_7336_;
}
v_reusejp_7336_:
{
return v___x_7337_;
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
lean_object* v___x_7340_; lean_object* v___x_7341_; 
v___x_7340_ = lean_unsigned_to_nat(1u);
v___x_7341_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_7341_, 0, v___x_7340_);
lean_ctor_set(v___x_7341_, 1, v_k_7070_);
lean_ctor_set(v___x_7341_, 2, v_v_7071_);
lean_ctor_set(v___x_7341_, 3, v_t_7072_);
lean_ctor_set(v___x_7341_, 4, v_t_7072_);
return v___x_7341_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Build_Common_0__Lake_mkLinkOrder_go(lean_object* v_lib_7342_, lean_object* v_ps_7343_, lean_object* v_v_7344_, lean_object* v_o_7345_){
_start:
{
lean_object* v_name_7346_; lean_object* v_deps_7347_; lean_object* v_o_7348_; uint8_t v___x_7349_; 
v_name_7346_ = lean_ctor_get(v_lib_7342_, 1);
lean_inc_ref(v_name_7346_);
v_deps_7347_ = lean_ctor_get(v_lib_7342_, 2);
lean_inc_ref(v_deps_7347_);
v_o_7348_ = lean_array_push(v_o_7345_, v_lib_7342_);
v___x_7349_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__0___redArg(v_name_7346_, v_v_7344_);
if (v___x_7349_ == 0)
{
uint8_t v___x_7350_; 
v___x_7350_ = l_List_elem___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__1(v_name_7346_, v_ps_7343_);
if (v___x_7350_ == 0)
{
lean_object* v_ps_7351_; lean_object* v___x_7352_; lean_object* v___x_7353_; lean_object* v___x_7354_; lean_object* v___x_7355_; lean_object* v___x_7356_; uint8_t v___x_7357_; 
lean_inc_ref(v_name_7346_);
v_ps_7351_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_ps_7351_, 0, v_name_7346_);
lean_ctor_set(v_ps_7351_, 1, v_ps_7343_);
v___x_7352_ = lean_box(0);
v___x_7353_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__3___redArg(v_name_7346_, v___x_7352_, v_v_7344_);
v___x_7354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7354_, 0, v___x_7353_);
lean_ctor_set(v___x_7354_, 1, v_o_7348_);
v___x_7355_ = lean_unsigned_to_nat(0u);
v___x_7356_ = lean_array_get_size(v_deps_7347_);
v___x_7357_ = lean_nat_dec_lt(v___x_7355_, v___x_7356_);
if (v___x_7357_ == 0)
{
uint8_t v_tag_7358_; 
lean_dec_ref_known(v_ps_7351_, 2);
lean_dec_ref(v_deps_7347_);
v_tag_7358_ = 1;
struct lean_results_1 _res = {v___x_7354_, v_tag_7358_};
return _res;
}
else
{
size_t v___x_7359_; size_t v___x_7360_; lean_object* v___y_7361_; uint8_t v___y_7362_; 
v___x_7359_ = ((size_t)0ULL);
v___x_7360_ = lean_usize_of_nat(v___x_7356_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__2(v_ps_7351_, v_deps_7347_, v___x_7359_, v___x_7360_, v___x_7354_);
v___y_7361_ = _res.v0;
v___y_7362_ = _res.v1;
}
lean_dec_ref(v_deps_7347_);
struct lean_results_1 _res = {v___y_7361_, v___y_7362_};
return _res;
}
}
else
{
lean_object* v___x_7363_; uint8_t v_tag_7364_; 
lean_dec_ref(v_o_7348_);
lean_dec_ref(v_deps_7347_);
lean_dec(v_v_7344_);
v___x_7363_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_7363_, 0, v_name_7346_);
lean_ctor_set(v___x_7363_, 1, v_ps_7343_);
v_tag_7364_ = 0;
struct lean_results_1 _res = {v___x_7363_, v_tag_7364_};
return _res;
}
}
else
{
lean_object* v___x_7365_; uint8_t v_tag_7366_; 
lean_dec_ref(v_deps_7347_);
lean_dec_ref(v_name_7346_);
lean_dec(v_ps_7343_);
v___x_7365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7365_, 0, v_v_7344_);
lean_ctor_set(v___x_7365_, 1, v_o_7348_);
v_tag_7366_ = 1;
struct lean_results_1 _res = {v___x_7365_, v_tag_7366_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__2(lean_object* v_ps_7367_, lean_object* v_as_7368_, size_t v_i_7369_, size_t v_stop_7370_, lean_object* v_b_7371_){
_start:
{
uint8_t v___x_7372_; 
v___x_7372_ = lean_usize_dec_eq(v_i_7369_, v_stop_7370_);
if (v___x_7372_ == 0)
{
lean_object* v_fst_7373_; lean_object* v_snd_7374_; lean_object* v___x_7375_; lean_object* v___y_7376_; uint8_t v___y_7377_; 
v_fst_7373_ = lean_ctor_get(v_b_7371_, 0);
lean_inc(v_fst_7373_);
v_snd_7374_ = lean_ctor_get(v_b_7371_, 1);
lean_inc(v_snd_7374_);
lean_dec_ref(v_b_7371_);
v___x_7375_ = lean_array_uget_borrowed(v_as_7368_, v_i_7369_);
lean_inc(v_ps_7367_);
lean_inc(v___x_7375_);
{
struct lean_results_1 _res = l___private_Lake_Build_Common_0__Lake_mkLinkOrder_go(v___x_7375_, v_ps_7367_, v_fst_7373_, v_snd_7374_);
v___y_7376_ = _res.v0;
v___y_7377_ = _res.v1;
}
if (v___y_7377_ == 0)
{
lean_dec(v_ps_7367_);
struct lean_results_1 _res = {v___y_7376_, v___y_7377_};
return _res;
}
else
{
size_t v___x_7378_; size_t v___x_7379_; 
v___x_7378_ = ((size_t)1ULL);
v___x_7379_ = lean_usize_add(v_i_7369_, v___x_7378_);
v_i_7369_ = v___x_7379_;
v_b_7371_ = v___y_7376_;
goto _start;
}
}
else
{
uint8_t v_tag_7382_; 
lean_dec(v_ps_7367_);
v_tag_7382_ = 1;
struct lean_results_1 _res = {v_b_7371_, v_tag_7382_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__2___boxed(lean_object* v_ps_7383_, lean_object* v_as_7384_, lean_object* v_i_7385_, lean_object* v_stop_7386_, lean_object* v_b_7387_){
_start:
{
size_t v_i_boxed_7388_; size_t v_stop_boxed_7389_; lean_object* v_res_7390_; 
v_i_boxed_7388_ = lean_unbox_usize(v_i_7385_);
lean_dec(v_i_7385_);
v_stop_boxed_7389_ = lean_unbox_usize(v_stop_7386_);
lean_dec(v_stop_7386_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__2(v_ps_7383_, v_as_7384_, v_i_boxed_7388_, v_stop_boxed_7389_, v_b_7387_);
v_res_7390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7390_, 0, _res.v0);
}
lean_dec_ref(v_as_7384_);
return v_res_7390_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_mkLinkOrder_go___boxed(lean_object* v_lib_7391_, lean_object* v_ps_7392_, lean_object* v_v_7393_, lean_object* v_o_7394_){
_start:
{
lean_object* v_res_7395_; 
{
struct lean_results_1 _res = l___private_Lake_Build_Common_0__Lake_mkLinkOrder_go(v_lib_7391_, v_ps_7392_, v_v_7393_, v_o_7394_);
v_res_7395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7395_, 0, _res.v0);
}
return v_res_7395_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__0(lean_object* v_00_u03b2_7396_, lean_object* v_k_7397_, lean_object* v_t_7398_){
_start:
{
uint8_t v___x_7399_; 
v___x_7399_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__0___redArg(v_k_7397_, v_t_7398_);
return v___x_7399_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__0___boxed(lean_object* v_00_u03b2_7400_, lean_object* v_k_7401_, lean_object* v_t_7402_){
_start:
{
uint8_t v_res_7403_; lean_object* v_r_7404_; 
v_res_7403_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__0(v_00_u03b2_7400_, v_k_7401_, v_t_7402_);
lean_dec(v_t_7402_);
lean_dec_ref(v_k_7401_);
v_r_7404_ = lean_box(v_res_7403_);
return v_r_7404_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__3(lean_object* v_00_u03b2_7405_, lean_object* v_k_7406_, lean_object* v_v_7407_, lean_object* v_t_7408_, lean_object* v_hl_7409_){
_start:
{
lean_object* v___x_7410_; 
v___x_7410_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Build_Common_0__Lake_mkLinkOrder_go_spec__3___redArg(v_k_7406_, v_v_7407_, v_t_7408_);
return v___x_7410_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lake_formatCycle___at___00Lake_mkLinkOrder_spec__0_spec__0(lean_object* v_a_7412_, lean_object* v_a_7413_){
_start:
{
if (!lean_is_scalar(v_a_7412_))
{
lean_object* v_head_7415_; lean_object* v_tail_7416_; lean_object* v___x_7418_; uint8_t v_isShared_7419_; uint8_t v_isSharedCheck_7426_; 
v_head_7415_ = lean_ctor_get(v_a_7412_, 0);
v_tail_7416_ = lean_ctor_get(v_a_7412_, 1);
v_isSharedCheck_7426_ = !lean_is_exclusive(v_a_7412_);
if (v_isSharedCheck_7426_ == 0)
{
v___x_7418_ = v_a_7412_;
v_isShared_7419_ = v_isSharedCheck_7426_;
goto v_resetjp_7417_;
}
else
{
lean_inc(v_tail_7416_);
lean_inc(v_head_7415_);
lean_dec(v_a_7412_);
v___x_7418_ = lean_box(0);
v_isShared_7419_ = v_isSharedCheck_7426_;
goto v_resetjp_7417_;
}
v_resetjp_7417_:
{
lean_object* v___x_7420_; lean_object* v___x_7421_; lean_object* v___x_7423_; 
v___x_7420_ = ((lean_object*)(l_List_mapTR_loop___at___00Lake_formatCycle___at___00Lake_mkLinkOrder_spec__0_spec__0___closed__0));
v___x_7421_ = lean_string_append(v___x_7420_, v_head_7415_);
lean_dec(v_head_7415_);
if (v_isShared_7419_ == 0)
{
lean_ctor_set(v___x_7418_, 1, v_a_7413_);
lean_ctor_set(v___x_7418_, 0, v___x_7421_);
v___x_7423_ = v___x_7418_;
goto v_reusejp_7422_;
}
else
{
lean_object* v_reuseFailAlloc_7425_; 
v_reuseFailAlloc_7425_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7425_, 0, v___x_7421_);
lean_ctor_set(v_reuseFailAlloc_7425_, 1, v_a_7413_);
v___x_7423_ = v_reuseFailAlloc_7425_;
goto v_reusejp_7422_;
}
v_reusejp_7422_:
{
v_a_7412_ = v_tail_7416_;
v_a_7413_ = v___x_7423_;
goto _start;
}
}
}
else
{
lean_object* v___x_7414_; 
v___x_7414_ = l_List_reverse___redArg(v_a_7413_);
return v___x_7414_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatCycle___at___00Lake_mkLinkOrder_spec__0(lean_object* v_cycle_7427_){
_start:
{
lean_object* v___x_7428_; lean_object* v___x_7429_; lean_object* v___x_7430_; lean_object* v___x_7431_; 
v___x_7428_ = ((lean_object*)(l_Lake_resolveArtifactOutput___closed__1));
v___x_7429_ = lean_box(0);
v___x_7430_ = l_List_mapTR_loop___at___00Lake_formatCycle___at___00Lake_mkLinkOrder_spec__0_spec__0(v_cycle_7427_, v___x_7429_);
v___x_7431_ = l_String_intercalate(v___x_7428_, v___x_7430_);
return v___x_7431_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkLinkOrder_spec__1(lean_object* v_as_7432_, size_t v_i_7433_, size_t v_stop_7434_, lean_object* v_b_7435_){
_start:
{
uint8_t v___x_7436_; 
v___x_7436_ = lean_usize_dec_eq(v_i_7433_, v_stop_7434_);
if (v___x_7436_ == 0)
{
lean_object* v_fst_7437_; lean_object* v_snd_7438_; lean_object* v___x_7439_; lean_object* v___x_7440_; lean_object* v___y_7441_; uint8_t v___y_7442_; 
v_fst_7437_ = lean_ctor_get(v_b_7435_, 0);
lean_inc(v_fst_7437_);
v_snd_7438_ = lean_ctor_get(v_b_7435_, 1);
lean_inc(v_snd_7438_);
lean_dec_ref(v_b_7435_);
v___x_7439_ = lean_array_uget_borrowed(v_as_7432_, v_i_7433_);
v___x_7440_ = lean_box(0);
lean_inc(v___x_7439_);
{
struct lean_results_1 _res = l___private_Lake_Build_Common_0__Lake_mkLinkOrder_go(v___x_7439_, v___x_7440_, v_fst_7437_, v_snd_7438_);
v___y_7441_ = _res.v0;
v___y_7442_ = _res.v1;
}
if (v___y_7442_ == 0)
{
struct lean_results_1 _res = {v___y_7441_, v___y_7442_};
return _res;
}
else
{
size_t v___x_7443_; size_t v___x_7444_; 
v___x_7443_ = ((size_t)1ULL);
v___x_7444_ = lean_usize_add(v_i_7433_, v___x_7443_);
v_i_7433_ = v___x_7444_;
v_b_7435_ = v___y_7441_;
goto _start;
}
}
else
{
uint8_t v_tag_7447_; 
v_tag_7447_ = 1;
struct lean_results_1 _res = {v_b_7435_, v_tag_7447_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkLinkOrder_spec__1___boxed(lean_object* v_as_7448_, lean_object* v_i_7449_, lean_object* v_stop_7450_, lean_object* v_b_7451_){
_start:
{
size_t v_i_boxed_7452_; size_t v_stop_boxed_7453_; lean_object* v_res_7454_; 
v_i_boxed_7452_ = lean_unbox_usize(v_i_7449_);
lean_dec(v_i_7449_);
v_stop_boxed_7453_ = lean_unbox_usize(v_stop_7450_);
lean_dec(v_stop_7450_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkLinkOrder_spec__1(v_as_7448_, v_i_boxed_7452_, v_stop_boxed_7453_, v_b_7451_);
v_res_7454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7454_, 0, _res.v0);
}
lean_dec_ref(v_as_7448_);
return v_res_7454_;
}
}
LEAN_EXPORT lean_object* l_Lake_mkLinkOrder___redArg(lean_object* v_libs_7461_, lean_object* v_a_7462_){
_start:
{
lean_object* v_snd_7465_; lean_object* v___x_7467_; lean_object* v___x_7468_; lean_object* v___x_7469_; uint8_t v___x_7470_; 
v___x_7467_ = lean_unsigned_to_nat(0u);
v___x_7468_ = ((lean_object*)(l_Lake_mkLinkOrder___redArg___closed__0));
v___x_7469_ = lean_array_get_size(v_libs_7461_);
v___x_7470_ = lean_nat_dec_lt(v___x_7467_, v___x_7469_);
if (v___x_7470_ == 0)
{
v_snd_7465_ = v___x_7468_;
goto v___jp_7464_;
}
else
{
lean_object* v___x_7471_; size_t v___x_7472_; size_t v___x_7473_; lean_object* v___y_7474_; uint8_t v___y_7475_; 
v___x_7471_ = ((lean_object*)(l_Lake_mkLinkOrder___redArg___closed__1));
v___x_7472_ = ((size_t)0ULL);
v___x_7473_ = lean_usize_of_nat(v___x_7469_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkLinkOrder_spec__1(v_libs_7461_, v___x_7472_, v___x_7473_, v___x_7471_);
v___y_7474_ = _res.v0;
v___y_7475_ = _res.v1;
}
if (v___y_7475_ == 0)
{
lean_object* v_log_7476_; uint8_t v_action_7477_; uint8_t v_wantsRebuild_7478_; uint8_t v_canceled_7479_; lean_object* v_trace_7480_; lean_object* v_buildTime_7481_; lean_object* v___x_7483_; uint8_t v_isShared_7484_; uint8_t v_isSharedCheck_7496_; 
v_log_7476_ = lean_ctor_get(v_a_7462_, 0);
v_action_7477_ = lean_ctor_get_uint8(v_a_7462_, sizeof(void*)*3);
v_wantsRebuild_7478_ = lean_ctor_get_uint8(v_a_7462_, sizeof(void*)*3 + 1);
v_canceled_7479_ = lean_ctor_get_uint8(v_a_7462_, sizeof(void*)*3 + 2);
v_trace_7480_ = lean_ctor_get(v_a_7462_, 1);
v_buildTime_7481_ = lean_ctor_get(v_a_7462_, 2);
v_isSharedCheck_7496_ = !lean_is_exclusive(v_a_7462_);
if (v_isSharedCheck_7496_ == 0)
{
v___x_7483_ = v_a_7462_;
v_isShared_7484_ = v_isSharedCheck_7496_;
goto v_resetjp_7482_;
}
else
{
lean_inc(v_buildTime_7481_);
lean_inc(v_trace_7480_);
lean_inc(v_log_7476_);
lean_dec(v_a_7462_);
v___x_7483_ = lean_box(0);
v_isShared_7484_ = v_isSharedCheck_7496_;
goto v_resetjp_7482_;
}
v_resetjp_7482_:
{
lean_object* v___x_7485_; lean_object* v___x_7486_; lean_object* v___x_7487_; uint8_t v___x_7488_; lean_object* v___x_7489_; lean_object* v___x_7490_; lean_object* v___x_7491_; lean_object* v___x_7493_; 
v___x_7485_ = ((lean_object*)(l_Lake_mkLinkOrder___redArg___closed__2));
v___x_7486_ = l_Lake_formatCycle___at___00Lake_mkLinkOrder_spec__0(v___y_7474_);
v___x_7487_ = lean_string_append(v___x_7485_, v___x_7486_);
lean_dec_ref(v___x_7486_);
v___x_7488_ = 3;
v___x_7489_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_7489_, 0, v___x_7487_);
lean_ctor_set_uint8(v___x_7489_, sizeof(void*)*1, v___x_7488_);
v___x_7490_ = lean_array_get_size(v_log_7476_);
v___x_7491_ = lean_array_push(v_log_7476_, v___x_7489_);
if (v_isShared_7484_ == 0)
{
lean_ctor_set(v___x_7483_, 0, v___x_7491_);
v___x_7493_ = v___x_7483_;
goto v_reusejp_7492_;
}
else
{
lean_object* v_reuseFailAlloc_7495_; 
v_reuseFailAlloc_7495_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_7495_, 0, v___x_7491_);
lean_ctor_set(v_reuseFailAlloc_7495_, 1, v_trace_7480_);
lean_ctor_set(v_reuseFailAlloc_7495_, 2, v_buildTime_7481_);
lean_ctor_set_uint8(v_reuseFailAlloc_7495_, sizeof(void*)*3, v_action_7477_);
lean_ctor_set_uint8(v_reuseFailAlloc_7495_, sizeof(void*)*3 + 1, v_wantsRebuild_7478_);
lean_ctor_set_uint8(v_reuseFailAlloc_7495_, sizeof(void*)*3 + 2, v_canceled_7479_);
v___x_7493_ = v_reuseFailAlloc_7495_;
goto v_reusejp_7492_;
}
v_reusejp_7492_:
{
lean_object* v___x_7494_; 
v___x_7494_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_7494_, 0, v___x_7490_);
lean_ctor_set(v___x_7494_, 1, v___x_7493_);
return v___x_7494_;
}
}
}
else
{
lean_object* v_snd_7497_; 
v_snd_7497_ = lean_ctor_get(v___y_7474_, 1);
lean_inc(v_snd_7497_);
lean_dec(v___y_7474_);
v_snd_7465_ = v_snd_7497_;
goto v___jp_7464_;
}
}
v___jp_7464_:
{
lean_object* v___x_7466_; 
v___x_7466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7466_, 0, v_snd_7465_);
lean_ctor_set(v___x_7466_, 1, v_a_7462_);
return v___x_7466_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_mkLinkOrder___redArg___boxed(lean_object* v_libs_7498_, lean_object* v_a_7499_, lean_object* v_a_7500_){
_start:
{
lean_object* v_res_7501_; 
v_res_7501_ = l_Lake_mkLinkOrder___redArg(v_libs_7498_, v_a_7499_);
lean_dec_ref(v_libs_7498_);
return v_res_7501_;
}
}
LEAN_EXPORT lean_object* l_Lake_mkLinkOrder(lean_object* v_libs_7502_, lean_object* v_a_7503_, lean_object* v_a_7504_, lean_object* v_a_7505_, lean_object* v_a_7506_, lean_object* v_a_7507_, lean_object* v_a_7508_){
_start:
{
lean_object* v___x_7510_; 
v___x_7510_ = l_Lake_mkLinkOrder___redArg(v_libs_7502_, v_a_7508_);
return v___x_7510_;
}
}
LEAN_EXPORT lean_object* l_Lake_mkLinkOrder___boxed(lean_object* v_libs_7511_, lean_object* v_a_7512_, lean_object* v_a_7513_, lean_object* v_a_7514_, lean_object* v_a_7515_, lean_object* v_a_7516_, lean_object* v_a_7517_, lean_object* v_a_7518_){
_start:
{
lean_object* v_res_7519_; 
v_res_7519_ = l_Lake_mkLinkOrder(v_libs_7511_, v_a_7512_, v_a_7513_, v_a_7514_, v_a_7515_, v_a_7516_, v_a_7517_);
lean_dec_ref(v_a_7516_);
lean_dec_ref(v_a_7515_);
lean_dec(v_a_7514_);
lean_dec(v_a_7513_);
lean_dec_ref(v_a_7512_);
lean_dec_ref(v_libs_7511_);
return v_res_7519_;
}
}
LEAN_EXPORT lean_object* l_Lake_mkLinkArgs___redArg(lean_object* v_objs_7520_, lean_object* v_libs_7521_, uint8_t v_linkDeps_7522_, lean_object* v_a_7523_){
_start:
{
lean_object* v_libs_7526_; lean_object* v___y_7527_; 
if (v_linkDeps_7522_ == 0)
{
lean_object* v___x_7530_; 
v___x_7530_ = ((lean_object*)(l_Lake_mkLinkOrder___redArg___closed__0));
v_libs_7526_ = v___x_7530_;
v___y_7527_ = v_a_7523_;
goto v___jp_7525_;
}
else
{
lean_object* v___x_7531_; 
v___x_7531_ = l_Lake_mkLinkOrder___redArg(v_libs_7521_, v_a_7523_);
if (lean_ptr_tag(v___x_7531_) == 0)
{
lean_object* v_a_7532_; lean_object* v_a_7533_; 
v_a_7532_ = lean_ctor_get(v___x_7531_, 0);
lean_inc(v_a_7532_);
v_a_7533_ = lean_ctor_get(v___x_7531_, 1);
lean_inc(v_a_7533_);
lean_dec_ref_known(v___x_7531_, 2);
v_libs_7526_ = v_a_7532_;
v___y_7527_ = v_a_7533_;
goto v___jp_7525_;
}
else
{
lean_object* v_a_7534_; lean_object* v_a_7535_; lean_object* v___x_7537_; uint8_t v_isShared_7538_; uint8_t v_isSharedCheck_7542_; 
v_a_7534_ = lean_ctor_get(v___x_7531_, 0);
v_a_7535_ = lean_ctor_get(v___x_7531_, 1);
v_isSharedCheck_7542_ = !lean_is_exclusive(v___x_7531_);
if (v_isSharedCheck_7542_ == 0)
{
v___x_7537_ = v___x_7531_;
v_isShared_7538_ = v_isSharedCheck_7542_;
goto v_resetjp_7536_;
}
else
{
lean_inc(v_a_7535_);
lean_inc(v_a_7534_);
lean_dec(v___x_7531_);
v___x_7537_ = lean_box(0);
v_isShared_7538_ = v_isSharedCheck_7542_;
goto v_resetjp_7536_;
}
v_resetjp_7536_:
{
lean_object* v___x_7540_; 
if (v_isShared_7538_ == 0)
{
v___x_7540_ = v___x_7537_;
goto v_reusejp_7539_;
}
else
{
lean_object* v_reuseFailAlloc_7541_; 
v_reuseFailAlloc_7541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7541_, 0, v_a_7534_);
lean_ctor_set(v_reuseFailAlloc_7541_, 1, v_a_7535_);
v___x_7540_ = v_reuseFailAlloc_7541_;
goto v_reusejp_7539_;
}
v_reusejp_7539_:
{
return v___x_7540_;
}
}
}
}
v___jp_7525_:
{
lean_object* v___x_7528_; lean_object* v___x_7529_; 
v___x_7528_ = l___private_Lake_Build_Common_0__Lake_mkLinkObjArgs(v_objs_7520_, v_libs_7526_);
lean_dec_ref(v_libs_7526_);
v___x_7529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7529_, 0, v___x_7528_);
lean_ctor_set(v___x_7529_, 1, v___y_7527_);
return v___x_7529_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_mkLinkArgs___redArg___boxed(lean_object* v_objs_7543_, lean_object* v_libs_7544_, lean_object* v_linkDeps_7545_, lean_object* v_a_7546_, lean_object* v_a_7547_){
_start:
{
uint8_t v_linkDeps_boxed_7548_; lean_object* v_res_7549_; 
v_linkDeps_boxed_7548_ = lean_unbox(v_linkDeps_7545_);
v_res_7549_ = l_Lake_mkLinkArgs___redArg(v_objs_7543_, v_libs_7544_, v_linkDeps_boxed_7548_, v_a_7546_);
lean_dec_ref(v_libs_7544_);
lean_dec_ref(v_objs_7543_);
return v_res_7549_;
}
}
LEAN_EXPORT lean_object* l_Lake_mkLinkArgs(lean_object* v_objs_7550_, lean_object* v_libs_7551_, uint8_t v_linkDeps_7552_, lean_object* v_a_7553_, lean_object* v_a_7554_, lean_object* v_a_7555_, lean_object* v_a_7556_, lean_object* v_a_7557_, lean_object* v_a_7558_){
_start:
{
lean_object* v_libs_7561_; lean_object* v___y_7562_; 
if (v_linkDeps_7552_ == 0)
{
lean_object* v___x_7565_; 
v___x_7565_ = ((lean_object*)(l_Lake_mkLinkOrder___redArg___closed__0));
v_libs_7561_ = v___x_7565_;
v___y_7562_ = v_a_7558_;
goto v___jp_7560_;
}
else
{
lean_object* v___x_7566_; 
v___x_7566_ = l_Lake_mkLinkOrder___redArg(v_libs_7551_, v_a_7558_);
if (lean_ptr_tag(v___x_7566_) == 0)
{
lean_object* v_a_7567_; lean_object* v_a_7568_; 
v_a_7567_ = lean_ctor_get(v___x_7566_, 0);
lean_inc(v_a_7567_);
v_a_7568_ = lean_ctor_get(v___x_7566_, 1);
lean_inc(v_a_7568_);
lean_dec_ref_known(v___x_7566_, 2);
v_libs_7561_ = v_a_7567_;
v___y_7562_ = v_a_7568_;
goto v___jp_7560_;
}
else
{
lean_object* v_a_7569_; lean_object* v_a_7570_; lean_object* v___x_7572_; uint8_t v_isShared_7573_; uint8_t v_isSharedCheck_7577_; 
v_a_7569_ = lean_ctor_get(v___x_7566_, 0);
v_a_7570_ = lean_ctor_get(v___x_7566_, 1);
v_isSharedCheck_7577_ = !lean_is_exclusive(v___x_7566_);
if (v_isSharedCheck_7577_ == 0)
{
v___x_7572_ = v___x_7566_;
v_isShared_7573_ = v_isSharedCheck_7577_;
goto v_resetjp_7571_;
}
else
{
lean_inc(v_a_7570_);
lean_inc(v_a_7569_);
lean_dec(v___x_7566_);
v___x_7572_ = lean_box(0);
v_isShared_7573_ = v_isSharedCheck_7577_;
goto v_resetjp_7571_;
}
v_resetjp_7571_:
{
lean_object* v___x_7575_; 
if (v_isShared_7573_ == 0)
{
v___x_7575_ = v___x_7572_;
goto v_reusejp_7574_;
}
else
{
lean_object* v_reuseFailAlloc_7576_; 
v_reuseFailAlloc_7576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7576_, 0, v_a_7569_);
lean_ctor_set(v_reuseFailAlloc_7576_, 1, v_a_7570_);
v___x_7575_ = v_reuseFailAlloc_7576_;
goto v_reusejp_7574_;
}
v_reusejp_7574_:
{
return v___x_7575_;
}
}
}
}
v___jp_7560_:
{
lean_object* v___x_7563_; lean_object* v___x_7564_; 
v___x_7563_ = l___private_Lake_Build_Common_0__Lake_mkLinkObjArgs(v_objs_7550_, v_libs_7561_);
lean_dec_ref(v_libs_7561_);
v___x_7564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7564_, 0, v___x_7563_);
lean_ctor_set(v___x_7564_, 1, v___y_7562_);
return v___x_7564_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_mkLinkArgs___boxed(lean_object* v_objs_7578_, lean_object* v_libs_7579_, lean_object* v_linkDeps_7580_, lean_object* v_a_7581_, lean_object* v_a_7582_, lean_object* v_a_7583_, lean_object* v_a_7584_, lean_object* v_a_7585_, lean_object* v_a_7586_, lean_object* v_a_7587_){
_start:
{
uint8_t v_linkDeps_boxed_7588_; lean_object* v_res_7589_; 
v_linkDeps_boxed_7588_ = lean_unbox(v_linkDeps_7580_);
v_res_7589_ = l_Lake_mkLinkArgs(v_objs_7578_, v_libs_7579_, v_linkDeps_boxed_7588_, v_a_7581_, v_a_7582_, v_a_7583_, v_a_7584_, v_a_7585_, v_a_7586_);
lean_dec_ref(v_a_7585_);
lean_dec_ref(v_a_7584_);
lean_dec(v_a_7583_);
lean_dec(v_a_7582_);
lean_dec_ref(v_a_7581_);
lean_dec_ref(v_libs_7579_);
lean_dec_ref(v_objs_7578_);
return v_res_7589_;
}
}
static lean_object* _init_l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0(void){
_start:
{
lean_object* v___x_7590_; lean_object* v___x_7591_; lean_object* v___x_7592_; lean_object* v___x_7593_; 
v___x_7590_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Common_0__Lake_mkLinkObjArgs_spec__1___closed__1));
v___x_7591_ = lean_unsigned_to_nat(2u);
v___x_7592_ = lean_mk_empty_array_with_capacity(v___x_7591_);
v___x_7593_ = lean_array_push(v___x_7592_, v___x_7590_);
return v___x_7593_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg(lean_object* v_objs_7594_, lean_object* v_libs_7595_, lean_object* v_args_7596_, uint8_t v_linkDeps_7597_, uint8_t v_sharedLean_7598_, lean_object* v_a_7599_, lean_object* v_a_7600_){
_start:
{
lean_object* v_toContext_7602_; lean_object* v_lakeEnv_7603_; lean_object* v_lean_7604_; lean_object* v_libs_7606_; lean_object* v___y_7607_; 
v_toContext_7602_ = lean_ctor_get(v_a_7599_, 1);
v_lakeEnv_7603_ = lean_ctor_get(v_toContext_7602_, 0);
v_lean_7604_ = lean_ctor_get(v_lakeEnv_7603_, 1);
if (v_linkDeps_7597_ == 0)
{
lean_object* v___x_7617_; 
v___x_7617_ = ((lean_object*)(l_Lake_mkLinkOrder___redArg___closed__0));
v_libs_7606_ = v___x_7617_;
v___y_7607_ = v_a_7600_;
goto v___jp_7605_;
}
else
{
lean_object* v___x_7618_; 
v___x_7618_ = l_Lake_mkLinkOrder___redArg(v_libs_7595_, v_a_7600_);
if (lean_ptr_tag(v___x_7618_) == 0)
{
lean_object* v_a_7619_; lean_object* v_a_7620_; 
v_a_7619_ = lean_ctor_get(v___x_7618_, 0);
lean_inc(v_a_7619_);
v_a_7620_ = lean_ctor_get(v___x_7618_, 1);
lean_inc(v_a_7620_);
lean_dec_ref_known(v___x_7618_, 2);
v_libs_7606_ = v_a_7619_;
v___y_7607_ = v_a_7620_;
goto v___jp_7605_;
}
else
{
lean_object* v_a_7621_; lean_object* v_a_7622_; lean_object* v___x_7624_; uint8_t v_isShared_7625_; uint8_t v_isSharedCheck_7629_; 
v_a_7621_ = lean_ctor_get(v___x_7618_, 0);
v_a_7622_ = lean_ctor_get(v___x_7618_, 1);
v_isSharedCheck_7629_ = !lean_is_exclusive(v___x_7618_);
if (v_isSharedCheck_7629_ == 0)
{
v___x_7624_ = v___x_7618_;
v_isShared_7625_ = v_isSharedCheck_7629_;
goto v_resetjp_7623_;
}
else
{
lean_inc(v_a_7622_);
lean_inc(v_a_7621_);
lean_dec(v___x_7618_);
v___x_7624_ = lean_box(0);
v_isShared_7625_ = v_isSharedCheck_7629_;
goto v_resetjp_7623_;
}
v_resetjp_7623_:
{
lean_object* v___x_7627_; 
if (v_isShared_7625_ == 0)
{
v___x_7627_ = v___x_7624_;
goto v_reusejp_7626_;
}
else
{
lean_object* v_reuseFailAlloc_7628_; 
v_reuseFailAlloc_7628_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7628_, 0, v_a_7621_);
lean_ctor_set(v_reuseFailAlloc_7628_, 1, v_a_7622_);
v___x_7627_ = v_reuseFailAlloc_7628_;
goto v_reusejp_7626_;
}
v_reusejp_7626_:
{
return v___x_7627_;
}
}
}
}
v___jp_7605_:
{
lean_object* v_leanLibDir_7608_; lean_object* v___x_7609_; lean_object* v___x_7610_; lean_object* v___x_7611_; lean_object* v___x_7612_; lean_object* v___x_7613_; lean_object* v___x_7614_; lean_object* v___x_7615_; lean_object* v___x_7616_; 
v_leanLibDir_7608_ = lean_ctor_get(v_lean_7604_, 3);
v___x_7609_ = l___private_Lake_Build_Common_0__Lake_mkLinkObjArgs(v_objs_7594_, v_libs_7606_);
lean_dec_ref(v_libs_7606_);
v___x_7610_ = l_Array_append___redArg(v___x_7609_, v_args_7596_);
v___x_7611_ = lean_obj_once(&l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0, &l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0_once, _init_l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0);
lean_inc_ref(v_leanLibDir_7608_);
v___x_7612_ = lean_array_push(v___x_7611_, v_leanLibDir_7608_);
v___x_7613_ = l_Array_append___redArg(v___x_7610_, v___x_7612_);
lean_dec_ref(v___x_7612_);
v___x_7614_ = l_Lake_LeanInstall_ccLinkFlags(v_sharedLean_7598_, v_lean_7604_);
v___x_7615_ = l_Array_append___redArg(v___x_7613_, v___x_7614_);
lean_dec_ref(v___x_7614_);
v___x_7616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7616_, 0, v___x_7615_);
lean_ctor_set(v___x_7616_, 1, v___y_7607_);
return v___x_7616_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___boxed(lean_object* v_objs_7630_, lean_object* v_libs_7631_, lean_object* v_args_7632_, lean_object* v_linkDeps_7633_, lean_object* v_sharedLean_7634_, lean_object* v_a_7635_, lean_object* v_a_7636_, lean_object* v_a_7637_){
_start:
{
uint8_t v_linkDeps_boxed_7638_; uint8_t v_sharedLean_boxed_7639_; lean_object* v_res_7640_; 
v_linkDeps_boxed_7638_ = lean_unbox(v_linkDeps_7633_);
v_sharedLean_boxed_7639_ = lean_unbox(v_sharedLean_7634_);
v_res_7640_ = l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg(v_objs_7630_, v_libs_7631_, v_args_7632_, v_linkDeps_boxed_7638_, v_sharedLean_boxed_7639_, v_a_7635_, v_a_7636_);
lean_dec_ref(v_a_7635_);
lean_dec_ref(v_args_7632_);
lean_dec_ref(v_libs_7631_);
lean_dec_ref(v_objs_7630_);
return v_res_7640_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs(lean_object* v_objs_7641_, lean_object* v_libs_7642_, lean_object* v_args_7643_, uint8_t v_linkDeps_7644_, uint8_t v_sharedLean_7645_, lean_object* v_a_7646_, lean_object* v_a_7647_, lean_object* v_a_7648_, lean_object* v_a_7649_, lean_object* v_a_7650_, lean_object* v_a_7651_){
_start:
{
lean_object* v_toContext_7653_; lean_object* v_lakeEnv_7654_; lean_object* v_lean_7655_; lean_object* v_libs_7657_; lean_object* v___y_7658_; 
v_toContext_7653_ = lean_ctor_get(v_a_7650_, 1);
v_lakeEnv_7654_ = lean_ctor_get(v_toContext_7653_, 0);
v_lean_7655_ = lean_ctor_get(v_lakeEnv_7654_, 1);
if (v_linkDeps_7644_ == 0)
{
lean_object* v___x_7670_; 
v___x_7670_ = ((lean_object*)(l_Lake_mkLinkOrder___redArg___closed__0));
v_libs_7657_ = v___x_7670_;
v___y_7658_ = v_a_7651_;
goto v___jp_7656_;
}
else
{
lean_object* v___x_7671_; 
v___x_7671_ = l_Lake_mkLinkOrder___redArg(v_libs_7642_, v_a_7651_);
if (lean_ptr_tag(v___x_7671_) == 0)
{
lean_object* v_a_7672_; lean_object* v_a_7673_; 
v_a_7672_ = lean_ctor_get(v___x_7671_, 0);
lean_inc(v_a_7672_);
v_a_7673_ = lean_ctor_get(v___x_7671_, 1);
lean_inc(v_a_7673_);
lean_dec_ref_known(v___x_7671_, 2);
v_libs_7657_ = v_a_7672_;
v___y_7658_ = v_a_7673_;
goto v___jp_7656_;
}
else
{
lean_object* v_a_7674_; lean_object* v_a_7675_; lean_object* v___x_7677_; uint8_t v_isShared_7678_; uint8_t v_isSharedCheck_7682_; 
v_a_7674_ = lean_ctor_get(v___x_7671_, 0);
v_a_7675_ = lean_ctor_get(v___x_7671_, 1);
v_isSharedCheck_7682_ = !lean_is_exclusive(v___x_7671_);
if (v_isSharedCheck_7682_ == 0)
{
v___x_7677_ = v___x_7671_;
v_isShared_7678_ = v_isSharedCheck_7682_;
goto v_resetjp_7676_;
}
else
{
lean_inc(v_a_7675_);
lean_inc(v_a_7674_);
lean_dec(v___x_7671_);
v___x_7677_ = lean_box(0);
v_isShared_7678_ = v_isSharedCheck_7682_;
goto v_resetjp_7676_;
}
v_resetjp_7676_:
{
lean_object* v___x_7680_; 
if (v_isShared_7678_ == 0)
{
v___x_7680_ = v___x_7677_;
goto v_reusejp_7679_;
}
else
{
lean_object* v_reuseFailAlloc_7681_; 
v_reuseFailAlloc_7681_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7681_, 0, v_a_7674_);
lean_ctor_set(v_reuseFailAlloc_7681_, 1, v_a_7675_);
v___x_7680_ = v_reuseFailAlloc_7681_;
goto v_reusejp_7679_;
}
v_reusejp_7679_:
{
return v___x_7680_;
}
}
}
}
v___jp_7656_:
{
lean_object* v_leanLibDir_7659_; lean_object* v___x_7660_; lean_object* v___x_7661_; lean_object* v___x_7662_; lean_object* v___x_7663_; lean_object* v___x_7664_; lean_object* v___x_7665_; lean_object* v___x_7666_; lean_object* v___x_7667_; lean_object* v___x_7668_; lean_object* v___x_7669_; 
v_leanLibDir_7659_ = lean_ctor_get(v_lean_7655_, 3);
v___x_7660_ = l___private_Lake_Build_Common_0__Lake_mkLinkObjArgs(v_objs_7641_, v_libs_7657_);
lean_dec_ref(v_libs_7657_);
v___x_7661_ = l_Array_append___redArg(v___x_7660_, v_args_7643_);
v___x_7662_ = lean_unsigned_to_nat(2u);
v___x_7663_ = lean_mk_empty_array_with_capacity(v___x_7662_);
lean_dec_ref(v___x_7663_);
v___x_7664_ = lean_obj_once(&l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0, &l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0_once, _init_l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0);
lean_inc_ref(v_leanLibDir_7659_);
v___x_7665_ = lean_array_push(v___x_7664_, v_leanLibDir_7659_);
v___x_7666_ = l_Array_append___redArg(v___x_7661_, v___x_7665_);
lean_dec_ref(v___x_7665_);
v___x_7667_ = l_Lake_LeanInstall_ccLinkFlags(v_sharedLean_7645_, v_lean_7655_);
v___x_7668_ = l_Array_append___redArg(v___x_7666_, v___x_7667_);
lean_dec_ref(v___x_7667_);
v___x_7669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7669_, 0, v___x_7668_);
lean_ctor_set(v___x_7669_, 1, v___y_7658_);
return v___x_7669_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___boxed(lean_object* v_objs_7683_, lean_object* v_libs_7684_, lean_object* v_args_7685_, lean_object* v_linkDeps_7686_, lean_object* v_sharedLean_7687_, lean_object* v_a_7688_, lean_object* v_a_7689_, lean_object* v_a_7690_, lean_object* v_a_7691_, lean_object* v_a_7692_, lean_object* v_a_7693_, lean_object* v_a_7694_){
_start:
{
uint8_t v_linkDeps_boxed_7695_; uint8_t v_sharedLean_boxed_7696_; lean_object* v_res_7697_; 
v_linkDeps_boxed_7695_ = lean_unbox(v_linkDeps_7686_);
v_sharedLean_boxed_7696_ = lean_unbox(v_sharedLean_7687_);
v_res_7697_ = l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs(v_objs_7683_, v_libs_7684_, v_args_7685_, v_linkDeps_boxed_7695_, v_sharedLean_boxed_7696_, v_a_7688_, v_a_7689_, v_a_7690_, v_a_7691_, v_a_7692_, v_a_7693_);
lean_dec_ref(v_a_7692_);
lean_dec_ref(v_a_7691_);
lean_dec(v_a_7690_);
lean_dec(v_a_7689_);
lean_dec_ref(v_a_7688_);
lean_dec_ref(v_args_7685_);
lean_dec_ref(v_libs_7684_);
lean_dec_ref(v_objs_7683_);
return v_res_7697_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildSharedLibSync___lam__0(lean_object* v_linkObjs_7698_, lean_object* v_args_7699_, lean_object* v_libFile_7700_, lean_object* v_linker_7701_, lean_object* v___y_7702_, uint8_t v_linkDeps_7703_, lean_object* v_linkLibs_7704_, lean_object* v___y_7705_, lean_object* v___y_7706_, lean_object* v___y_7707_, lean_object* v___y_7708_, lean_object* v___y_7709_, lean_object* v___y_7710_){
_start:
{
lean_object* v_libs_7713_; lean_object* v___y_7714_; 
if (v_linkDeps_7703_ == 0)
{
lean_object* v___x_7752_; 
v___x_7752_ = ((lean_object*)(l_Lake_mkLinkOrder___redArg___closed__0));
v_libs_7713_ = v___x_7752_;
v___y_7714_ = v___y_7710_;
goto v___jp_7712_;
}
else
{
lean_object* v___x_7753_; 
v___x_7753_ = l_Lake_mkLinkOrder___redArg(v_linkLibs_7704_, v___y_7710_);
if (lean_ptr_tag(v___x_7753_) == 0)
{
lean_object* v_a_7754_; lean_object* v_a_7755_; 
v_a_7754_ = lean_ctor_get(v___x_7753_, 0);
lean_inc(v_a_7754_);
v_a_7755_ = lean_ctor_get(v___x_7753_, 1);
lean_inc(v_a_7755_);
lean_dec_ref_known(v___x_7753_, 2);
v_libs_7713_ = v_a_7754_;
v___y_7714_ = v_a_7755_;
goto v___jp_7712_;
}
else
{
lean_object* v_a_7756_; lean_object* v_a_7757_; lean_object* v___x_7759_; uint8_t v_isShared_7760_; uint8_t v_isSharedCheck_7764_; 
lean_dec(v___y_7702_);
lean_dec_ref(v_linker_7701_);
lean_dec_ref(v_libFile_7700_);
v_a_7756_ = lean_ctor_get(v___x_7753_, 0);
v_a_7757_ = lean_ctor_get(v___x_7753_, 1);
v_isSharedCheck_7764_ = !lean_is_exclusive(v___x_7753_);
if (v_isSharedCheck_7764_ == 0)
{
v___x_7759_ = v___x_7753_;
v_isShared_7760_ = v_isSharedCheck_7764_;
goto v_resetjp_7758_;
}
else
{
lean_inc(v_a_7757_);
lean_inc(v_a_7756_);
lean_dec(v___x_7753_);
v___x_7759_ = lean_box(0);
v_isShared_7760_ = v_isSharedCheck_7764_;
goto v_resetjp_7758_;
}
v_resetjp_7758_:
{
lean_object* v___x_7762_; 
if (v_isShared_7760_ == 0)
{
v___x_7762_ = v___x_7759_;
goto v_reusejp_7761_;
}
else
{
lean_object* v_reuseFailAlloc_7763_; 
v_reuseFailAlloc_7763_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7763_, 0, v_a_7756_);
lean_ctor_set(v_reuseFailAlloc_7763_, 1, v_a_7757_);
v___x_7762_ = v_reuseFailAlloc_7763_;
goto v_reusejp_7761_;
}
v_reusejp_7761_:
{
return v___x_7762_;
}
}
}
}
v___jp_7712_:
{
lean_object* v_log_7715_; uint8_t v_action_7716_; uint8_t v_wantsRebuild_7717_; uint8_t v_canceled_7718_; lean_object* v_trace_7719_; lean_object* v_buildTime_7720_; lean_object* v___x_7722_; uint8_t v_isShared_7723_; uint8_t v_isSharedCheck_7751_; 
v_log_7715_ = lean_ctor_get(v___y_7714_, 0);
v_action_7716_ = lean_ctor_get_uint8(v___y_7714_, sizeof(void*)*3);
v_wantsRebuild_7717_ = lean_ctor_get_uint8(v___y_7714_, sizeof(void*)*3 + 1);
v_canceled_7718_ = lean_ctor_get_uint8(v___y_7714_, sizeof(void*)*3 + 2);
v_trace_7719_ = lean_ctor_get(v___y_7714_, 1);
v_buildTime_7720_ = lean_ctor_get(v___y_7714_, 2);
v_isSharedCheck_7751_ = !lean_is_exclusive(v___y_7714_);
if (v_isSharedCheck_7751_ == 0)
{
v___x_7722_ = v___y_7714_;
v_isShared_7723_ = v_isSharedCheck_7751_;
goto v_resetjp_7721_;
}
else
{
lean_inc(v_buildTime_7720_);
lean_inc(v_trace_7719_);
lean_inc(v_log_7715_);
lean_dec(v___y_7714_);
v___x_7722_ = lean_box(0);
v_isShared_7723_ = v_isSharedCheck_7751_;
goto v_resetjp_7721_;
}
v_resetjp_7721_:
{
lean_object* v___x_7724_; lean_object* v___x_7725_; lean_object* v___x_7726_; 
v___x_7724_ = l___private_Lake_Build_Common_0__Lake_mkLinkObjArgs(v_linkObjs_7698_, v_libs_7713_);
lean_dec_ref(v_libs_7713_);
v___x_7725_ = l_Array_append___redArg(v___x_7724_, v_args_7699_);
v___x_7726_ = l_Lake_compileSharedLib(v_libFile_7700_, v___x_7725_, v_linker_7701_, v___y_7702_, v_log_7715_);
lean_dec_ref(v___x_7725_);
if (lean_ptr_tag(v___x_7726_) == 0)
{
lean_object* v_a_7727_; lean_object* v_a_7728_; lean_object* v___x_7730_; uint8_t v_isShared_7731_; uint8_t v_isSharedCheck_7738_; 
v_a_7727_ = lean_ctor_get(v___x_7726_, 0);
v_a_7728_ = lean_ctor_get(v___x_7726_, 1);
v_isSharedCheck_7738_ = !lean_is_exclusive(v___x_7726_);
if (v_isSharedCheck_7738_ == 0)
{
v___x_7730_ = v___x_7726_;
v_isShared_7731_ = v_isSharedCheck_7738_;
goto v_resetjp_7729_;
}
else
{
lean_inc(v_a_7728_);
lean_inc(v_a_7727_);
lean_dec(v___x_7726_);
v___x_7730_ = lean_box(0);
v_isShared_7731_ = v_isSharedCheck_7738_;
goto v_resetjp_7729_;
}
v_resetjp_7729_:
{
lean_object* v___x_7733_; 
if (v_isShared_7723_ == 0)
{
lean_ctor_set(v___x_7722_, 0, v_a_7728_);
v___x_7733_ = v___x_7722_;
goto v_reusejp_7732_;
}
else
{
lean_object* v_reuseFailAlloc_7737_; 
v_reuseFailAlloc_7737_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_7737_, 0, v_a_7728_);
lean_ctor_set(v_reuseFailAlloc_7737_, 1, v_trace_7719_);
lean_ctor_set(v_reuseFailAlloc_7737_, 2, v_buildTime_7720_);
lean_ctor_set_uint8(v_reuseFailAlloc_7737_, sizeof(void*)*3, v_action_7716_);
lean_ctor_set_uint8(v_reuseFailAlloc_7737_, sizeof(void*)*3 + 1, v_wantsRebuild_7717_);
lean_ctor_set_uint8(v_reuseFailAlloc_7737_, sizeof(void*)*3 + 2, v_canceled_7718_);
v___x_7733_ = v_reuseFailAlloc_7737_;
goto v_reusejp_7732_;
}
v_reusejp_7732_:
{
lean_object* v___x_7735_; 
if (v_isShared_7731_ == 0)
{
lean_ctor_set(v___x_7730_, 1, v___x_7733_);
v___x_7735_ = v___x_7730_;
goto v_reusejp_7734_;
}
else
{
lean_object* v_reuseFailAlloc_7736_; 
v_reuseFailAlloc_7736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7736_, 0, v_a_7727_);
lean_ctor_set(v_reuseFailAlloc_7736_, 1, v___x_7733_);
v___x_7735_ = v_reuseFailAlloc_7736_;
goto v_reusejp_7734_;
}
v_reusejp_7734_:
{
return v___x_7735_;
}
}
}
}
else
{
lean_object* v_a_7739_; lean_object* v_a_7740_; lean_object* v___x_7742_; uint8_t v_isShared_7743_; uint8_t v_isSharedCheck_7750_; 
v_a_7739_ = lean_ctor_get(v___x_7726_, 0);
v_a_7740_ = lean_ctor_get(v___x_7726_, 1);
v_isSharedCheck_7750_ = !lean_is_exclusive(v___x_7726_);
if (v_isSharedCheck_7750_ == 0)
{
v___x_7742_ = v___x_7726_;
v_isShared_7743_ = v_isSharedCheck_7750_;
goto v_resetjp_7741_;
}
else
{
lean_inc(v_a_7740_);
lean_inc(v_a_7739_);
lean_dec(v___x_7726_);
v___x_7742_ = lean_box(0);
v_isShared_7743_ = v_isSharedCheck_7750_;
goto v_resetjp_7741_;
}
v_resetjp_7741_:
{
lean_object* v___x_7745_; 
if (v_isShared_7723_ == 0)
{
lean_ctor_set(v___x_7722_, 0, v_a_7740_);
v___x_7745_ = v___x_7722_;
goto v_reusejp_7744_;
}
else
{
lean_object* v_reuseFailAlloc_7749_; 
v_reuseFailAlloc_7749_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_7749_, 0, v_a_7740_);
lean_ctor_set(v_reuseFailAlloc_7749_, 1, v_trace_7719_);
lean_ctor_set(v_reuseFailAlloc_7749_, 2, v_buildTime_7720_);
lean_ctor_set_uint8(v_reuseFailAlloc_7749_, sizeof(void*)*3, v_action_7716_);
lean_ctor_set_uint8(v_reuseFailAlloc_7749_, sizeof(void*)*3 + 1, v_wantsRebuild_7717_);
lean_ctor_set_uint8(v_reuseFailAlloc_7749_, sizeof(void*)*3 + 2, v_canceled_7718_);
v___x_7745_ = v_reuseFailAlloc_7749_;
goto v_reusejp_7744_;
}
v_reusejp_7744_:
{
lean_object* v___x_7747_; 
if (v_isShared_7743_ == 0)
{
lean_ctor_set(v___x_7742_, 1, v___x_7745_);
v___x_7747_ = v___x_7742_;
goto v_reusejp_7746_;
}
else
{
lean_object* v_reuseFailAlloc_7748_; 
v_reuseFailAlloc_7748_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7748_, 0, v_a_7739_);
lean_ctor_set(v_reuseFailAlloc_7748_, 1, v___x_7745_);
v___x_7747_ = v_reuseFailAlloc_7748_;
goto v_reusejp_7746_;
}
v_reusejp_7746_:
{
return v___x_7747_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildSharedLibSync___lam__0___boxed(lean_object* v_linkObjs_7765_, lean_object* v_args_7766_, lean_object* v_libFile_7767_, lean_object* v_linker_7768_, lean_object* v___y_7769_, lean_object* v_linkDeps_7770_, lean_object* v_linkLibs_7771_, lean_object* v___y_7772_, lean_object* v___y_7773_, lean_object* v___y_7774_, lean_object* v___y_7775_, lean_object* v___y_7776_, lean_object* v___y_7777_, lean_object* v___y_7778_){
_start:
{
uint8_t v_linkDeps_boxed_7779_; lean_object* v_res_7780_; 
v_linkDeps_boxed_7779_ = lean_unbox(v_linkDeps_7770_);
v_res_7780_ = l_Lake_buildSharedLibSync___lam__0(v_linkObjs_7765_, v_args_7766_, v_libFile_7767_, v_linker_7768_, v___y_7769_, v_linkDeps_boxed_7779_, v_linkLibs_7771_, v___y_7772_, v___y_7773_, v___y_7774_, v___y_7775_, v___y_7776_, v___y_7777_);
lean_dec_ref(v___y_7776_);
lean_dec_ref(v___y_7775_);
lean_dec(v___y_7774_);
lean_dec(v___y_7773_);
lean_dec_ref(v___y_7772_);
lean_dec_ref(v_linkLibs_7771_);
lean_dec_ref(v_args_7766_);
lean_dec_ref(v_linkObjs_7765_);
return v_res_7780_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildSharedLibSync(lean_object* v_libName_7782_, lean_object* v_libFile_7783_, lean_object* v_linkObjs_7784_, lean_object* v_linkLibs_7785_, lean_object* v_args_7786_, lean_object* v_linker_7787_, uint8_t v_plugin_7788_, uint8_t v_linkDeps_7789_, lean_object* v_macosxDeploymentTarget_x3f_7790_, lean_object* v_a_7791_, lean_object* v_a_7792_, lean_object* v_a_7793_, lean_object* v_a_7794_, lean_object* v_a_7795_, lean_object* v_a_7796_){
_start:
{
lean_object* v___y_7799_; lean_object* v___y_7800_; lean_object* v___y_7801_; lean_object* v___y_7802_; lean_object* v___y_7803_; lean_object* v___y_7804_; lean_object* v___y_7805_; lean_object* v_log_7831_; uint8_t v_action_7832_; uint8_t v_wantsRebuild_7833_; uint8_t v_canceled_7834_; lean_object* v_trace_7835_; lean_object* v_buildTime_7836_; lean_object* v___x_7838_; uint8_t v_isShared_7839_; uint8_t v_isSharedCheck_7866_; 
v_log_7831_ = lean_ctor_get(v_a_7796_, 0);
v_action_7832_ = lean_ctor_get_uint8(v_a_7796_, sizeof(void*)*3);
v_wantsRebuild_7833_ = lean_ctor_get_uint8(v_a_7796_, sizeof(void*)*3 + 1);
v_canceled_7834_ = lean_ctor_get_uint8(v_a_7796_, sizeof(void*)*3 + 2);
v_trace_7835_ = lean_ctor_get(v_a_7796_, 1);
v_buildTime_7836_ = lean_ctor_get(v_a_7796_, 2);
v_isSharedCheck_7866_ = !lean_is_exclusive(v_a_7796_);
if (v_isSharedCheck_7866_ == 0)
{
v___x_7838_ = v_a_7796_;
v_isShared_7839_ = v_isSharedCheck_7866_;
goto v_resetjp_7837_;
}
else
{
lean_inc(v_buildTime_7836_);
lean_inc(v_trace_7835_);
lean_inc(v_log_7831_);
lean_dec(v_a_7796_);
v___x_7838_ = lean_box(0);
v_isShared_7839_ = v_isSharedCheck_7866_;
goto v_resetjp_7837_;
}
v___jp_7798_:
{
uint8_t v___x_7806_; lean_object* v___x_7807_; uint8_t v___x_7808_; lean_object* v___x_7809_; 
v___x_7806_ = 0;
v___x_7807_ = l_Lake_sharedLibExt;
v___x_7808_ = 1;
v___x_7809_ = l_Lake_buildArtifactUnlessUpToDate(v_libFile_7783_, v___y_7799_, v___x_7806_, v___x_7807_, v___x_7808_, v___x_7806_, v___x_7806_, v___y_7800_, v___y_7801_, v___y_7802_, v___y_7803_, v___y_7804_, v___y_7805_);
if (lean_ptr_tag(v___x_7809_) == 0)
{
lean_object* v_a_7810_; lean_object* v_a_7811_; lean_object* v___x_7813_; uint8_t v_isShared_7814_; uint8_t v_isSharedCheck_7821_; 
v_a_7810_ = lean_ctor_get(v___x_7809_, 0);
v_a_7811_ = lean_ctor_get(v___x_7809_, 1);
v_isSharedCheck_7821_ = !lean_is_exclusive(v___x_7809_);
if (v_isSharedCheck_7821_ == 0)
{
v___x_7813_ = v___x_7809_;
v_isShared_7814_ = v_isSharedCheck_7821_;
goto v_resetjp_7812_;
}
else
{
lean_inc(v_a_7811_);
lean_inc(v_a_7810_);
lean_dec(v___x_7809_);
v___x_7813_ = lean_box(0);
v_isShared_7814_ = v_isSharedCheck_7821_;
goto v_resetjp_7812_;
}
v_resetjp_7812_:
{
lean_object* v_path_7815_; lean_object* v___x_7816_; lean_object* v___x_7817_; lean_object* v___x_7819_; 
v_path_7815_ = lean_ctor_get(v_a_7810_, 1);
lean_inc_ref(v_path_7815_);
lean_dec(v_a_7810_);
v___x_7816_ = ((lean_object*)(l_Lake_mkLinkOrder___redArg___closed__0));
v___x_7817_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_7817_, 0, v_path_7815_);
lean_ctor_set(v___x_7817_, 1, v_libName_7782_);
lean_ctor_set(v___x_7817_, 2, v_linkLibs_7785_);
lean_ctor_set(v___x_7817_, 3, v___x_7816_);
lean_ctor_set_uint8(v___x_7817_, sizeof(void*)*4, v_plugin_7788_);
if (v_isShared_7814_ == 0)
{
lean_ctor_set(v___x_7813_, 0, v___x_7817_);
v___x_7819_ = v___x_7813_;
goto v_reusejp_7818_;
}
else
{
lean_object* v_reuseFailAlloc_7820_; 
v_reuseFailAlloc_7820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7820_, 0, v___x_7817_);
lean_ctor_set(v_reuseFailAlloc_7820_, 1, v_a_7811_);
v___x_7819_ = v_reuseFailAlloc_7820_;
goto v_reusejp_7818_;
}
v_reusejp_7818_:
{
return v___x_7819_;
}
}
}
else
{
lean_object* v_a_7822_; lean_object* v_a_7823_; lean_object* v___x_7825_; uint8_t v_isShared_7826_; uint8_t v_isSharedCheck_7830_; 
lean_dec_ref(v_linkLibs_7785_);
lean_dec_ref(v_libName_7782_);
v_a_7822_ = lean_ctor_get(v___x_7809_, 0);
v_a_7823_ = lean_ctor_get(v___x_7809_, 1);
v_isSharedCheck_7830_ = !lean_is_exclusive(v___x_7809_);
if (v_isSharedCheck_7830_ == 0)
{
v___x_7825_ = v___x_7809_;
v_isShared_7826_ = v_isSharedCheck_7830_;
goto v_resetjp_7824_;
}
else
{
lean_inc(v_a_7823_);
lean_inc(v_a_7822_);
lean_dec(v___x_7809_);
v___x_7825_ = lean_box(0);
v_isShared_7826_ = v_isSharedCheck_7830_;
goto v_resetjp_7824_;
}
v_resetjp_7824_:
{
lean_object* v___x_7828_; 
if (v_isShared_7826_ == 0)
{
v___x_7828_ = v___x_7825_;
goto v_reusejp_7827_;
}
else
{
lean_object* v_reuseFailAlloc_7829_; 
v_reuseFailAlloc_7829_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7829_, 0, v_a_7822_);
lean_ctor_set(v_reuseFailAlloc_7829_, 1, v_a_7823_);
v___x_7828_ = v_reuseFailAlloc_7829_;
goto v_reusejp_7827_;
}
v_reusejp_7827_:
{
return v___x_7828_;
}
}
}
}
v_resetjp_7837_:
{
lean_object* v___x_7840_; lean_object* v___x_7841_; lean_object* v___x_7843_; 
v___x_7840_ = l_Lake_platformTrace;
v___x_7841_ = l_Lake_BuildTrace_mix(v_trace_7835_, v___x_7840_);
lean_inc(v_buildTime_7836_);
lean_inc_ref(v___x_7841_);
lean_inc_ref(v_log_7831_);
if (v_isShared_7839_ == 0)
{
lean_ctor_set(v___x_7838_, 1, v___x_7841_);
v___x_7843_ = v___x_7838_;
goto v_reusejp_7842_;
}
else
{
lean_object* v_reuseFailAlloc_7865_; 
v_reuseFailAlloc_7865_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_7865_, 0, v_log_7831_);
lean_ctor_set(v_reuseFailAlloc_7865_, 1, v___x_7841_);
lean_ctor_set(v_reuseFailAlloc_7865_, 2, v_buildTime_7836_);
lean_ctor_set_uint8(v_reuseFailAlloc_7865_, sizeof(void*)*3, v_action_7832_);
lean_ctor_set_uint8(v_reuseFailAlloc_7865_, sizeof(void*)*3 + 1, v_wantsRebuild_7833_);
lean_ctor_set_uint8(v_reuseFailAlloc_7865_, sizeof(void*)*3 + 2, v_canceled_7834_);
v___x_7843_ = v_reuseFailAlloc_7865_;
goto v_reusejp_7842_;
}
v_reusejp_7842_:
{
lean_object* v___y_7845_; lean_object* v_val_7846_; 
if (!lean_is_scalar(v_macosxDeploymentTarget_x3f_7790_))
{
lean_object* v_val_7864_; 
lean_dec_ref(v___x_7843_);
v_val_7864_ = lean_ctor_get(v_macosxDeploymentTarget_x3f_7790_, 0);
lean_inc(v_val_7864_);
v___y_7845_ = v_macosxDeploymentTarget_x3f_7790_;
v_val_7846_ = v_val_7864_;
goto v___jp_7844_;
}
else
{
lean_object* v_toBuildConfig_7859_; lean_object* v_macosxDeploymentTarget_x3f_7860_; lean_object* v___x_7861_; lean_object* v___f_7862_; 
v_toBuildConfig_7859_ = lean_ctor_get(v_a_7795_, 0);
v_macosxDeploymentTarget_x3f_7860_ = lean_ctor_get(v_toBuildConfig_7859_, 4);
v___x_7861_ = lean_box(v_linkDeps_7789_);
lean_inc_ref(v_linkLibs_7785_);
lean_inc(v_macosxDeploymentTarget_x3f_7860_);
lean_inc_ref(v_linker_7787_);
lean_inc_ref(v_libFile_7783_);
lean_inc_ref(v_args_7786_);
lean_inc_ref(v_linkObjs_7784_);
v___f_7862_ = lean_alloc_closure((void*)(l_Lake_buildSharedLibSync___lam__0___boxed), 14, 7);
lean_closure_set(v___f_7862_, 0, v_linkObjs_7784_);
lean_closure_set(v___f_7862_, 1, v_args_7786_);
lean_closure_set(v___f_7862_, 2, v_libFile_7783_);
lean_closure_set(v___f_7862_, 3, v_linker_7787_);
lean_closure_set(v___f_7862_, 4, v_macosxDeploymentTarget_x3f_7860_);
lean_closure_set(v___f_7862_, 5, v___x_7861_);
lean_closure_set(v___f_7862_, 6, v_linkLibs_7785_);
if (lean_obj_tag(v_macosxDeploymentTarget_x3f_7860_) == 1)
{
lean_object* v_val_7863_; 
lean_dec_ref(v___f_7862_);
lean_dec_ref(v___x_7843_);
v_val_7863_ = lean_ctor_get(v_macosxDeploymentTarget_x3f_7860_, 0);
lean_inc(v_val_7863_);
lean_inc_ref(v_macosxDeploymentTarget_x3f_7860_);
v___y_7845_ = v_macosxDeploymentTarget_x3f_7860_;
v_val_7846_ = v_val_7863_;
goto v___jp_7844_;
}
else
{
lean_dec_ref(v___x_7841_);
lean_dec(v_buildTime_7836_);
lean_dec_ref(v_log_7831_);
lean_dec_ref(v_linker_7787_);
lean_dec_ref(v_args_7786_);
lean_dec_ref(v_linkObjs_7784_);
v___y_7799_ = v___f_7862_;
v___y_7800_ = v_a_7791_;
v___y_7801_ = v_a_7792_;
v___y_7802_ = v_a_7793_;
v___y_7803_ = v_a_7794_;
v___y_7804_ = v_a_7795_;
v___y_7805_ = v___x_7843_;
goto v___jp_7798_;
}
}
v___jp_7844_:
{
lean_object* v___x_7847_; lean_object* v___f_7848_; uint64_t v___x_7849_; uint64_t v___x_7850_; uint64_t v___x_7851_; lean_object* v___x_7852_; lean_object* v___x_7853_; lean_object* v___x_7854_; lean_object* v___x_7855_; lean_object* v___x_7856_; lean_object* v___x_7857_; lean_object* v___x_7858_; 
v___x_7847_ = lean_box(v_linkDeps_7789_);
lean_inc_ref(v_linkLibs_7785_);
lean_inc_ref(v_libFile_7783_);
v___f_7848_ = lean_alloc_closure((void*)(l_Lake_buildSharedLibSync___lam__0___boxed), 14, 7);
lean_closure_set(v___f_7848_, 0, v_linkObjs_7784_);
lean_closure_set(v___f_7848_, 1, v_args_7786_);
lean_closure_set(v___f_7848_, 2, v_libFile_7783_);
lean_closure_set(v___f_7848_, 3, v_linker_7787_);
lean_closure_set(v___f_7848_, 4, v___y_7845_);
lean_closure_set(v___f_7848_, 5, v___x_7847_);
lean_closure_set(v___f_7848_, 6, v_linkLibs_7785_);
v___x_7849_ = l_Lake_Hash_nil;
v___x_7850_ = lean_string_hash(v_val_7846_);
v___x_7851_ = lean_uint64_mix_hash(v___x_7849_, v___x_7850_);
v___x_7852_ = ((lean_object*)(l_Lake_buildSharedLibSync___closed__0));
v___x_7853_ = lean_string_append(v___x_7852_, v_val_7846_);
lean_dec_ref(v_val_7846_);
v___x_7854_ = lean_box(0);
v___x_7855_ = lean_obj_once(&l_Lake_platformTrace___closed__3, &l_Lake_platformTrace___closed__3_once, _init_l_Lake_platformTrace___closed__3);
v___x_7856_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_7856_, 0, v___x_7853_);
lean_ctor_set(v___x_7856_, 1, v___x_7854_);
lean_ctor_set(v___x_7856_, 2, v___x_7855_);
lean_ctor_set_uint64(v___x_7856_, sizeof(void*)*3, v___x_7851_);
v___x_7857_ = l_Lake_BuildTrace_mix(v___x_7841_, v___x_7856_);
v___x_7858_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_7858_, 0, v_log_7831_);
lean_ctor_set(v___x_7858_, 1, v___x_7857_);
lean_ctor_set(v___x_7858_, 2, v_buildTime_7836_);
lean_ctor_set_uint8(v___x_7858_, sizeof(void*)*3, v_action_7832_);
lean_ctor_set_uint8(v___x_7858_, sizeof(void*)*3 + 1, v_wantsRebuild_7833_);
lean_ctor_set_uint8(v___x_7858_, sizeof(void*)*3 + 2, v_canceled_7834_);
v___y_7799_ = v___f_7848_;
v___y_7800_ = v_a_7791_;
v___y_7801_ = v_a_7792_;
v___y_7802_ = v_a_7793_;
v___y_7803_ = v_a_7794_;
v___y_7804_ = v_a_7795_;
v___y_7805_ = v___x_7858_;
goto v___jp_7798_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildSharedLibSync___boxed(lean_object* v_libName_7867_, lean_object* v_libFile_7868_, lean_object* v_linkObjs_7869_, lean_object* v_linkLibs_7870_, lean_object* v_args_7871_, lean_object* v_linker_7872_, lean_object* v_plugin_7873_, lean_object* v_linkDeps_7874_, lean_object* v_macosxDeploymentTarget_x3f_7875_, lean_object* v_a_7876_, lean_object* v_a_7877_, lean_object* v_a_7878_, lean_object* v_a_7879_, lean_object* v_a_7880_, lean_object* v_a_7881_, lean_object* v_a_7882_){
_start:
{
uint8_t v_plugin_boxed_7883_; uint8_t v_linkDeps_boxed_7884_; lean_object* v_res_7885_; 
v_plugin_boxed_7883_ = lean_unbox(v_plugin_7873_);
v_linkDeps_boxed_7884_ = lean_unbox(v_linkDeps_7874_);
v_res_7885_ = l_Lake_buildSharedLibSync(v_libName_7867_, v_libFile_7868_, v_linkObjs_7869_, v_linkLibs_7870_, v_args_7871_, v_linker_7872_, v_plugin_boxed_7883_, v_linkDeps_boxed_7884_, v_macosxDeploymentTarget_x3f_7875_, v_a_7876_, v_a_7877_, v_a_7878_, v_a_7879_, v_a_7880_, v_a_7881_);
lean_dec_ref(v_a_7880_);
lean_dec_ref(v_a_7879_);
lean_dec(v_a_7878_);
lean_dec(v_a_7877_);
return v_res_7885_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildSharedLib___lam__0(lean_object* v_extraDepTrace_7886_, lean_object* v_traceArgs_7887_, lean_object* v_weakArgs_7888_, lean_object* v_libName_7889_, lean_object* v_libFile_7890_, lean_object* v_objs_7891_, lean_object* v_linker_7892_, uint8_t v_plugin_7893_, uint8_t v_linkDeps_7894_, lean_object* v_macosxDeploymentTarget_x3f_7895_, lean_object* v_libs_7896_, lean_object* v___y_7897_, lean_object* v___y_7898_, lean_object* v___y_7899_, lean_object* v___y_7900_, lean_object* v___y_7901_, lean_object* v___y_7902_){
_start:
{
lean_object* v___x_7904_; 
lean_inc_ref(v___y_7901_);
lean_inc_ref(v___y_7900_);
lean_inc(v___y_7899_);
lean_inc(v___y_7898_);
lean_inc_ref(v___y_7897_);
v___x_7904_ = lean_apply_7(v_extraDepTrace_7886_, v___y_7897_, v___y_7898_, v___y_7899_, v___y_7900_, v___y_7901_, v___y_7902_, lean_box(0));
if (lean_ptr_tag(v___x_7904_) == 0)
{
lean_object* v_a_7905_; lean_object* v_a_7906_; lean_object* v_log_7907_; uint8_t v_action_7908_; uint8_t v_wantsRebuild_7909_; uint8_t v_canceled_7910_; lean_object* v_trace_7911_; lean_object* v_buildTime_7912_; lean_object* v___x_7914_; uint8_t v_isShared_7915_; uint8_t v_isSharedCheck_7941_; 
v_a_7905_ = lean_ctor_get(v___x_7904_, 1);
lean_inc(v_a_7905_);
v_a_7906_ = lean_ctor_get(v___x_7904_, 0);
lean_inc(v_a_7906_);
lean_dec_ref_known(v___x_7904_, 2);
v_log_7907_ = lean_ctor_get(v_a_7905_, 0);
v_action_7908_ = lean_ctor_get_uint8(v_a_7905_, sizeof(void*)*3);
v_wantsRebuild_7909_ = lean_ctor_get_uint8(v_a_7905_, sizeof(void*)*3 + 1);
v_canceled_7910_ = lean_ctor_get_uint8(v_a_7905_, sizeof(void*)*3 + 2);
v_trace_7911_ = lean_ctor_get(v_a_7905_, 1);
v_buildTime_7912_ = lean_ctor_get(v_a_7905_, 2);
v_isSharedCheck_7941_ = !lean_is_exclusive(v_a_7905_);
if (v_isSharedCheck_7941_ == 0)
{
v___x_7914_ = v_a_7905_;
v_isShared_7915_ = v_isSharedCheck_7941_;
goto v_resetjp_7913_;
}
else
{
lean_inc(v_buildTime_7912_);
lean_inc(v_trace_7911_);
lean_inc(v_log_7907_);
lean_dec(v_a_7905_);
v___x_7914_ = lean_box(0);
v_isShared_7915_ = v_isSharedCheck_7941_;
goto v_resetjp_7913_;
}
v_resetjp_7913_:
{
lean_object* v___x_7916_; uint64_t v___y_7918_; uint64_t v___x_7934_; lean_object* v___x_7935_; lean_object* v___x_7936_; uint8_t v___x_7937_; 
v___x_7916_ = l_Lake_BuildTrace_mix(v_trace_7911_, v_a_7906_);
v___x_7934_ = l_Lake_Hash_nil;
v___x_7935_ = lean_unsigned_to_nat(0u);
v___x_7936_ = lean_array_get_size(v_traceArgs_7887_);
v___x_7937_ = lean_nat_dec_lt(v___x_7935_, v___x_7936_);
if (v___x_7937_ == 0)
{
v___y_7918_ = v___x_7934_;
goto v___jp_7917_;
}
else
{
size_t v___x_7938_; size_t v___x_7939_; uint64_t v___x_7940_; 
v___x_7938_ = ((size_t)0ULL);
v___x_7939_ = lean_usize_of_nat(v___x_7936_);
v___x_7940_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Internal_buildLeanO_spec__1(v_traceArgs_7887_, v___x_7938_, v___x_7939_, v___x_7934_);
v___y_7918_ = v___x_7940_;
goto v___jp_7917_;
}
v___jp_7917_:
{
lean_object* v___x_7919_; lean_object* v___x_7920_; lean_object* v___x_7921_; lean_object* v___x_7922_; lean_object* v___x_7923_; lean_object* v___x_7924_; lean_object* v___x_7925_; lean_object* v___x_7926_; lean_object* v___x_7927_; lean_object* v___x_7928_; lean_object* v___x_7930_; 
v___x_7919_ = ((lean_object*)(l_Lake_buildO___lam__2___closed__0));
v___x_7920_ = ((lean_object*)(l_Lake_buildO___lam__2___closed__1));
lean_inc_ref(v_traceArgs_7887_);
v___x_7921_ = lean_array_to_list(v_traceArgs_7887_);
v___x_7922_ = l_List_toString___at___00Lake_Internal_buildLeanO_spec__0(v___x_7921_);
lean_dec(v___x_7921_);
v___x_7923_ = lean_string_append(v___x_7920_, v___x_7922_);
lean_dec_ref(v___x_7922_);
v___x_7924_ = lean_string_append(v___x_7919_, v___x_7923_);
lean_dec_ref(v___x_7923_);
v___x_7925_ = lean_box(0);
v___x_7926_ = lean_obj_once(&l_Lake_platformTrace___closed__3, &l_Lake_platformTrace___closed__3_once, _init_l_Lake_platformTrace___closed__3);
v___x_7927_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_7927_, 0, v___x_7924_);
lean_ctor_set(v___x_7927_, 1, v___x_7925_);
lean_ctor_set(v___x_7927_, 2, v___x_7926_);
lean_ctor_set_uint64(v___x_7927_, sizeof(void*)*3, v___y_7918_);
v___x_7928_ = l_Lake_BuildTrace_mix(v___x_7916_, v___x_7927_);
if (v_isShared_7915_ == 0)
{
lean_ctor_set(v___x_7914_, 1, v___x_7928_);
v___x_7930_ = v___x_7914_;
goto v_reusejp_7929_;
}
else
{
lean_object* v_reuseFailAlloc_7933_; 
v_reuseFailAlloc_7933_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_7933_, 0, v_log_7907_);
lean_ctor_set(v_reuseFailAlloc_7933_, 1, v___x_7928_);
lean_ctor_set(v_reuseFailAlloc_7933_, 2, v_buildTime_7912_);
lean_ctor_set_uint8(v_reuseFailAlloc_7933_, sizeof(void*)*3, v_action_7908_);
lean_ctor_set_uint8(v_reuseFailAlloc_7933_, sizeof(void*)*3 + 1, v_wantsRebuild_7909_);
lean_ctor_set_uint8(v_reuseFailAlloc_7933_, sizeof(void*)*3 + 2, v_canceled_7910_);
v___x_7930_ = v_reuseFailAlloc_7933_;
goto v_reusejp_7929_;
}
v_reusejp_7929_:
{
lean_object* v___x_7931_; lean_object* v___x_7932_; 
v___x_7931_ = l_Array_append___redArg(v_weakArgs_7888_, v_traceArgs_7887_);
lean_dec_ref(v_traceArgs_7887_);
v___x_7932_ = l_Lake_buildSharedLibSync(v_libName_7889_, v_libFile_7890_, v_objs_7891_, v_libs_7896_, v___x_7931_, v_linker_7892_, v_plugin_7893_, v_linkDeps_7894_, v_macosxDeploymentTarget_x3f_7895_, v___y_7897_, v___y_7898_, v___y_7899_, v___y_7900_, v___y_7901_, v___x_7930_);
return v___x_7932_;
}
}
}
}
else
{
lean_object* v_a_7942_; lean_object* v_a_7943_; lean_object* v___x_7945_; uint8_t v_isShared_7946_; uint8_t v_isSharedCheck_7950_; 
lean_dec_ref(v___y_7897_);
lean_dec_ref(v_libs_7896_);
lean_dec(v_macosxDeploymentTarget_x3f_7895_);
lean_dec_ref(v_linker_7892_);
lean_dec_ref(v_objs_7891_);
lean_dec_ref(v_libFile_7890_);
lean_dec_ref(v_libName_7889_);
lean_dec_ref(v_weakArgs_7888_);
lean_dec_ref(v_traceArgs_7887_);
v_a_7942_ = lean_ctor_get(v___x_7904_, 0);
v_a_7943_ = lean_ctor_get(v___x_7904_, 1);
v_isSharedCheck_7950_ = !lean_is_exclusive(v___x_7904_);
if (v_isSharedCheck_7950_ == 0)
{
v___x_7945_ = v___x_7904_;
v_isShared_7946_ = v_isSharedCheck_7950_;
goto v_resetjp_7944_;
}
else
{
lean_inc(v_a_7943_);
lean_inc(v_a_7942_);
lean_dec(v___x_7904_);
v___x_7945_ = lean_box(0);
v_isShared_7946_ = v_isSharedCheck_7950_;
goto v_resetjp_7944_;
}
v_resetjp_7944_:
{
lean_object* v___x_7948_; 
if (v_isShared_7946_ == 0)
{
v___x_7948_ = v___x_7945_;
goto v_reusejp_7947_;
}
else
{
lean_object* v_reuseFailAlloc_7949_; 
v_reuseFailAlloc_7949_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7949_, 0, v_a_7942_);
lean_ctor_set(v_reuseFailAlloc_7949_, 1, v_a_7943_);
v___x_7948_ = v_reuseFailAlloc_7949_;
goto v_reusejp_7947_;
}
v_reusejp_7947_:
{
return v___x_7948_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildSharedLib___lam__0___boxed(lean_object** _args){
lean_object* v_extraDepTrace_7951_ = _args[0];
lean_object* v_traceArgs_7952_ = _args[1];
lean_object* v_weakArgs_7953_ = _args[2];
lean_object* v_libName_7954_ = _args[3];
lean_object* v_libFile_7955_ = _args[4];
lean_object* v_objs_7956_ = _args[5];
lean_object* v_linker_7957_ = _args[6];
lean_object* v_plugin_7958_ = _args[7];
lean_object* v_linkDeps_7959_ = _args[8];
lean_object* v_macosxDeploymentTarget_x3f_7960_ = _args[9];
lean_object* v_libs_7961_ = _args[10];
lean_object* v___y_7962_ = _args[11];
lean_object* v___y_7963_ = _args[12];
lean_object* v___y_7964_ = _args[13];
lean_object* v___y_7965_ = _args[14];
lean_object* v___y_7966_ = _args[15];
lean_object* v___y_7967_ = _args[16];
lean_object* v___y_7968_ = _args[17];
_start:
{
uint8_t v_plugin_boxed_7969_; uint8_t v_linkDeps_boxed_7970_; lean_object* v_res_7971_; 
v_plugin_boxed_7969_ = lean_unbox(v_plugin_7958_);
v_linkDeps_boxed_7970_ = lean_unbox(v_linkDeps_7959_);
v_res_7971_ = l_Lake_buildSharedLib___lam__0(v_extraDepTrace_7951_, v_traceArgs_7952_, v_weakArgs_7953_, v_libName_7954_, v_libFile_7955_, v_objs_7956_, v_linker_7957_, v_plugin_boxed_7969_, v_linkDeps_boxed_7970_, v_macosxDeploymentTarget_x3f_7960_, v_libs_7961_, v___y_7962_, v___y_7963_, v___y_7964_, v___y_7965_, v___y_7966_, v___y_7967_);
lean_dec_ref(v___y_7966_);
lean_dec_ref(v___y_7965_);
lean_dec(v___y_7964_);
lean_dec(v___y_7963_);
return v_res_7971_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildSharedLib___lam__1(lean_object* v_extraDepTrace_7973_, lean_object* v_traceArgs_7974_, lean_object* v_weakArgs_7975_, lean_object* v_libName_7976_, lean_object* v_libFile_7977_, lean_object* v_linker_7978_, uint8_t v_plugin_7979_, uint8_t v_linkDeps_7980_, lean_object* v_macosxDeploymentTarget_x3f_7981_, lean_object* v_linkLibs_7982_, lean_object* v___x_7983_, lean_object* v_objs_7984_, lean_object* v___y_7985_, lean_object* v___y_7986_, lean_object* v___y_7987_, lean_object* v___y_7988_, lean_object* v___y_7989_, lean_object* v___y_7990_){
_start:
{
lean_object* v_trace_7992_; lean_object* v___x_7993_; lean_object* v___x_7994_; lean_object* v___f_7995_; lean_object* v___x_7996_; lean_object* v___x_7997_; lean_object* v___x_7998_; uint8_t v___x_7999_; lean_object* v___x_8000_; lean_object* v___x_8001_; 
v_trace_7992_ = lean_ctor_get(v___y_7990_, 1);
v___x_7993_ = lean_box(v_plugin_7979_);
v___x_7994_ = lean_box(v_linkDeps_7980_);
v___f_7995_ = lean_alloc_closure((void*)(l_Lake_buildSharedLib___lam__0___boxed), 18, 10);
lean_closure_set(v___f_7995_, 0, v_extraDepTrace_7973_);
lean_closure_set(v___f_7995_, 1, v_traceArgs_7974_);
lean_closure_set(v___f_7995_, 2, v_weakArgs_7975_);
lean_closure_set(v___f_7995_, 3, v_libName_7976_);
lean_closure_set(v___f_7995_, 4, v_libFile_7977_);
lean_closure_set(v___f_7995_, 5, v_objs_7984_);
lean_closure_set(v___f_7995_, 6, v_linker_7978_);
lean_closure_set(v___f_7995_, 7, v___x_7993_);
lean_closure_set(v___f_7995_, 8, v___x_7994_);
lean_closure_set(v___f_7995_, 9, v_macosxDeploymentTarget_x3f_7981_);
v___x_7996_ = ((lean_object*)(l_Lake_buildSharedLib___lam__1___closed__0));
v___x_7997_ = l_Lake_Job_collectArray___redArg(v_linkLibs_7982_, v___x_7996_);
v___x_7998_ = lean_unsigned_to_nat(0u);
v___x_7999_ = 0;
v___x_8000_ = l_Lake_Job_mapM___redArg(v___x_7983_, v___x_7997_, v___f_7995_, v___x_7998_, v___x_7999_, v___y_7985_, v___y_7986_, v___y_7987_, v___y_7988_, v___y_7989_, v_trace_7992_);
v___x_8001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_8001_, 0, v___x_8000_);
lean_ctor_set(v___x_8001_, 1, v___y_7990_);
return v___x_8001_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildSharedLib___lam__1___boxed(lean_object** _args){
lean_object* v_extraDepTrace_8002_ = _args[0];
lean_object* v_traceArgs_8003_ = _args[1];
lean_object* v_weakArgs_8004_ = _args[2];
lean_object* v_libName_8005_ = _args[3];
lean_object* v_libFile_8006_ = _args[4];
lean_object* v_linker_8007_ = _args[5];
lean_object* v_plugin_8008_ = _args[6];
lean_object* v_linkDeps_8009_ = _args[7];
lean_object* v_macosxDeploymentTarget_x3f_8010_ = _args[8];
lean_object* v_linkLibs_8011_ = _args[9];
lean_object* v___x_8012_ = _args[10];
lean_object* v_objs_8013_ = _args[11];
lean_object* v___y_8014_ = _args[12];
lean_object* v___y_8015_ = _args[13];
lean_object* v___y_8016_ = _args[14];
lean_object* v___y_8017_ = _args[15];
lean_object* v___y_8018_ = _args[16];
lean_object* v___y_8019_ = _args[17];
lean_object* v___y_8020_ = _args[18];
_start:
{
uint8_t v_plugin_boxed_8021_; uint8_t v_linkDeps_boxed_8022_; lean_object* v_res_8023_; 
v_plugin_boxed_8021_ = lean_unbox(v_plugin_8008_);
v_linkDeps_boxed_8022_ = lean_unbox(v_linkDeps_8009_);
v_res_8023_ = l_Lake_buildSharedLib___lam__1(v_extraDepTrace_8002_, v_traceArgs_8003_, v_weakArgs_8004_, v_libName_8005_, v_libFile_8006_, v_linker_8007_, v_plugin_boxed_8021_, v_linkDeps_boxed_8022_, v_macosxDeploymentTarget_x3f_8010_, v_linkLibs_8011_, v___x_8012_, v_objs_8013_, v___y_8014_, v___y_8015_, v___y_8016_, v___y_8017_, v___y_8018_, v___y_8019_);
lean_dec_ref(v___y_8018_);
lean_dec_ref(v___y_8017_);
lean_dec(v___y_8016_);
lean_dec(v___y_8015_);
lean_dec_ref(v_linkLibs_8011_);
return v_res_8023_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildSharedLib(lean_object* v_libName_8025_, lean_object* v_libFile_8026_, lean_object* v_linkObjs_8027_, lean_object* v_linkLibs_8028_, lean_object* v_weakArgs_8029_, lean_object* v_traceArgs_8030_, lean_object* v_linker_8031_, lean_object* v_extraDepTrace_8032_, uint8_t v_plugin_8033_, uint8_t v_linkDeps_8034_, lean_object* v_macosxDeploymentTarget_x3f_8035_, lean_object* v_a_8036_, lean_object* v_a_8037_, lean_object* v_a_8038_, lean_object* v_a_8039_, lean_object* v_a_8040_, lean_object* v_a_8041_){
_start:
{
lean_object* v___x_8043_; lean_object* v___x_8044_; lean_object* v___x_8045_; lean_object* v___f_8046_; lean_object* v___x_8047_; lean_object* v___x_8048_; lean_object* v___x_8049_; uint8_t v___x_8050_; lean_object* v___x_8051_; 
v___x_8043_ = l_Lake_instDataKindDynlib;
v___x_8044_ = lean_box(v_plugin_8033_);
v___x_8045_ = lean_box(v_linkDeps_8034_);
v___f_8046_ = lean_alloc_closure((void*)(l_Lake_buildSharedLib___lam__1___boxed), 19, 11);
lean_closure_set(v___f_8046_, 0, v_extraDepTrace_8032_);
lean_closure_set(v___f_8046_, 1, v_traceArgs_8030_);
lean_closure_set(v___f_8046_, 2, v_weakArgs_8029_);
lean_closure_set(v___f_8046_, 3, v_libName_8025_);
lean_closure_set(v___f_8046_, 4, v_libFile_8026_);
lean_closure_set(v___f_8046_, 5, v_linker_8031_);
lean_closure_set(v___f_8046_, 6, v___x_8044_);
lean_closure_set(v___f_8046_, 7, v___x_8045_);
lean_closure_set(v___f_8046_, 8, v_macosxDeploymentTarget_x3f_8035_);
lean_closure_set(v___f_8046_, 9, v_linkLibs_8028_);
lean_closure_set(v___f_8046_, 10, v___x_8043_);
v___x_8047_ = ((lean_object*)(l_Lake_buildSharedLib___closed__0));
v___x_8048_ = l_Lake_Job_collectArray___redArg(v_linkObjs_8027_, v___x_8047_);
v___x_8049_ = lean_unsigned_to_nat(0u);
v___x_8050_ = 1;
v___x_8051_ = l_Lake_Job_bindM___redArg(v___x_8043_, v___x_8048_, v___f_8046_, v___x_8049_, v___x_8050_, v_a_8036_, v_a_8037_, v_a_8038_, v_a_8039_, v_a_8040_, v_a_8041_);
return v___x_8051_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildSharedLib___boxed(lean_object** _args){
lean_object* v_libName_8052_ = _args[0];
lean_object* v_libFile_8053_ = _args[1];
lean_object* v_linkObjs_8054_ = _args[2];
lean_object* v_linkLibs_8055_ = _args[3];
lean_object* v_weakArgs_8056_ = _args[4];
lean_object* v_traceArgs_8057_ = _args[5];
lean_object* v_linker_8058_ = _args[6];
lean_object* v_extraDepTrace_8059_ = _args[7];
lean_object* v_plugin_8060_ = _args[8];
lean_object* v_linkDeps_8061_ = _args[9];
lean_object* v_macosxDeploymentTarget_x3f_8062_ = _args[10];
lean_object* v_a_8063_ = _args[11];
lean_object* v_a_8064_ = _args[12];
lean_object* v_a_8065_ = _args[13];
lean_object* v_a_8066_ = _args[14];
lean_object* v_a_8067_ = _args[15];
lean_object* v_a_8068_ = _args[16];
lean_object* v_a_8069_ = _args[17];
_start:
{
uint8_t v_plugin_boxed_8070_; uint8_t v_linkDeps_boxed_8071_; lean_object* v_res_8072_; 
v_plugin_boxed_8070_ = lean_unbox(v_plugin_8060_);
v_linkDeps_boxed_8071_ = lean_unbox(v_linkDeps_8061_);
v_res_8072_ = l_Lake_buildSharedLib(v_libName_8052_, v_libFile_8053_, v_linkObjs_8054_, v_linkLibs_8055_, v_weakArgs_8056_, v_traceArgs_8057_, v_linker_8058_, v_extraDepTrace_8059_, v_plugin_boxed_8070_, v_linkDeps_boxed_8071_, v_macosxDeploymentTarget_x3f_8062_, v_a_8063_, v_a_8064_, v_a_8065_, v_a_8066_, v_a_8067_, v_a_8068_);
lean_dec_ref(v_a_8068_);
lean_dec_ref(v_a_8067_);
lean_dec_ref(v_a_8066_);
lean_dec(v_a_8065_);
lean_dec(v_a_8064_);
lean_dec_ref(v_linkObjs_8054_);
return v_res_8072_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibSync___lam__0(lean_object* v_linkObjs_8073_, lean_object* v_args_8074_, uint8_t v___x_8075_, lean_object* v_libFile_8076_, lean_object* v_macosxDeploymentTarget_x3f_8077_, uint8_t v_linkDeps_8078_, lean_object* v_linkLibs_8079_, lean_object* v___y_8080_, lean_object* v___y_8081_, lean_object* v___y_8082_, lean_object* v___y_8083_, lean_object* v___y_8084_, lean_object* v___y_8085_){
_start:
{
lean_object* v_toContext_8087_; lean_object* v_lakeEnv_8088_; lean_object* v_lean_8089_; lean_object* v_libs_8091_; lean_object* v___y_8092_; 
v_toContext_8087_ = lean_ctor_get(v___y_8084_, 1);
v_lakeEnv_8088_ = lean_ctor_get(v_toContext_8087_, 0);
v_lean_8089_ = lean_ctor_get(v_lakeEnv_8088_, 1);
if (v_linkDeps_8078_ == 0)
{
lean_object* v___x_8139_; 
v___x_8139_ = ((lean_object*)(l_Lake_mkLinkOrder___redArg___closed__0));
v_libs_8091_ = v___x_8139_;
v___y_8092_ = v___y_8085_;
goto v___jp_8090_;
}
else
{
lean_object* v___x_8140_; 
v___x_8140_ = l_Lake_mkLinkOrder___redArg(v_linkLibs_8079_, v___y_8085_);
if (lean_ptr_tag(v___x_8140_) == 0)
{
lean_object* v_a_8141_; lean_object* v_a_8142_; 
v_a_8141_ = lean_ctor_get(v___x_8140_, 0);
lean_inc(v_a_8141_);
v_a_8142_ = lean_ctor_get(v___x_8140_, 1);
lean_inc(v_a_8142_);
lean_dec_ref_known(v___x_8140_, 2);
v_libs_8091_ = v_a_8141_;
v___y_8092_ = v_a_8142_;
goto v___jp_8090_;
}
else
{
lean_object* v_a_8143_; lean_object* v_a_8144_; lean_object* v___x_8146_; uint8_t v_isShared_8147_; uint8_t v_isSharedCheck_8151_; 
lean_dec(v_macosxDeploymentTarget_x3f_8077_);
lean_dec_ref(v_libFile_8076_);
v_a_8143_ = lean_ctor_get(v___x_8140_, 0);
v_a_8144_ = lean_ctor_get(v___x_8140_, 1);
v_isSharedCheck_8151_ = !lean_is_exclusive(v___x_8140_);
if (v_isSharedCheck_8151_ == 0)
{
v___x_8146_ = v___x_8140_;
v_isShared_8147_ = v_isSharedCheck_8151_;
goto v_resetjp_8145_;
}
else
{
lean_inc(v_a_8144_);
lean_inc(v_a_8143_);
lean_dec(v___x_8140_);
v___x_8146_ = lean_box(0);
v_isShared_8147_ = v_isSharedCheck_8151_;
goto v_resetjp_8145_;
}
v_resetjp_8145_:
{
lean_object* v___x_8149_; 
if (v_isShared_8147_ == 0)
{
v___x_8149_ = v___x_8146_;
goto v_reusejp_8148_;
}
else
{
lean_object* v_reuseFailAlloc_8150_; 
v_reuseFailAlloc_8150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_8150_, 0, v_a_8143_);
lean_ctor_set(v_reuseFailAlloc_8150_, 1, v_a_8144_);
v___x_8149_ = v_reuseFailAlloc_8150_;
goto v_reusejp_8148_;
}
v_reusejp_8148_:
{
return v___x_8149_;
}
}
}
}
v___jp_8090_:
{
lean_object* v_leanLibDir_8093_; lean_object* v_cc_8094_; lean_object* v_log_8095_; uint8_t v_action_8096_; uint8_t v_wantsRebuild_8097_; uint8_t v_canceled_8098_; lean_object* v_trace_8099_; lean_object* v_buildTime_8100_; lean_object* v___x_8102_; uint8_t v_isShared_8103_; uint8_t v_isSharedCheck_8138_; 
v_leanLibDir_8093_ = lean_ctor_get(v_lean_8089_, 3);
v_cc_8094_ = lean_ctor_get(v_lean_8089_, 14);
v_log_8095_ = lean_ctor_get(v___y_8092_, 0);
v_action_8096_ = lean_ctor_get_uint8(v___y_8092_, sizeof(void*)*3);
v_wantsRebuild_8097_ = lean_ctor_get_uint8(v___y_8092_, sizeof(void*)*3 + 1);
v_canceled_8098_ = lean_ctor_get_uint8(v___y_8092_, sizeof(void*)*3 + 2);
v_trace_8099_ = lean_ctor_get(v___y_8092_, 1);
v_buildTime_8100_ = lean_ctor_get(v___y_8092_, 2);
v_isSharedCheck_8138_ = !lean_is_exclusive(v___y_8092_);
if (v_isSharedCheck_8138_ == 0)
{
v___x_8102_ = v___y_8092_;
v_isShared_8103_ = v_isSharedCheck_8138_;
goto v_resetjp_8101_;
}
else
{
lean_inc(v_buildTime_8100_);
lean_inc(v_trace_8099_);
lean_inc(v_log_8095_);
lean_dec(v___y_8092_);
v___x_8102_ = lean_box(0);
v_isShared_8103_ = v_isSharedCheck_8138_;
goto v_resetjp_8101_;
}
v_resetjp_8101_:
{
lean_object* v___x_8104_; lean_object* v___x_8105_; lean_object* v___x_8106_; lean_object* v___x_8107_; lean_object* v___x_8108_; lean_object* v___x_8109_; lean_object* v___x_8110_; lean_object* v___x_8111_; lean_object* v___x_8112_; lean_object* v___x_8113_; 
v___x_8104_ = l___private_Lake_Build_Common_0__Lake_mkLinkObjArgs(v_linkObjs_8073_, v_libs_8091_);
lean_dec_ref(v_libs_8091_);
v___x_8105_ = l_Array_append___redArg(v___x_8104_, v_args_8074_);
v___x_8106_ = lean_unsigned_to_nat(2u);
v___x_8107_ = lean_mk_empty_array_with_capacity(v___x_8106_);
lean_dec_ref(v___x_8107_);
v___x_8108_ = lean_obj_once(&l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0, &l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0_once, _init_l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0);
lean_inc_ref(v_leanLibDir_8093_);
v___x_8109_ = lean_array_push(v___x_8108_, v_leanLibDir_8093_);
v___x_8110_ = l_Array_append___redArg(v___x_8105_, v___x_8109_);
lean_dec_ref(v___x_8109_);
v___x_8111_ = l_Lake_LeanInstall_ccLinkFlags(v___x_8075_, v_lean_8089_);
v___x_8112_ = l_Array_append___redArg(v___x_8110_, v___x_8111_);
lean_dec_ref(v___x_8111_);
lean_inc_ref(v_cc_8094_);
v___x_8113_ = l_Lake_compileSharedLib(v_libFile_8076_, v___x_8112_, v_cc_8094_, v_macosxDeploymentTarget_x3f_8077_, v_log_8095_);
lean_dec_ref(v___x_8112_);
if (lean_ptr_tag(v___x_8113_) == 0)
{
lean_object* v_a_8114_; lean_object* v_a_8115_; lean_object* v___x_8117_; uint8_t v_isShared_8118_; uint8_t v_isSharedCheck_8125_; 
v_a_8114_ = lean_ctor_get(v___x_8113_, 0);
v_a_8115_ = lean_ctor_get(v___x_8113_, 1);
v_isSharedCheck_8125_ = !lean_is_exclusive(v___x_8113_);
if (v_isSharedCheck_8125_ == 0)
{
v___x_8117_ = v___x_8113_;
v_isShared_8118_ = v_isSharedCheck_8125_;
goto v_resetjp_8116_;
}
else
{
lean_inc(v_a_8115_);
lean_inc(v_a_8114_);
lean_dec(v___x_8113_);
v___x_8117_ = lean_box(0);
v_isShared_8118_ = v_isSharedCheck_8125_;
goto v_resetjp_8116_;
}
v_resetjp_8116_:
{
lean_object* v___x_8120_; 
if (v_isShared_8103_ == 0)
{
lean_ctor_set(v___x_8102_, 0, v_a_8115_);
v___x_8120_ = v___x_8102_;
goto v_reusejp_8119_;
}
else
{
lean_object* v_reuseFailAlloc_8124_; 
v_reuseFailAlloc_8124_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_8124_, 0, v_a_8115_);
lean_ctor_set(v_reuseFailAlloc_8124_, 1, v_trace_8099_);
lean_ctor_set(v_reuseFailAlloc_8124_, 2, v_buildTime_8100_);
lean_ctor_set_uint8(v_reuseFailAlloc_8124_, sizeof(void*)*3, v_action_8096_);
lean_ctor_set_uint8(v_reuseFailAlloc_8124_, sizeof(void*)*3 + 1, v_wantsRebuild_8097_);
lean_ctor_set_uint8(v_reuseFailAlloc_8124_, sizeof(void*)*3 + 2, v_canceled_8098_);
v___x_8120_ = v_reuseFailAlloc_8124_;
goto v_reusejp_8119_;
}
v_reusejp_8119_:
{
lean_object* v___x_8122_; 
if (v_isShared_8118_ == 0)
{
lean_ctor_set(v___x_8117_, 1, v___x_8120_);
v___x_8122_ = v___x_8117_;
goto v_reusejp_8121_;
}
else
{
lean_object* v_reuseFailAlloc_8123_; 
v_reuseFailAlloc_8123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_8123_, 0, v_a_8114_);
lean_ctor_set(v_reuseFailAlloc_8123_, 1, v___x_8120_);
v___x_8122_ = v_reuseFailAlloc_8123_;
goto v_reusejp_8121_;
}
v_reusejp_8121_:
{
return v___x_8122_;
}
}
}
}
else
{
lean_object* v_a_8126_; lean_object* v_a_8127_; lean_object* v___x_8129_; uint8_t v_isShared_8130_; uint8_t v_isSharedCheck_8137_; 
v_a_8126_ = lean_ctor_get(v___x_8113_, 0);
v_a_8127_ = lean_ctor_get(v___x_8113_, 1);
v_isSharedCheck_8137_ = !lean_is_exclusive(v___x_8113_);
if (v_isSharedCheck_8137_ == 0)
{
v___x_8129_ = v___x_8113_;
v_isShared_8130_ = v_isSharedCheck_8137_;
goto v_resetjp_8128_;
}
else
{
lean_inc(v_a_8127_);
lean_inc(v_a_8126_);
lean_dec(v___x_8113_);
v___x_8129_ = lean_box(0);
v_isShared_8130_ = v_isSharedCheck_8137_;
goto v_resetjp_8128_;
}
v_resetjp_8128_:
{
lean_object* v___x_8132_; 
if (v_isShared_8103_ == 0)
{
lean_ctor_set(v___x_8102_, 0, v_a_8127_);
v___x_8132_ = v___x_8102_;
goto v_reusejp_8131_;
}
else
{
lean_object* v_reuseFailAlloc_8136_; 
v_reuseFailAlloc_8136_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_8136_, 0, v_a_8127_);
lean_ctor_set(v_reuseFailAlloc_8136_, 1, v_trace_8099_);
lean_ctor_set(v_reuseFailAlloc_8136_, 2, v_buildTime_8100_);
lean_ctor_set_uint8(v_reuseFailAlloc_8136_, sizeof(void*)*3, v_action_8096_);
lean_ctor_set_uint8(v_reuseFailAlloc_8136_, sizeof(void*)*3 + 1, v_wantsRebuild_8097_);
lean_ctor_set_uint8(v_reuseFailAlloc_8136_, sizeof(void*)*3 + 2, v_canceled_8098_);
v___x_8132_ = v_reuseFailAlloc_8136_;
goto v_reusejp_8131_;
}
v_reusejp_8131_:
{
lean_object* v___x_8134_; 
if (v_isShared_8130_ == 0)
{
lean_ctor_set(v___x_8129_, 1, v___x_8132_);
v___x_8134_ = v___x_8129_;
goto v_reusejp_8133_;
}
else
{
lean_object* v_reuseFailAlloc_8135_; 
v_reuseFailAlloc_8135_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_8135_, 0, v_a_8126_);
lean_ctor_set(v_reuseFailAlloc_8135_, 1, v___x_8132_);
v___x_8134_ = v_reuseFailAlloc_8135_;
goto v_reusejp_8133_;
}
v_reusejp_8133_:
{
return v___x_8134_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibSync___lam__0___boxed(lean_object* v_linkObjs_8152_, lean_object* v_args_8153_, lean_object* v___x_8154_, lean_object* v_libFile_8155_, lean_object* v_macosxDeploymentTarget_x3f_8156_, lean_object* v_linkDeps_8157_, lean_object* v_linkLibs_8158_, lean_object* v___y_8159_, lean_object* v___y_8160_, lean_object* v___y_8161_, lean_object* v___y_8162_, lean_object* v___y_8163_, lean_object* v___y_8164_, lean_object* v___y_8165_){
_start:
{
uint8_t v___x_28227__boxed_8166_; uint8_t v_linkDeps_boxed_8167_; lean_object* v_res_8168_; 
v___x_28227__boxed_8166_ = lean_unbox(v___x_8154_);
v_linkDeps_boxed_8167_ = lean_unbox(v_linkDeps_8157_);
v_res_8168_ = l_Lake_buildLeanSharedLibSync___lam__0(v_linkObjs_8152_, v_args_8153_, v___x_28227__boxed_8166_, v_libFile_8155_, v_macosxDeploymentTarget_x3f_8156_, v_linkDeps_boxed_8167_, v_linkLibs_8158_, v___y_8159_, v___y_8160_, v___y_8161_, v___y_8162_, v___y_8163_, v___y_8164_);
lean_dec_ref(v___y_8163_);
lean_dec_ref(v___y_8162_);
lean_dec(v___y_8161_);
lean_dec(v___y_8160_);
lean_dec_ref(v___y_8159_);
lean_dec_ref(v_linkLibs_8158_);
lean_dec_ref(v_args_8153_);
lean_dec_ref(v_linkObjs_8152_);
return v_res_8168_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibSync(lean_object* v_libName_8169_, lean_object* v_libFile_8170_, lean_object* v_linkObjs_8171_, lean_object* v_linkLibs_8172_, lean_object* v_args_8173_, uint8_t v_plugin_8174_, uint8_t v_linkDeps_8175_, lean_object* v_macosxDeploymentTarget_x3f_8176_, lean_object* v_a_8177_, lean_object* v_a_8178_, lean_object* v_a_8179_, lean_object* v_a_8180_, lean_object* v_a_8181_, lean_object* v_a_8182_){
_start:
{
lean_object* v_log_8184_; uint8_t v_action_8185_; uint8_t v_wantsRebuild_8186_; uint8_t v_canceled_8187_; lean_object* v_trace_8188_; lean_object* v_buildTime_8189_; lean_object* v___x_8191_; uint8_t v_isShared_8192_; uint8_t v_isSharedCheck_8228_; 
v_log_8184_ = lean_ctor_get(v_a_8182_, 0);
v_action_8185_ = lean_ctor_get_uint8(v_a_8182_, sizeof(void*)*3);
v_wantsRebuild_8186_ = lean_ctor_get_uint8(v_a_8182_, sizeof(void*)*3 + 1);
v_canceled_8187_ = lean_ctor_get_uint8(v_a_8182_, sizeof(void*)*3 + 2);
v_trace_8188_ = lean_ctor_get(v_a_8182_, 1);
v_buildTime_8189_ = lean_ctor_get(v_a_8182_, 2);
v_isSharedCheck_8228_ = !lean_is_exclusive(v_a_8182_);
if (v_isSharedCheck_8228_ == 0)
{
v___x_8191_ = v_a_8182_;
v_isShared_8192_ = v_isSharedCheck_8228_;
goto v_resetjp_8190_;
}
else
{
lean_inc(v_buildTime_8189_);
lean_inc(v_trace_8188_);
lean_inc(v_log_8184_);
lean_dec(v_a_8182_);
v___x_8191_ = lean_box(0);
v_isShared_8192_ = v_isSharedCheck_8228_;
goto v_resetjp_8190_;
}
v_resetjp_8190_:
{
lean_object* v_leanTrace_8193_; lean_object* v___x_8194_; lean_object* v___x_8195_; lean_object* v___x_8196_; lean_object* v___x_8198_; 
v_leanTrace_8193_ = lean_ctor_get(v_a_8181_, 2);
lean_inc_ref(v_leanTrace_8193_);
v___x_8194_ = l_Lake_BuildTrace_mix(v_trace_8188_, v_leanTrace_8193_);
v___x_8195_ = l_Lake_platformTrace;
v___x_8196_ = l_Lake_BuildTrace_mix(v___x_8194_, v___x_8195_);
if (v_isShared_8192_ == 0)
{
lean_ctor_set(v___x_8191_, 1, v___x_8196_);
v___x_8198_ = v___x_8191_;
goto v_reusejp_8197_;
}
else
{
lean_object* v_reuseFailAlloc_8227_; 
v_reuseFailAlloc_8227_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_8227_, 0, v_log_8184_);
lean_ctor_set(v_reuseFailAlloc_8227_, 1, v___x_8196_);
lean_ctor_set(v_reuseFailAlloc_8227_, 2, v_buildTime_8189_);
lean_ctor_set_uint8(v_reuseFailAlloc_8227_, sizeof(void*)*3, v_action_8185_);
lean_ctor_set_uint8(v_reuseFailAlloc_8227_, sizeof(void*)*3 + 1, v_wantsRebuild_8186_);
lean_ctor_set_uint8(v_reuseFailAlloc_8227_, sizeof(void*)*3 + 2, v_canceled_8187_);
v___x_8198_ = v_reuseFailAlloc_8227_;
goto v_reusejp_8197_;
}
v_reusejp_8197_:
{
uint8_t v___x_8199_; lean_object* v___x_8200_; lean_object* v___x_8201_; lean_object* v___f_8202_; uint8_t v___x_8203_; lean_object* v___x_8204_; lean_object* v___x_8205_; 
v___x_8199_ = 1;
v___x_8200_ = lean_box(v___x_8199_);
v___x_8201_ = lean_box(v_linkDeps_8175_);
lean_inc_ref(v_linkLibs_8172_);
lean_inc_ref(v_libFile_8170_);
v___f_8202_ = lean_alloc_closure((void*)(l_Lake_buildLeanSharedLibSync___lam__0___boxed), 14, 7);
lean_closure_set(v___f_8202_, 0, v_linkObjs_8171_);
lean_closure_set(v___f_8202_, 1, v_args_8173_);
lean_closure_set(v___f_8202_, 2, v___x_8200_);
lean_closure_set(v___f_8202_, 3, v_libFile_8170_);
lean_closure_set(v___f_8202_, 4, v_macosxDeploymentTarget_x3f_8176_);
lean_closure_set(v___f_8202_, 5, v___x_8201_);
lean_closure_set(v___f_8202_, 6, v_linkLibs_8172_);
v___x_8203_ = 0;
v___x_8204_ = l_Lake_sharedLibExt;
v___x_8205_ = l_Lake_buildArtifactUnlessUpToDate(v_libFile_8170_, v___f_8202_, v___x_8203_, v___x_8204_, v___x_8199_, v___x_8203_, v___x_8203_, v_a_8177_, v_a_8178_, v_a_8179_, v_a_8180_, v_a_8181_, v___x_8198_);
if (lean_ptr_tag(v___x_8205_) == 0)
{
lean_object* v_a_8206_; lean_object* v_a_8207_; lean_object* v___x_8209_; uint8_t v_isShared_8210_; uint8_t v_isSharedCheck_8217_; 
v_a_8206_ = lean_ctor_get(v___x_8205_, 0);
v_a_8207_ = lean_ctor_get(v___x_8205_, 1);
v_isSharedCheck_8217_ = !lean_is_exclusive(v___x_8205_);
if (v_isSharedCheck_8217_ == 0)
{
v___x_8209_ = v___x_8205_;
v_isShared_8210_ = v_isSharedCheck_8217_;
goto v_resetjp_8208_;
}
else
{
lean_inc(v_a_8207_);
lean_inc(v_a_8206_);
lean_dec(v___x_8205_);
v___x_8209_ = lean_box(0);
v_isShared_8210_ = v_isSharedCheck_8217_;
goto v_resetjp_8208_;
}
v_resetjp_8208_:
{
lean_object* v_path_8211_; lean_object* v___x_8212_; lean_object* v___x_8213_; lean_object* v___x_8215_; 
v_path_8211_ = lean_ctor_get(v_a_8206_, 1);
lean_inc_ref(v_path_8211_);
lean_dec(v_a_8206_);
v___x_8212_ = ((lean_object*)(l_Lake_mkLinkOrder___redArg___closed__0));
v___x_8213_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_8213_, 0, v_path_8211_);
lean_ctor_set(v___x_8213_, 1, v_libName_8169_);
lean_ctor_set(v___x_8213_, 2, v_linkLibs_8172_);
lean_ctor_set(v___x_8213_, 3, v___x_8212_);
lean_ctor_set_uint8(v___x_8213_, sizeof(void*)*4, v_plugin_8174_);
if (v_isShared_8210_ == 0)
{
lean_ctor_set(v___x_8209_, 0, v___x_8213_);
v___x_8215_ = v___x_8209_;
goto v_reusejp_8214_;
}
else
{
lean_object* v_reuseFailAlloc_8216_; 
v_reuseFailAlloc_8216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_8216_, 0, v___x_8213_);
lean_ctor_set(v_reuseFailAlloc_8216_, 1, v_a_8207_);
v___x_8215_ = v_reuseFailAlloc_8216_;
goto v_reusejp_8214_;
}
v_reusejp_8214_:
{
return v___x_8215_;
}
}
}
else
{
lean_object* v_a_8218_; lean_object* v_a_8219_; lean_object* v___x_8221_; uint8_t v_isShared_8222_; uint8_t v_isSharedCheck_8226_; 
lean_dec_ref(v_linkLibs_8172_);
lean_dec_ref(v_libName_8169_);
v_a_8218_ = lean_ctor_get(v___x_8205_, 0);
v_a_8219_ = lean_ctor_get(v___x_8205_, 1);
v_isSharedCheck_8226_ = !lean_is_exclusive(v___x_8205_);
if (v_isSharedCheck_8226_ == 0)
{
v___x_8221_ = v___x_8205_;
v_isShared_8222_ = v_isSharedCheck_8226_;
goto v_resetjp_8220_;
}
else
{
lean_inc(v_a_8219_);
lean_inc(v_a_8218_);
lean_dec(v___x_8205_);
v___x_8221_ = lean_box(0);
v_isShared_8222_ = v_isSharedCheck_8226_;
goto v_resetjp_8220_;
}
v_resetjp_8220_:
{
lean_object* v___x_8224_; 
if (v_isShared_8222_ == 0)
{
v___x_8224_ = v___x_8221_;
goto v_reusejp_8223_;
}
else
{
lean_object* v_reuseFailAlloc_8225_; 
v_reuseFailAlloc_8225_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_8225_, 0, v_a_8218_);
lean_ctor_set(v_reuseFailAlloc_8225_, 1, v_a_8219_);
v___x_8224_ = v_reuseFailAlloc_8225_;
goto v_reusejp_8223_;
}
v_reusejp_8223_:
{
return v___x_8224_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibSync___boxed(lean_object* v_libName_8229_, lean_object* v_libFile_8230_, lean_object* v_linkObjs_8231_, lean_object* v_linkLibs_8232_, lean_object* v_args_8233_, lean_object* v_plugin_8234_, lean_object* v_linkDeps_8235_, lean_object* v_macosxDeploymentTarget_x3f_8236_, lean_object* v_a_8237_, lean_object* v_a_8238_, lean_object* v_a_8239_, lean_object* v_a_8240_, lean_object* v_a_8241_, lean_object* v_a_8242_, lean_object* v_a_8243_){
_start:
{
uint8_t v_plugin_boxed_8244_; uint8_t v_linkDeps_boxed_8245_; lean_object* v_res_8246_; 
v_plugin_boxed_8244_ = lean_unbox(v_plugin_8234_);
v_linkDeps_boxed_8245_ = lean_unbox(v_linkDeps_8235_);
v_res_8246_ = l_Lake_buildLeanSharedLibSync(v_libName_8229_, v_libFile_8230_, v_linkObjs_8231_, v_linkLibs_8232_, v_args_8233_, v_plugin_boxed_8244_, v_linkDeps_boxed_8245_, v_macosxDeploymentTarget_x3f_8236_, v_a_8237_, v_a_8238_, v_a_8239_, v_a_8240_, v_a_8241_, v_a_8242_);
lean_dec_ref(v_a_8241_);
lean_dec_ref(v_a_8240_);
lean_dec(v_a_8239_);
lean_dec(v_a_8238_);
return v_res_8246_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLib___lam__0(lean_object* v_traceArgs_8247_, lean_object* v_weakArgs_8248_, lean_object* v_libName_8249_, lean_object* v_libFile_8250_, lean_object* v_objs_8251_, uint8_t v_plugin_8252_, uint8_t v_linkDeps_8253_, lean_object* v_macosxDeploymentTarget_x3f_8254_, lean_object* v_libs_8255_, lean_object* v___y_8256_, lean_object* v___y_8257_, lean_object* v___y_8258_, lean_object* v___y_8259_, lean_object* v___y_8260_, lean_object* v___y_8261_){
_start:
{
uint64_t v___y_8264_; uint64_t v___x_8290_; lean_object* v___x_8291_; lean_object* v___x_8292_; uint8_t v___x_8293_; 
v___x_8290_ = l_Lake_Hash_nil;
v___x_8291_ = lean_unsigned_to_nat(0u);
v___x_8292_ = lean_array_get_size(v_traceArgs_8247_);
v___x_8293_ = lean_nat_dec_lt(v___x_8291_, v___x_8292_);
if (v___x_8293_ == 0)
{
v___y_8264_ = v___x_8290_;
goto v___jp_8263_;
}
else
{
size_t v___x_8294_; size_t v___x_8295_; uint64_t v___x_8296_; 
v___x_8294_ = ((size_t)0ULL);
v___x_8295_ = lean_usize_of_nat(v___x_8292_);
v___x_8296_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Internal_buildLeanO_spec__1(v_traceArgs_8247_, v___x_8294_, v___x_8295_, v___x_8290_);
v___y_8264_ = v___x_8296_;
goto v___jp_8263_;
}
v___jp_8263_:
{
lean_object* v_log_8265_; uint8_t v_action_8266_; uint8_t v_wantsRebuild_8267_; uint8_t v_canceled_8268_; lean_object* v_trace_8269_; lean_object* v_buildTime_8270_; lean_object* v___x_8272_; uint8_t v_isShared_8273_; uint8_t v_isSharedCheck_8289_; 
v_log_8265_ = lean_ctor_get(v___y_8261_, 0);
v_action_8266_ = lean_ctor_get_uint8(v___y_8261_, sizeof(void*)*3);
v_wantsRebuild_8267_ = lean_ctor_get_uint8(v___y_8261_, sizeof(void*)*3 + 1);
v_canceled_8268_ = lean_ctor_get_uint8(v___y_8261_, sizeof(void*)*3 + 2);
v_trace_8269_ = lean_ctor_get(v___y_8261_, 1);
v_buildTime_8270_ = lean_ctor_get(v___y_8261_, 2);
v_isSharedCheck_8289_ = !lean_is_exclusive(v___y_8261_);
if (v_isSharedCheck_8289_ == 0)
{
v___x_8272_ = v___y_8261_;
v_isShared_8273_ = v_isSharedCheck_8289_;
goto v_resetjp_8271_;
}
else
{
lean_inc(v_buildTime_8270_);
lean_inc(v_trace_8269_);
lean_inc(v_log_8265_);
lean_dec(v___y_8261_);
v___x_8272_ = lean_box(0);
v_isShared_8273_ = v_isSharedCheck_8289_;
goto v_resetjp_8271_;
}
v_resetjp_8271_:
{
lean_object* v___x_8274_; lean_object* v___x_8275_; lean_object* v___x_8276_; lean_object* v___x_8277_; lean_object* v___x_8278_; lean_object* v___x_8279_; lean_object* v___x_8280_; lean_object* v___x_8281_; lean_object* v___x_8282_; lean_object* v___x_8283_; lean_object* v___x_8285_; 
v___x_8274_ = ((lean_object*)(l_Lake_buildO___lam__2___closed__0));
v___x_8275_ = ((lean_object*)(l_Lake_buildO___lam__2___closed__1));
lean_inc_ref(v_traceArgs_8247_);
v___x_8276_ = lean_array_to_list(v_traceArgs_8247_);
v___x_8277_ = l_List_toString___at___00Lake_Internal_buildLeanO_spec__0(v___x_8276_);
lean_dec(v___x_8276_);
v___x_8278_ = lean_string_append(v___x_8275_, v___x_8277_);
lean_dec_ref(v___x_8277_);
v___x_8279_ = lean_string_append(v___x_8274_, v___x_8278_);
lean_dec_ref(v___x_8278_);
v___x_8280_ = lean_box(0);
v___x_8281_ = lean_obj_once(&l_Lake_platformTrace___closed__3, &l_Lake_platformTrace___closed__3_once, _init_l_Lake_platformTrace___closed__3);
v___x_8282_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_8282_, 0, v___x_8279_);
lean_ctor_set(v___x_8282_, 1, v___x_8280_);
lean_ctor_set(v___x_8282_, 2, v___x_8281_);
lean_ctor_set_uint64(v___x_8282_, sizeof(void*)*3, v___y_8264_);
v___x_8283_ = l_Lake_BuildTrace_mix(v_trace_8269_, v___x_8282_);
if (v_isShared_8273_ == 0)
{
lean_ctor_set(v___x_8272_, 1, v___x_8283_);
v___x_8285_ = v___x_8272_;
goto v_reusejp_8284_;
}
else
{
lean_object* v_reuseFailAlloc_8288_; 
v_reuseFailAlloc_8288_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_8288_, 0, v_log_8265_);
lean_ctor_set(v_reuseFailAlloc_8288_, 1, v___x_8283_);
lean_ctor_set(v_reuseFailAlloc_8288_, 2, v_buildTime_8270_);
lean_ctor_set_uint8(v_reuseFailAlloc_8288_, sizeof(void*)*3, v_action_8266_);
lean_ctor_set_uint8(v_reuseFailAlloc_8288_, sizeof(void*)*3 + 1, v_wantsRebuild_8267_);
lean_ctor_set_uint8(v_reuseFailAlloc_8288_, sizeof(void*)*3 + 2, v_canceled_8268_);
v___x_8285_ = v_reuseFailAlloc_8288_;
goto v_reusejp_8284_;
}
v_reusejp_8284_:
{
lean_object* v___x_8286_; lean_object* v___x_8287_; 
v___x_8286_ = l_Array_append___redArg(v_weakArgs_8248_, v_traceArgs_8247_);
lean_dec_ref(v_traceArgs_8247_);
v___x_8287_ = l_Lake_buildLeanSharedLibSync(v_libName_8249_, v_libFile_8250_, v_objs_8251_, v_libs_8255_, v___x_8286_, v_plugin_8252_, v_linkDeps_8253_, v_macosxDeploymentTarget_x3f_8254_, v___y_8256_, v___y_8257_, v___y_8258_, v___y_8259_, v___y_8260_, v___x_8285_);
return v___x_8287_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLib___lam__0___boxed(lean_object* v_traceArgs_8297_, lean_object* v_weakArgs_8298_, lean_object* v_libName_8299_, lean_object* v_libFile_8300_, lean_object* v_objs_8301_, lean_object* v_plugin_8302_, lean_object* v_linkDeps_8303_, lean_object* v_macosxDeploymentTarget_x3f_8304_, lean_object* v_libs_8305_, lean_object* v___y_8306_, lean_object* v___y_8307_, lean_object* v___y_8308_, lean_object* v___y_8309_, lean_object* v___y_8310_, lean_object* v___y_8311_, lean_object* v___y_8312_){
_start:
{
uint8_t v_plugin_boxed_8313_; uint8_t v_linkDeps_boxed_8314_; lean_object* v_res_8315_; 
v_plugin_boxed_8313_ = lean_unbox(v_plugin_8302_);
v_linkDeps_boxed_8314_ = lean_unbox(v_linkDeps_8303_);
v_res_8315_ = l_Lake_buildLeanSharedLib___lam__0(v_traceArgs_8297_, v_weakArgs_8298_, v_libName_8299_, v_libFile_8300_, v_objs_8301_, v_plugin_boxed_8313_, v_linkDeps_boxed_8314_, v_macosxDeploymentTarget_x3f_8304_, v_libs_8305_, v___y_8306_, v___y_8307_, v___y_8308_, v___y_8309_, v___y_8310_, v___y_8311_);
lean_dec_ref(v___y_8310_);
lean_dec_ref(v___y_8309_);
lean_dec(v___y_8308_);
lean_dec(v___y_8307_);
return v_res_8315_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLib___lam__1(lean_object* v_traceArgs_8316_, lean_object* v_weakArgs_8317_, lean_object* v_libName_8318_, lean_object* v_libFile_8319_, uint8_t v_plugin_8320_, uint8_t v_linkDeps_8321_, lean_object* v_macosxDeploymentTarget_x3f_8322_, lean_object* v_linkLibs_8323_, lean_object* v___x_8324_, lean_object* v_objs_8325_, lean_object* v___y_8326_, lean_object* v___y_8327_, lean_object* v___y_8328_, lean_object* v___y_8329_, lean_object* v___y_8330_, lean_object* v___y_8331_){
_start:
{
lean_object* v_trace_8333_; lean_object* v___x_8334_; lean_object* v___x_8335_; lean_object* v___f_8336_; lean_object* v___x_8337_; lean_object* v___x_8338_; lean_object* v___x_8339_; uint8_t v___x_8340_; lean_object* v___x_8341_; lean_object* v___x_8342_; 
v_trace_8333_ = lean_ctor_get(v___y_8331_, 1);
v___x_8334_ = lean_box(v_plugin_8320_);
v___x_8335_ = lean_box(v_linkDeps_8321_);
v___f_8336_ = lean_alloc_closure((void*)(l_Lake_buildLeanSharedLib___lam__0___boxed), 16, 8);
lean_closure_set(v___f_8336_, 0, v_traceArgs_8316_);
lean_closure_set(v___f_8336_, 1, v_weakArgs_8317_);
lean_closure_set(v___f_8336_, 2, v_libName_8318_);
lean_closure_set(v___f_8336_, 3, v_libFile_8319_);
lean_closure_set(v___f_8336_, 4, v_objs_8325_);
lean_closure_set(v___f_8336_, 5, v___x_8334_);
lean_closure_set(v___f_8336_, 6, v___x_8335_);
lean_closure_set(v___f_8336_, 7, v_macosxDeploymentTarget_x3f_8322_);
v___x_8337_ = ((lean_object*)(l_Lake_buildSharedLib___lam__1___closed__0));
v___x_8338_ = l_Lake_Job_collectArray___redArg(v_linkLibs_8323_, v___x_8337_);
v___x_8339_ = lean_unsigned_to_nat(0u);
v___x_8340_ = 0;
v___x_8341_ = l_Lake_Job_mapM___redArg(v___x_8324_, v___x_8338_, v___f_8336_, v___x_8339_, v___x_8340_, v___y_8326_, v___y_8327_, v___y_8328_, v___y_8329_, v___y_8330_, v_trace_8333_);
v___x_8342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_8342_, 0, v___x_8341_);
lean_ctor_set(v___x_8342_, 1, v___y_8331_);
return v___x_8342_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLib___lam__1___boxed(lean_object** _args){
lean_object* v_traceArgs_8343_ = _args[0];
lean_object* v_weakArgs_8344_ = _args[1];
lean_object* v_libName_8345_ = _args[2];
lean_object* v_libFile_8346_ = _args[3];
lean_object* v_plugin_8347_ = _args[4];
lean_object* v_linkDeps_8348_ = _args[5];
lean_object* v_macosxDeploymentTarget_x3f_8349_ = _args[6];
lean_object* v_linkLibs_8350_ = _args[7];
lean_object* v___x_8351_ = _args[8];
lean_object* v_objs_8352_ = _args[9];
lean_object* v___y_8353_ = _args[10];
lean_object* v___y_8354_ = _args[11];
lean_object* v___y_8355_ = _args[12];
lean_object* v___y_8356_ = _args[13];
lean_object* v___y_8357_ = _args[14];
lean_object* v___y_8358_ = _args[15];
lean_object* v___y_8359_ = _args[16];
_start:
{
uint8_t v_plugin_boxed_8360_; uint8_t v_linkDeps_boxed_8361_; lean_object* v_res_8362_; 
v_plugin_boxed_8360_ = lean_unbox(v_plugin_8347_);
v_linkDeps_boxed_8361_ = lean_unbox(v_linkDeps_8348_);
v_res_8362_ = l_Lake_buildLeanSharedLib___lam__1(v_traceArgs_8343_, v_weakArgs_8344_, v_libName_8345_, v_libFile_8346_, v_plugin_boxed_8360_, v_linkDeps_boxed_8361_, v_macosxDeploymentTarget_x3f_8349_, v_linkLibs_8350_, v___x_8351_, v_objs_8352_, v___y_8353_, v___y_8354_, v___y_8355_, v___y_8356_, v___y_8357_, v___y_8358_);
lean_dec_ref(v___y_8357_);
lean_dec_ref(v___y_8356_);
lean_dec(v___y_8355_);
lean_dec(v___y_8354_);
lean_dec_ref(v_linkLibs_8350_);
return v_res_8362_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLib(lean_object* v_libName_8363_, lean_object* v_libFile_8364_, lean_object* v_linkObjs_8365_, lean_object* v_linkLibs_8366_, lean_object* v_weakArgs_8367_, lean_object* v_traceArgs_8368_, uint8_t v_plugin_8369_, uint8_t v_linkDeps_8370_, lean_object* v_macosxDeploymentTarget_x3f_8371_, lean_object* v_a_8372_, lean_object* v_a_8373_, lean_object* v_a_8374_, lean_object* v_a_8375_, lean_object* v_a_8376_, lean_object* v_a_8377_){
_start:
{
lean_object* v___x_8379_; lean_object* v___x_8380_; lean_object* v___x_8381_; lean_object* v___f_8382_; lean_object* v___x_8383_; lean_object* v___x_8384_; lean_object* v___x_8385_; uint8_t v___x_8386_; lean_object* v___x_8387_; 
v___x_8379_ = l_Lake_instDataKindDynlib;
v___x_8380_ = lean_box(v_plugin_8369_);
v___x_8381_ = lean_box(v_linkDeps_8370_);
v___f_8382_ = lean_alloc_closure((void*)(l_Lake_buildLeanSharedLib___lam__1___boxed), 17, 9);
lean_closure_set(v___f_8382_, 0, v_traceArgs_8368_);
lean_closure_set(v___f_8382_, 1, v_weakArgs_8367_);
lean_closure_set(v___f_8382_, 2, v_libName_8363_);
lean_closure_set(v___f_8382_, 3, v_libFile_8364_);
lean_closure_set(v___f_8382_, 4, v___x_8380_);
lean_closure_set(v___f_8382_, 5, v___x_8381_);
lean_closure_set(v___f_8382_, 6, v_macosxDeploymentTarget_x3f_8371_);
lean_closure_set(v___f_8382_, 7, v_linkLibs_8366_);
lean_closure_set(v___f_8382_, 8, v___x_8379_);
v___x_8383_ = ((lean_object*)(l_Lake_buildSharedLib___closed__0));
v___x_8384_ = l_Lake_Job_collectArray___redArg(v_linkObjs_8365_, v___x_8383_);
v___x_8385_ = lean_unsigned_to_nat(0u);
v___x_8386_ = 1;
v___x_8387_ = l_Lake_Job_bindM___redArg(v___x_8379_, v___x_8384_, v___f_8382_, v___x_8385_, v___x_8386_, v_a_8372_, v_a_8373_, v_a_8374_, v_a_8375_, v_a_8376_, v_a_8377_);
return v___x_8387_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLib___boxed(lean_object* v_libName_8388_, lean_object* v_libFile_8389_, lean_object* v_linkObjs_8390_, lean_object* v_linkLibs_8391_, lean_object* v_weakArgs_8392_, lean_object* v_traceArgs_8393_, lean_object* v_plugin_8394_, lean_object* v_linkDeps_8395_, lean_object* v_macosxDeploymentTarget_x3f_8396_, lean_object* v_a_8397_, lean_object* v_a_8398_, lean_object* v_a_8399_, lean_object* v_a_8400_, lean_object* v_a_8401_, lean_object* v_a_8402_, lean_object* v_a_8403_){
_start:
{
uint8_t v_plugin_boxed_8404_; uint8_t v_linkDeps_boxed_8405_; lean_object* v_res_8406_; 
v_plugin_boxed_8404_ = lean_unbox(v_plugin_8394_);
v_linkDeps_boxed_8405_ = lean_unbox(v_linkDeps_8395_);
v_res_8406_ = l_Lake_buildLeanSharedLib(v_libName_8388_, v_libFile_8389_, v_linkObjs_8390_, v_linkLibs_8391_, v_weakArgs_8392_, v_traceArgs_8393_, v_plugin_boxed_8404_, v_linkDeps_boxed_8405_, v_macosxDeploymentTarget_x3f_8396_, v_a_8397_, v_a_8398_, v_a_8399_, v_a_8400_, v_a_8401_, v_a_8402_);
lean_dec_ref(v_a_8402_);
lean_dec_ref(v_a_8401_);
lean_dec_ref(v_a_8400_);
lean_dec(v_a_8399_);
lean_dec(v_a_8398_);
lean_dec_ref(v_linkObjs_8390_);
return v_res_8406_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanExeSync___lam__0(lean_object* v_linkLibs_8407_, lean_object* v_linkObjs_8408_, lean_object* v_args_8409_, uint8_t v_sharedLean_8410_, lean_object* v_exeFile_8411_, lean_object* v___y_8412_, lean_object* v___y_8413_, lean_object* v___y_8414_, lean_object* v___y_8415_, lean_object* v___y_8416_, lean_object* v___y_8417_, lean_object* v___y_8418_){
_start:
{
lean_object* v_toContext_8420_; lean_object* v_lakeEnv_8421_; lean_object* v_lean_8422_; lean_object* v___x_8423_; 
v_toContext_8420_ = lean_ctor_get(v___y_8417_, 1);
v_lakeEnv_8421_ = lean_ctor_get(v_toContext_8420_, 0);
v_lean_8422_ = lean_ctor_get(v_lakeEnv_8421_, 1);
v___x_8423_ = l_Lake_mkLinkOrder___redArg(v_linkLibs_8407_, v___y_8418_);
if (lean_ptr_tag(v___x_8423_) == 0)
{
lean_object* v_a_8424_; lean_object* v_a_8425_; lean_object* v_leanLibDir_8426_; lean_object* v_cc_8427_; lean_object* v_log_8428_; uint8_t v_action_8429_; uint8_t v_wantsRebuild_8430_; uint8_t v_canceled_8431_; lean_object* v_trace_8432_; lean_object* v_buildTime_8433_; lean_object* v___x_8435_; uint8_t v_isShared_8436_; uint8_t v_isSharedCheck_8471_; 
v_a_8424_ = lean_ctor_get(v___x_8423_, 1);
lean_inc(v_a_8424_);
v_a_8425_ = lean_ctor_get(v___x_8423_, 0);
lean_inc(v_a_8425_);
lean_dec_ref_known(v___x_8423_, 2);
v_leanLibDir_8426_ = lean_ctor_get(v_lean_8422_, 3);
v_cc_8427_ = lean_ctor_get(v_lean_8422_, 14);
v_log_8428_ = lean_ctor_get(v_a_8424_, 0);
v_action_8429_ = lean_ctor_get_uint8(v_a_8424_, sizeof(void*)*3);
v_wantsRebuild_8430_ = lean_ctor_get_uint8(v_a_8424_, sizeof(void*)*3 + 1);
v_canceled_8431_ = lean_ctor_get_uint8(v_a_8424_, sizeof(void*)*3 + 2);
v_trace_8432_ = lean_ctor_get(v_a_8424_, 1);
v_buildTime_8433_ = lean_ctor_get(v_a_8424_, 2);
v_isSharedCheck_8471_ = !lean_is_exclusive(v_a_8424_);
if (v_isSharedCheck_8471_ == 0)
{
v___x_8435_ = v_a_8424_;
v_isShared_8436_ = v_isSharedCheck_8471_;
goto v_resetjp_8434_;
}
else
{
lean_inc(v_buildTime_8433_);
lean_inc(v_trace_8432_);
lean_inc(v_log_8428_);
lean_dec(v_a_8424_);
v___x_8435_ = lean_box(0);
v_isShared_8436_ = v_isSharedCheck_8471_;
goto v_resetjp_8434_;
}
v_resetjp_8434_:
{
lean_object* v___x_8437_; lean_object* v___x_8438_; lean_object* v___x_8439_; lean_object* v___x_8440_; lean_object* v___x_8441_; lean_object* v___x_8442_; lean_object* v___x_8443_; lean_object* v___x_8444_; lean_object* v___x_8445_; lean_object* v___x_8446_; 
v___x_8437_ = l___private_Lake_Build_Common_0__Lake_mkLinkObjArgs(v_linkObjs_8408_, v_a_8425_);
lean_dec(v_a_8425_);
v___x_8438_ = l_Array_append___redArg(v___x_8437_, v_args_8409_);
v___x_8439_ = lean_unsigned_to_nat(2u);
v___x_8440_ = lean_mk_empty_array_with_capacity(v___x_8439_);
lean_dec_ref(v___x_8440_);
v___x_8441_ = lean_obj_once(&l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0, &l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0_once, _init_l___private_Lake_Build_Common_0__Lake_mkLeanLinkArgs___redArg___closed__0);
lean_inc_ref(v_leanLibDir_8426_);
v___x_8442_ = lean_array_push(v___x_8441_, v_leanLibDir_8426_);
v___x_8443_ = l_Array_append___redArg(v___x_8438_, v___x_8442_);
lean_dec_ref(v___x_8442_);
v___x_8444_ = l_Lake_LeanInstall_ccLinkFlags(v_sharedLean_8410_, v_lean_8422_);
v___x_8445_ = l_Array_append___redArg(v___x_8443_, v___x_8444_);
lean_dec_ref(v___x_8444_);
lean_inc_ref(v_cc_8427_);
v___x_8446_ = l_Lake_compileExe(v_exeFile_8411_, v___x_8445_, v_cc_8427_, v___y_8412_, v_log_8428_);
lean_dec_ref(v___x_8445_);
if (lean_ptr_tag(v___x_8446_) == 0)
{
lean_object* v_a_8447_; lean_object* v_a_8448_; lean_object* v___x_8450_; uint8_t v_isShared_8451_; uint8_t v_isSharedCheck_8458_; 
v_a_8447_ = lean_ctor_get(v___x_8446_, 0);
v_a_8448_ = lean_ctor_get(v___x_8446_, 1);
v_isSharedCheck_8458_ = !lean_is_exclusive(v___x_8446_);
if (v_isSharedCheck_8458_ == 0)
{
v___x_8450_ = v___x_8446_;
v_isShared_8451_ = v_isSharedCheck_8458_;
goto v_resetjp_8449_;
}
else
{
lean_inc(v_a_8448_);
lean_inc(v_a_8447_);
lean_dec(v___x_8446_);
v___x_8450_ = lean_box(0);
v_isShared_8451_ = v_isSharedCheck_8458_;
goto v_resetjp_8449_;
}
v_resetjp_8449_:
{
lean_object* v___x_8453_; 
if (v_isShared_8436_ == 0)
{
lean_ctor_set(v___x_8435_, 0, v_a_8448_);
v___x_8453_ = v___x_8435_;
goto v_reusejp_8452_;
}
else
{
lean_object* v_reuseFailAlloc_8457_; 
v_reuseFailAlloc_8457_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_8457_, 0, v_a_8448_);
lean_ctor_set(v_reuseFailAlloc_8457_, 1, v_trace_8432_);
lean_ctor_set(v_reuseFailAlloc_8457_, 2, v_buildTime_8433_);
lean_ctor_set_uint8(v_reuseFailAlloc_8457_, sizeof(void*)*3, v_action_8429_);
lean_ctor_set_uint8(v_reuseFailAlloc_8457_, sizeof(void*)*3 + 1, v_wantsRebuild_8430_);
lean_ctor_set_uint8(v_reuseFailAlloc_8457_, sizeof(void*)*3 + 2, v_canceled_8431_);
v___x_8453_ = v_reuseFailAlloc_8457_;
goto v_reusejp_8452_;
}
v_reusejp_8452_:
{
lean_object* v___x_8455_; 
if (v_isShared_8451_ == 0)
{
lean_ctor_set(v___x_8450_, 1, v___x_8453_);
v___x_8455_ = v___x_8450_;
goto v_reusejp_8454_;
}
else
{
lean_object* v_reuseFailAlloc_8456_; 
v_reuseFailAlloc_8456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_8456_, 0, v_a_8447_);
lean_ctor_set(v_reuseFailAlloc_8456_, 1, v___x_8453_);
v___x_8455_ = v_reuseFailAlloc_8456_;
goto v_reusejp_8454_;
}
v_reusejp_8454_:
{
return v___x_8455_;
}
}
}
}
else
{
lean_object* v_a_8459_; lean_object* v_a_8460_; lean_object* v___x_8462_; uint8_t v_isShared_8463_; uint8_t v_isSharedCheck_8470_; 
v_a_8459_ = lean_ctor_get(v___x_8446_, 0);
v_a_8460_ = lean_ctor_get(v___x_8446_, 1);
v_isSharedCheck_8470_ = !lean_is_exclusive(v___x_8446_);
if (v_isSharedCheck_8470_ == 0)
{
v___x_8462_ = v___x_8446_;
v_isShared_8463_ = v_isSharedCheck_8470_;
goto v_resetjp_8461_;
}
else
{
lean_inc(v_a_8460_);
lean_inc(v_a_8459_);
lean_dec(v___x_8446_);
v___x_8462_ = lean_box(0);
v_isShared_8463_ = v_isSharedCheck_8470_;
goto v_resetjp_8461_;
}
v_resetjp_8461_:
{
lean_object* v___x_8465_; 
if (v_isShared_8436_ == 0)
{
lean_ctor_set(v___x_8435_, 0, v_a_8460_);
v___x_8465_ = v___x_8435_;
goto v_reusejp_8464_;
}
else
{
lean_object* v_reuseFailAlloc_8469_; 
v_reuseFailAlloc_8469_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_8469_, 0, v_a_8460_);
lean_ctor_set(v_reuseFailAlloc_8469_, 1, v_trace_8432_);
lean_ctor_set(v_reuseFailAlloc_8469_, 2, v_buildTime_8433_);
lean_ctor_set_uint8(v_reuseFailAlloc_8469_, sizeof(void*)*3, v_action_8429_);
lean_ctor_set_uint8(v_reuseFailAlloc_8469_, sizeof(void*)*3 + 1, v_wantsRebuild_8430_);
lean_ctor_set_uint8(v_reuseFailAlloc_8469_, sizeof(void*)*3 + 2, v_canceled_8431_);
v___x_8465_ = v_reuseFailAlloc_8469_;
goto v_reusejp_8464_;
}
v_reusejp_8464_:
{
lean_object* v___x_8467_; 
if (v_isShared_8463_ == 0)
{
lean_ctor_set(v___x_8462_, 1, v___x_8465_);
v___x_8467_ = v___x_8462_;
goto v_reusejp_8466_;
}
else
{
lean_object* v_reuseFailAlloc_8468_; 
v_reuseFailAlloc_8468_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_8468_, 0, v_a_8459_);
lean_ctor_set(v_reuseFailAlloc_8468_, 1, v___x_8465_);
v___x_8467_ = v_reuseFailAlloc_8468_;
goto v_reusejp_8466_;
}
v_reusejp_8466_:
{
return v___x_8467_;
}
}
}
}
}
}
else
{
lean_object* v_a_8472_; lean_object* v_a_8473_; lean_object* v___x_8475_; uint8_t v_isShared_8476_; uint8_t v_isSharedCheck_8480_; 
lean_dec(v___y_8412_);
lean_dec_ref(v_exeFile_8411_);
v_a_8472_ = lean_ctor_get(v___x_8423_, 0);
v_a_8473_ = lean_ctor_get(v___x_8423_, 1);
v_isSharedCheck_8480_ = !lean_is_exclusive(v___x_8423_);
if (v_isSharedCheck_8480_ == 0)
{
v___x_8475_ = v___x_8423_;
v_isShared_8476_ = v_isSharedCheck_8480_;
goto v_resetjp_8474_;
}
else
{
lean_inc(v_a_8473_);
lean_inc(v_a_8472_);
lean_dec(v___x_8423_);
v___x_8475_ = lean_box(0);
v_isShared_8476_ = v_isSharedCheck_8480_;
goto v_resetjp_8474_;
}
v_resetjp_8474_:
{
lean_object* v___x_8478_; 
if (v_isShared_8476_ == 0)
{
v___x_8478_ = v___x_8475_;
goto v_reusejp_8477_;
}
else
{
lean_object* v_reuseFailAlloc_8479_; 
v_reuseFailAlloc_8479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_8479_, 0, v_a_8472_);
lean_ctor_set(v_reuseFailAlloc_8479_, 1, v_a_8473_);
v___x_8478_ = v_reuseFailAlloc_8479_;
goto v_reusejp_8477_;
}
v_reusejp_8477_:
{
return v___x_8478_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanExeSync___lam__0___boxed(lean_object* v_linkLibs_8481_, lean_object* v_linkObjs_8482_, lean_object* v_args_8483_, lean_object* v_sharedLean_8484_, lean_object* v_exeFile_8485_, lean_object* v___y_8486_, lean_object* v___y_8487_, lean_object* v___y_8488_, lean_object* v___y_8489_, lean_object* v___y_8490_, lean_object* v___y_8491_, lean_object* v___y_8492_, lean_object* v___y_8493_){
_start:
{
uint8_t v_sharedLean_boxed_8494_; lean_object* v_res_8495_; 
v_sharedLean_boxed_8494_ = lean_unbox(v_sharedLean_8484_);
v_res_8495_ = l_Lake_buildLeanExeSync___lam__0(v_linkLibs_8481_, v_linkObjs_8482_, v_args_8483_, v_sharedLean_boxed_8494_, v_exeFile_8485_, v___y_8486_, v___y_8487_, v___y_8488_, v___y_8489_, v___y_8490_, v___y_8491_, v___y_8492_);
lean_dec_ref(v___y_8491_);
lean_dec_ref(v___y_8490_);
lean_dec(v___y_8489_);
lean_dec(v___y_8488_);
lean_dec_ref(v___y_8487_);
lean_dec_ref(v_args_8483_);
lean_dec_ref(v_linkObjs_8482_);
lean_dec_ref(v_linkLibs_8481_);
return v_res_8495_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanExeSync(lean_object* v_exeFile_8496_, lean_object* v_linkObjs_8497_, lean_object* v_linkLibs_8498_, lean_object* v_args_8499_, uint8_t v_sharedLean_8500_, lean_object* v_macosxDeploymentTarget_x3f_8501_, lean_object* v_a_8502_, lean_object* v_a_8503_, lean_object* v_a_8504_, lean_object* v_a_8505_, lean_object* v_a_8506_, lean_object* v_a_8507_){
_start:
{
lean_object* v___y_8510_; lean_object* v___y_8511_; lean_object* v___y_8512_; lean_object* v___y_8513_; lean_object* v___y_8514_; lean_object* v___y_8515_; lean_object* v___y_8516_; lean_object* v_log_8540_; uint8_t v_action_8541_; uint8_t v_wantsRebuild_8542_; uint8_t v_canceled_8543_; lean_object* v_trace_8544_; lean_object* v_buildTime_8545_; lean_object* v___x_8547_; uint8_t v_isShared_8548_; uint8_t v_isSharedCheck_8577_; 
v_log_8540_ = lean_ctor_get(v_a_8507_, 0);
v_action_8541_ = lean_ctor_get_uint8(v_a_8507_, sizeof(void*)*3);
v_wantsRebuild_8542_ = lean_ctor_get_uint8(v_a_8507_, sizeof(void*)*3 + 1);
v_canceled_8543_ = lean_ctor_get_uint8(v_a_8507_, sizeof(void*)*3 + 2);
v_trace_8544_ = lean_ctor_get(v_a_8507_, 1);
v_buildTime_8545_ = lean_ctor_get(v_a_8507_, 2);
v_isSharedCheck_8577_ = !lean_is_exclusive(v_a_8507_);
if (v_isSharedCheck_8577_ == 0)
{
v___x_8547_ = v_a_8507_;
v_isShared_8548_ = v_isSharedCheck_8577_;
goto v_resetjp_8546_;
}
else
{
lean_inc(v_buildTime_8545_);
lean_inc(v_trace_8544_);
lean_inc(v_log_8540_);
lean_dec(v_a_8507_);
v___x_8547_ = lean_box(0);
v_isShared_8548_ = v_isSharedCheck_8577_;
goto v_resetjp_8546_;
}
v___jp_8509_:
{
uint8_t v___x_8517_; uint8_t v___x_8518_; lean_object* v___x_8519_; lean_object* v___x_8520_; 
v___x_8517_ = 1;
v___x_8518_ = 0;
v___x_8519_ = l_System_FilePath_exeExtension;
v___x_8520_ = l_Lake_buildArtifactUnlessUpToDate(v_exeFile_8496_, v___y_8510_, v___x_8518_, v___x_8519_, v___x_8517_, v___x_8517_, v___x_8518_, v___y_8511_, v___y_8512_, v___y_8513_, v___y_8514_, v___y_8515_, v___y_8516_);
if (lean_ptr_tag(v___x_8520_) == 0)
{
lean_object* v_a_8521_; lean_object* v_a_8522_; lean_object* v___x_8524_; uint8_t v_isShared_8525_; uint8_t v_isSharedCheck_8530_; 
v_a_8521_ = lean_ctor_get(v___x_8520_, 0);
v_a_8522_ = lean_ctor_get(v___x_8520_, 1);
v_isSharedCheck_8530_ = !lean_is_exclusive(v___x_8520_);
if (v_isSharedCheck_8530_ == 0)
{
v___x_8524_ = v___x_8520_;
v_isShared_8525_ = v_isSharedCheck_8530_;
goto v_resetjp_8523_;
}
else
{
lean_inc(v_a_8522_);
lean_inc(v_a_8521_);
lean_dec(v___x_8520_);
v___x_8524_ = lean_box(0);
v_isShared_8525_ = v_isSharedCheck_8530_;
goto v_resetjp_8523_;
}
v_resetjp_8523_:
{
lean_object* v_path_8526_; lean_object* v___x_8528_; 
v_path_8526_ = lean_ctor_get(v_a_8521_, 1);
lean_inc_ref(v_path_8526_);
lean_dec(v_a_8521_);
if (v_isShared_8525_ == 0)
{
lean_ctor_set(v___x_8524_, 0, v_path_8526_);
v___x_8528_ = v___x_8524_;
goto v_reusejp_8527_;
}
else
{
lean_object* v_reuseFailAlloc_8529_; 
v_reuseFailAlloc_8529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_8529_, 0, v_path_8526_);
lean_ctor_set(v_reuseFailAlloc_8529_, 1, v_a_8522_);
v___x_8528_ = v_reuseFailAlloc_8529_;
goto v_reusejp_8527_;
}
v_reusejp_8527_:
{
return v___x_8528_;
}
}
}
else
{
lean_object* v_a_8531_; lean_object* v_a_8532_; lean_object* v___x_8534_; uint8_t v_isShared_8535_; uint8_t v_isSharedCheck_8539_; 
v_a_8531_ = lean_ctor_get(v___x_8520_, 0);
v_a_8532_ = lean_ctor_get(v___x_8520_, 1);
v_isSharedCheck_8539_ = !lean_is_exclusive(v___x_8520_);
if (v_isSharedCheck_8539_ == 0)
{
v___x_8534_ = v___x_8520_;
v_isShared_8535_ = v_isSharedCheck_8539_;
goto v_resetjp_8533_;
}
else
{
lean_inc(v_a_8532_);
lean_inc(v_a_8531_);
lean_dec(v___x_8520_);
v___x_8534_ = lean_box(0);
v_isShared_8535_ = v_isSharedCheck_8539_;
goto v_resetjp_8533_;
}
v_resetjp_8533_:
{
lean_object* v___x_8537_; 
if (v_isShared_8535_ == 0)
{
v___x_8537_ = v___x_8534_;
goto v_reusejp_8536_;
}
else
{
lean_object* v_reuseFailAlloc_8538_; 
v_reuseFailAlloc_8538_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_8538_, 0, v_a_8531_);
lean_ctor_set(v_reuseFailAlloc_8538_, 1, v_a_8532_);
v___x_8537_ = v_reuseFailAlloc_8538_;
goto v_reusejp_8536_;
}
v_reusejp_8536_:
{
return v___x_8537_;
}
}
}
}
v_resetjp_8546_:
{
lean_object* v_toBuildConfig_8549_; lean_object* v_leanTrace_8550_; lean_object* v___x_8551_; lean_object* v___x_8552_; lean_object* v___x_8553_; lean_object* v___x_8555_; 
v_toBuildConfig_8549_ = lean_ctor_get(v_a_8506_, 0);
v_leanTrace_8550_ = lean_ctor_get(v_a_8506_, 2);
lean_inc_ref(v_leanTrace_8550_);
v___x_8551_ = l_Lake_BuildTrace_mix(v_trace_8544_, v_leanTrace_8550_);
v___x_8552_ = l_Lake_platformTrace;
v___x_8553_ = l_Lake_BuildTrace_mix(v___x_8551_, v___x_8552_);
lean_inc(v_buildTime_8545_);
lean_inc_ref(v___x_8553_);
lean_inc_ref(v_log_8540_);
if (v_isShared_8548_ == 0)
{
lean_ctor_set(v___x_8547_, 1, v___x_8553_);
v___x_8555_ = v___x_8547_;
goto v_reusejp_8554_;
}
else
{
lean_object* v_reuseFailAlloc_8576_; 
v_reuseFailAlloc_8576_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_8576_, 0, v_log_8540_);
lean_ctor_set(v_reuseFailAlloc_8576_, 1, v___x_8553_);
lean_ctor_set(v_reuseFailAlloc_8576_, 2, v_buildTime_8545_);
lean_ctor_set_uint8(v_reuseFailAlloc_8576_, sizeof(void*)*3, v_action_8541_);
lean_ctor_set_uint8(v_reuseFailAlloc_8576_, sizeof(void*)*3 + 1, v_wantsRebuild_8542_);
lean_ctor_set_uint8(v_reuseFailAlloc_8576_, sizeof(void*)*3 + 2, v_canceled_8543_);
v___x_8555_ = v_reuseFailAlloc_8576_;
goto v_reusejp_8554_;
}
v_reusejp_8554_:
{
lean_object* v___y_8557_; lean_object* v_val_8558_; 
if (!lean_is_scalar(v_macosxDeploymentTarget_x3f_8501_))
{
lean_object* v_val_8575_; 
lean_dec_ref(v___x_8555_);
v_val_8575_ = lean_ctor_get(v_macosxDeploymentTarget_x3f_8501_, 0);
lean_inc(v_val_8575_);
v___y_8557_ = v_macosxDeploymentTarget_x3f_8501_;
v_val_8558_ = v_val_8575_;
goto v___jp_8556_;
}
else
{
lean_object* v_macosxDeploymentTarget_x3f_8571_; lean_object* v___x_8572_; lean_object* v___f_8573_; 
v_macosxDeploymentTarget_x3f_8571_ = lean_ctor_get(v_toBuildConfig_8549_, 4);
v___x_8572_ = lean_box(v_sharedLean_8500_);
lean_inc(v_macosxDeploymentTarget_x3f_8571_);
lean_inc_ref(v_exeFile_8496_);
lean_inc_ref(v_args_8499_);
lean_inc_ref(v_linkObjs_8497_);
lean_inc_ref(v_linkLibs_8498_);
v___f_8573_ = lean_alloc_closure((void*)(l_Lake_buildLeanExeSync___lam__0___boxed), 13, 6);
lean_closure_set(v___f_8573_, 0, v_linkLibs_8498_);
lean_closure_set(v___f_8573_, 1, v_linkObjs_8497_);
lean_closure_set(v___f_8573_, 2, v_args_8499_);
lean_closure_set(v___f_8573_, 3, v___x_8572_);
lean_closure_set(v___f_8573_, 4, v_exeFile_8496_);
lean_closure_set(v___f_8573_, 5, v_macosxDeploymentTarget_x3f_8571_);
if (lean_obj_tag(v_macosxDeploymentTarget_x3f_8571_) == 1)
{
lean_object* v_val_8574_; 
lean_dec_ref(v___f_8573_);
lean_dec_ref(v___x_8555_);
v_val_8574_ = lean_ctor_get(v_macosxDeploymentTarget_x3f_8571_, 0);
lean_inc(v_val_8574_);
lean_inc_ref(v_macosxDeploymentTarget_x3f_8571_);
v___y_8557_ = v_macosxDeploymentTarget_x3f_8571_;
v_val_8558_ = v_val_8574_;
goto v___jp_8556_;
}
else
{
lean_dec_ref(v___x_8553_);
lean_dec(v_buildTime_8545_);
lean_dec_ref(v_log_8540_);
lean_dec_ref(v_args_8499_);
lean_dec_ref(v_linkLibs_8498_);
lean_dec_ref(v_linkObjs_8497_);
v___y_8510_ = v___f_8573_;
v___y_8511_ = v_a_8502_;
v___y_8512_ = v_a_8503_;
v___y_8513_ = v_a_8504_;
v___y_8514_ = v_a_8505_;
v___y_8515_ = v_a_8506_;
v___y_8516_ = v___x_8555_;
goto v___jp_8509_;
}
}
v___jp_8556_:
{
lean_object* v___x_8559_; lean_object* v___f_8560_; uint64_t v___x_8561_; uint64_t v___x_8562_; uint64_t v___x_8563_; lean_object* v___x_8564_; lean_object* v___x_8565_; lean_object* v___x_8566_; lean_object* v___x_8567_; lean_object* v___x_8568_; lean_object* v___x_8569_; lean_object* v___x_8570_; 
v___x_8559_ = lean_box(v_sharedLean_8500_);
lean_inc_ref(v_exeFile_8496_);
v___f_8560_ = lean_alloc_closure((void*)(l_Lake_buildLeanExeSync___lam__0___boxed), 13, 6);
lean_closure_set(v___f_8560_, 0, v_linkLibs_8498_);
lean_closure_set(v___f_8560_, 1, v_linkObjs_8497_);
lean_closure_set(v___f_8560_, 2, v_args_8499_);
lean_closure_set(v___f_8560_, 3, v___x_8559_);
lean_closure_set(v___f_8560_, 4, v_exeFile_8496_);
lean_closure_set(v___f_8560_, 5, v___y_8557_);
v___x_8561_ = l_Lake_Hash_nil;
v___x_8562_ = lean_string_hash(v_val_8558_);
v___x_8563_ = lean_uint64_mix_hash(v___x_8561_, v___x_8562_);
v___x_8564_ = ((lean_object*)(l_Lake_buildSharedLibSync___closed__0));
v___x_8565_ = lean_string_append(v___x_8564_, v_val_8558_);
lean_dec_ref(v_val_8558_);
v___x_8566_ = lean_box(0);
v___x_8567_ = lean_obj_once(&l_Lake_platformTrace___closed__3, &l_Lake_platformTrace___closed__3_once, _init_l_Lake_platformTrace___closed__3);
v___x_8568_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_8568_, 0, v___x_8565_);
lean_ctor_set(v___x_8568_, 1, v___x_8566_);
lean_ctor_set(v___x_8568_, 2, v___x_8567_);
lean_ctor_set_uint64(v___x_8568_, sizeof(void*)*3, v___x_8563_);
v___x_8569_ = l_Lake_BuildTrace_mix(v___x_8553_, v___x_8568_);
v___x_8570_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_8570_, 0, v_log_8540_);
lean_ctor_set(v___x_8570_, 1, v___x_8569_);
lean_ctor_set(v___x_8570_, 2, v_buildTime_8545_);
lean_ctor_set_uint8(v___x_8570_, sizeof(void*)*3, v_action_8541_);
lean_ctor_set_uint8(v___x_8570_, sizeof(void*)*3 + 1, v_wantsRebuild_8542_);
lean_ctor_set_uint8(v___x_8570_, sizeof(void*)*3 + 2, v_canceled_8543_);
v___y_8510_ = v___f_8560_;
v___y_8511_ = v_a_8502_;
v___y_8512_ = v_a_8503_;
v___y_8513_ = v_a_8504_;
v___y_8514_ = v_a_8505_;
v___y_8515_ = v_a_8506_;
v___y_8516_ = v___x_8570_;
goto v___jp_8509_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanExeSync___boxed(lean_object* v_exeFile_8578_, lean_object* v_linkObjs_8579_, lean_object* v_linkLibs_8580_, lean_object* v_args_8581_, lean_object* v_sharedLean_8582_, lean_object* v_macosxDeploymentTarget_x3f_8583_, lean_object* v_a_8584_, lean_object* v_a_8585_, lean_object* v_a_8586_, lean_object* v_a_8587_, lean_object* v_a_8588_, lean_object* v_a_8589_, lean_object* v_a_8590_){
_start:
{
uint8_t v_sharedLean_boxed_8591_; lean_object* v_res_8592_; 
v_sharedLean_boxed_8591_ = lean_unbox(v_sharedLean_8582_);
v_res_8592_ = l_Lake_buildLeanExeSync(v_exeFile_8578_, v_linkObjs_8579_, v_linkLibs_8580_, v_args_8581_, v_sharedLean_boxed_8591_, v_macosxDeploymentTarget_x3f_8583_, v_a_8584_, v_a_8585_, v_a_8586_, v_a_8587_, v_a_8588_, v_a_8589_);
lean_dec_ref(v_a_8588_);
lean_dec_ref(v_a_8587_);
lean_dec(v_a_8586_);
lean_dec(v_a_8585_);
return v_res_8592_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanExe___lam__0(lean_object* v_traceArgs_8593_, lean_object* v_weakArgs_8594_, lean_object* v_exeFile_8595_, lean_object* v_objs_8596_, uint8_t v_sharedLean_8597_, lean_object* v_macosxDeploymentTarget_x3f_8598_, lean_object* v_libs_8599_, lean_object* v___y_8600_, lean_object* v___y_8601_, lean_object* v___y_8602_, lean_object* v___y_8603_, lean_object* v___y_8604_, lean_object* v___y_8605_){
_start:
{
uint64_t v___y_8608_; uint64_t v___x_8634_; lean_object* v___x_8635_; lean_object* v___x_8636_; uint8_t v___x_8637_; 
v___x_8634_ = l_Lake_Hash_nil;
v___x_8635_ = lean_unsigned_to_nat(0u);
v___x_8636_ = lean_array_get_size(v_traceArgs_8593_);
v___x_8637_ = lean_nat_dec_lt(v___x_8635_, v___x_8636_);
if (v___x_8637_ == 0)
{
v___y_8608_ = v___x_8634_;
goto v___jp_8607_;
}
else
{
size_t v___x_8638_; size_t v___x_8639_; uint64_t v___x_8640_; 
v___x_8638_ = ((size_t)0ULL);
v___x_8639_ = lean_usize_of_nat(v___x_8636_);
v___x_8640_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Internal_buildLeanO_spec__1(v_traceArgs_8593_, v___x_8638_, v___x_8639_, v___x_8634_);
v___y_8608_ = v___x_8640_;
goto v___jp_8607_;
}
v___jp_8607_:
{
lean_object* v_log_8609_; uint8_t v_action_8610_; uint8_t v_wantsRebuild_8611_; uint8_t v_canceled_8612_; lean_object* v_trace_8613_; lean_object* v_buildTime_8614_; lean_object* v___x_8616_; uint8_t v_isShared_8617_; uint8_t v_isSharedCheck_8633_; 
v_log_8609_ = lean_ctor_get(v___y_8605_, 0);
v_action_8610_ = lean_ctor_get_uint8(v___y_8605_, sizeof(void*)*3);
v_wantsRebuild_8611_ = lean_ctor_get_uint8(v___y_8605_, sizeof(void*)*3 + 1);
v_canceled_8612_ = lean_ctor_get_uint8(v___y_8605_, sizeof(void*)*3 + 2);
v_trace_8613_ = lean_ctor_get(v___y_8605_, 1);
v_buildTime_8614_ = lean_ctor_get(v___y_8605_, 2);
v_isSharedCheck_8633_ = !lean_is_exclusive(v___y_8605_);
if (v_isSharedCheck_8633_ == 0)
{
v___x_8616_ = v___y_8605_;
v_isShared_8617_ = v_isSharedCheck_8633_;
goto v_resetjp_8615_;
}
else
{
lean_inc(v_buildTime_8614_);
lean_inc(v_trace_8613_);
lean_inc(v_log_8609_);
lean_dec(v___y_8605_);
v___x_8616_ = lean_box(0);
v_isShared_8617_ = v_isSharedCheck_8633_;
goto v_resetjp_8615_;
}
v_resetjp_8615_:
{
lean_object* v___x_8618_; lean_object* v___x_8619_; lean_object* v___x_8620_; lean_object* v___x_8621_; lean_object* v___x_8622_; lean_object* v___x_8623_; lean_object* v___x_8624_; lean_object* v___x_8625_; lean_object* v___x_8626_; lean_object* v___x_8627_; lean_object* v___x_8629_; 
v___x_8618_ = ((lean_object*)(l_Lake_buildO___lam__2___closed__0));
v___x_8619_ = ((lean_object*)(l_Lake_buildO___lam__2___closed__1));
lean_inc_ref(v_traceArgs_8593_);
v___x_8620_ = lean_array_to_list(v_traceArgs_8593_);
v___x_8621_ = l_List_toString___at___00Lake_Internal_buildLeanO_spec__0(v___x_8620_);
lean_dec(v___x_8620_);
v___x_8622_ = lean_string_append(v___x_8619_, v___x_8621_);
lean_dec_ref(v___x_8621_);
v___x_8623_ = lean_string_append(v___x_8618_, v___x_8622_);
lean_dec_ref(v___x_8622_);
v___x_8624_ = lean_box(0);
v___x_8625_ = lean_obj_once(&l_Lake_platformTrace___closed__3, &l_Lake_platformTrace___closed__3_once, _init_l_Lake_platformTrace___closed__3);
v___x_8626_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_8626_, 0, v___x_8623_);
lean_ctor_set(v___x_8626_, 1, v___x_8624_);
lean_ctor_set(v___x_8626_, 2, v___x_8625_);
lean_ctor_set_uint64(v___x_8626_, sizeof(void*)*3, v___y_8608_);
v___x_8627_ = l_Lake_BuildTrace_mix(v_trace_8613_, v___x_8626_);
if (v_isShared_8617_ == 0)
{
lean_ctor_set(v___x_8616_, 1, v___x_8627_);
v___x_8629_ = v___x_8616_;
goto v_reusejp_8628_;
}
else
{
lean_object* v_reuseFailAlloc_8632_; 
v_reuseFailAlloc_8632_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_8632_, 0, v_log_8609_);
lean_ctor_set(v_reuseFailAlloc_8632_, 1, v___x_8627_);
lean_ctor_set(v_reuseFailAlloc_8632_, 2, v_buildTime_8614_);
lean_ctor_set_uint8(v_reuseFailAlloc_8632_, sizeof(void*)*3, v_action_8610_);
lean_ctor_set_uint8(v_reuseFailAlloc_8632_, sizeof(void*)*3 + 1, v_wantsRebuild_8611_);
lean_ctor_set_uint8(v_reuseFailAlloc_8632_, sizeof(void*)*3 + 2, v_canceled_8612_);
v___x_8629_ = v_reuseFailAlloc_8632_;
goto v_reusejp_8628_;
}
v_reusejp_8628_:
{
lean_object* v___x_8630_; lean_object* v___x_8631_; 
v___x_8630_ = l_Array_append___redArg(v_weakArgs_8594_, v_traceArgs_8593_);
lean_dec_ref(v_traceArgs_8593_);
v___x_8631_ = l_Lake_buildLeanExeSync(v_exeFile_8595_, v_objs_8596_, v_libs_8599_, v___x_8630_, v_sharedLean_8597_, v_macosxDeploymentTarget_x3f_8598_, v___y_8600_, v___y_8601_, v___y_8602_, v___y_8603_, v___y_8604_, v___x_8629_);
return v___x_8631_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanExe___lam__0___boxed(lean_object* v_traceArgs_8641_, lean_object* v_weakArgs_8642_, lean_object* v_exeFile_8643_, lean_object* v_objs_8644_, lean_object* v_sharedLean_8645_, lean_object* v_macosxDeploymentTarget_x3f_8646_, lean_object* v_libs_8647_, lean_object* v___y_8648_, lean_object* v___y_8649_, lean_object* v___y_8650_, lean_object* v___y_8651_, lean_object* v___y_8652_, lean_object* v___y_8653_, lean_object* v___y_8654_){
_start:
{
uint8_t v_sharedLean_boxed_8655_; lean_object* v_res_8656_; 
v_sharedLean_boxed_8655_ = lean_unbox(v_sharedLean_8645_);
v_res_8656_ = l_Lake_buildLeanExe___lam__0(v_traceArgs_8641_, v_weakArgs_8642_, v_exeFile_8643_, v_objs_8644_, v_sharedLean_boxed_8655_, v_macosxDeploymentTarget_x3f_8646_, v_libs_8647_, v___y_8648_, v___y_8649_, v___y_8650_, v___y_8651_, v___y_8652_, v___y_8653_);
lean_dec_ref(v___y_8652_);
lean_dec_ref(v___y_8651_);
lean_dec(v___y_8650_);
lean_dec(v___y_8649_);
return v_res_8656_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanExe___lam__1(lean_object* v_traceArgs_8657_, lean_object* v_weakArgs_8658_, lean_object* v_exeFile_8659_, uint8_t v_sharedLean_8660_, lean_object* v_macosxDeploymentTarget_x3f_8661_, lean_object* v_linkLibs_8662_, lean_object* v___x_8663_, lean_object* v_objs_8664_, lean_object* v___y_8665_, lean_object* v___y_8666_, lean_object* v___y_8667_, lean_object* v___y_8668_, lean_object* v___y_8669_, lean_object* v___y_8670_){
_start:
{
lean_object* v_trace_8672_; lean_object* v___x_8673_; lean_object* v___f_8674_; lean_object* v___x_8675_; lean_object* v___x_8676_; lean_object* v___x_8677_; uint8_t v___x_8678_; lean_object* v___x_8679_; lean_object* v___x_8680_; 
v_trace_8672_ = lean_ctor_get(v___y_8670_, 1);
v___x_8673_ = lean_box(v_sharedLean_8660_);
v___f_8674_ = lean_alloc_closure((void*)(l_Lake_buildLeanExe___lam__0___boxed), 14, 6);
lean_closure_set(v___f_8674_, 0, v_traceArgs_8657_);
lean_closure_set(v___f_8674_, 1, v_weakArgs_8658_);
lean_closure_set(v___f_8674_, 2, v_exeFile_8659_);
lean_closure_set(v___f_8674_, 3, v_objs_8664_);
lean_closure_set(v___f_8674_, 4, v___x_8673_);
lean_closure_set(v___f_8674_, 5, v_macosxDeploymentTarget_x3f_8661_);
v___x_8675_ = ((lean_object*)(l_Lake_buildSharedLib___lam__1___closed__0));
v___x_8676_ = l_Lake_Job_collectArray___redArg(v_linkLibs_8662_, v___x_8675_);
v___x_8677_ = lean_unsigned_to_nat(0u);
v___x_8678_ = 0;
v___x_8679_ = l_Lake_Job_mapM___redArg(v___x_8663_, v___x_8676_, v___f_8674_, v___x_8677_, v___x_8678_, v___y_8665_, v___y_8666_, v___y_8667_, v___y_8668_, v___y_8669_, v_trace_8672_);
v___x_8680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_8680_, 0, v___x_8679_);
lean_ctor_set(v___x_8680_, 1, v___y_8670_);
return v___x_8680_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanExe___lam__1___boxed(lean_object* v_traceArgs_8681_, lean_object* v_weakArgs_8682_, lean_object* v_exeFile_8683_, lean_object* v_sharedLean_8684_, lean_object* v_macosxDeploymentTarget_x3f_8685_, lean_object* v_linkLibs_8686_, lean_object* v___x_8687_, lean_object* v_objs_8688_, lean_object* v___y_8689_, lean_object* v___y_8690_, lean_object* v___y_8691_, lean_object* v___y_8692_, lean_object* v___y_8693_, lean_object* v___y_8694_, lean_object* v___y_8695_){
_start:
{
uint8_t v_sharedLean_boxed_8696_; lean_object* v_res_8697_; 
v_sharedLean_boxed_8696_ = lean_unbox(v_sharedLean_8684_);
v_res_8697_ = l_Lake_buildLeanExe___lam__1(v_traceArgs_8681_, v_weakArgs_8682_, v_exeFile_8683_, v_sharedLean_boxed_8696_, v_macosxDeploymentTarget_x3f_8685_, v_linkLibs_8686_, v___x_8687_, v_objs_8688_, v___y_8689_, v___y_8690_, v___y_8691_, v___y_8692_, v___y_8693_, v___y_8694_);
lean_dec_ref(v___y_8693_);
lean_dec_ref(v___y_8692_);
lean_dec(v___y_8691_);
lean_dec(v___y_8690_);
lean_dec_ref(v_linkLibs_8686_);
return v_res_8697_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanExe(lean_object* v_exeFile_8698_, lean_object* v_linkObjs_8699_, lean_object* v_linkLibs_8700_, lean_object* v_weakArgs_8701_, lean_object* v_traceArgs_8702_, uint8_t v_sharedLean_8703_, lean_object* v_macosxDeploymentTarget_x3f_8704_, lean_object* v_a_8705_, lean_object* v_a_8706_, lean_object* v_a_8707_, lean_object* v_a_8708_, lean_object* v_a_8709_, lean_object* v_a_8710_){
_start:
{
lean_object* v___x_8712_; lean_object* v___x_8713_; lean_object* v___f_8714_; lean_object* v___x_8715_; lean_object* v___x_8716_; lean_object* v___x_8717_; uint8_t v___x_8718_; lean_object* v___x_8719_; 
v___x_8712_ = l_Lake_instDataKindFilePath;
v___x_8713_ = lean_box(v_sharedLean_8703_);
v___f_8714_ = lean_alloc_closure((void*)(l_Lake_buildLeanExe___lam__1___boxed), 15, 7);
lean_closure_set(v___f_8714_, 0, v_traceArgs_8702_);
lean_closure_set(v___f_8714_, 1, v_weakArgs_8701_);
lean_closure_set(v___f_8714_, 2, v_exeFile_8698_);
lean_closure_set(v___f_8714_, 3, v___x_8713_);
lean_closure_set(v___f_8714_, 4, v_macosxDeploymentTarget_x3f_8704_);
lean_closure_set(v___f_8714_, 5, v_linkLibs_8700_);
lean_closure_set(v___f_8714_, 6, v___x_8712_);
v___x_8715_ = ((lean_object*)(l_Lake_buildSharedLib___closed__0));
v___x_8716_ = l_Lake_Job_collectArray___redArg(v_linkObjs_8699_, v___x_8715_);
v___x_8717_ = lean_unsigned_to_nat(0u);
v___x_8718_ = 1;
v___x_8719_ = l_Lake_Job_bindM___redArg(v___x_8712_, v___x_8716_, v___f_8714_, v___x_8717_, v___x_8718_, v_a_8705_, v_a_8706_, v_a_8707_, v_a_8708_, v_a_8709_, v_a_8710_);
return v___x_8719_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanExe___boxed(lean_object* v_exeFile_8720_, lean_object* v_linkObjs_8721_, lean_object* v_linkLibs_8722_, lean_object* v_weakArgs_8723_, lean_object* v_traceArgs_8724_, lean_object* v_sharedLean_8725_, lean_object* v_macosxDeploymentTarget_x3f_8726_, lean_object* v_a_8727_, lean_object* v_a_8728_, lean_object* v_a_8729_, lean_object* v_a_8730_, lean_object* v_a_8731_, lean_object* v_a_8732_, lean_object* v_a_8733_){
_start:
{
uint8_t v_sharedLean_boxed_8734_; lean_object* v_res_8735_; 
v_sharedLean_boxed_8734_ = lean_unbox(v_sharedLean_8725_);
v_res_8735_ = l_Lake_buildLeanExe(v_exeFile_8720_, v_linkObjs_8721_, v_linkLibs_8722_, v_weakArgs_8723_, v_traceArgs_8724_, v_sharedLean_boxed_8734_, v_macosxDeploymentTarget_x3f_8726_, v_a_8727_, v_a_8728_, v_a_8729_, v_a_8730_, v_a_8731_, v_a_8732_);
lean_dec_ref(v_a_8732_);
lean_dec_ref(v_a_8731_);
lean_dec_ref(v_a_8730_);
lean_dec(v_a_8729_);
lean_dec(v_a_8728_);
lean_dec_ref(v_linkObjs_8721_);
return v_res_8735_;
}
}
lean_object* runtime_initialize_Lake_Build_Job_Monad(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Monad(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_JsonObject(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_IO(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Actions(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Build_Common(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Build_Job_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_JsonObject(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Actions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_instMonadWorkspaceJobM = _init_l_Lake_instMonadWorkspaceJobM();
lean_mark_persistent(l_Lake_instMonadWorkspaceJobM);
l_Lake_platformTrace = _init_l_Lake_platformTrace();
lean_mark_persistent(l_Lake_platformTrace);
l_Lake_buildO___lam__2___boxed__const__1 = _init_l_Lake_buildO___lam__2___boxed__const__1();
lean_mark_persistent(l_Lake_buildO___lam__2___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Build_Common(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Build_Job_Monad(uint8_t builtin);
lean_object* initialize_Lake_Config_Monad(uint8_t builtin);
lean_object* initialize_Lake_Util_JsonObject(uint8_t builtin);
lean_object* initialize_Lake_Util_IO(uint8_t builtin);
lean_object* initialize_Lake_Build_Actions(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Build_Common(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Build_Job_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_JsonObject(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Actions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Common(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Build_Common(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Build_Common(builtin);
}
#ifdef __cplusplus
}
#endif
