// Lean compiler output
// Module: Lake.Load.Resolve
// Imports: public import Lake.Config.Workspace public import Lake.Load.Manifest import Lake.Util.IO import Lake.Util.StoreInsts import Lake.Config.Monad import Lake.Load.Materialize import Lake.Load.Lean.Eval import Lake.Load.Package import Init.Data.Vector.Lemmas import Init.Data.Range.Polymorphic.Iterators import Init.Data.Range.Polymorphic.Lemmas import Init.TacticsExtra import Lean.Runtime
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
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_System_FilePath_normalize(lean_object*);
lean_object* l_Lake_Dependency_materialize(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lake_PackageEntry_materialize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lake_Manifest_load(lean_object*);
extern lean_object* l_Lake_defaultManifestFile;
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lake_resolveConfigFile(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_loadConfigFile___redArg(lean_object*, lean_object*);
lean_object* l_Lake_mkPackage(lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lake_FacetConfigMap_insert(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_instDecidableEqString___boxed(lean_object*, lean_object*);
uint8_t l_Option_instDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lake_defaultLakeDir;
lean_object* l_Lake_Manifest_tryLoadEntries(lean_object*);
lean_object* l_Lake_mkRelPathString(lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
extern lean_object* l_Lake_toolchainFileName;
lean_object* l_IO_FS_writeFile(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lake_Env_noToolchainVars(lean_object*);
lean_object* lean_io_process_spawn(lean_object*);
lean_object* l_IO_Process_Child_wait(lean_object*, lean_object*);
uint8_t lean_uint32_to_uint8(uint32_t);
lean_object* lean_io_exit(uint8_t, uint32_t);
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
lean_object* l_Lake_ToolchainVer_ofFile_x3f(lean_object*);
uint8_t l_Lake_instDecidableEqToolchainVer_decEq(lean_object*, lean_object*);
uint8_t l_Lake_MaterializedDep_fixedToolchain(lean_object*);
uint8_t l_Lake_ToolchainVer_ble(lean_object*, lean_object*);
uint8_t l_Lake_ToolchainVer_blt(lean_object*, lean_object*);
lean_object* l_Lake_createParentDirs(lean_object*);
lean_object* lean_io_rename(lean_object*, lean_object*);
uint8_t l_System_FilePath_pathExists(lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lake_Manifest_save(lean_object*, lean_object*);
static const lean_array_object l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addFacetDecls_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addFacetDecls_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_addFacetDecls(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_addFacetDecls___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_init(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_init___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_reuseDep___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_reuseDep(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_reuseDep___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_guardBySizeImpl___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_guardBySizeImpl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_guardBySizeImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__5(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = ": package requires itself (or a package with the same name)"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___closed__0 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_UpdateT_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_UpdateT_run(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "unknown package `"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "could not rename workspace packages directory: "};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__0 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__0_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "workspace packages directory changed; renaming '"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__1 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__1_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "' to '"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__2 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__2_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3_value;
static const lean_array_object l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4_value;
static lean_once_cell_t l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5;
static lean_once_cell_t l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6;
static lean_once_cell_t l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = ": no previous manifest, creating one from scratch"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__8 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__8_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = ": ignoring previous manifest because it failed to load: "};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__9 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__9_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = ": ignoring missing manifest:\n  "};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = ": ignoring manifest because it failed to load: "};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lake_restartCode;
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\n    from "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "\n  "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = " (fixed toolchain)"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "toolchain not updated; multiple toolchain candidates:\n  "};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__0 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__0_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "restarting Lake via Elan"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__1 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__1_value;
static const lean_ctor_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__1_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2_value;
static const lean_ctor_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "run"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__4 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__4_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "--install"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__5 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__5_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lake"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6_value;
static lean_once_cell_t l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7;
static lean_once_cell_t l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "no Elan detected; you will need to manually restart Lake"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__9 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__9_value;
static const lean_ctor_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__9_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "cannot auto-restart; you will need to manually restart Lake"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__11 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__11_value;
static const lean_ctor_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__11_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "updating toolchain to '"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "toolchain not updated; already up-to-date"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__14 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__14_value;
static const lean_ctor_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__14_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "toolchain not updated; no toolchain information found"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__16 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__16_value;
static const lean_ctor_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__16_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__17 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__17_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "toolchain not updated; multiple toolchain candidates:"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__18 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__18_value;
static const lean_array_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__19 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__19_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.Data.DTreeMap.Internal.Balancing"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceL!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceL! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceR!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceR! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__6_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4(lean_object*);
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = ": updating '"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__0 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__0_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "' with "};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__1 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(lean_object*, lean_object*);
static const lean_array_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = ": running post-update hooks"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___closed__0 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_updateAndMaterialize(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_updateAndMaterialize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "manifest out of date: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = " of dependency '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "' changed; use `lake update "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "` to update it"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__3_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "source kind (git/path)"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "git revision"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "git url"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_validateManifest(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_validateManifest___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "dependency '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "' of '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 169, .m_capacity = 169, .m_length = 168, .m_data = "' not in manifest; this suggests that the manifest is corrupt; use `lake update` to generate a new, complete file (warning: this will update ALL workspace dependencies)"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "' not in manifest; use `lake update "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "` to add it"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__4_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Workspace_materializeDeps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "missing manifest; use `lake update` to generate one"};
static const lean_object* l_Lake_Workspace_materializeDeps___closed__0 = (const lean_object*)&l_Lake_Workspace_materializeDeps___closed__0_value;
static const lean_ctor_object l_Lake_Workspace_materializeDeps___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Workspace_materializeDeps___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_Workspace_materializeDeps___closed__1 = (const lean_object*)&l_Lake_Workspace_materializeDeps___closed__1_value;
static const lean_string_object l_Lake_Workspace_materializeDeps___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "package-overrides.json"};
static const lean_object* l_Lake_Workspace_materializeDeps___closed__2 = (const lean_object*)&l_Lake_Workspace_materializeDeps___closed__2_value;
static const lean_string_object l_Lake_Workspace_materializeDeps___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 147, .m_capacity = 147, .m_length = 146, .m_data = "manifest out of date: packages directory changed; use `lake update` to rebuild the manifest (warning: this will update ALL workspace dependencies)"};
static const lean_object* l_Lake_Workspace_materializeDeps___closed__3 = (const lean_object*)&l_Lake_Workspace_materializeDeps___closed__3_value;
static const lean_ctor_object l_Lake_Workspace_materializeDeps___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Workspace_materializeDeps___closed__3_value),LEAN_SCALAR_PTR_LITERAL(2, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_Workspace_materializeDeps___closed__4 = (const lean_object*)&l_Lake_Workspace_materializeDeps___closed__4_value;
LEAN_EXPORT lean_object* l_Lake_Workspace_materializeDeps(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_materializeDeps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig(lean_object* v_ws_3_, lean_object* v_dep_4_, lean_object* v_lakeOpts_5_, lean_object* v_leanOpts_6_, uint8_t v_reconfigure_7_){
_start:
{
lean_object* v_lakeEnv_8_; lean_object* v_packages_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v_manifestEntry_12_; lean_object* v_dir_13_; lean_object* v_pkgDir_14_; lean_object* v_relPkgDir_15_; lean_object* v_remoteUrl_16_; lean_object* v_name_17_; lean_object* v_scope_18_; lean_object* v_configFile_19_; lean_object* v_manifestFile_x3f_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___y_25_; 
v_lakeEnv_8_ = lean_ctor_get(v_ws_3_, 0);
v_packages_9_ = lean_ctor_get(v_ws_3_, 4);
v___x_10_ = lean_unsigned_to_nat(0u);
v___x_11_ = lean_array_fget_borrowed(v_packages_9_, v___x_10_);
v_manifestEntry_12_ = lean_ctor_get(v_dep_4_, 4);
lean_inc_ref(v_manifestEntry_12_);
v_dir_13_ = lean_ctor_get(v___x_11_, 4);
v_pkgDir_14_ = lean_ctor_get(v_dep_4_, 0);
lean_inc_ref_n(v_pkgDir_14_, 2);
v_relPkgDir_15_ = lean_ctor_get(v_dep_4_, 1);
lean_inc_ref(v_relPkgDir_15_);
v_remoteUrl_16_ = lean_ctor_get(v_dep_4_, 2);
lean_inc_ref(v_remoteUrl_16_);
lean_dec_ref(v_dep_4_);
v_name_17_ = lean_ctor_get(v_manifestEntry_12_, 0);
lean_inc(v_name_17_);
v_scope_18_ = lean_ctor_get(v_manifestEntry_12_, 1);
lean_inc_ref(v_scope_18_);
v_configFile_19_ = lean_ctor_get(v_manifestEntry_12_, 2);
lean_inc_ref_n(v_configFile_19_, 2);
v_manifestFile_x3f_20_ = lean_ctor_get(v_manifestEntry_12_, 3);
lean_inc(v_manifestFile_x3f_20_);
lean_dec_ref(v_manifestEntry_12_);
v___x_21_ = lean_box(0);
v___x_22_ = lean_array_get_size(v_packages_9_);
v___x_23_ = l_Lake_joinRelative(v_pkgDir_14_, v_configFile_19_);
if (lean_obj_tag(v_manifestFile_x3f_20_) == 0)
{
lean_object* v___x_30_; 
v___x_30_ = l_Lake_defaultManifestFile;
v___y_25_ = v___x_30_;
goto v___jp_24_;
}
else
{
lean_object* v_val_31_; 
v_val_31_ = lean_ctor_get(v_manifestFile_x3f_20_, 0);
lean_inc(v_val_31_);
lean_dec_ref_known(v_manifestFile_x3f_20_, 1);
v___y_25_ = v_val_31_;
goto v___jp_24_;
}
v___jp_24_:
{
lean_object* v___x_26_; uint8_t v___x_27_; uint8_t v___x_28_; lean_object* v___x_29_; 
v___x_26_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_27_ = 0;
v___x_28_ = 1;
lean_inc_ref(v_dir_13_);
lean_inc_ref(v_lakeEnv_8_);
v___x_29_ = lean_alloc_ctor(0, 16, 3);
lean_ctor_set(v___x_29_, 0, v_lakeEnv_8_);
lean_ctor_set(v___x_29_, 1, v___x_21_);
lean_ctor_set(v___x_29_, 2, v_dir_13_);
lean_ctor_set(v___x_29_, 3, v___x_22_);
lean_ctor_set(v___x_29_, 4, v_name_17_);
lean_ctor_set(v___x_29_, 5, v_relPkgDir_15_);
lean_ctor_set(v___x_29_, 6, v_pkgDir_14_);
lean_ctor_set(v___x_29_, 7, v_configFile_19_);
lean_ctor_set(v___x_29_, 8, v___x_23_);
lean_ctor_set(v___x_29_, 9, v___x_21_);
lean_ctor_set(v___x_29_, 10, v___y_25_);
lean_ctor_set(v___x_29_, 11, v___x_26_);
lean_ctor_set(v___x_29_, 12, v_lakeOpts_5_);
lean_ctor_set(v___x_29_, 13, v_leanOpts_6_);
lean_ctor_set(v___x_29_, 14, v_scope_18_);
lean_ctor_set(v___x_29_, 15, v_remoteUrl_16_);
lean_ctor_set_uint8(v___x_29_, sizeof(void*)*16, v_reconfigure_7_);
lean_ctor_set_uint8(v___x_29_, sizeof(void*)*16 + 1, v___x_27_);
lean_ctor_set_uint8(v___x_29_, sizeof(void*)*16 + 2, v___x_28_);
return v___x_29_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___boxed(lean_object* v_ws_32_, lean_object* v_dep_33_, lean_object* v_lakeOpts_34_, lean_object* v_leanOpts_35_, lean_object* v_reconfigure_36_){
_start:
{
uint8_t v_reconfigure_boxed_37_; lean_object* v_res_38_; 
v_reconfigure_boxed_37_ = lean_unbox(v_reconfigure_36_);
v_res_38_ = l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig(v_ws_32_, v_dep_33_, v_lakeOpts_34_, v_leanOpts_35_, v_reconfigure_boxed_37_);
lean_dec_ref(v_ws_32_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addFacetDecls_spec__0(lean_object* v_as_39_, size_t v_i_40_, size_t v_stop_41_, lean_object* v_b_42_){
_start:
{
uint8_t v___x_43_; 
v___x_43_ = lean_usize_dec_eq(v_i_40_, v_stop_41_);
if (v___x_43_ == 0)
{
lean_object* v___x_44_; lean_object* v_name_45_; lean_object* v_config_46_; lean_object* v_lakeEnv_47_; lean_object* v_lakeConfig_48_; lean_object* v_lakeCache_49_; lean_object* v_lakeArgs_x3f_50_; lean_object* v_packages_51_; lean_object* v_packageMap_52_; lean_object* v_facetConfigs_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_64_; 
v___x_44_ = lean_array_uget_borrowed(v_as_39_, v_i_40_);
v_name_45_ = lean_ctor_get(v___x_44_, 0);
v_config_46_ = lean_ctor_get(v___x_44_, 1);
v_lakeEnv_47_ = lean_ctor_get(v_b_42_, 0);
v_lakeConfig_48_ = lean_ctor_get(v_b_42_, 1);
v_lakeCache_49_ = lean_ctor_get(v_b_42_, 2);
v_lakeArgs_x3f_50_ = lean_ctor_get(v_b_42_, 3);
v_packages_51_ = lean_ctor_get(v_b_42_, 4);
v_packageMap_52_ = lean_ctor_get(v_b_42_, 5);
v_facetConfigs_53_ = lean_ctor_get(v_b_42_, 6);
v_isSharedCheck_64_ = !lean_is_exclusive(v_b_42_);
if (v_isSharedCheck_64_ == 0)
{
v___x_55_ = v_b_42_;
v_isShared_56_ = v_isSharedCheck_64_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_facetConfigs_53_);
lean_inc(v_packageMap_52_);
lean_inc(v_packages_51_);
lean_inc(v_lakeArgs_x3f_50_);
lean_inc(v_lakeCache_49_);
lean_inc(v_lakeConfig_48_);
lean_inc(v_lakeEnv_47_);
lean_dec(v_b_42_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_64_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
lean_object* v___x_57_; lean_object* v___x_59_; 
lean_inc(v_config_46_);
lean_inc(v_name_45_);
v___x_57_ = l_Lake_FacetConfigMap_insert(v_name_45_, v_config_46_, v_facetConfigs_53_);
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 6, v___x_57_);
v___x_59_ = v___x_55_;
goto v_reusejp_58_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v_lakeEnv_47_);
lean_ctor_set(v_reuseFailAlloc_63_, 1, v_lakeConfig_48_);
lean_ctor_set(v_reuseFailAlloc_63_, 2, v_lakeCache_49_);
lean_ctor_set(v_reuseFailAlloc_63_, 3, v_lakeArgs_x3f_50_);
lean_ctor_set(v_reuseFailAlloc_63_, 4, v_packages_51_);
lean_ctor_set(v_reuseFailAlloc_63_, 5, v_packageMap_52_);
lean_ctor_set(v_reuseFailAlloc_63_, 6, v___x_57_);
v___x_59_ = v_reuseFailAlloc_63_;
goto v_reusejp_58_;
}
v_reusejp_58_:
{
size_t v___x_60_; size_t v___x_61_; 
v___x_60_ = ((size_t)1ULL);
v___x_61_ = lean_usize_add(v_i_40_, v___x_60_);
v_i_40_ = v___x_61_;
v_b_42_ = v___x_59_;
goto _start;
}
}
}
else
{
return v_b_42_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addFacetDecls_spec__0___boxed(lean_object* v_as_65_, lean_object* v_i_66_, lean_object* v_stop_67_, lean_object* v_b_68_){
_start:
{
size_t v_i_boxed_69_; size_t v_stop_boxed_70_; lean_object* v_res_71_; 
v_i_boxed_69_ = lean_unbox_usize(v_i_66_);
lean_dec(v_i_66_);
v_stop_boxed_70_ = lean_unbox_usize(v_stop_67_);
lean_dec(v_stop_67_);
v_res_71_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addFacetDecls_spec__0(v_as_65_, v_i_boxed_69_, v_stop_boxed_70_, v_b_68_);
lean_dec_ref(v_as_65_);
return v_res_71_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_addFacetDecls(lean_object* v_decls_72_, lean_object* v_self_73_){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; uint8_t v___x_76_; 
v___x_74_ = lean_unsigned_to_nat(0u);
v___x_75_ = lean_array_get_size(v_decls_72_);
v___x_76_ = lean_nat_dec_lt(v___x_74_, v___x_75_);
if (v___x_76_ == 0)
{
return v_self_73_;
}
else
{
size_t v___x_77_; size_t v___x_78_; lean_object* v___x_79_; 
v___x_77_ = ((size_t)0ULL);
v___x_78_ = lean_usize_of_nat(v___x_75_);
v___x_79_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addFacetDecls_spec__0(v_decls_72_, v___x_77_, v___x_78_, v_self_73_);
return v___x_79_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_addFacetDecls___boxed(lean_object* v_decls_80_, lean_object* v_self_81_){
_start:
{
lean_object* v_res_82_; 
v_res_82_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addFacetDecls(v_decls_80_, v_self_81_);
lean_dec_ref(v_decls_80_);
return v_res_82_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0___redArg(lean_object* v_k_83_, lean_object* v_v_84_, lean_object* v_t_85_){
_start:
{
if (lean_obj_tag(v_t_85_) == 0)
{
lean_object* v_size_86_; lean_object* v_k_87_; lean_object* v_v_88_; lean_object* v_l_89_; lean_object* v_r_90_; lean_object* v___x_92_; uint8_t v_isShared_93_; uint8_t v_isSharedCheck_370_; 
v_size_86_ = lean_ctor_get(v_t_85_, 0);
v_k_87_ = lean_ctor_get(v_t_85_, 1);
v_v_88_ = lean_ctor_get(v_t_85_, 2);
v_l_89_ = lean_ctor_get(v_t_85_, 3);
v_r_90_ = lean_ctor_get(v_t_85_, 4);
v_isSharedCheck_370_ = !lean_is_exclusive(v_t_85_);
if (v_isSharedCheck_370_ == 0)
{
v___x_92_ = v_t_85_;
v_isShared_93_ = v_isSharedCheck_370_;
goto v_resetjp_91_;
}
else
{
lean_inc(v_r_90_);
lean_inc(v_l_89_);
lean_inc(v_v_88_);
lean_inc(v_k_87_);
lean_inc(v_size_86_);
lean_dec(v_t_85_);
v___x_92_ = lean_box(0);
v_isShared_93_ = v_isSharedCheck_370_;
goto v_resetjp_91_;
}
v_resetjp_91_:
{
uint8_t v___x_94_; 
v___x_94_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_83_, v_k_87_);
switch(v___x_94_)
{
case 0:
{
lean_object* v_impl_95_; lean_object* v___x_96_; 
lean_dec(v_size_86_);
v_impl_95_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0___redArg(v_k_83_, v_v_84_, v_l_89_);
v___x_96_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_90_) == 0)
{
lean_object* v_size_97_; lean_object* v_size_98_; lean_object* v_k_99_; lean_object* v_v_100_; lean_object* v_l_101_; lean_object* v_r_102_; lean_object* v___x_103_; lean_object* v___x_104_; uint8_t v___x_105_; 
v_size_97_ = lean_ctor_get(v_r_90_, 0);
v_size_98_ = lean_ctor_get(v_impl_95_, 0);
v_k_99_ = lean_ctor_get(v_impl_95_, 1);
v_v_100_ = lean_ctor_get(v_impl_95_, 2);
v_l_101_ = lean_ctor_get(v_impl_95_, 3);
v_r_102_ = lean_ctor_get(v_impl_95_, 4);
lean_inc(v_r_102_);
v___x_103_ = lean_unsigned_to_nat(3u);
v___x_104_ = lean_nat_mul(v___x_103_, v_size_97_);
v___x_105_ = lean_nat_dec_lt(v___x_104_, v_size_98_);
lean_dec(v___x_104_);
if (v___x_105_ == 0)
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_109_; 
lean_dec(v_r_102_);
v___x_106_ = lean_nat_add(v___x_96_, v_size_98_);
v___x_107_ = lean_nat_add(v___x_106_, v_size_97_);
lean_dec(v___x_106_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 3, v_impl_95_);
lean_ctor_set(v___x_92_, 0, v___x_107_);
v___x_109_ = v___x_92_;
goto v_reusejp_108_;
}
else
{
lean_object* v_reuseFailAlloc_110_; 
v_reuseFailAlloc_110_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_110_, 0, v___x_107_);
lean_ctor_set(v_reuseFailAlloc_110_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_110_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_110_, 3, v_impl_95_);
lean_ctor_set(v_reuseFailAlloc_110_, 4, v_r_90_);
v___x_109_ = v_reuseFailAlloc_110_;
goto v_reusejp_108_;
}
v_reusejp_108_:
{
return v___x_109_;
}
}
else
{
lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_176_; 
lean_inc(v_l_101_);
lean_inc(v_v_100_);
lean_inc(v_k_99_);
lean_inc(v_size_98_);
v_isSharedCheck_176_ = !lean_is_exclusive(v_impl_95_);
if (v_isSharedCheck_176_ == 0)
{
lean_object* v_unused_177_; lean_object* v_unused_178_; lean_object* v_unused_179_; lean_object* v_unused_180_; lean_object* v_unused_181_; 
v_unused_177_ = lean_ctor_get(v_impl_95_, 4);
lean_dec(v_unused_177_);
v_unused_178_ = lean_ctor_get(v_impl_95_, 3);
lean_dec(v_unused_178_);
v_unused_179_ = lean_ctor_get(v_impl_95_, 2);
lean_dec(v_unused_179_);
v_unused_180_ = lean_ctor_get(v_impl_95_, 1);
lean_dec(v_unused_180_);
v_unused_181_ = lean_ctor_get(v_impl_95_, 0);
lean_dec(v_unused_181_);
v___x_112_ = v_impl_95_;
v_isShared_113_ = v_isSharedCheck_176_;
goto v_resetjp_111_;
}
else
{
lean_dec(v_impl_95_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_176_;
goto v_resetjp_111_;
}
v_resetjp_111_:
{
lean_object* v_size_114_; lean_object* v_size_115_; lean_object* v_k_116_; lean_object* v_v_117_; lean_object* v_l_118_; lean_object* v_r_119_; lean_object* v___x_120_; lean_object* v___x_121_; uint8_t v___x_122_; 
v_size_114_ = lean_ctor_get(v_l_101_, 0);
v_size_115_ = lean_ctor_get(v_r_102_, 0);
v_k_116_ = lean_ctor_get(v_r_102_, 1);
v_v_117_ = lean_ctor_get(v_r_102_, 2);
v_l_118_ = lean_ctor_get(v_r_102_, 3);
v_r_119_ = lean_ctor_get(v_r_102_, 4);
v___x_120_ = lean_unsigned_to_nat(2u);
v___x_121_ = lean_nat_mul(v___x_120_, v_size_114_);
v___x_122_ = lean_nat_dec_lt(v_size_115_, v___x_121_);
lean_dec(v___x_121_);
if (v___x_122_ == 0)
{
lean_object* v___x_124_; uint8_t v_isShared_125_; uint8_t v_isSharedCheck_151_; 
lean_inc(v_r_119_);
lean_inc(v_l_118_);
lean_inc(v_v_117_);
lean_inc(v_k_116_);
v_isSharedCheck_151_ = !lean_is_exclusive(v_r_102_);
if (v_isSharedCheck_151_ == 0)
{
lean_object* v_unused_152_; lean_object* v_unused_153_; lean_object* v_unused_154_; lean_object* v_unused_155_; lean_object* v_unused_156_; 
v_unused_152_ = lean_ctor_get(v_r_102_, 4);
lean_dec(v_unused_152_);
v_unused_153_ = lean_ctor_get(v_r_102_, 3);
lean_dec(v_unused_153_);
v_unused_154_ = lean_ctor_get(v_r_102_, 2);
lean_dec(v_unused_154_);
v_unused_155_ = lean_ctor_get(v_r_102_, 1);
lean_dec(v_unused_155_);
v_unused_156_ = lean_ctor_get(v_r_102_, 0);
lean_dec(v_unused_156_);
v___x_124_ = v_r_102_;
v_isShared_125_ = v_isSharedCheck_151_;
goto v_resetjp_123_;
}
else
{
lean_dec(v_r_102_);
v___x_124_ = lean_box(0);
v_isShared_125_ = v_isSharedCheck_151_;
goto v_resetjp_123_;
}
v_resetjp_123_:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___y_129_; lean_object* v___y_130_; lean_object* v___y_131_; lean_object* v___x_139_; lean_object* v___y_141_; 
v___x_126_ = lean_nat_add(v___x_96_, v_size_98_);
lean_dec(v_size_98_);
v___x_127_ = lean_nat_add(v___x_126_, v_size_97_);
lean_dec(v___x_126_);
v___x_139_ = lean_nat_add(v___x_96_, v_size_114_);
if (lean_obj_tag(v_l_118_) == 0)
{
lean_object* v_size_149_; 
v_size_149_ = lean_ctor_get(v_l_118_, 0);
lean_inc(v_size_149_);
v___y_141_ = v_size_149_;
goto v___jp_140_;
}
else
{
lean_object* v___x_150_; 
v___x_150_ = lean_unsigned_to_nat(0u);
v___y_141_ = v___x_150_;
goto v___jp_140_;
}
v___jp_128_:
{
lean_object* v___x_132_; lean_object* v___x_134_; 
v___x_132_ = lean_nat_add(v___y_130_, v___y_131_);
lean_dec(v___y_131_);
lean_dec(v___y_130_);
if (v_isShared_125_ == 0)
{
lean_ctor_set(v___x_124_, 4, v_r_90_);
lean_ctor_set(v___x_124_, 3, v_r_119_);
lean_ctor_set(v___x_124_, 2, v_v_88_);
lean_ctor_set(v___x_124_, 1, v_k_87_);
lean_ctor_set(v___x_124_, 0, v___x_132_);
v___x_134_ = v___x_124_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_138_; 
v_reuseFailAlloc_138_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_138_, 0, v___x_132_);
lean_ctor_set(v_reuseFailAlloc_138_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_138_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_138_, 3, v_r_119_);
lean_ctor_set(v_reuseFailAlloc_138_, 4, v_r_90_);
v___x_134_ = v_reuseFailAlloc_138_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
lean_object* v___x_136_; 
if (v_isShared_113_ == 0)
{
lean_ctor_set(v___x_112_, 4, v___x_134_);
lean_ctor_set(v___x_112_, 3, v___y_129_);
lean_ctor_set(v___x_112_, 2, v_v_117_);
lean_ctor_set(v___x_112_, 1, v_k_116_);
lean_ctor_set(v___x_112_, 0, v___x_127_);
v___x_136_ = v___x_112_;
goto v_reusejp_135_;
}
else
{
lean_object* v_reuseFailAlloc_137_; 
v_reuseFailAlloc_137_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_137_, 0, v___x_127_);
lean_ctor_set(v_reuseFailAlloc_137_, 1, v_k_116_);
lean_ctor_set(v_reuseFailAlloc_137_, 2, v_v_117_);
lean_ctor_set(v_reuseFailAlloc_137_, 3, v___y_129_);
lean_ctor_set(v_reuseFailAlloc_137_, 4, v___x_134_);
v___x_136_ = v_reuseFailAlloc_137_;
goto v_reusejp_135_;
}
v_reusejp_135_:
{
return v___x_136_;
}
}
}
v___jp_140_:
{
lean_object* v___x_142_; lean_object* v___x_144_; 
v___x_142_ = lean_nat_add(v___x_139_, v___y_141_);
lean_dec(v___y_141_);
lean_dec(v___x_139_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v_l_118_);
lean_ctor_set(v___x_92_, 3, v_l_101_);
lean_ctor_set(v___x_92_, 2, v_v_100_);
lean_ctor_set(v___x_92_, 1, v_k_99_);
lean_ctor_set(v___x_92_, 0, v___x_142_);
v___x_144_ = v___x_92_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v___x_142_);
lean_ctor_set(v_reuseFailAlloc_148_, 1, v_k_99_);
lean_ctor_set(v_reuseFailAlloc_148_, 2, v_v_100_);
lean_ctor_set(v_reuseFailAlloc_148_, 3, v_l_101_);
lean_ctor_set(v_reuseFailAlloc_148_, 4, v_l_118_);
v___x_144_ = v_reuseFailAlloc_148_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
lean_object* v___x_145_; 
v___x_145_ = lean_nat_add(v___x_96_, v_size_97_);
if (lean_obj_tag(v_r_119_) == 0)
{
lean_object* v_size_146_; 
v_size_146_ = lean_ctor_get(v_r_119_, 0);
lean_inc(v_size_146_);
v___y_129_ = v___x_144_;
v___y_130_ = v___x_145_;
v___y_131_ = v_size_146_;
goto v___jp_128_;
}
else
{
lean_object* v___x_147_; 
v___x_147_ = lean_unsigned_to_nat(0u);
v___y_129_ = v___x_144_;
v___y_130_ = v___x_145_;
v___y_131_ = v___x_147_;
goto v___jp_128_;
}
}
}
}
}
else
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_162_; 
lean_del_object(v___x_92_);
v___x_157_ = lean_nat_add(v___x_96_, v_size_98_);
lean_dec(v_size_98_);
v___x_158_ = lean_nat_add(v___x_157_, v_size_97_);
lean_dec(v___x_157_);
v___x_159_ = lean_nat_add(v___x_96_, v_size_97_);
v___x_160_ = lean_nat_add(v___x_159_, v_size_115_);
lean_dec(v___x_159_);
lean_inc_ref(v_r_90_);
if (v_isShared_113_ == 0)
{
lean_ctor_set(v___x_112_, 4, v_r_90_);
lean_ctor_set(v___x_112_, 3, v_r_102_);
lean_ctor_set(v___x_112_, 2, v_v_88_);
lean_ctor_set(v___x_112_, 1, v_k_87_);
lean_ctor_set(v___x_112_, 0, v___x_160_);
v___x_162_ = v___x_112_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v___x_160_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_175_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_175_, 3, v_r_102_);
lean_ctor_set(v_reuseFailAlloc_175_, 4, v_r_90_);
v___x_162_ = v_reuseFailAlloc_175_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
lean_object* v___x_164_; uint8_t v_isShared_165_; uint8_t v_isSharedCheck_169_; 
v_isSharedCheck_169_ = !lean_is_exclusive(v_r_90_);
if (v_isSharedCheck_169_ == 0)
{
lean_object* v_unused_170_; lean_object* v_unused_171_; lean_object* v_unused_172_; lean_object* v_unused_173_; lean_object* v_unused_174_; 
v_unused_170_ = lean_ctor_get(v_r_90_, 4);
lean_dec(v_unused_170_);
v_unused_171_ = lean_ctor_get(v_r_90_, 3);
lean_dec(v_unused_171_);
v_unused_172_ = lean_ctor_get(v_r_90_, 2);
lean_dec(v_unused_172_);
v_unused_173_ = lean_ctor_get(v_r_90_, 1);
lean_dec(v_unused_173_);
v_unused_174_ = lean_ctor_get(v_r_90_, 0);
lean_dec(v_unused_174_);
v___x_164_ = v_r_90_;
v_isShared_165_ = v_isSharedCheck_169_;
goto v_resetjp_163_;
}
else
{
lean_dec(v_r_90_);
v___x_164_ = lean_box(0);
v_isShared_165_ = v_isSharedCheck_169_;
goto v_resetjp_163_;
}
v_resetjp_163_:
{
lean_object* v___x_167_; 
if (v_isShared_165_ == 0)
{
lean_ctor_set(v___x_164_, 4, v___x_162_);
lean_ctor_set(v___x_164_, 3, v_l_101_);
lean_ctor_set(v___x_164_, 2, v_v_100_);
lean_ctor_set(v___x_164_, 1, v_k_99_);
lean_ctor_set(v___x_164_, 0, v___x_158_);
v___x_167_ = v___x_164_;
goto v_reusejp_166_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v___x_158_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v_k_99_);
lean_ctor_set(v_reuseFailAlloc_168_, 2, v_v_100_);
lean_ctor_set(v_reuseFailAlloc_168_, 3, v_l_101_);
lean_ctor_set(v_reuseFailAlloc_168_, 4, v___x_162_);
v___x_167_ = v_reuseFailAlloc_168_;
goto v_reusejp_166_;
}
v_reusejp_166_:
{
return v___x_167_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_182_; 
v_l_182_ = lean_ctor_get(v_impl_95_, 3);
if (lean_obj_tag(v_l_182_) == 0)
{
lean_object* v_r_183_; lean_object* v_k_184_; lean_object* v_v_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_196_; 
lean_inc_ref(v_l_182_);
v_r_183_ = lean_ctor_get(v_impl_95_, 4);
v_k_184_ = lean_ctor_get(v_impl_95_, 1);
v_v_185_ = lean_ctor_get(v_impl_95_, 2);
v_isSharedCheck_196_ = !lean_is_exclusive(v_impl_95_);
if (v_isSharedCheck_196_ == 0)
{
lean_object* v_unused_197_; lean_object* v_unused_198_; 
v_unused_197_ = lean_ctor_get(v_impl_95_, 3);
lean_dec(v_unused_197_);
v_unused_198_ = lean_ctor_get(v_impl_95_, 0);
lean_dec(v_unused_198_);
v___x_187_ = v_impl_95_;
v_isShared_188_ = v_isSharedCheck_196_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_r_183_);
lean_inc(v_v_185_);
lean_inc(v_k_184_);
lean_dec(v_impl_95_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_196_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_189_; lean_object* v___x_191_; 
v___x_189_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_183_);
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 3, v_r_183_);
lean_ctor_set(v___x_187_, 2, v_v_88_);
lean_ctor_set(v___x_187_, 1, v_k_87_);
lean_ctor_set(v___x_187_, 0, v___x_96_);
v___x_191_ = v___x_187_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v___x_96_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_195_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_195_, 3, v_r_183_);
lean_ctor_set(v_reuseFailAlloc_195_, 4, v_r_183_);
v___x_191_ = v_reuseFailAlloc_195_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
lean_object* v___x_193_; 
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v___x_191_);
lean_ctor_set(v___x_92_, 3, v_l_182_);
lean_ctor_set(v___x_92_, 2, v_v_185_);
lean_ctor_set(v___x_92_, 1, v_k_184_);
lean_ctor_set(v___x_92_, 0, v___x_189_);
v___x_193_ = v___x_92_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v___x_189_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v_k_184_);
lean_ctor_set(v_reuseFailAlloc_194_, 2, v_v_185_);
lean_ctor_set(v_reuseFailAlloc_194_, 3, v_l_182_);
lean_ctor_set(v_reuseFailAlloc_194_, 4, v___x_191_);
v___x_193_ = v_reuseFailAlloc_194_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
return v___x_193_;
}
}
}
}
else
{
lean_object* v_r_199_; 
v_r_199_ = lean_ctor_get(v_impl_95_, 4);
lean_inc(v_r_199_);
if (lean_obj_tag(v_r_199_) == 0)
{
lean_object* v_k_200_; lean_object* v_v_201_; lean_object* v___x_203_; uint8_t v_isShared_204_; uint8_t v_isSharedCheck_224_; 
lean_inc(v_l_182_);
v_k_200_ = lean_ctor_get(v_impl_95_, 1);
v_v_201_ = lean_ctor_get(v_impl_95_, 2);
v_isSharedCheck_224_ = !lean_is_exclusive(v_impl_95_);
if (v_isSharedCheck_224_ == 0)
{
lean_object* v_unused_225_; lean_object* v_unused_226_; lean_object* v_unused_227_; 
v_unused_225_ = lean_ctor_get(v_impl_95_, 4);
lean_dec(v_unused_225_);
v_unused_226_ = lean_ctor_get(v_impl_95_, 3);
lean_dec(v_unused_226_);
v_unused_227_ = lean_ctor_get(v_impl_95_, 0);
lean_dec(v_unused_227_);
v___x_203_ = v_impl_95_;
v_isShared_204_ = v_isSharedCheck_224_;
goto v_resetjp_202_;
}
else
{
lean_inc(v_v_201_);
lean_inc(v_k_200_);
lean_dec(v_impl_95_);
v___x_203_ = lean_box(0);
v_isShared_204_ = v_isSharedCheck_224_;
goto v_resetjp_202_;
}
v_resetjp_202_:
{
lean_object* v_k_205_; lean_object* v_v_206_; lean_object* v___x_208_; uint8_t v_isShared_209_; uint8_t v_isSharedCheck_220_; 
v_k_205_ = lean_ctor_get(v_r_199_, 1);
v_v_206_ = lean_ctor_get(v_r_199_, 2);
v_isSharedCheck_220_ = !lean_is_exclusive(v_r_199_);
if (v_isSharedCheck_220_ == 0)
{
lean_object* v_unused_221_; lean_object* v_unused_222_; lean_object* v_unused_223_; 
v_unused_221_ = lean_ctor_get(v_r_199_, 4);
lean_dec(v_unused_221_);
v_unused_222_ = lean_ctor_get(v_r_199_, 3);
lean_dec(v_unused_222_);
v_unused_223_ = lean_ctor_get(v_r_199_, 0);
lean_dec(v_unused_223_);
v___x_208_ = v_r_199_;
v_isShared_209_ = v_isSharedCheck_220_;
goto v_resetjp_207_;
}
else
{
lean_inc(v_v_206_);
lean_inc(v_k_205_);
lean_dec(v_r_199_);
v___x_208_ = lean_box(0);
v_isShared_209_ = v_isSharedCheck_220_;
goto v_resetjp_207_;
}
v_resetjp_207_:
{
lean_object* v___x_210_; lean_object* v___x_212_; 
v___x_210_ = lean_unsigned_to_nat(3u);
if (v_isShared_209_ == 0)
{
lean_ctor_set(v___x_208_, 4, v_l_182_);
lean_ctor_set(v___x_208_, 3, v_l_182_);
lean_ctor_set(v___x_208_, 2, v_v_201_);
lean_ctor_set(v___x_208_, 1, v_k_200_);
lean_ctor_set(v___x_208_, 0, v___x_96_);
v___x_212_ = v___x_208_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v___x_96_);
lean_ctor_set(v_reuseFailAlloc_219_, 1, v_k_200_);
lean_ctor_set(v_reuseFailAlloc_219_, 2, v_v_201_);
lean_ctor_set(v_reuseFailAlloc_219_, 3, v_l_182_);
lean_ctor_set(v_reuseFailAlloc_219_, 4, v_l_182_);
v___x_212_ = v_reuseFailAlloc_219_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
lean_object* v___x_214_; 
if (v_isShared_204_ == 0)
{
lean_ctor_set(v___x_203_, 4, v_l_182_);
lean_ctor_set(v___x_203_, 2, v_v_88_);
lean_ctor_set(v___x_203_, 1, v_k_87_);
lean_ctor_set(v___x_203_, 0, v___x_96_);
v___x_214_ = v___x_203_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_218_; 
v_reuseFailAlloc_218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_218_, 0, v___x_96_);
lean_ctor_set(v_reuseFailAlloc_218_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_218_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_218_, 3, v_l_182_);
lean_ctor_set(v_reuseFailAlloc_218_, 4, v_l_182_);
v___x_214_ = v_reuseFailAlloc_218_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
lean_object* v___x_216_; 
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v___x_214_);
lean_ctor_set(v___x_92_, 3, v___x_212_);
lean_ctor_set(v___x_92_, 2, v_v_206_);
lean_ctor_set(v___x_92_, 1, v_k_205_);
lean_ctor_set(v___x_92_, 0, v___x_210_);
v___x_216_ = v___x_92_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v___x_210_);
lean_ctor_set(v_reuseFailAlloc_217_, 1, v_k_205_);
lean_ctor_set(v_reuseFailAlloc_217_, 2, v_v_206_);
lean_ctor_set(v_reuseFailAlloc_217_, 3, v___x_212_);
lean_ctor_set(v_reuseFailAlloc_217_, 4, v___x_214_);
v___x_216_ = v_reuseFailAlloc_217_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
return v___x_216_;
}
}
}
}
}
}
else
{
lean_object* v___x_228_; lean_object* v___x_230_; 
v___x_228_ = lean_unsigned_to_nat(2u);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v_r_199_);
lean_ctor_set(v___x_92_, 3, v_impl_95_);
lean_ctor_set(v___x_92_, 0, v___x_228_);
v___x_230_ = v___x_92_;
goto v_reusejp_229_;
}
else
{
lean_object* v_reuseFailAlloc_231_; 
v_reuseFailAlloc_231_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_231_, 0, v___x_228_);
lean_ctor_set(v_reuseFailAlloc_231_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_231_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_231_, 3, v_impl_95_);
lean_ctor_set(v_reuseFailAlloc_231_, 4, v_r_199_);
v___x_230_ = v_reuseFailAlloc_231_;
goto v_reusejp_229_;
}
v_reusejp_229_:
{
return v___x_230_;
}
}
}
}
}
case 1:
{
lean_object* v___x_233_; 
lean_dec(v_v_88_);
lean_dec(v_k_87_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 2, v_v_84_);
lean_ctor_set(v___x_92_, 1, v_k_83_);
v___x_233_ = v___x_92_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v_size_86_);
lean_ctor_set(v_reuseFailAlloc_234_, 1, v_k_83_);
lean_ctor_set(v_reuseFailAlloc_234_, 2, v_v_84_);
lean_ctor_set(v_reuseFailAlloc_234_, 3, v_l_89_);
lean_ctor_set(v_reuseFailAlloc_234_, 4, v_r_90_);
v___x_233_ = v_reuseFailAlloc_234_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
return v___x_233_;
}
}
default: 
{
lean_object* v_impl_235_; lean_object* v___x_236_; 
lean_dec(v_size_86_);
v_impl_235_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0___redArg(v_k_83_, v_v_84_, v_r_90_);
v___x_236_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_89_) == 0)
{
lean_object* v_size_237_; lean_object* v_size_238_; lean_object* v_k_239_; lean_object* v_v_240_; lean_object* v_l_241_; lean_object* v_r_242_; lean_object* v___x_243_; lean_object* v___x_244_; uint8_t v___x_245_; 
v_size_237_ = lean_ctor_get(v_l_89_, 0);
v_size_238_ = lean_ctor_get(v_impl_235_, 0);
v_k_239_ = lean_ctor_get(v_impl_235_, 1);
v_v_240_ = lean_ctor_get(v_impl_235_, 2);
v_l_241_ = lean_ctor_get(v_impl_235_, 3);
lean_inc(v_l_241_);
v_r_242_ = lean_ctor_get(v_impl_235_, 4);
v___x_243_ = lean_unsigned_to_nat(3u);
v___x_244_ = lean_nat_mul(v___x_243_, v_size_237_);
v___x_245_ = lean_nat_dec_lt(v___x_244_, v_size_238_);
lean_dec(v___x_244_);
if (v___x_245_ == 0)
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_249_; 
lean_dec(v_l_241_);
v___x_246_ = lean_nat_add(v___x_236_, v_size_237_);
v___x_247_ = lean_nat_add(v___x_246_, v_size_238_);
lean_dec(v___x_246_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v_impl_235_);
lean_ctor_set(v___x_92_, 0, v___x_247_);
v___x_249_ = v___x_92_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v___x_247_);
lean_ctor_set(v_reuseFailAlloc_250_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_250_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_250_, 3, v_l_89_);
lean_ctor_set(v_reuseFailAlloc_250_, 4, v_impl_235_);
v___x_249_ = v_reuseFailAlloc_250_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
return v___x_249_;
}
}
else
{
lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_314_; 
lean_inc(v_r_242_);
lean_inc(v_v_240_);
lean_inc(v_k_239_);
lean_inc(v_size_238_);
v_isSharedCheck_314_ = !lean_is_exclusive(v_impl_235_);
if (v_isSharedCheck_314_ == 0)
{
lean_object* v_unused_315_; lean_object* v_unused_316_; lean_object* v_unused_317_; lean_object* v_unused_318_; lean_object* v_unused_319_; 
v_unused_315_ = lean_ctor_get(v_impl_235_, 4);
lean_dec(v_unused_315_);
v_unused_316_ = lean_ctor_get(v_impl_235_, 3);
lean_dec(v_unused_316_);
v_unused_317_ = lean_ctor_get(v_impl_235_, 2);
lean_dec(v_unused_317_);
v_unused_318_ = lean_ctor_get(v_impl_235_, 1);
lean_dec(v_unused_318_);
v_unused_319_ = lean_ctor_get(v_impl_235_, 0);
lean_dec(v_unused_319_);
v___x_252_ = v_impl_235_;
v_isShared_253_ = v_isSharedCheck_314_;
goto v_resetjp_251_;
}
else
{
lean_dec(v_impl_235_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_314_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v_size_254_; lean_object* v_k_255_; lean_object* v_v_256_; lean_object* v_l_257_; lean_object* v_r_258_; lean_object* v_size_259_; lean_object* v___x_260_; lean_object* v___x_261_; uint8_t v___x_262_; 
v_size_254_ = lean_ctor_get(v_l_241_, 0);
v_k_255_ = lean_ctor_get(v_l_241_, 1);
v_v_256_ = lean_ctor_get(v_l_241_, 2);
v_l_257_ = lean_ctor_get(v_l_241_, 3);
v_r_258_ = lean_ctor_get(v_l_241_, 4);
v_size_259_ = lean_ctor_get(v_r_242_, 0);
v___x_260_ = lean_unsigned_to_nat(2u);
v___x_261_ = lean_nat_mul(v___x_260_, v_size_259_);
v___x_262_ = lean_nat_dec_lt(v_size_254_, v___x_261_);
lean_dec(v___x_261_);
if (v___x_262_ == 0)
{
lean_object* v___x_264_; uint8_t v_isShared_265_; uint8_t v_isSharedCheck_290_; 
lean_inc(v_r_258_);
lean_inc(v_l_257_);
lean_inc(v_v_256_);
lean_inc(v_k_255_);
v_isSharedCheck_290_ = !lean_is_exclusive(v_l_241_);
if (v_isSharedCheck_290_ == 0)
{
lean_object* v_unused_291_; lean_object* v_unused_292_; lean_object* v_unused_293_; lean_object* v_unused_294_; lean_object* v_unused_295_; 
v_unused_291_ = lean_ctor_get(v_l_241_, 4);
lean_dec(v_unused_291_);
v_unused_292_ = lean_ctor_get(v_l_241_, 3);
lean_dec(v_unused_292_);
v_unused_293_ = lean_ctor_get(v_l_241_, 2);
lean_dec(v_unused_293_);
v_unused_294_ = lean_ctor_get(v_l_241_, 1);
lean_dec(v_unused_294_);
v_unused_295_ = lean_ctor_get(v_l_241_, 0);
lean_dec(v_unused_295_);
v___x_264_ = v_l_241_;
v_isShared_265_ = v_isSharedCheck_290_;
goto v_resetjp_263_;
}
else
{
lean_dec(v_l_241_);
v___x_264_ = lean_box(0);
v_isShared_265_ = v_isSharedCheck_290_;
goto v_resetjp_263_;
}
v_resetjp_263_:
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___y_269_; lean_object* v___y_270_; lean_object* v___y_271_; lean_object* v___y_280_; 
v___x_266_ = lean_nat_add(v___x_236_, v_size_237_);
v___x_267_ = lean_nat_add(v___x_266_, v_size_238_);
lean_dec(v_size_238_);
if (lean_obj_tag(v_l_257_) == 0)
{
lean_object* v_size_288_; 
v_size_288_ = lean_ctor_get(v_l_257_, 0);
lean_inc(v_size_288_);
v___y_280_ = v_size_288_;
goto v___jp_279_;
}
else
{
lean_object* v___x_289_; 
v___x_289_ = lean_unsigned_to_nat(0u);
v___y_280_ = v___x_289_;
goto v___jp_279_;
}
v___jp_268_:
{
lean_object* v___x_272_; lean_object* v___x_274_; 
v___x_272_ = lean_nat_add(v___y_270_, v___y_271_);
lean_dec(v___y_271_);
lean_dec(v___y_270_);
if (v_isShared_265_ == 0)
{
lean_ctor_set(v___x_264_, 4, v_r_242_);
lean_ctor_set(v___x_264_, 3, v_r_258_);
lean_ctor_set(v___x_264_, 2, v_v_240_);
lean_ctor_set(v___x_264_, 1, v_k_239_);
lean_ctor_set(v___x_264_, 0, v___x_272_);
v___x_274_ = v___x_264_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v___x_272_);
lean_ctor_set(v_reuseFailAlloc_278_, 1, v_k_239_);
lean_ctor_set(v_reuseFailAlloc_278_, 2, v_v_240_);
lean_ctor_set(v_reuseFailAlloc_278_, 3, v_r_258_);
lean_ctor_set(v_reuseFailAlloc_278_, 4, v_r_242_);
v___x_274_ = v_reuseFailAlloc_278_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
lean_object* v___x_276_; 
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 4, v___x_274_);
lean_ctor_set(v___x_252_, 3, v___y_269_);
lean_ctor_set(v___x_252_, 2, v_v_256_);
lean_ctor_set(v___x_252_, 1, v_k_255_);
lean_ctor_set(v___x_252_, 0, v___x_267_);
v___x_276_ = v___x_252_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v___x_267_);
lean_ctor_set(v_reuseFailAlloc_277_, 1, v_k_255_);
lean_ctor_set(v_reuseFailAlloc_277_, 2, v_v_256_);
lean_ctor_set(v_reuseFailAlloc_277_, 3, v___y_269_);
lean_ctor_set(v_reuseFailAlloc_277_, 4, v___x_274_);
v___x_276_ = v_reuseFailAlloc_277_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
return v___x_276_;
}
}
}
v___jp_279_:
{
lean_object* v___x_281_; lean_object* v___x_283_; 
v___x_281_ = lean_nat_add(v___x_266_, v___y_280_);
lean_dec(v___y_280_);
lean_dec(v___x_266_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v_l_257_);
lean_ctor_set(v___x_92_, 0, v___x_281_);
v___x_283_ = v___x_92_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v___x_281_);
lean_ctor_set(v_reuseFailAlloc_287_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_287_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_287_, 3, v_l_89_);
lean_ctor_set(v_reuseFailAlloc_287_, 4, v_l_257_);
v___x_283_ = v_reuseFailAlloc_287_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
lean_object* v___x_284_; 
v___x_284_ = lean_nat_add(v___x_236_, v_size_259_);
if (lean_obj_tag(v_r_258_) == 0)
{
lean_object* v_size_285_; 
v_size_285_ = lean_ctor_get(v_r_258_, 0);
lean_inc(v_size_285_);
v___y_269_ = v___x_283_;
v___y_270_ = v___x_284_;
v___y_271_ = v_size_285_;
goto v___jp_268_;
}
else
{
lean_object* v___x_286_; 
v___x_286_ = lean_unsigned_to_nat(0u);
v___y_269_ = v___x_283_;
v___y_270_ = v___x_284_;
v___y_271_ = v___x_286_;
goto v___jp_268_;
}
}
}
}
}
else
{
lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_300_; 
lean_del_object(v___x_92_);
v___x_296_ = lean_nat_add(v___x_236_, v_size_237_);
v___x_297_ = lean_nat_add(v___x_296_, v_size_238_);
lean_dec(v_size_238_);
v___x_298_ = lean_nat_add(v___x_296_, v_size_254_);
lean_dec(v___x_296_);
lean_inc_ref(v_l_89_);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 4, v_l_241_);
lean_ctor_set(v___x_252_, 3, v_l_89_);
lean_ctor_set(v___x_252_, 2, v_v_88_);
lean_ctor_set(v___x_252_, 1, v_k_87_);
lean_ctor_set(v___x_252_, 0, v___x_298_);
v___x_300_ = v___x_252_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v___x_298_);
lean_ctor_set(v_reuseFailAlloc_313_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_313_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_313_, 3, v_l_89_);
lean_ctor_set(v_reuseFailAlloc_313_, 4, v_l_241_);
v___x_300_ = v_reuseFailAlloc_313_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_307_; 
v_isSharedCheck_307_ = !lean_is_exclusive(v_l_89_);
if (v_isSharedCheck_307_ == 0)
{
lean_object* v_unused_308_; lean_object* v_unused_309_; lean_object* v_unused_310_; lean_object* v_unused_311_; lean_object* v_unused_312_; 
v_unused_308_ = lean_ctor_get(v_l_89_, 4);
lean_dec(v_unused_308_);
v_unused_309_ = lean_ctor_get(v_l_89_, 3);
lean_dec(v_unused_309_);
v_unused_310_ = lean_ctor_get(v_l_89_, 2);
lean_dec(v_unused_310_);
v_unused_311_ = lean_ctor_get(v_l_89_, 1);
lean_dec(v_unused_311_);
v_unused_312_ = lean_ctor_get(v_l_89_, 0);
lean_dec(v_unused_312_);
v___x_302_ = v_l_89_;
v_isShared_303_ = v_isSharedCheck_307_;
goto v_resetjp_301_;
}
else
{
lean_dec(v_l_89_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_307_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
lean_object* v___x_305_; 
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 4, v_r_242_);
lean_ctor_set(v___x_302_, 3, v___x_300_);
lean_ctor_set(v___x_302_, 2, v_v_240_);
lean_ctor_set(v___x_302_, 1, v_k_239_);
lean_ctor_set(v___x_302_, 0, v___x_297_);
v___x_305_ = v___x_302_;
goto v_reusejp_304_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v___x_297_);
lean_ctor_set(v_reuseFailAlloc_306_, 1, v_k_239_);
lean_ctor_set(v_reuseFailAlloc_306_, 2, v_v_240_);
lean_ctor_set(v_reuseFailAlloc_306_, 3, v___x_300_);
lean_ctor_set(v_reuseFailAlloc_306_, 4, v_r_242_);
v___x_305_ = v_reuseFailAlloc_306_;
goto v_reusejp_304_;
}
v_reusejp_304_:
{
return v___x_305_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_320_; 
v_l_320_ = lean_ctor_get(v_impl_235_, 3);
lean_inc(v_l_320_);
if (lean_obj_tag(v_l_320_) == 0)
{
lean_object* v_r_321_; lean_object* v_k_322_; lean_object* v_v_323_; lean_object* v___x_325_; uint8_t v_isShared_326_; uint8_t v_isSharedCheck_346_; 
v_r_321_ = lean_ctor_get(v_impl_235_, 4);
v_k_322_ = lean_ctor_get(v_impl_235_, 1);
v_v_323_ = lean_ctor_get(v_impl_235_, 2);
v_isSharedCheck_346_ = !lean_is_exclusive(v_impl_235_);
if (v_isSharedCheck_346_ == 0)
{
lean_object* v_unused_347_; lean_object* v_unused_348_; 
v_unused_347_ = lean_ctor_get(v_impl_235_, 3);
lean_dec(v_unused_347_);
v_unused_348_ = lean_ctor_get(v_impl_235_, 0);
lean_dec(v_unused_348_);
v___x_325_ = v_impl_235_;
v_isShared_326_ = v_isSharedCheck_346_;
goto v_resetjp_324_;
}
else
{
lean_inc(v_r_321_);
lean_inc(v_v_323_);
lean_inc(v_k_322_);
lean_dec(v_impl_235_);
v___x_325_ = lean_box(0);
v_isShared_326_ = v_isSharedCheck_346_;
goto v_resetjp_324_;
}
v_resetjp_324_:
{
lean_object* v_k_327_; lean_object* v_v_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_342_; 
v_k_327_ = lean_ctor_get(v_l_320_, 1);
v_v_328_ = lean_ctor_get(v_l_320_, 2);
v_isSharedCheck_342_ = !lean_is_exclusive(v_l_320_);
if (v_isSharedCheck_342_ == 0)
{
lean_object* v_unused_343_; lean_object* v_unused_344_; lean_object* v_unused_345_; 
v_unused_343_ = lean_ctor_get(v_l_320_, 4);
lean_dec(v_unused_343_);
v_unused_344_ = lean_ctor_get(v_l_320_, 3);
lean_dec(v_unused_344_);
v_unused_345_ = lean_ctor_get(v_l_320_, 0);
lean_dec(v_unused_345_);
v___x_330_ = v_l_320_;
v_isShared_331_ = v_isSharedCheck_342_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_v_328_);
lean_inc(v_k_327_);
lean_dec(v_l_320_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_342_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_332_; lean_object* v___x_334_; 
v___x_332_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_321_, 2);
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 4, v_r_321_);
lean_ctor_set(v___x_330_, 3, v_r_321_);
lean_ctor_set(v___x_330_, 2, v_v_88_);
lean_ctor_set(v___x_330_, 1, v_k_87_);
lean_ctor_set(v___x_330_, 0, v___x_236_);
v___x_334_ = v___x_330_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_341_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_341_, 3, v_r_321_);
lean_ctor_set(v_reuseFailAlloc_341_, 4, v_r_321_);
v___x_334_ = v_reuseFailAlloc_341_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
lean_object* v___x_336_; 
lean_inc(v_r_321_);
if (v_isShared_326_ == 0)
{
lean_ctor_set(v___x_325_, 3, v_r_321_);
lean_ctor_set(v___x_325_, 0, v___x_236_);
v___x_336_ = v___x_325_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_340_, 1, v_k_322_);
lean_ctor_set(v_reuseFailAlloc_340_, 2, v_v_323_);
lean_ctor_set(v_reuseFailAlloc_340_, 3, v_r_321_);
lean_ctor_set(v_reuseFailAlloc_340_, 4, v_r_321_);
v___x_336_ = v_reuseFailAlloc_340_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
lean_object* v___x_338_; 
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v___x_336_);
lean_ctor_set(v___x_92_, 3, v___x_334_);
lean_ctor_set(v___x_92_, 2, v_v_328_);
lean_ctor_set(v___x_92_, 1, v_k_327_);
lean_ctor_set(v___x_92_, 0, v___x_332_);
v___x_338_ = v___x_92_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v___x_332_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v_k_327_);
lean_ctor_set(v_reuseFailAlloc_339_, 2, v_v_328_);
lean_ctor_set(v_reuseFailAlloc_339_, 3, v___x_334_);
lean_ctor_set(v_reuseFailAlloc_339_, 4, v___x_336_);
v___x_338_ = v_reuseFailAlloc_339_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
return v___x_338_;
}
}
}
}
}
}
else
{
lean_object* v_r_349_; 
v_r_349_ = lean_ctor_get(v_impl_235_, 4);
lean_inc(v_r_349_);
if (lean_obj_tag(v_r_349_) == 0)
{
lean_object* v_k_350_; lean_object* v_v_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_362_; 
v_k_350_ = lean_ctor_get(v_impl_235_, 1);
v_v_351_ = lean_ctor_get(v_impl_235_, 2);
v_isSharedCheck_362_ = !lean_is_exclusive(v_impl_235_);
if (v_isSharedCheck_362_ == 0)
{
lean_object* v_unused_363_; lean_object* v_unused_364_; lean_object* v_unused_365_; 
v_unused_363_ = lean_ctor_get(v_impl_235_, 4);
lean_dec(v_unused_363_);
v_unused_364_ = lean_ctor_get(v_impl_235_, 3);
lean_dec(v_unused_364_);
v_unused_365_ = lean_ctor_get(v_impl_235_, 0);
lean_dec(v_unused_365_);
v___x_353_ = v_impl_235_;
v_isShared_354_ = v_isSharedCheck_362_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_v_351_);
lean_inc(v_k_350_);
lean_dec(v_impl_235_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_362_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; lean_object* v___x_357_; 
v___x_355_ = lean_unsigned_to_nat(3u);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 4, v_l_320_);
lean_ctor_set(v___x_353_, 2, v_v_88_);
lean_ctor_set(v___x_353_, 1, v_k_87_);
lean_ctor_set(v___x_353_, 0, v___x_236_);
v___x_357_ = v___x_353_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_361_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_361_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_361_, 3, v_l_320_);
lean_ctor_set(v_reuseFailAlloc_361_, 4, v_l_320_);
v___x_357_ = v_reuseFailAlloc_361_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
lean_object* v___x_359_; 
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v_r_349_);
lean_ctor_set(v___x_92_, 3, v___x_357_);
lean_ctor_set(v___x_92_, 2, v_v_351_);
lean_ctor_set(v___x_92_, 1, v_k_350_);
lean_ctor_set(v___x_92_, 0, v___x_355_);
v___x_359_ = v___x_92_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v___x_355_);
lean_ctor_set(v_reuseFailAlloc_360_, 1, v_k_350_);
lean_ctor_set(v_reuseFailAlloc_360_, 2, v_v_351_);
lean_ctor_set(v_reuseFailAlloc_360_, 3, v___x_357_);
lean_ctor_set(v_reuseFailAlloc_360_, 4, v_r_349_);
v___x_359_ = v_reuseFailAlloc_360_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
return v___x_359_;
}
}
}
}
else
{
lean_object* v___x_366_; lean_object* v___x_368_; 
v___x_366_ = lean_unsigned_to_nat(2u);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v_impl_235_);
lean_ctor_set(v___x_92_, 3, v_r_349_);
lean_ctor_set(v___x_92_, 0, v___x_366_);
v___x_368_ = v___x_92_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v___x_366_);
lean_ctor_set(v_reuseFailAlloc_369_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_369_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_369_, 3, v_r_349_);
lean_ctor_set(v_reuseFailAlloc_369_, 4, v_impl_235_);
v___x_368_ = v_reuseFailAlloc_369_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
return v___x_368_;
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
lean_object* v___x_371_; lean_object* v___x_372_; 
v___x_371_ = lean_unsigned_to_nat(1u);
v___x_372_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_372_, 0, v___x_371_);
lean_ctor_set(v___x_372_, 1, v_k_83_);
lean_ctor_set(v___x_372_, 2, v_v_84_);
lean_ctor_set(v___x_372_, 3, v_t_85_);
lean_ctor_set(v___x_372_, 4, v_t_85_);
return v___x_372_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(lean_object* v_ws_373_, lean_object* v_dep_374_, lean_object* v_lakeOpts_375_, lean_object* v_leanOpts_376_, uint8_t v_reconfigure_377_, lean_object* v_a_378_){
_start:
{
lean_object* v_lakeEnv_380_; lean_object* v_lakeConfig_381_; lean_object* v_lakeCache_382_; lean_object* v_lakeArgs_x3f_383_; lean_object* v_packages_384_; lean_object* v_packageMap_385_; lean_object* v_facetConfigs_386_; lean_object* v___x_388_; uint8_t v_isShared_389_; uint8_t v_isSharedCheck_453_; 
v_lakeEnv_380_ = lean_ctor_get(v_ws_373_, 0);
v_lakeConfig_381_ = lean_ctor_get(v_ws_373_, 1);
v_lakeCache_382_ = lean_ctor_get(v_ws_373_, 2);
v_lakeArgs_x3f_383_ = lean_ctor_get(v_ws_373_, 3);
v_packages_384_ = lean_ctor_get(v_ws_373_, 4);
v_packageMap_385_ = lean_ctor_get(v_ws_373_, 5);
v_facetConfigs_386_ = lean_ctor_get(v_ws_373_, 6);
v_isSharedCheck_453_ = !lean_is_exclusive(v_ws_373_);
if (v_isSharedCheck_453_ == 0)
{
v___x_388_ = v_ws_373_;
v_isShared_389_ = v_isSharedCheck_453_;
goto v_resetjp_387_;
}
else
{
lean_inc(v_facetConfigs_386_);
lean_inc(v_packageMap_385_);
lean_inc(v_packages_384_);
lean_inc(v_lakeArgs_x3f_383_);
lean_inc(v_lakeCache_382_);
lean_inc(v_lakeConfig_381_);
lean_inc(v_lakeEnv_380_);
lean_dec(v_ws_373_);
v___x_388_ = lean_box(0);
v_isShared_389_ = v_isSharedCheck_453_;
goto v_resetjp_387_;
}
v_resetjp_387_:
{
lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v_manifestEntry_392_; lean_object* v_dir_393_; lean_object* v_pkgDir_394_; lean_object* v_relPkgDir_395_; lean_object* v_remoteUrl_396_; lean_object* v_name_397_; lean_object* v_scope_398_; lean_object* v_configFile_399_; lean_object* v_manifestFile_x3f_400_; lean_object* v_wsIdx_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___y_405_; 
v___x_390_ = lean_unsigned_to_nat(0u);
v___x_391_ = lean_array_fget_borrowed(v_packages_384_, v___x_390_);
v_manifestEntry_392_ = lean_ctor_get(v_dep_374_, 4);
lean_inc_ref(v_manifestEntry_392_);
v_dir_393_ = lean_ctor_get(v___x_391_, 4);
v_pkgDir_394_ = lean_ctor_get(v_dep_374_, 0);
lean_inc_ref_n(v_pkgDir_394_, 2);
v_relPkgDir_395_ = lean_ctor_get(v_dep_374_, 1);
lean_inc_ref(v_relPkgDir_395_);
v_remoteUrl_396_ = lean_ctor_get(v_dep_374_, 2);
lean_inc_ref(v_remoteUrl_396_);
lean_dec_ref(v_dep_374_);
v_name_397_ = lean_ctor_get(v_manifestEntry_392_, 0);
lean_inc(v_name_397_);
v_scope_398_ = lean_ctor_get(v_manifestEntry_392_, 1);
lean_inc_ref(v_scope_398_);
v_configFile_399_ = lean_ctor_get(v_manifestEntry_392_, 2);
lean_inc_ref_n(v_configFile_399_, 2);
v_manifestFile_x3f_400_ = lean_ctor_get(v_manifestEntry_392_, 3);
lean_inc(v_manifestFile_x3f_400_);
lean_dec_ref(v_manifestEntry_392_);
v_wsIdx_401_ = lean_array_get_size(v_packages_384_);
v___x_402_ = lean_box(0);
v___x_403_ = l_Lake_joinRelative(v_pkgDir_394_, v_configFile_399_);
if (lean_obj_tag(v_manifestFile_x3f_400_) == 0)
{
lean_object* v___x_451_; 
v___x_451_ = l_Lake_defaultManifestFile;
v___y_405_ = v___x_451_;
goto v___jp_404_;
}
else
{
lean_object* v_val_452_; 
v_val_452_ = lean_ctor_get(v_manifestFile_x3f_400_, 0);
lean_inc(v_val_452_);
lean_dec_ref_known(v_manifestFile_x3f_400_, 1);
v___y_405_ = v_val_452_;
goto v___jp_404_;
}
v___jp_404_:
{
lean_object* v___x_406_; uint8_t v___x_407_; uint8_t v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_406_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_407_ = 0;
v___x_408_ = 1;
lean_inc(v_name_397_);
lean_inc_ref(v_dir_393_);
lean_inc_ref(v_lakeEnv_380_);
v___x_409_ = lean_alloc_ctor(0, 16, 3);
lean_ctor_set(v___x_409_, 0, v_lakeEnv_380_);
lean_ctor_set(v___x_409_, 1, v___x_402_);
lean_ctor_set(v___x_409_, 2, v_dir_393_);
lean_ctor_set(v___x_409_, 3, v_wsIdx_401_);
lean_ctor_set(v___x_409_, 4, v_name_397_);
lean_ctor_set(v___x_409_, 5, v_relPkgDir_395_);
lean_ctor_set(v___x_409_, 6, v_pkgDir_394_);
lean_ctor_set(v___x_409_, 7, v_configFile_399_);
lean_ctor_set(v___x_409_, 8, v___x_403_);
lean_ctor_set(v___x_409_, 9, v___x_402_);
lean_ctor_set(v___x_409_, 10, v___y_405_);
lean_ctor_set(v___x_409_, 11, v___x_406_);
lean_ctor_set(v___x_409_, 12, v_lakeOpts_375_);
lean_ctor_set(v___x_409_, 13, v_leanOpts_376_);
lean_ctor_set(v___x_409_, 14, v_scope_398_);
lean_ctor_set(v___x_409_, 15, v_remoteUrl_396_);
lean_ctor_set_uint8(v___x_409_, sizeof(void*)*16, v_reconfigure_377_);
lean_ctor_set_uint8(v___x_409_, sizeof(void*)*16 + 1, v___x_407_);
lean_ctor_set_uint8(v___x_409_, sizeof(void*)*16 + 2, v___x_408_);
v___x_410_ = l_Lean_Name_toString(v_name_397_, v___x_407_);
v___x_411_ = l_Lake_resolveConfigFile(v___x_410_, v___x_409_, v_a_378_);
if (lean_obj_tag(v___x_411_) == 0)
{
lean_object* v_a_412_; lean_object* v_a_413_; lean_object* v___x_414_; 
v_a_412_ = lean_ctor_get(v___x_411_, 0);
lean_inc_n(v_a_412_, 2);
v_a_413_ = lean_ctor_get(v___x_411_, 1);
lean_inc(v_a_413_);
lean_dec_ref_known(v___x_411_, 2);
v___x_414_ = l_Lake_loadConfigFile___redArg(v_a_412_, v_a_413_);
if (lean_obj_tag(v___x_414_) == 0)
{
lean_object* v_a_415_; lean_object* v_a_416_; lean_object* v___x_418_; uint8_t v_isShared_419_; uint8_t v_isSharedCheck_432_; 
v_a_415_ = lean_ctor_get(v___x_414_, 0);
v_a_416_ = lean_ctor_get(v___x_414_, 1);
v_isSharedCheck_432_ = !lean_is_exclusive(v___x_414_);
if (v_isSharedCheck_432_ == 0)
{
v___x_418_ = v___x_414_;
v_isShared_419_ = v_isSharedCheck_432_;
goto v_resetjp_417_;
}
else
{
lean_inc(v_a_416_);
lean_inc(v_a_415_);
lean_dec(v___x_414_);
v___x_418_ = lean_box(0);
v_isShared_419_ = v_isSharedCheck_432_;
goto v_resetjp_417_;
}
v_resetjp_417_:
{
lean_object* v_facetDecls_420_; lean_object* v___x_421_; lean_object* v_keyName_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_426_; 
v_facetDecls_420_ = lean_ctor_get(v_a_415_, 2);
lean_inc_ref(v_facetDecls_420_);
v___x_421_ = l_Lake_mkPackage(v_a_412_, v_a_415_, v_wsIdx_401_);
lean_dec(v_a_412_);
v_keyName_422_ = lean_ctor_get(v___x_421_, 2);
lean_inc(v_keyName_422_);
lean_inc_ref(v___x_421_);
v___x_423_ = lean_array_push(v_packages_384_, v___x_421_);
v___x_424_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0___redArg(v_keyName_422_, v___x_421_, v_packageMap_385_);
if (v_isShared_389_ == 0)
{
lean_ctor_set(v___x_388_, 5, v___x_424_);
lean_ctor_set(v___x_388_, 4, v___x_423_);
v___x_426_ = v___x_388_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v_lakeEnv_380_);
lean_ctor_set(v_reuseFailAlloc_431_, 1, v_lakeConfig_381_);
lean_ctor_set(v_reuseFailAlloc_431_, 2, v_lakeCache_382_);
lean_ctor_set(v_reuseFailAlloc_431_, 3, v_lakeArgs_x3f_383_);
lean_ctor_set(v_reuseFailAlloc_431_, 4, v___x_423_);
lean_ctor_set(v_reuseFailAlloc_431_, 5, v___x_424_);
lean_ctor_set(v_reuseFailAlloc_431_, 6, v_facetConfigs_386_);
v___x_426_ = v_reuseFailAlloc_431_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
lean_object* v___x_427_; lean_object* v___x_429_; 
v___x_427_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addFacetDecls(v_facetDecls_420_, v___x_426_);
lean_dec_ref(v_facetDecls_420_);
if (v_isShared_419_ == 0)
{
lean_ctor_set(v___x_418_, 0, v___x_427_);
v___x_429_ = v___x_418_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v___x_427_);
lean_ctor_set(v_reuseFailAlloc_430_, 1, v_a_416_);
v___x_429_ = v_reuseFailAlloc_430_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
return v___x_429_;
}
}
}
}
else
{
lean_object* v_a_433_; lean_object* v_a_434_; lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_441_; 
lean_dec(v_a_412_);
lean_del_object(v___x_388_);
lean_dec(v_facetConfigs_386_);
lean_dec(v_packageMap_385_);
lean_dec_ref(v_packages_384_);
lean_dec(v_lakeArgs_x3f_383_);
lean_dec_ref(v_lakeCache_382_);
lean_dec_ref(v_lakeConfig_381_);
lean_dec_ref(v_lakeEnv_380_);
v_a_433_ = lean_ctor_get(v___x_414_, 0);
v_a_434_ = lean_ctor_get(v___x_414_, 1);
v_isSharedCheck_441_ = !lean_is_exclusive(v___x_414_);
if (v_isSharedCheck_441_ == 0)
{
v___x_436_ = v___x_414_;
v_isShared_437_ = v_isSharedCheck_441_;
goto v_resetjp_435_;
}
else
{
lean_inc(v_a_434_);
lean_inc(v_a_433_);
lean_dec(v___x_414_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_441_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v___x_439_; 
if (v_isShared_437_ == 0)
{
v___x_439_ = v___x_436_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_440_; 
v_reuseFailAlloc_440_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_440_, 0, v_a_433_);
lean_ctor_set(v_reuseFailAlloc_440_, 1, v_a_434_);
v___x_439_ = v_reuseFailAlloc_440_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
return v___x_439_;
}
}
}
}
else
{
lean_object* v_a_442_; lean_object* v_a_443_; lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_450_; 
lean_del_object(v___x_388_);
lean_dec(v_facetConfigs_386_);
lean_dec(v_packageMap_385_);
lean_dec_ref(v_packages_384_);
lean_dec(v_lakeArgs_x3f_383_);
lean_dec_ref(v_lakeCache_382_);
lean_dec_ref(v_lakeConfig_381_);
lean_dec_ref(v_lakeEnv_380_);
v_a_442_ = lean_ctor_get(v___x_411_, 0);
v_a_443_ = lean_ctor_get(v___x_411_, 1);
v_isSharedCheck_450_ = !lean_is_exclusive(v___x_411_);
if (v_isSharedCheck_450_ == 0)
{
v___x_445_ = v___x_411_;
v_isShared_446_ = v_isSharedCheck_450_;
goto v_resetjp_444_;
}
else
{
lean_inc(v_a_443_);
lean_inc(v_a_442_);
lean_dec(v___x_411_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_450_;
goto v_resetjp_444_;
}
v_resetjp_444_:
{
lean_object* v___x_448_; 
if (v_isShared_446_ == 0)
{
v___x_448_ = v___x_445_;
goto v_reusejp_447_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v_a_442_);
lean_ctor_set(v_reuseFailAlloc_449_, 1, v_a_443_);
v___x_448_ = v_reuseFailAlloc_449_;
goto v_reusejp_447_;
}
v_reusejp_447_:
{
return v___x_448_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27___boxed(lean_object* v_ws_454_, lean_object* v_dep_455_, lean_object* v_lakeOpts_456_, lean_object* v_leanOpts_457_, lean_object* v_reconfigure_458_, lean_object* v_a_459_, lean_object* v_a_460_){
_start:
{
uint8_t v_reconfigure_boxed_461_; lean_object* v_res_462_; 
v_reconfigure_boxed_461_ = lean_unbox(v_reconfigure_458_);
v_res_462_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_454_, v_dep_455_, v_lakeOpts_456_, v_leanOpts_457_, v_reconfigure_boxed_461_, v_a_459_);
return v_res_462_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0(lean_object* v_00_u03b2_463_, lean_object* v_k_464_, lean_object* v_v_465_, lean_object* v_t_466_, lean_object* v_hl_467_){
_start:
{
lean_object* v___x_468_; 
v___x_468_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0___redArg(v_k_464_, v_v_465_, v_t_466_);
return v___x_468_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(lean_object* v_self_469_, lean_object* v_pkg_470_, lean_object* v_depIdxs_471_){
_start:
{
lean_object* v_wsIdx_472_; lean_object* v_baseName_473_; lean_object* v_keyName_474_; lean_object* v_origName_475_; lean_object* v_dir_476_; lean_object* v_relDir_477_; lean_object* v_config_478_; lean_object* v_configFile_479_; lean_object* v_relConfigFile_480_; lean_object* v_relManifestFile_481_; lean_object* v_scope_482_; lean_object* v_remoteUrl_483_; lean_object* v_depConfigs_484_; lean_object* v_depPkgs_485_; lean_object* v_targetDecls_486_; lean_object* v_targetDeclMap_487_; lean_object* v_defaultTargets_488_; lean_object* v_cacheServices_489_; lean_object* v_scripts_490_; lean_object* v_defaultScripts_491_; lean_object* v_postUpdateHooks_492_; lean_object* v_buildArchive_493_; lean_object* v_testDriver_494_; lean_object* v_lintDriver_495_; lean_object* v___x_497_; uint8_t v_isShared_498_; uint8_t v_isSharedCheck_518_; 
v_wsIdx_472_ = lean_ctor_get(v_pkg_470_, 0);
v_baseName_473_ = lean_ctor_get(v_pkg_470_, 1);
v_keyName_474_ = lean_ctor_get(v_pkg_470_, 2);
v_origName_475_ = lean_ctor_get(v_pkg_470_, 3);
v_dir_476_ = lean_ctor_get(v_pkg_470_, 4);
v_relDir_477_ = lean_ctor_get(v_pkg_470_, 5);
v_config_478_ = lean_ctor_get(v_pkg_470_, 6);
v_configFile_479_ = lean_ctor_get(v_pkg_470_, 7);
v_relConfigFile_480_ = lean_ctor_get(v_pkg_470_, 8);
v_relManifestFile_481_ = lean_ctor_get(v_pkg_470_, 9);
v_scope_482_ = lean_ctor_get(v_pkg_470_, 10);
v_remoteUrl_483_ = lean_ctor_get(v_pkg_470_, 11);
v_depConfigs_484_ = lean_ctor_get(v_pkg_470_, 12);
v_depPkgs_485_ = lean_ctor_get(v_pkg_470_, 14);
v_targetDecls_486_ = lean_ctor_get(v_pkg_470_, 15);
v_targetDeclMap_487_ = lean_ctor_get(v_pkg_470_, 16);
v_defaultTargets_488_ = lean_ctor_get(v_pkg_470_, 17);
v_cacheServices_489_ = lean_ctor_get(v_pkg_470_, 18);
v_scripts_490_ = lean_ctor_get(v_pkg_470_, 19);
v_defaultScripts_491_ = lean_ctor_get(v_pkg_470_, 20);
v_postUpdateHooks_492_ = lean_ctor_get(v_pkg_470_, 21);
v_buildArchive_493_ = lean_ctor_get(v_pkg_470_, 22);
v_testDriver_494_ = lean_ctor_get(v_pkg_470_, 23);
v_lintDriver_495_ = lean_ctor_get(v_pkg_470_, 24);
v_isSharedCheck_518_ = !lean_is_exclusive(v_pkg_470_);
if (v_isSharedCheck_518_ == 0)
{
lean_object* v_unused_519_; 
v_unused_519_ = lean_ctor_get(v_pkg_470_, 13);
lean_dec(v_unused_519_);
v___x_497_ = v_pkg_470_;
v_isShared_498_ = v_isSharedCheck_518_;
goto v_resetjp_496_;
}
else
{
lean_inc(v_lintDriver_495_);
lean_inc(v_testDriver_494_);
lean_inc(v_buildArchive_493_);
lean_inc(v_postUpdateHooks_492_);
lean_inc(v_defaultScripts_491_);
lean_inc(v_scripts_490_);
lean_inc(v_cacheServices_489_);
lean_inc(v_defaultTargets_488_);
lean_inc(v_targetDeclMap_487_);
lean_inc(v_targetDecls_486_);
lean_inc(v_depPkgs_485_);
lean_inc(v_depConfigs_484_);
lean_inc(v_remoteUrl_483_);
lean_inc(v_scope_482_);
lean_inc(v_relManifestFile_481_);
lean_inc(v_relConfigFile_480_);
lean_inc(v_configFile_479_);
lean_inc(v_config_478_);
lean_inc(v_relDir_477_);
lean_inc(v_dir_476_);
lean_inc(v_origName_475_);
lean_inc(v_keyName_474_);
lean_inc(v_baseName_473_);
lean_inc(v_wsIdx_472_);
lean_dec(v_pkg_470_);
v___x_497_ = lean_box(0);
v_isShared_498_ = v_isSharedCheck_518_;
goto v_resetjp_496_;
}
v_resetjp_496_:
{
lean_object* v_lakeEnv_499_; lean_object* v_lakeConfig_500_; lean_object* v_lakeCache_501_; lean_object* v_lakeArgs_x3f_502_; lean_object* v_packages_503_; lean_object* v_packageMap_504_; lean_object* v_facetConfigs_505_; lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_517_; 
v_lakeEnv_499_ = lean_ctor_get(v_self_469_, 0);
v_lakeConfig_500_ = lean_ctor_get(v_self_469_, 1);
v_lakeCache_501_ = lean_ctor_get(v_self_469_, 2);
v_lakeArgs_x3f_502_ = lean_ctor_get(v_self_469_, 3);
v_packages_503_ = lean_ctor_get(v_self_469_, 4);
v_packageMap_504_ = lean_ctor_get(v_self_469_, 5);
v_facetConfigs_505_ = lean_ctor_get(v_self_469_, 6);
v_isSharedCheck_517_ = !lean_is_exclusive(v_self_469_);
if (v_isSharedCheck_517_ == 0)
{
v___x_507_ = v_self_469_;
v_isShared_508_ = v_isSharedCheck_517_;
goto v_resetjp_506_;
}
else
{
lean_inc(v_facetConfigs_505_);
lean_inc(v_packageMap_504_);
lean_inc(v_packages_503_);
lean_inc(v_lakeArgs_x3f_502_);
lean_inc(v_lakeCache_501_);
lean_inc(v_lakeConfig_500_);
lean_inc(v_lakeEnv_499_);
lean_dec(v_self_469_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_517_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
lean_object* v_pkg_510_; 
lean_inc(v_keyName_474_);
lean_inc(v_wsIdx_472_);
if (v_isShared_498_ == 0)
{
lean_ctor_set(v___x_497_, 13, v_depIdxs_471_);
v_pkg_510_ = v___x_497_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 25, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v_wsIdx_472_);
lean_ctor_set(v_reuseFailAlloc_516_, 1, v_baseName_473_);
lean_ctor_set(v_reuseFailAlloc_516_, 2, v_keyName_474_);
lean_ctor_set(v_reuseFailAlloc_516_, 3, v_origName_475_);
lean_ctor_set(v_reuseFailAlloc_516_, 4, v_dir_476_);
lean_ctor_set(v_reuseFailAlloc_516_, 5, v_relDir_477_);
lean_ctor_set(v_reuseFailAlloc_516_, 6, v_config_478_);
lean_ctor_set(v_reuseFailAlloc_516_, 7, v_configFile_479_);
lean_ctor_set(v_reuseFailAlloc_516_, 8, v_relConfigFile_480_);
lean_ctor_set(v_reuseFailAlloc_516_, 9, v_relManifestFile_481_);
lean_ctor_set(v_reuseFailAlloc_516_, 10, v_scope_482_);
lean_ctor_set(v_reuseFailAlloc_516_, 11, v_remoteUrl_483_);
lean_ctor_set(v_reuseFailAlloc_516_, 12, v_depConfigs_484_);
lean_ctor_set(v_reuseFailAlloc_516_, 13, v_depIdxs_471_);
lean_ctor_set(v_reuseFailAlloc_516_, 14, v_depPkgs_485_);
lean_ctor_set(v_reuseFailAlloc_516_, 15, v_targetDecls_486_);
lean_ctor_set(v_reuseFailAlloc_516_, 16, v_targetDeclMap_487_);
lean_ctor_set(v_reuseFailAlloc_516_, 17, v_defaultTargets_488_);
lean_ctor_set(v_reuseFailAlloc_516_, 18, v_cacheServices_489_);
lean_ctor_set(v_reuseFailAlloc_516_, 19, v_scripts_490_);
lean_ctor_set(v_reuseFailAlloc_516_, 20, v_defaultScripts_491_);
lean_ctor_set(v_reuseFailAlloc_516_, 21, v_postUpdateHooks_492_);
lean_ctor_set(v_reuseFailAlloc_516_, 22, v_buildArchive_493_);
lean_ctor_set(v_reuseFailAlloc_516_, 23, v_testDriver_494_);
lean_ctor_set(v_reuseFailAlloc_516_, 24, v_lintDriver_495_);
v_pkg_510_ = v_reuseFailAlloc_516_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_514_; 
lean_inc_ref(v_pkg_510_);
v___x_511_ = lean_array_fset(v_packages_503_, v_wsIdx_472_, v_pkg_510_);
lean_dec(v_wsIdx_472_);
v___x_512_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0___redArg(v_keyName_474_, v_pkg_510_, v_packageMap_504_);
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 5, v___x_512_);
lean_ctor_set(v___x_507_, 4, v___x_511_);
v___x_514_ = v___x_507_;
goto v_reusejp_513_;
}
else
{
lean_object* v_reuseFailAlloc_515_; 
v_reuseFailAlloc_515_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_515_, 0, v_lakeEnv_499_);
lean_ctor_set(v_reuseFailAlloc_515_, 1, v_lakeConfig_500_);
lean_ctor_set(v_reuseFailAlloc_515_, 2, v_lakeCache_501_);
lean_ctor_set(v_reuseFailAlloc_515_, 3, v_lakeArgs_x3f_502_);
lean_ctor_set(v_reuseFailAlloc_515_, 4, v___x_511_);
lean_ctor_set(v_reuseFailAlloc_515_, 5, v___x_512_);
lean_ctor_set(v_reuseFailAlloc_515_, 6, v_facetConfigs_505_);
v___x_514_ = v_reuseFailAlloc_515_;
goto v_reusejp_513_;
}
v_reusejp_513_:
{
return v___x_514_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs(lean_object* v_self_520_, lean_object* v_pkg_521_, lean_object* v_depIdxs_522_, lean_object* v_h__wsIdx_523_, lean_object* v_h__depIdxs_524_){
_start:
{
lean_object* v___x_525_; 
v___x_525_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_self_520_, v_pkg_521_, v_depIdxs_522_);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__0(lean_object* v_val_526_, size_t v_sz_527_, size_t v_i_528_, lean_object* v_bs_529_){
_start:
{
uint8_t v___x_530_; 
v___x_530_ = lean_usize_dec_lt(v_i_528_, v_sz_527_);
if (v___x_530_ == 0)
{
return v_bs_529_;
}
else
{
lean_object* v_v_531_; lean_object* v___x_532_; lean_object* v_bs_x27_533_; lean_object* v___x_534_; size_t v___x_535_; size_t v___x_536_; lean_object* v___x_537_; 
v_v_531_ = lean_array_uget(v_bs_529_, v_i_528_);
v___x_532_ = lean_unsigned_to_nat(0u);
v_bs_x27_533_ = lean_array_uset(v_bs_529_, v_i_528_, v___x_532_);
v___x_534_ = lean_array_fget_borrowed(v_val_526_, v_v_531_);
lean_dec(v_v_531_);
v___x_535_ = ((size_t)1ULL);
v___x_536_ = lean_usize_add(v_i_528_, v___x_535_);
lean_inc(v___x_534_);
v___x_537_ = lean_array_uset(v_bs_x27_533_, v_i_528_, v___x_534_);
v_i_528_ = v___x_536_;
v_bs_529_ = v___x_537_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__0___boxed(lean_object* v_val_539_, lean_object* v_sz_540_, lean_object* v_i_541_, lean_object* v_bs_542_){
_start:
{
size_t v_sz_boxed_543_; size_t v_i_boxed_544_; lean_object* v_res_545_; 
v_sz_boxed_543_ = lean_unbox_usize(v_sz_540_);
lean_dec(v_sz_540_);
v_i_boxed_544_ = lean_unbox_usize(v_i_541_);
lean_dec(v_i_541_);
v_res_545_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__0(v_val_539_, v_sz_boxed_543_, v_i_boxed_544_, v_bs_542_);
lean_dec_ref(v_val_539_);
return v_res_545_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1___redArg(lean_object* v_x_546_, lean_object* v_x_547_){
_start:
{
lean_object* v_zero_548_; uint8_t v_isZero_549_; 
v_zero_548_ = lean_unsigned_to_nat(0u);
v_isZero_549_ = lean_nat_dec_eq(v_x_546_, v_zero_548_);
if (v_isZero_549_ == 1)
{
lean_dec(v_x_546_);
return v_x_547_;
}
else
{
lean_object* v_one_550_; lean_object* v_n_551_; lean_object* v_pkg_552_; lean_object* v_wsIdx_553_; lean_object* v_baseName_554_; lean_object* v_keyName_555_; lean_object* v_origName_556_; lean_object* v_dir_557_; lean_object* v_relDir_558_; lean_object* v_config_559_; lean_object* v_configFile_560_; lean_object* v_relConfigFile_561_; lean_object* v_relManifestFile_562_; lean_object* v_scope_563_; lean_object* v_remoteUrl_564_; lean_object* v_depConfigs_565_; lean_object* v_depIdxs_566_; lean_object* v_targetDecls_567_; lean_object* v_targetDeclMap_568_; lean_object* v_defaultTargets_569_; lean_object* v_cacheServices_570_; lean_object* v_scripts_571_; lean_object* v_defaultScripts_572_; lean_object* v_postUpdateHooks_573_; lean_object* v_buildArchive_574_; lean_object* v_testDriver_575_; lean_object* v_lintDriver_576_; lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_588_; 
v_one_550_ = lean_unsigned_to_nat(1u);
v_n_551_ = lean_nat_sub(v_x_546_, v_one_550_);
lean_dec(v_x_546_);
v_pkg_552_ = lean_array_fget(v_x_547_, v_n_551_);
v_wsIdx_553_ = lean_ctor_get(v_pkg_552_, 0);
v_baseName_554_ = lean_ctor_get(v_pkg_552_, 1);
v_keyName_555_ = lean_ctor_get(v_pkg_552_, 2);
v_origName_556_ = lean_ctor_get(v_pkg_552_, 3);
v_dir_557_ = lean_ctor_get(v_pkg_552_, 4);
v_relDir_558_ = lean_ctor_get(v_pkg_552_, 5);
v_config_559_ = lean_ctor_get(v_pkg_552_, 6);
v_configFile_560_ = lean_ctor_get(v_pkg_552_, 7);
v_relConfigFile_561_ = lean_ctor_get(v_pkg_552_, 8);
v_relManifestFile_562_ = lean_ctor_get(v_pkg_552_, 9);
v_scope_563_ = lean_ctor_get(v_pkg_552_, 10);
v_remoteUrl_564_ = lean_ctor_get(v_pkg_552_, 11);
v_depConfigs_565_ = lean_ctor_get(v_pkg_552_, 12);
v_depIdxs_566_ = lean_ctor_get(v_pkg_552_, 13);
v_targetDecls_567_ = lean_ctor_get(v_pkg_552_, 15);
v_targetDeclMap_568_ = lean_ctor_get(v_pkg_552_, 16);
v_defaultTargets_569_ = lean_ctor_get(v_pkg_552_, 17);
v_cacheServices_570_ = lean_ctor_get(v_pkg_552_, 18);
v_scripts_571_ = lean_ctor_get(v_pkg_552_, 19);
v_defaultScripts_572_ = lean_ctor_get(v_pkg_552_, 20);
v_postUpdateHooks_573_ = lean_ctor_get(v_pkg_552_, 21);
v_buildArchive_574_ = lean_ctor_get(v_pkg_552_, 22);
v_testDriver_575_ = lean_ctor_get(v_pkg_552_, 23);
v_lintDriver_576_ = lean_ctor_get(v_pkg_552_, 24);
v_isSharedCheck_588_ = !lean_is_exclusive(v_pkg_552_);
if (v_isSharedCheck_588_ == 0)
{
lean_object* v_unused_589_; 
v_unused_589_ = lean_ctor_get(v_pkg_552_, 14);
lean_dec(v_unused_589_);
v___x_578_ = v_pkg_552_;
v_isShared_579_ = v_isSharedCheck_588_;
goto v_resetjp_577_;
}
else
{
lean_inc(v_lintDriver_576_);
lean_inc(v_testDriver_575_);
lean_inc(v_buildArchive_574_);
lean_inc(v_postUpdateHooks_573_);
lean_inc(v_defaultScripts_572_);
lean_inc(v_scripts_571_);
lean_inc(v_cacheServices_570_);
lean_inc(v_defaultTargets_569_);
lean_inc(v_targetDeclMap_568_);
lean_inc(v_targetDecls_567_);
lean_inc(v_depIdxs_566_);
lean_inc(v_depConfigs_565_);
lean_inc(v_remoteUrl_564_);
lean_inc(v_scope_563_);
lean_inc(v_relManifestFile_562_);
lean_inc(v_relConfigFile_561_);
lean_inc(v_configFile_560_);
lean_inc(v_config_559_);
lean_inc(v_relDir_558_);
lean_inc(v_dir_557_);
lean_inc(v_origName_556_);
lean_inc(v_keyName_555_);
lean_inc(v_baseName_554_);
lean_inc(v_wsIdx_553_);
lean_dec(v_pkg_552_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_588_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
size_t v_sz_580_; size_t v___x_581_; lean_object* v_depPkgs_582_; lean_object* v___x_584_; 
v_sz_580_ = lean_array_size(v_depIdxs_566_);
v___x_581_ = ((size_t)0ULL);
lean_inc_ref(v_depIdxs_566_);
v_depPkgs_582_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__0(v_x_547_, v_sz_580_, v___x_581_, v_depIdxs_566_);
if (v_isShared_579_ == 0)
{
lean_ctor_set(v___x_578_, 14, v_depPkgs_582_);
v___x_584_ = v___x_578_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(0, 25, 0);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v_wsIdx_553_);
lean_ctor_set(v_reuseFailAlloc_587_, 1, v_baseName_554_);
lean_ctor_set(v_reuseFailAlloc_587_, 2, v_keyName_555_);
lean_ctor_set(v_reuseFailAlloc_587_, 3, v_origName_556_);
lean_ctor_set(v_reuseFailAlloc_587_, 4, v_dir_557_);
lean_ctor_set(v_reuseFailAlloc_587_, 5, v_relDir_558_);
lean_ctor_set(v_reuseFailAlloc_587_, 6, v_config_559_);
lean_ctor_set(v_reuseFailAlloc_587_, 7, v_configFile_560_);
lean_ctor_set(v_reuseFailAlloc_587_, 8, v_relConfigFile_561_);
lean_ctor_set(v_reuseFailAlloc_587_, 9, v_relManifestFile_562_);
lean_ctor_set(v_reuseFailAlloc_587_, 10, v_scope_563_);
lean_ctor_set(v_reuseFailAlloc_587_, 11, v_remoteUrl_564_);
lean_ctor_set(v_reuseFailAlloc_587_, 12, v_depConfigs_565_);
lean_ctor_set(v_reuseFailAlloc_587_, 13, v_depIdxs_566_);
lean_ctor_set(v_reuseFailAlloc_587_, 14, v_depPkgs_582_);
lean_ctor_set(v_reuseFailAlloc_587_, 15, v_targetDecls_567_);
lean_ctor_set(v_reuseFailAlloc_587_, 16, v_targetDeclMap_568_);
lean_ctor_set(v_reuseFailAlloc_587_, 17, v_defaultTargets_569_);
lean_ctor_set(v_reuseFailAlloc_587_, 18, v_cacheServices_570_);
lean_ctor_set(v_reuseFailAlloc_587_, 19, v_scripts_571_);
lean_ctor_set(v_reuseFailAlloc_587_, 20, v_defaultScripts_572_);
lean_ctor_set(v_reuseFailAlloc_587_, 21, v_postUpdateHooks_573_);
lean_ctor_set(v_reuseFailAlloc_587_, 22, v_buildArchive_574_);
lean_ctor_set(v_reuseFailAlloc_587_, 23, v_testDriver_575_);
lean_ctor_set(v_reuseFailAlloc_587_, 24, v_lintDriver_576_);
v___x_584_ = v_reuseFailAlloc_587_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
lean_object* v_pkgs_x27_585_; 
v_pkgs_x27_585_ = lean_array_fset(v_x_547_, v_n_551_, v___x_584_);
v_x_546_ = v_n_551_;
v_x_547_ = v_pkgs_x27_585_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1(lean_object* v___x_590_, lean_object* v_x_591_, lean_object* v_x_592_){
_start:
{
lean_object* v_zero_593_; uint8_t v_isZero_594_; 
v_zero_593_ = lean_unsigned_to_nat(0u);
v_isZero_594_ = lean_nat_dec_eq(v_x_591_, v_zero_593_);
if (v_isZero_594_ == 1)
{
return v_x_592_;
}
else
{
lean_object* v_one_595_; lean_object* v_n_596_; lean_object* v_pkg_597_; lean_object* v_wsIdx_598_; lean_object* v_baseName_599_; lean_object* v_keyName_600_; lean_object* v_origName_601_; lean_object* v_dir_602_; lean_object* v_relDir_603_; lean_object* v_config_604_; lean_object* v_configFile_605_; lean_object* v_relConfigFile_606_; lean_object* v_relManifestFile_607_; lean_object* v_scope_608_; lean_object* v_remoteUrl_609_; lean_object* v_depConfigs_610_; lean_object* v_depIdxs_611_; lean_object* v_targetDecls_612_; lean_object* v_targetDeclMap_613_; lean_object* v_defaultTargets_614_; lean_object* v_cacheServices_615_; lean_object* v_scripts_616_; lean_object* v_defaultScripts_617_; lean_object* v_postUpdateHooks_618_; lean_object* v_buildArchive_619_; lean_object* v_testDriver_620_; lean_object* v_lintDriver_621_; lean_object* v___x_623_; uint8_t v_isShared_624_; uint8_t v_isSharedCheck_633_; 
v_one_595_ = lean_unsigned_to_nat(1u);
v_n_596_ = lean_nat_sub(v_x_591_, v_one_595_);
v_pkg_597_ = lean_array_fget(v_x_592_, v_n_596_);
v_wsIdx_598_ = lean_ctor_get(v_pkg_597_, 0);
v_baseName_599_ = lean_ctor_get(v_pkg_597_, 1);
v_keyName_600_ = lean_ctor_get(v_pkg_597_, 2);
v_origName_601_ = lean_ctor_get(v_pkg_597_, 3);
v_dir_602_ = lean_ctor_get(v_pkg_597_, 4);
v_relDir_603_ = lean_ctor_get(v_pkg_597_, 5);
v_config_604_ = lean_ctor_get(v_pkg_597_, 6);
v_configFile_605_ = lean_ctor_get(v_pkg_597_, 7);
v_relConfigFile_606_ = lean_ctor_get(v_pkg_597_, 8);
v_relManifestFile_607_ = lean_ctor_get(v_pkg_597_, 9);
v_scope_608_ = lean_ctor_get(v_pkg_597_, 10);
v_remoteUrl_609_ = lean_ctor_get(v_pkg_597_, 11);
v_depConfigs_610_ = lean_ctor_get(v_pkg_597_, 12);
v_depIdxs_611_ = lean_ctor_get(v_pkg_597_, 13);
v_targetDecls_612_ = lean_ctor_get(v_pkg_597_, 15);
v_targetDeclMap_613_ = lean_ctor_get(v_pkg_597_, 16);
v_defaultTargets_614_ = lean_ctor_get(v_pkg_597_, 17);
v_cacheServices_615_ = lean_ctor_get(v_pkg_597_, 18);
v_scripts_616_ = lean_ctor_get(v_pkg_597_, 19);
v_defaultScripts_617_ = lean_ctor_get(v_pkg_597_, 20);
v_postUpdateHooks_618_ = lean_ctor_get(v_pkg_597_, 21);
v_buildArchive_619_ = lean_ctor_get(v_pkg_597_, 22);
v_testDriver_620_ = lean_ctor_get(v_pkg_597_, 23);
v_lintDriver_621_ = lean_ctor_get(v_pkg_597_, 24);
v_isSharedCheck_633_ = !lean_is_exclusive(v_pkg_597_);
if (v_isSharedCheck_633_ == 0)
{
lean_object* v_unused_634_; 
v_unused_634_ = lean_ctor_get(v_pkg_597_, 14);
lean_dec(v_unused_634_);
v___x_623_ = v_pkg_597_;
v_isShared_624_ = v_isSharedCheck_633_;
goto v_resetjp_622_;
}
else
{
lean_inc(v_lintDriver_621_);
lean_inc(v_testDriver_620_);
lean_inc(v_buildArchive_619_);
lean_inc(v_postUpdateHooks_618_);
lean_inc(v_defaultScripts_617_);
lean_inc(v_scripts_616_);
lean_inc(v_cacheServices_615_);
lean_inc(v_defaultTargets_614_);
lean_inc(v_targetDeclMap_613_);
lean_inc(v_targetDecls_612_);
lean_inc(v_depIdxs_611_);
lean_inc(v_depConfigs_610_);
lean_inc(v_remoteUrl_609_);
lean_inc(v_scope_608_);
lean_inc(v_relManifestFile_607_);
lean_inc(v_relConfigFile_606_);
lean_inc(v_configFile_605_);
lean_inc(v_config_604_);
lean_inc(v_relDir_603_);
lean_inc(v_dir_602_);
lean_inc(v_origName_601_);
lean_inc(v_keyName_600_);
lean_inc(v_baseName_599_);
lean_inc(v_wsIdx_598_);
lean_dec(v_pkg_597_);
v___x_623_ = lean_box(0);
v_isShared_624_ = v_isSharedCheck_633_;
goto v_resetjp_622_;
}
v_resetjp_622_:
{
size_t v_sz_625_; size_t v___x_626_; lean_object* v_depPkgs_627_; lean_object* v___x_629_; 
v_sz_625_ = lean_array_size(v_depIdxs_611_);
v___x_626_ = ((size_t)0ULL);
lean_inc_ref(v_depIdxs_611_);
v_depPkgs_627_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__0(v_x_592_, v_sz_625_, v___x_626_, v_depIdxs_611_);
if (v_isShared_624_ == 0)
{
lean_ctor_set(v___x_623_, 14, v_depPkgs_627_);
v___x_629_ = v___x_623_;
goto v_reusejp_628_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(0, 25, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v_wsIdx_598_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v_baseName_599_);
lean_ctor_set(v_reuseFailAlloc_632_, 2, v_keyName_600_);
lean_ctor_set(v_reuseFailAlloc_632_, 3, v_origName_601_);
lean_ctor_set(v_reuseFailAlloc_632_, 4, v_dir_602_);
lean_ctor_set(v_reuseFailAlloc_632_, 5, v_relDir_603_);
lean_ctor_set(v_reuseFailAlloc_632_, 6, v_config_604_);
lean_ctor_set(v_reuseFailAlloc_632_, 7, v_configFile_605_);
lean_ctor_set(v_reuseFailAlloc_632_, 8, v_relConfigFile_606_);
lean_ctor_set(v_reuseFailAlloc_632_, 9, v_relManifestFile_607_);
lean_ctor_set(v_reuseFailAlloc_632_, 10, v_scope_608_);
lean_ctor_set(v_reuseFailAlloc_632_, 11, v_remoteUrl_609_);
lean_ctor_set(v_reuseFailAlloc_632_, 12, v_depConfigs_610_);
lean_ctor_set(v_reuseFailAlloc_632_, 13, v_depIdxs_611_);
lean_ctor_set(v_reuseFailAlloc_632_, 14, v_depPkgs_627_);
lean_ctor_set(v_reuseFailAlloc_632_, 15, v_targetDecls_612_);
lean_ctor_set(v_reuseFailAlloc_632_, 16, v_targetDeclMap_613_);
lean_ctor_set(v_reuseFailAlloc_632_, 17, v_defaultTargets_614_);
lean_ctor_set(v_reuseFailAlloc_632_, 18, v_cacheServices_615_);
lean_ctor_set(v_reuseFailAlloc_632_, 19, v_scripts_616_);
lean_ctor_set(v_reuseFailAlloc_632_, 20, v_defaultScripts_617_);
lean_ctor_set(v_reuseFailAlloc_632_, 21, v_postUpdateHooks_618_);
lean_ctor_set(v_reuseFailAlloc_632_, 22, v_buildArchive_619_);
lean_ctor_set(v_reuseFailAlloc_632_, 23, v_testDriver_620_);
lean_ctor_set(v_reuseFailAlloc_632_, 24, v_lintDriver_621_);
v___x_629_ = v_reuseFailAlloc_632_;
goto v_reusejp_628_;
}
v_reusejp_628_:
{
lean_object* v_pkgs_x27_630_; lean_object* v___x_631_; 
v_pkgs_x27_630_ = lean_array_fset(v_x_592_, v_n_596_, v___x_629_);
v___x_631_ = l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1___redArg(v_n_596_, v_pkgs_x27_630_);
return v___x_631_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1___boxed(lean_object* v___x_635_, lean_object* v_x_636_, lean_object* v_x_637_){
_start:
{
lean_object* v_res_638_; 
v_res_638_ = l_Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1(v___x_635_, v_x_636_, v_x_637_);
lean_dec(v_x_636_);
lean_dec(v___x_635_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__2(lean_object* v_as_639_, size_t v_i_640_, size_t v_stop_641_, lean_object* v_b_642_){
_start:
{
uint8_t v___x_643_; 
v___x_643_ = lean_usize_dec_eq(v_i_640_, v_stop_641_);
if (v___x_643_ == 0)
{
lean_object* v___x_644_; lean_object* v_keyName_645_; lean_object* v___x_646_; size_t v___x_647_; size_t v___x_648_; 
v___x_644_ = lean_array_uget_borrowed(v_as_639_, v_i_640_);
v_keyName_645_ = lean_ctor_get(v___x_644_, 2);
lean_inc(v___x_644_);
lean_inc(v_keyName_645_);
v___x_646_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0___redArg(v_keyName_645_, v___x_644_, v_b_642_);
v___x_647_ = ((size_t)1ULL);
v___x_648_ = lean_usize_add(v_i_640_, v___x_647_);
v_i_640_ = v___x_648_;
v_b_642_ = v___x_646_;
goto _start;
}
else
{
return v_b_642_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__2___boxed(lean_object* v_as_650_, lean_object* v_i_651_, lean_object* v_stop_652_, lean_object* v_b_653_){
_start:
{
size_t v_i_boxed_654_; size_t v_stop_boxed_655_; lean_object* v_res_656_; 
v_i_boxed_654_ = lean_unbox_usize(v_i_651_);
lean_dec(v_i_651_);
v_stop_boxed_655_ = lean_unbox_usize(v_stop_652_);
lean_dec(v_stop_652_);
v_res_656_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__2(v_as_650_, v_i_boxed_654_, v_stop_boxed_655_, v_b_653_);
lean_dec_ref(v_as_650_);
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(lean_object* v_self_657_){
_start:
{
lean_object* v_lakeEnv_658_; lean_object* v_lakeConfig_659_; lean_object* v_lakeCache_660_; lean_object* v_lakeArgs_x3f_661_; lean_object* v_packages_662_; lean_object* v_facetConfigs_663_; lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_682_; 
v_lakeEnv_658_ = lean_ctor_get(v_self_657_, 0);
v_lakeConfig_659_ = lean_ctor_get(v_self_657_, 1);
v_lakeCache_660_ = lean_ctor_get(v_self_657_, 2);
v_lakeArgs_x3f_661_ = lean_ctor_get(v_self_657_, 3);
v_packages_662_ = lean_ctor_get(v_self_657_, 4);
v_facetConfigs_663_ = lean_ctor_get(v_self_657_, 6);
v_isSharedCheck_682_ = !lean_is_exclusive(v_self_657_);
if (v_isSharedCheck_682_ == 0)
{
lean_object* v_unused_683_; 
v_unused_683_ = lean_ctor_get(v_self_657_, 5);
lean_dec(v_unused_683_);
v___x_665_ = v_self_657_;
v_isShared_666_ = v_isSharedCheck_682_;
goto v_resetjp_664_;
}
else
{
lean_inc(v_facetConfigs_663_);
lean_inc(v_packages_662_);
lean_inc(v_lakeArgs_x3f_661_);
lean_inc(v_lakeCache_660_);
lean_inc(v_lakeConfig_659_);
lean_inc(v_lakeEnv_658_);
lean_dec(v_self_657_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_682_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v___x_667_; lean_object* v_val_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; uint8_t v___x_672_; 
v___x_667_ = lean_array_get_size(v_packages_662_);
v_val_668_ = l_Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1(v___x_667_, v___x_667_, v_packages_662_);
v___x_669_ = lean_box(1);
v___x_670_ = lean_unsigned_to_nat(0u);
v___x_671_ = lean_array_get_size(v_val_668_);
v___x_672_ = lean_nat_dec_lt(v___x_670_, v___x_671_);
if (v___x_672_ == 0)
{
lean_object* v___x_674_; 
if (v_isShared_666_ == 0)
{
lean_ctor_set(v___x_665_, 5, v___x_669_);
lean_ctor_set(v___x_665_, 4, v_val_668_);
v___x_674_ = v___x_665_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v_lakeEnv_658_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_lakeConfig_659_);
lean_ctor_set(v_reuseFailAlloc_675_, 2, v_lakeCache_660_);
lean_ctor_set(v_reuseFailAlloc_675_, 3, v_lakeArgs_x3f_661_);
lean_ctor_set(v_reuseFailAlloc_675_, 4, v_val_668_);
lean_ctor_set(v_reuseFailAlloc_675_, 5, v___x_669_);
lean_ctor_set(v_reuseFailAlloc_675_, 6, v_facetConfigs_663_);
v___x_674_ = v_reuseFailAlloc_675_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
return v___x_674_;
}
}
else
{
size_t v___x_676_; size_t v___x_677_; lean_object* v___x_678_; lean_object* v___x_680_; 
v___x_676_ = ((size_t)0ULL);
v___x_677_ = lean_usize_of_nat(v___x_671_);
v___x_678_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__2(v_val_668_, v___x_676_, v___x_677_, v___x_669_);
if (v_isShared_666_ == 0)
{
lean_ctor_set(v___x_665_, 5, v___x_678_);
lean_ctor_set(v___x_665_, 4, v_val_668_);
v___x_680_ = v___x_665_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v_lakeEnv_658_);
lean_ctor_set(v_reuseFailAlloc_681_, 1, v_lakeConfig_659_);
lean_ctor_set(v_reuseFailAlloc_681_, 2, v_lakeCache_660_);
lean_ctor_set(v_reuseFailAlloc_681_, 3, v_lakeArgs_x3f_661_);
lean_ctor_set(v_reuseFailAlloc_681_, 4, v_val_668_);
lean_ctor_set(v_reuseFailAlloc_681_, 5, v___x_678_);
lean_ctor_set(v_reuseFailAlloc_681_, 6, v_facetConfigs_663_);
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
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1(lean_object* v___x_684_, lean_object* v_x_685_, lean_object* v_x_686_){
_start:
{
lean_object* v___x_687_; 
v___x_687_ = l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1___redArg(v_x_685_, v_x_686_);
return v___x_687_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1___boxed(lean_object* v___x_688_, lean_object* v_x_689_, lean_object* v_x_690_){
_start:
{
lean_object* v_res_691_; 
v_res_691_ = l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1(v___x_688_, v_x_689_, v_x_690_);
lean_dec(v___x_688_);
return v_res_691_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_init(lean_object* v_ws_692_, lean_object* v_size_693_){
_start:
{
lean_object* v___x_694_; lean_object* v___x_695_; 
v___x_694_ = lean_mk_empty_array_with_capacity(v_size_693_);
v___x_695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_695_, 0, v_ws_692_);
lean_ctor_set(v___x_695_, 1, v___x_694_);
return v___x_695_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_init___boxed(lean_object* v_ws_696_, lean_object* v_size_697_){
_start:
{
lean_object* v_res_698_; 
v_res_698_ = l___private_Lake_Load_Resolve_0__Lake_ResolveState_init(v_ws_696_, v_size_697_);
lean_dec(v_size_697_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_reuseDep___redArg(lean_object* v_s_699_, lean_object* v_wsIdx_700_){
_start:
{
lean_object* v_ws_701_; lean_object* v_depIdxs_702_; lean_object* v___x_704_; uint8_t v_isShared_705_; uint8_t v_isSharedCheck_710_; 
v_ws_701_ = lean_ctor_get(v_s_699_, 0);
v_depIdxs_702_ = lean_ctor_get(v_s_699_, 1);
v_isSharedCheck_710_ = !lean_is_exclusive(v_s_699_);
if (v_isSharedCheck_710_ == 0)
{
v___x_704_ = v_s_699_;
v_isShared_705_ = v_isSharedCheck_710_;
goto v_resetjp_703_;
}
else
{
lean_inc(v_depIdxs_702_);
lean_inc(v_ws_701_);
lean_dec(v_s_699_);
v___x_704_ = lean_box(0);
v_isShared_705_ = v_isSharedCheck_710_;
goto v_resetjp_703_;
}
v_resetjp_703_:
{
lean_object* v___x_706_; lean_object* v___x_708_; 
v___x_706_ = lean_array_push(v_depIdxs_702_, v_wsIdx_700_);
if (v_isShared_705_ == 0)
{
lean_ctor_set(v___x_704_, 1, v___x_706_);
v___x_708_ = v___x_704_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v_ws_701_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v___x_706_);
v___x_708_ = v_reuseFailAlloc_709_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
return v___x_708_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_reuseDep(lean_object* v_n_711_, lean_object* v_s_712_, lean_object* v_wsIdx_713_){
_start:
{
lean_object* v_ws_714_; lean_object* v_depIdxs_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_723_; 
v_ws_714_ = lean_ctor_get(v_s_712_, 0);
v_depIdxs_715_ = lean_ctor_get(v_s_712_, 1);
v_isSharedCheck_723_ = !lean_is_exclusive(v_s_712_);
if (v_isSharedCheck_723_ == 0)
{
v___x_717_ = v_s_712_;
v_isShared_718_ = v_isSharedCheck_723_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_depIdxs_715_);
lean_inc(v_ws_714_);
lean_dec(v_s_712_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_723_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v___x_719_; lean_object* v___x_721_; 
v___x_719_ = lean_array_push(v_depIdxs_715_, v_wsIdx_713_);
if (v_isShared_718_ == 0)
{
lean_ctor_set(v___x_717_, 1, v___x_719_);
v___x_721_ = v___x_717_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_722_; 
v_reuseFailAlloc_722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_722_, 0, v_ws_714_);
lean_ctor_set(v_reuseFailAlloc_722_, 1, v___x_719_);
v___x_721_ = v_reuseFailAlloc_722_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
return v___x_721_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_reuseDep___boxed(lean_object* v_n_724_, lean_object* v_s_725_, lean_object* v_wsIdx_726_){
_start:
{
lean_object* v_res_727_; 
v_res_727_ = l___private_Lake_Load_Resolve_0__Lake_ResolveState_reuseDep(v_n_724_, v_s_725_, v_wsIdx_726_);
lean_dec(v_n_724_);
return v_res_727_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep___redArg(lean_object* v_s_728_, lean_object* v_dep_729_, lean_object* v_lakeOpts_730_, lean_object* v_leanOpts_731_, uint8_t v_reconfigure_732_, lean_object* v_a_733_){
_start:
{
lean_object* v_ws_735_; lean_object* v_depIdxs_736_; lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_765_; 
v_ws_735_ = lean_ctor_get(v_s_728_, 0);
v_depIdxs_736_ = lean_ctor_get(v_s_728_, 1);
v_isSharedCheck_765_ = !lean_is_exclusive(v_s_728_);
if (v_isSharedCheck_765_ == 0)
{
v___x_738_ = v_s_728_;
v_isShared_739_ = v_isSharedCheck_765_;
goto v_resetjp_737_;
}
else
{
lean_inc(v_depIdxs_736_);
lean_inc(v_ws_735_);
lean_dec(v_s_728_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_765_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v_packages_740_; lean_object* v_wsIdx_741_; lean_object* v___x_742_; 
v_packages_740_ = lean_ctor_get(v_ws_735_, 4);
v_wsIdx_741_ = lean_array_get_size(v_packages_740_);
v___x_742_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_735_, v_dep_729_, v_lakeOpts_730_, v_leanOpts_731_, v_reconfigure_732_, v_a_733_);
if (lean_obj_tag(v___x_742_) == 0)
{
lean_object* v_a_743_; lean_object* v_a_744_; lean_object* v___x_746_; uint8_t v_isShared_747_; uint8_t v_isSharedCheck_755_; 
v_a_743_ = lean_ctor_get(v___x_742_, 0);
v_a_744_ = lean_ctor_get(v___x_742_, 1);
v_isSharedCheck_755_ = !lean_is_exclusive(v___x_742_);
if (v_isSharedCheck_755_ == 0)
{
v___x_746_ = v___x_742_;
v_isShared_747_ = v_isSharedCheck_755_;
goto v_resetjp_745_;
}
else
{
lean_inc(v_a_744_);
lean_inc(v_a_743_);
lean_dec(v___x_742_);
v___x_746_ = lean_box(0);
v_isShared_747_ = v_isSharedCheck_755_;
goto v_resetjp_745_;
}
v_resetjp_745_:
{
lean_object* v___x_748_; lean_object* v___x_750_; 
v___x_748_ = lean_array_push(v_depIdxs_736_, v_wsIdx_741_);
if (v_isShared_739_ == 0)
{
lean_ctor_set(v___x_738_, 1, v___x_748_);
lean_ctor_set(v___x_738_, 0, v_a_743_);
v___x_750_ = v___x_738_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_754_; 
v_reuseFailAlloc_754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_754_, 0, v_a_743_);
lean_ctor_set(v_reuseFailAlloc_754_, 1, v___x_748_);
v___x_750_ = v_reuseFailAlloc_754_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
lean_object* v___x_752_; 
if (v_isShared_747_ == 0)
{
lean_ctor_set(v___x_746_, 0, v___x_750_);
v___x_752_ = v___x_746_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v___x_750_);
lean_ctor_set(v_reuseFailAlloc_753_, 1, v_a_744_);
v___x_752_ = v_reuseFailAlloc_753_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
return v___x_752_;
}
}
}
}
else
{
lean_object* v_a_756_; lean_object* v_a_757_; lean_object* v___x_759_; uint8_t v_isShared_760_; uint8_t v_isSharedCheck_764_; 
lean_del_object(v___x_738_);
lean_dec_ref(v_depIdxs_736_);
v_a_756_ = lean_ctor_get(v___x_742_, 0);
v_a_757_ = lean_ctor_get(v___x_742_, 1);
v_isSharedCheck_764_ = !lean_is_exclusive(v___x_742_);
if (v_isSharedCheck_764_ == 0)
{
v___x_759_ = v___x_742_;
v_isShared_760_ = v_isSharedCheck_764_;
goto v_resetjp_758_;
}
else
{
lean_inc(v_a_757_);
lean_inc(v_a_756_);
lean_dec(v___x_742_);
v___x_759_ = lean_box(0);
v_isShared_760_ = v_isSharedCheck_764_;
goto v_resetjp_758_;
}
v_resetjp_758_:
{
lean_object* v___x_762_; 
if (v_isShared_760_ == 0)
{
v___x_762_ = v___x_759_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v_a_756_);
lean_ctor_set(v_reuseFailAlloc_763_, 1, v_a_757_);
v___x_762_ = v_reuseFailAlloc_763_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
return v___x_762_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep___redArg___boxed(lean_object* v_s_766_, lean_object* v_dep_767_, lean_object* v_lakeOpts_768_, lean_object* v_leanOpts_769_, lean_object* v_reconfigure_770_, lean_object* v_a_771_, lean_object* v_a_772_){
_start:
{
uint8_t v_reconfigure_boxed_773_; lean_object* v_res_774_; 
v_reconfigure_boxed_773_ = lean_unbox(v_reconfigure_770_);
v_res_774_ = l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep___redArg(v_s_766_, v_dep_767_, v_lakeOpts_768_, v_leanOpts_769_, v_reconfigure_boxed_773_, v_a_771_);
return v_res_774_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep(lean_object* v_n_775_, lean_object* v_s_776_, lean_object* v_dep_777_, lean_object* v_lakeOpts_778_, lean_object* v_leanOpts_779_, uint8_t v_reconfigure_780_, lean_object* v_a_781_){
_start:
{
lean_object* v_ws_783_; lean_object* v_depIdxs_784_; lean_object* v___x_786_; uint8_t v_isShared_787_; uint8_t v_isSharedCheck_813_; 
v_ws_783_ = lean_ctor_get(v_s_776_, 0);
v_depIdxs_784_ = lean_ctor_get(v_s_776_, 1);
v_isSharedCheck_813_ = !lean_is_exclusive(v_s_776_);
if (v_isSharedCheck_813_ == 0)
{
v___x_786_ = v_s_776_;
v_isShared_787_ = v_isSharedCheck_813_;
goto v_resetjp_785_;
}
else
{
lean_inc(v_depIdxs_784_);
lean_inc(v_ws_783_);
lean_dec(v_s_776_);
v___x_786_ = lean_box(0);
v_isShared_787_ = v_isSharedCheck_813_;
goto v_resetjp_785_;
}
v_resetjp_785_:
{
lean_object* v_packages_788_; lean_object* v_wsIdx_789_; lean_object* v___x_790_; 
v_packages_788_ = lean_ctor_get(v_ws_783_, 4);
v_wsIdx_789_ = lean_array_get_size(v_packages_788_);
v___x_790_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_783_, v_dep_777_, v_lakeOpts_778_, v_leanOpts_779_, v_reconfigure_780_, v_a_781_);
if (lean_obj_tag(v___x_790_) == 0)
{
lean_object* v_a_791_; lean_object* v_a_792_; lean_object* v___x_794_; uint8_t v_isShared_795_; uint8_t v_isSharedCheck_803_; 
v_a_791_ = lean_ctor_get(v___x_790_, 0);
v_a_792_ = lean_ctor_get(v___x_790_, 1);
v_isSharedCheck_803_ = !lean_is_exclusive(v___x_790_);
if (v_isSharedCheck_803_ == 0)
{
v___x_794_ = v___x_790_;
v_isShared_795_ = v_isSharedCheck_803_;
goto v_resetjp_793_;
}
else
{
lean_inc(v_a_792_);
lean_inc(v_a_791_);
lean_dec(v___x_790_);
v___x_794_ = lean_box(0);
v_isShared_795_ = v_isSharedCheck_803_;
goto v_resetjp_793_;
}
v_resetjp_793_:
{
lean_object* v___x_796_; lean_object* v___x_798_; 
v___x_796_ = lean_array_push(v_depIdxs_784_, v_wsIdx_789_);
if (v_isShared_787_ == 0)
{
lean_ctor_set(v___x_786_, 1, v___x_796_);
lean_ctor_set(v___x_786_, 0, v_a_791_);
v___x_798_ = v___x_786_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v_a_791_);
lean_ctor_set(v_reuseFailAlloc_802_, 1, v___x_796_);
v___x_798_ = v_reuseFailAlloc_802_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
lean_object* v___x_800_; 
if (v_isShared_795_ == 0)
{
lean_ctor_set(v___x_794_, 0, v___x_798_);
v___x_800_ = v___x_794_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_798_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v_a_792_);
v___x_800_ = v_reuseFailAlloc_801_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
return v___x_800_;
}
}
}
}
else
{
lean_object* v_a_804_; lean_object* v_a_805_; lean_object* v___x_807_; uint8_t v_isShared_808_; uint8_t v_isSharedCheck_812_; 
lean_del_object(v___x_786_);
lean_dec_ref(v_depIdxs_784_);
v_a_804_ = lean_ctor_get(v___x_790_, 0);
v_a_805_ = lean_ctor_get(v___x_790_, 1);
v_isSharedCheck_812_ = !lean_is_exclusive(v___x_790_);
if (v_isSharedCheck_812_ == 0)
{
v___x_807_ = v___x_790_;
v_isShared_808_ = v_isSharedCheck_812_;
goto v_resetjp_806_;
}
else
{
lean_inc(v_a_805_);
lean_inc(v_a_804_);
lean_dec(v___x_790_);
v___x_807_ = lean_box(0);
v_isShared_808_ = v_isSharedCheck_812_;
goto v_resetjp_806_;
}
v_resetjp_806_:
{
lean_object* v___x_810_; 
if (v_isShared_808_ == 0)
{
v___x_810_ = v___x_807_;
goto v_reusejp_809_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v_a_804_);
lean_ctor_set(v_reuseFailAlloc_811_, 1, v_a_805_);
v___x_810_ = v_reuseFailAlloc_811_;
goto v_reusejp_809_;
}
v_reusejp_809_:
{
return v___x_810_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep___boxed(lean_object* v_n_814_, lean_object* v_s_815_, lean_object* v_dep_816_, lean_object* v_lakeOpts_817_, lean_object* v_leanOpts_818_, lean_object* v_reconfigure_819_, lean_object* v_a_820_, lean_object* v_a_821_){
_start:
{
uint8_t v_reconfigure_boxed_822_; lean_object* v_res_823_; 
v_reconfigure_boxed_822_ = lean_unbox(v_reconfigure_819_);
v_res_823_ = l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep(v_n_814_, v_s_815_, v_dep_816_, v_lakeOpts_817_, v_leanOpts_818_, v_reconfigure_boxed_822_, v_a_820_);
lean_dec(v_n_814_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_guardBySizeImpl___redArg(lean_object* v_inst_824_){
_start:
{
lean_object* v___x_825_; 
v___x_825_ = lean_apply_2(v_inst_824_, lean_box(0), lean_box(0));
return v___x_825_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_guardBySizeImpl(lean_object* v_m_826_, lean_object* v_00_u03b1_827_, lean_object* v_inst_828_, lean_object* v_inst_829_, lean_object* v_as_830_){
_start:
{
lean_object* v___x_831_; 
v___x_831_ = lean_apply_2(v_inst_828_, lean_box(0), lean_box(0));
return v___x_831_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_guardBySizeImpl___boxed(lean_object* v_m_832_, lean_object* v_00_u03b1_833_, lean_object* v_inst_834_, lean_object* v_inst_835_, lean_object* v_as_836_){
_start:
{
lean_object* v_res_837_; 
v_res_837_ = l___private_Lake_Load_Resolve_0__Lake_guardBySizeImpl(v_m_832_, v_00_u03b1_833_, v_inst_834_, v_inst_835_, v_as_836_);
lean_dec_ref(v_as_836_);
lean_dec(v_inst_835_);
return v_res_837_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__4(lean_object* v_resolve_838_, lean_object* v_pkg_839_, lean_object* v_dep_840_, lean_object* v_ws_841_, lean_object* v_toBind_842_, lean_object* v___f_843_, lean_object* v_____r_844_){
_start:
{
lean_object* v___x_845_; lean_object* v___x_846_; 
v___x_845_ = lean_apply_3(v_resolve_838_, v_pkg_839_, v_dep_840_, v_ws_841_);
v___x_846_ = lean_apply_4(v_toBind_842_, lean_box(0), lean_box(0), v___x_845_, v___f_843_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__3(lean_object* v_start_847_, lean_object* v_s_848_, lean_object* v_opts_849_, lean_object* v_leanOpts_850_, uint8_t v_reconfigure_851_, lean_object* v_inst_852_, lean_object* v_matDep_853_){
_start:
{
lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
v___x_854_ = lean_box(v_reconfigure_851_);
v___x_855_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep___boxed), 8, 6);
lean_closure_set(v___x_855_, 0, v_start_847_);
lean_closure_set(v___x_855_, 1, v_s_848_);
lean_closure_set(v___x_855_, 2, v_matDep_853_);
lean_closure_set(v___x_855_, 3, v_opts_849_);
lean_closure_set(v___x_855_, 4, v_leanOpts_850_);
lean_closure_set(v___x_855_, 5, v___x_854_);
v___x_856_ = lean_apply_2(v_inst_852_, lean_box(0), v___x_855_);
return v___x_856_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__3___boxed(lean_object* v_start_857_, lean_object* v_s_858_, lean_object* v_opts_859_, lean_object* v_leanOpts_860_, lean_object* v_reconfigure_861_, lean_object* v_inst_862_, lean_object* v_matDep_863_){
_start:
{
uint8_t v_reconfigure_boxed_864_; lean_object* v_res_865_; 
v_reconfigure_boxed_864_ = lean_unbox(v_reconfigure_861_);
v_res_865_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__3(v_start_857_, v_s_858_, v_opts_859_, v_leanOpts_860_, v_reconfigure_boxed_864_, v_inst_862_, v_matDep_863_);
return v_res_865_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__2(lean_object* v_dep_866_, lean_object* v_x_867_){
_start:
{
lean_object* v_baseName_868_; lean_object* v_name_869_; uint8_t v___x_870_; 
v_baseName_868_ = lean_ctor_get(v_x_867_, 1);
v_name_869_ = lean_ctor_get(v_dep_866_, 0);
v___x_870_ = lean_name_eq(v_baseName_868_, v_name_869_);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__2___boxed(lean_object* v_dep_871_, lean_object* v_x_872_){
_start:
{
uint8_t v_res_873_; lean_object* v_r_874_; 
v_res_873_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__2(v_dep_871_, v_x_872_);
lean_dec_ref(v_x_872_);
lean_dec_ref(v_dep_871_);
v_r_874_ = lean_box(v_res_873_);
return v_r_874_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__5(lean_object* v___f_875_, lean_object* v_____r_876_){
_start:
{
lean_object* v___x_877_; 
v___x_877_ = lean_apply_1(v___f_875_, v_____r_876_);
return v___x_877_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6(lean_object* v_toPure_879_, lean_object* v_start_880_, lean_object* v_leanOpts_881_, uint8_t v_reconfigure_882_, lean_object* v_inst_883_, lean_object* v_resolve_884_, lean_object* v_pkg_885_, lean_object* v_toBind_886_, lean_object* v_baseName_887_, lean_object* v_inst_888_, lean_object* v_dep_889_, lean_object* v_s_890_){
_start:
{
lean_object* v_ws_891_; lean_object* v_depIdxs_892_; lean_object* v_packages_893_; lean_object* v___f_894_; lean_object* v___x_895_; lean_object* v___x_896_; 
v_ws_891_ = lean_ctor_get(v_s_890_, 0);
lean_inc_ref(v_ws_891_);
v_depIdxs_892_ = lean_ctor_get(v_s_890_, 1);
v_packages_893_ = lean_ctor_get(v_ws_891_, 4);
lean_inc_ref(v_dep_889_);
v___f_894_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__2___boxed), 2, 1);
lean_closure_set(v___f_894_, 0, v_dep_889_);
v___x_895_ = lean_unsigned_to_nat(0u);
v___x_896_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_894_, v_packages_893_, v___x_895_);
if (lean_obj_tag(v___x_896_) == 1)
{
lean_object* v___x_898_; uint8_t v_isShared_899_; uint8_t v_isSharedCheck_906_; 
lean_inc_ref(v_depIdxs_892_);
lean_dec_ref(v_dep_889_);
lean_dec(v_inst_888_);
lean_dec(v_baseName_887_);
lean_dec(v_toBind_886_);
lean_dec_ref(v_pkg_885_);
lean_dec(v_resolve_884_);
lean_dec(v_inst_883_);
lean_dec_ref(v_leanOpts_881_);
lean_dec(v_start_880_);
v_isSharedCheck_906_ = !lean_is_exclusive(v_s_890_);
if (v_isSharedCheck_906_ == 0)
{
lean_object* v_unused_907_; lean_object* v_unused_908_; 
v_unused_907_ = lean_ctor_get(v_s_890_, 1);
lean_dec(v_unused_907_);
v_unused_908_ = lean_ctor_get(v_s_890_, 0);
lean_dec(v_unused_908_);
v___x_898_ = v_s_890_;
v_isShared_899_ = v_isSharedCheck_906_;
goto v_resetjp_897_;
}
else
{
lean_dec(v_s_890_);
v___x_898_ = lean_box(0);
v_isShared_899_ = v_isSharedCheck_906_;
goto v_resetjp_897_;
}
v_resetjp_897_:
{
lean_object* v_val_900_; lean_object* v___x_901_; lean_object* v___x_903_; 
v_val_900_ = lean_ctor_get(v___x_896_, 0);
lean_inc(v_val_900_);
lean_dec_ref_known(v___x_896_, 1);
v___x_901_ = lean_array_push(v_depIdxs_892_, v_val_900_);
if (v_isShared_899_ == 0)
{
lean_ctor_set(v___x_898_, 1, v___x_901_);
v___x_903_ = v___x_898_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v_ws_891_);
lean_ctor_set(v_reuseFailAlloc_905_, 1, v___x_901_);
v___x_903_ = v_reuseFailAlloc_905_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
lean_object* v___x_904_; 
v___x_904_ = lean_apply_2(v_toPure_879_, lean_box(0), v___x_903_);
return v___x_904_;
}
}
}
else
{
lean_object* v_name_909_; lean_object* v_opts_910_; lean_object* v___x_911_; lean_object* v___f_912_; lean_object* v___f_913_; uint8_t v___x_914_; 
lean_dec(v___x_896_);
lean_dec(v_toPure_879_);
v_name_909_ = lean_ctor_get(v_dep_889_, 0);
v_opts_910_ = lean_ctor_get(v_dep_889_, 4);
v___x_911_ = lean_box(v_reconfigure_882_);
lean_inc(v_opts_910_);
v___f_912_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__3___boxed), 7, 6);
lean_closure_set(v___f_912_, 0, v_start_880_);
lean_closure_set(v___f_912_, 1, v_s_890_);
lean_closure_set(v___f_912_, 2, v_opts_910_);
lean_closure_set(v___f_912_, 3, v_leanOpts_881_);
lean_closure_set(v___f_912_, 4, v___x_911_);
lean_closure_set(v___f_912_, 5, v_inst_883_);
lean_inc_ref(v___f_912_);
lean_inc(v_toBind_886_);
lean_inc_ref(v_ws_891_);
lean_inc_ref(v_dep_889_);
lean_inc_ref(v_pkg_885_);
lean_inc(v_resolve_884_);
v___f_913_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__4), 7, 6);
lean_closure_set(v___f_913_, 0, v_resolve_884_);
lean_closure_set(v___f_913_, 1, v_pkg_885_);
lean_closure_set(v___f_913_, 2, v_dep_889_);
lean_closure_set(v___f_913_, 3, v_ws_891_);
lean_closure_set(v___f_913_, 4, v_toBind_886_);
lean_closure_set(v___f_913_, 5, v___f_912_);
v___x_914_ = lean_name_eq(v_baseName_887_, v_name_909_);
if (v___x_914_ == 0)
{
lean_object* v___x_915_; lean_object* v___x_916_; 
lean_dec_ref(v___f_913_);
lean_dec(v_inst_888_);
lean_dec(v_baseName_887_);
v___x_915_ = lean_box(0);
v___x_916_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__4(v_resolve_884_, v_pkg_885_, v_dep_889_, v_ws_891_, v_toBind_886_, v___f_912_, v___x_915_);
return v___x_916_;
}
else
{
lean_object* v___f_917_; uint8_t v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; 
lean_dec_ref(v___f_912_);
lean_dec_ref(v_ws_891_);
lean_dec_ref(v_dep_889_);
lean_dec_ref(v_pkg_885_);
lean_dec(v_resolve_884_);
v___f_917_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__5), 2, 1);
lean_closure_set(v___f_917_, 0, v___f_913_);
v___x_918_ = 0;
v___x_919_ = l_Lean_Name_toString(v_baseName_887_, v___x_918_);
v___x_920_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_921_ = lean_string_append(v___x_919_, v___x_920_);
v___x_922_ = lean_apply_2(v_inst_888_, lean_box(0), v___x_921_);
v___x_923_ = lean_apply_4(v_toBind_886_, lean_box(0), lean_box(0), v___x_922_, v___f_917_);
return v___x_923_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___boxed(lean_object* v_toPure_924_, lean_object* v_start_925_, lean_object* v_leanOpts_926_, lean_object* v_reconfigure_927_, lean_object* v_inst_928_, lean_object* v_resolve_929_, lean_object* v_pkg_930_, lean_object* v_toBind_931_, lean_object* v_baseName_932_, lean_object* v_inst_933_, lean_object* v_dep_934_, lean_object* v_s_935_){
_start:
{
uint8_t v_reconfigure_boxed_936_; lean_object* v_res_937_; 
v_reconfigure_boxed_936_ = lean_unbox(v_reconfigure_927_);
v_res_937_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6(v_toPure_924_, v_start_925_, v_leanOpts_926_, v_reconfigure_boxed_936_, v_inst_928_, v_resolve_929_, v_pkg_930_, v_toBind_931_, v_baseName_932_, v_inst_933_, v_dep_934_, v_s_935_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__0___boxed(lean_object* v_next_938_, lean_object* v_inst_939_, lean_object* v_inst_940_, lean_object* v_inst_941_, lean_object* v_resolve_942_, lean_object* v_leanOpts_943_, lean_object* v_reconfigure_944_, lean_object* v_ws_945_, lean_object* v_____x_946_){
_start:
{
uint8_t v_reconfigure_boxed_947_; lean_object* v_res_948_; 
v_reconfigure_boxed_947_ = lean_unbox(v_reconfigure_944_);
v_res_948_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__0(v_next_938_, v_inst_939_, v_inst_940_, v_inst_941_, v_resolve_942_, v_leanOpts_943_, v_reconfigure_boxed_947_, v_ws_945_, v_____x_946_);
lean_dec(v_next_938_);
return v_res_948_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__1(lean_object* v_pkg_949_, lean_object* v_next_950_, lean_object* v_toPure_951_, lean_object* v_inst_952_, lean_object* v_inst_953_, lean_object* v_inst_954_, lean_object* v_resolve_955_, lean_object* v_leanOpts_956_, uint8_t v_reconfigure_957_, lean_object* v_toBind_958_, lean_object* v_____x_959_){
_start:
{
lean_object* v_ws_960_; lean_object* v_depIdxs_961_; lean_object* v_ws_962_; lean_object* v_packages_963_; lean_object* v___x_964_; uint8_t v___x_965_; 
v_ws_960_ = lean_ctor_get(v_____x_959_, 0);
lean_inc_ref(v_ws_960_);
v_depIdxs_961_ = lean_ctor_get(v_____x_959_, 1);
lean_inc_ref(v_depIdxs_961_);
lean_dec_ref(v_____x_959_);
v_ws_962_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_960_, v_pkg_949_, v_depIdxs_961_);
v_packages_963_ = lean_ctor_get(v_ws_962_, 4);
v___x_964_ = lean_array_get_size(v_packages_963_);
v___x_965_ = lean_nat_dec_lt(v_next_950_, v___x_964_);
if (v___x_965_ == 0)
{
lean_object* v___x_966_; 
lean_dec(v_toBind_958_);
lean_dec_ref(v_leanOpts_956_);
lean_dec(v_resolve_955_);
lean_dec(v_inst_954_);
lean_dec(v_inst_953_);
lean_dec_ref(v_inst_952_);
lean_dec(v_next_950_);
v___x_966_ = lean_apply_2(v_toPure_951_, lean_box(0), v_ws_962_);
return v___x_966_;
}
else
{
lean_object* v___x_967_; lean_object* v___f_968_; lean_object* v___x_969_; lean_object* v___x_970_; 
v___x_967_ = lean_box(v_reconfigure_957_);
v___f_968_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__0___boxed), 9, 8);
lean_closure_set(v___f_968_, 0, v_next_950_);
lean_closure_set(v___f_968_, 1, v_inst_952_);
lean_closure_set(v___f_968_, 2, v_inst_953_);
lean_closure_set(v___f_968_, 3, v_inst_954_);
lean_closure_set(v___f_968_, 4, v_resolve_955_);
lean_closure_set(v___f_968_, 5, v_leanOpts_956_);
lean_closure_set(v___f_968_, 6, v___x_967_);
lean_closure_set(v___f_968_, 7, v_ws_962_);
v___x_969_ = lean_apply_2(v_toPure_951_, lean_box(0), lean_box(0));
v___x_970_ = lean_apply_4(v_toBind_958_, lean_box(0), lean_box(0), v___x_969_, v___f_968_);
return v___x_970_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__1___boxed(lean_object* v_pkg_971_, lean_object* v_next_972_, lean_object* v_toPure_973_, lean_object* v_inst_974_, lean_object* v_inst_975_, lean_object* v_inst_976_, lean_object* v_resolve_977_, lean_object* v_leanOpts_978_, lean_object* v_reconfigure_979_, lean_object* v_toBind_980_, lean_object* v_____x_981_){
_start:
{
uint8_t v_reconfigure_boxed_982_; lean_object* v_res_983_; 
v_reconfigure_boxed_982_ = lean_unbox(v_reconfigure_979_);
v_res_983_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__1(v_pkg_971_, v_next_972_, v_toPure_973_, v_inst_974_, v_inst_975_, v_inst_976_, v_resolve_977_, v_leanOpts_978_, v_reconfigure_boxed_982_, v_toBind_980_, v_____x_981_);
return v_res_983_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(lean_object* v_inst_984_, lean_object* v_inst_985_, lean_object* v_inst_986_, lean_object* v_resolve_987_, lean_object* v_leanOpts_988_, uint8_t v_reconfigure_989_, lean_object* v_ws_990_, lean_object* v_i_991_, lean_object* v_next_992_){
_start:
{
lean_object* v_packages_993_; lean_object* v_pkg_994_; lean_object* v_toApplicative_995_; lean_object* v_baseName_996_; lean_object* v_depConfigs_997_; lean_object* v_toBind_998_; lean_object* v_toPure_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v_s_1002_; lean_object* v___x_1003_; lean_object* v___f_1004_; lean_object* v___x_1005_; uint8_t v___x_1006_; 
v_packages_993_ = lean_ctor_get(v_ws_990_, 4);
lean_inc_ref(v_packages_993_);
v_pkg_994_ = lean_array_fget(v_packages_993_, v_i_991_);
v_toApplicative_995_ = lean_ctor_get(v_inst_984_, 0);
v_baseName_996_ = lean_ctor_get(v_pkg_994_, 1);
lean_inc(v_baseName_996_);
v_depConfigs_997_ = lean_ctor_get(v_pkg_994_, 12);
lean_inc_ref(v_depConfigs_997_);
v_toBind_998_ = lean_ctor_get(v_inst_984_, 1);
lean_inc_n(v_toBind_998_, 2);
v_toPure_999_ = lean_ctor_get(v_toApplicative_995_, 1);
v___x_1000_ = lean_array_get_size(v_depConfigs_997_);
v___x_1001_ = lean_mk_empty_array_with_capacity(v___x_1000_);
v_s_1002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_1002_, 0, v_ws_990_);
lean_ctor_set(v_s_1002_, 1, v___x_1001_);
v___x_1003_ = lean_box(v_reconfigure_989_);
lean_inc_ref(v_leanOpts_988_);
lean_inc(v_resolve_987_);
lean_inc(v_inst_986_);
lean_inc(v_inst_985_);
lean_inc_ref(v_inst_984_);
lean_inc(v_toPure_999_);
lean_inc(v_pkg_994_);
v___f_1004_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__1___boxed), 11, 10);
lean_closure_set(v___f_1004_, 0, v_pkg_994_);
lean_closure_set(v___f_1004_, 1, v_next_992_);
lean_closure_set(v___f_1004_, 2, v_toPure_999_);
lean_closure_set(v___f_1004_, 3, v_inst_984_);
lean_closure_set(v___f_1004_, 4, v_inst_985_);
lean_closure_set(v___f_1004_, 5, v_inst_986_);
lean_closure_set(v___f_1004_, 6, v_resolve_987_);
lean_closure_set(v___f_1004_, 7, v_leanOpts_988_);
lean_closure_set(v___f_1004_, 8, v___x_1003_);
lean_closure_set(v___f_1004_, 9, v_toBind_998_);
v___x_1005_ = lean_unsigned_to_nat(0u);
v___x_1006_ = lean_nat_dec_lt(v___x_1005_, v___x_1000_);
if (v___x_1006_ == 0)
{
lean_object* v___x_1007_; lean_object* v___x_1008_; 
lean_inc(v_toPure_999_);
lean_dec_ref(v_depConfigs_997_);
lean_dec(v_baseName_996_);
lean_dec(v_pkg_994_);
lean_dec_ref(v_packages_993_);
lean_dec_ref(v_leanOpts_988_);
lean_dec(v_resolve_987_);
lean_dec(v_inst_986_);
lean_dec(v_inst_985_);
lean_dec_ref(v_inst_984_);
v___x_1007_ = lean_apply_2(v_toPure_999_, lean_box(0), v_s_1002_);
v___x_1008_ = lean_apply_4(v_toBind_998_, lean_box(0), lean_box(0), v___x_1007_, v___f_1004_);
return v___x_1008_;
}
else
{
lean_object* v_start_1009_; lean_object* v___x_1010_; lean_object* v___f_1011_; size_t v___x_1012_; size_t v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; 
v_start_1009_ = lean_array_get_size(v_packages_993_);
lean_dec_ref(v_packages_993_);
v___x_1010_ = lean_box(v_reconfigure_989_);
lean_inc(v_toBind_998_);
lean_inc(v_toPure_999_);
v___f_1011_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___boxed), 12, 10);
lean_closure_set(v___f_1011_, 0, v_toPure_999_);
lean_closure_set(v___f_1011_, 1, v_start_1009_);
lean_closure_set(v___f_1011_, 2, v_leanOpts_988_);
lean_closure_set(v___f_1011_, 3, v___x_1010_);
lean_closure_set(v___f_1011_, 4, v_inst_986_);
lean_closure_set(v___f_1011_, 5, v_resolve_987_);
lean_closure_set(v___f_1011_, 6, v_pkg_994_);
lean_closure_set(v___f_1011_, 7, v_toBind_998_);
lean_closure_set(v___f_1011_, 8, v_baseName_996_);
lean_closure_set(v___f_1011_, 9, v_inst_985_);
v___x_1012_ = lean_usize_of_nat(v___x_1000_);
v___x_1013_ = ((size_t)0ULL);
v___x_1014_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_984_, v___f_1011_, v_depConfigs_997_, v___x_1012_, v___x_1013_, v_s_1002_);
v___x_1015_ = lean_apply_4(v_toBind_998_, lean_box(0), lean_box(0), v___x_1014_, v___f_1004_);
return v___x_1015_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__0(lean_object* v_next_1016_, lean_object* v_inst_1017_, lean_object* v_inst_1018_, lean_object* v_inst_1019_, lean_object* v_resolve_1020_, lean_object* v_leanOpts_1021_, uint8_t v_reconfigure_1022_, lean_object* v_ws_1023_, lean_object* v_____x_1024_){
_start:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1025_ = lean_unsigned_to_nat(1u);
v___x_1026_ = lean_nat_add(v_next_1016_, v___x_1025_);
v___x_1027_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(v_inst_1017_, v_inst_1018_, v_inst_1019_, v_resolve_1020_, v_leanOpts_1021_, v_reconfigure_1022_, v_ws_1023_, v_next_1016_, v___x_1026_);
return v___x_1027_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___boxed(lean_object* v_inst_1028_, lean_object* v_inst_1029_, lean_object* v_inst_1030_, lean_object* v_resolve_1031_, lean_object* v_leanOpts_1032_, lean_object* v_reconfigure_1033_, lean_object* v_ws_1034_, lean_object* v_i_1035_, lean_object* v_next_1036_){
_start:
{
uint8_t v_reconfigure_boxed_1037_; lean_object* v_res_1038_; 
v_reconfigure_boxed_1037_ = lean_unbox(v_reconfigure_1033_);
v_res_1038_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(v_inst_1028_, v_inst_1029_, v_inst_1030_, v_resolve_1031_, v_leanOpts_1032_, v_reconfigure_boxed_1037_, v_ws_1034_, v_i_1035_, v_next_1036_);
lean_dec(v_i_1035_);
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go(lean_object* v_m_1039_, lean_object* v_inst_1040_, lean_object* v_inst_1041_, lean_object* v_inst_1042_, lean_object* v_resolve_1043_, lean_object* v_leanOpts_1044_, uint8_t v_reconfigure_1045_, lean_object* v_ws_1046_, lean_object* v_i_1047_, lean_object* v_i__lt_1048_, lean_object* v_next_1049_, lean_object* v_lt__next_1050_){
_start:
{
lean_object* v___x_1051_; 
v___x_1051_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(v_inst_1040_, v_inst_1041_, v_inst_1042_, v_resolve_1043_, v_leanOpts_1044_, v_reconfigure_1045_, v_ws_1046_, v_i_1047_, v_next_1049_);
return v___x_1051_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___boxed(lean_object* v_m_1052_, lean_object* v_inst_1053_, lean_object* v_inst_1054_, lean_object* v_inst_1055_, lean_object* v_resolve_1056_, lean_object* v_leanOpts_1057_, lean_object* v_reconfigure_1058_, lean_object* v_ws_1059_, lean_object* v_i_1060_, lean_object* v_i__lt_1061_, lean_object* v_next_1062_, lean_object* v_lt__next_1063_){
_start:
{
uint8_t v_reconfigure_boxed_1064_; lean_object* v_res_1065_; 
v_reconfigure_boxed_1064_ = lean_unbox(v_reconfigure_1058_);
v_res_1065_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go(v_m_1052_, v_inst_1053_, v_inst_1054_, v_inst_1055_, v_resolve_1056_, v_leanOpts_1057_, v_reconfigure_boxed_1064_, v_ws_1059_, v_i_1060_, v_i__lt_1061_, v_next_1062_, v_lt__next_1063_);
lean_dec(v_i_1060_);
return v_res_1065_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg(lean_object* v_inst_1067_, lean_object* v_inst_1068_, lean_object* v_inst_1069_, lean_object* v_ws_1070_, lean_object* v_resolve_1071_, lean_object* v_root_1072_, lean_object* v_next_1073_, lean_object* v_leanOpts_1074_, uint8_t v_reconfigure_1075_){
_start:
{
lean_object* v_toApplicative_1076_; lean_object* v_toFunctor_1077_; lean_object* v_map_1078_; lean_object* v___f_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; 
v_toApplicative_1076_ = lean_ctor_get(v_inst_1067_, 0);
v_toFunctor_1077_ = lean_ctor_get(v_toApplicative_1076_, 0);
v_map_1078_ = lean_ctor_get(v_toFunctor_1077_, 0);
lean_inc(v_map_1078_);
v___f_1079_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___closed__0));
v___x_1080_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(v_inst_1067_, v_inst_1068_, v_inst_1069_, v_resolve_1071_, v_leanOpts_1074_, v_reconfigure_1075_, v_ws_1070_, v_root_1072_, v_next_1073_);
v___x_1081_ = lean_apply_4(v_map_1078_, lean_box(0), lean_box(0), v___f_1079_, v___x_1080_);
return v___x_1081_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___boxed(lean_object* v_inst_1082_, lean_object* v_inst_1083_, lean_object* v_inst_1084_, lean_object* v_ws_1085_, lean_object* v_resolve_1086_, lean_object* v_root_1087_, lean_object* v_next_1088_, lean_object* v_leanOpts_1089_, lean_object* v_reconfigure_1090_){
_start:
{
uint8_t v_reconfigure_boxed_1091_; lean_object* v_res_1092_; 
v_reconfigure_boxed_1091_ = lean_unbox(v_reconfigure_1090_);
v_res_1092_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg(v_inst_1082_, v_inst_1083_, v_inst_1084_, v_ws_1085_, v_resolve_1086_, v_root_1087_, v_next_1088_, v_leanOpts_1089_, v_reconfigure_boxed_1091_);
lean_dec(v_root_1087_);
return v_res_1092_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore(lean_object* v_m_1093_, lean_object* v_inst_1094_, lean_object* v_inst_1095_, lean_object* v_inst_1096_, lean_object* v_ws_1097_, lean_object* v_resolve_1098_, lean_object* v_root_1099_, lean_object* v_root__lt_1100_, lean_object* v_next_1101_, lean_object* v_next__lt_1102_, lean_object* v_leanOpts_1103_, uint8_t v_reconfigure_1104_){
_start:
{
lean_object* v_toApplicative_1105_; lean_object* v_toFunctor_1106_; lean_object* v_map_1107_; lean_object* v___f_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; 
v_toApplicative_1105_ = lean_ctor_get(v_inst_1094_, 0);
v_toFunctor_1106_ = lean_ctor_get(v_toApplicative_1105_, 0);
v_map_1107_ = lean_ctor_get(v_toFunctor_1106_, 0);
lean_inc(v_map_1107_);
v___f_1108_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___closed__0));
v___x_1109_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(v_inst_1094_, v_inst_1095_, v_inst_1096_, v_resolve_1098_, v_leanOpts_1103_, v_reconfigure_1104_, v_ws_1097_, v_root_1099_, v_next_1101_);
v___x_1110_ = lean_apply_4(v_map_1107_, lean_box(0), lean_box(0), v___f_1108_, v___x_1109_);
return v___x_1110_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___boxed(lean_object* v_m_1111_, lean_object* v_inst_1112_, lean_object* v_inst_1113_, lean_object* v_inst_1114_, lean_object* v_ws_1115_, lean_object* v_resolve_1116_, lean_object* v_root_1117_, lean_object* v_root__lt_1118_, lean_object* v_next_1119_, lean_object* v_next__lt_1120_, lean_object* v_leanOpts_1121_, lean_object* v_reconfigure_1122_){
_start:
{
uint8_t v_reconfigure_boxed_1123_; lean_object* v_res_1124_; 
v_reconfigure_boxed_1123_ = lean_unbox(v_reconfigure_1122_);
v_res_1124_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore(v_m_1111_, v_inst_1112_, v_inst_1113_, v_inst_1114_, v_ws_1115_, v_resolve_1116_, v_root_1117_, v_root__lt_1118_, v_next_1119_, v_next__lt_1120_, v_leanOpts_1121_, v_reconfigure_boxed_1123_);
lean_dec(v_root_1117_);
return v_res_1124_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_UpdateT_run___redArg(lean_object* v_x_1125_, lean_object* v_init_1126_){
_start:
{
lean_object* v___x_1127_; 
v___x_1127_ = lean_apply_1(v_x_1125_, v_init_1126_);
return v___x_1127_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_UpdateT_run(lean_object* v_m_1128_, lean_object* v_00_u03b1_1129_, lean_object* v_x_1130_, lean_object* v_init_1131_){
_start:
{
lean_object* v___x_1132_; 
v___x_1132_ = lean_apply_1(v_x_1130_, v_init_1131_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2(lean_object* v_as_1133_, size_t v_i_1134_, size_t v_stop_1135_, lean_object* v_b_1136_){
_start:
{
uint8_t v___x_1137_; 
v___x_1137_ = lean_usize_dec_eq(v_i_1134_, v_stop_1135_);
if (v___x_1137_ == 0)
{
lean_object* v___x_1138_; lean_object* v_name_1139_; lean_object* v___x_1140_; size_t v___x_1141_; size_t v___x_1142_; 
v___x_1138_ = lean_array_uget_borrowed(v_as_1133_, v_i_1134_);
v_name_1139_ = lean_ctor_get(v___x_1138_, 0);
lean_inc(v_name_1139_);
v___x_1140_ = l_Lean_NameSet_insert(v_b_1136_, v_name_1139_);
v___x_1141_ = ((size_t)1ULL);
v___x_1142_ = lean_usize_add(v_i_1134_, v___x_1141_);
v_i_1134_ = v___x_1142_;
v_b_1136_ = v___x_1140_;
goto _start;
}
else
{
return v_b_1136_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2___boxed(lean_object* v_as_1144_, lean_object* v_i_1145_, lean_object* v_stop_1146_, lean_object* v_b_1147_){
_start:
{
size_t v_i_boxed_1148_; size_t v_stop_boxed_1149_; lean_object* v_res_1150_; 
v_i_boxed_1148_ = lean_unbox_usize(v_i_1145_);
lean_dec(v_i_1145_);
v_stop_boxed_1149_ = lean_unbox_usize(v_stop_1146_);
lean_dec(v_stop_1146_);
v_res_1150_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2(v_as_1144_, v_i_boxed_1148_, v_stop_boxed_1149_, v_b_1147_);
lean_dec_ref(v_as_1144_);
return v_res_1150_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(lean_object* v_as_1151_, size_t v_sz_1152_, size_t v_i_1153_, lean_object* v_b_1154_, lean_object* v___y_1155_){
_start:
{
uint8_t v___x_1157_; 
v___x_1157_ = lean_usize_dec_lt(v_i_1153_, v_sz_1152_);
if (v___x_1157_ == 0)
{
lean_object* v___x_1158_; lean_object* v___x_1159_; 
v___x_1158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1158_, 0, v_b_1154_);
lean_ctor_set(v___x_1158_, 1, v___y_1155_);
v___x_1159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1158_);
return v___x_1159_;
}
else
{
lean_object* v_a_1160_; lean_object* v_name_1161_; lean_object* v___x_1162_; size_t v___x_1163_; size_t v___x_1164_; 
v_a_1160_ = lean_array_uget_borrowed(v_as_1151_, v_i_1153_);
v_name_1161_ = lean_ctor_get(v_a_1160_, 0);
lean_inc(v_name_1161_);
v___x_1162_ = l_Lean_NameSet_insert(v_b_1154_, v_name_1161_);
v___x_1163_ = ((size_t)1ULL);
v___x_1164_ = lean_usize_add(v_i_1153_, v___x_1163_);
v_i_1153_ = v___x_1164_;
v_b_1154_ = v___x_1162_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg___boxed(lean_object* v_as_1166_, lean_object* v_sz_1167_, lean_object* v_i_1168_, lean_object* v_b_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_){
_start:
{
size_t v_sz_boxed_1172_; size_t v_i_boxed_1173_; lean_object* v_res_1174_; 
v_sz_boxed_1172_ = lean_unbox_usize(v_sz_1167_);
lean_dec(v_sz_1167_);
v_i_boxed_1173_ = lean_unbox_usize(v_i_1168_);
lean_dec(v_i_1168_);
v_res_1174_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(v_as_1166_, v_sz_boxed_1172_, v_i_boxed_1173_, v_b_1169_, v___y_1170_);
lean_dec_ref(v_as_1166_);
return v_res_1174_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(lean_object* v_fst_1177_, lean_object* v_init_1178_, lean_object* v_x_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_){
_start:
{
if (lean_obj_tag(v_x_1179_) == 0)
{
lean_object* v_k_1183_; lean_object* v_l_1184_; lean_object* v_r_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; 
v_k_1183_ = lean_ctor_get(v_x_1179_, 1);
lean_inc(v_k_1183_);
v_l_1184_ = lean_ctor_get(v_x_1179_, 3);
lean_inc(v_l_1184_);
v_r_1185_ = lean_ctor_get(v_x_1179_, 4);
lean_inc(v_r_1185_);
lean_dec_ref_known(v_x_1179_, 5);
v___x_1186_ = lean_box(0);
v___x_1187_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(v_fst_1177_, v_init_1178_, v_l_1184_, v___y_1180_, v___y_1181_);
if (lean_obj_tag(v___x_1187_) == 0)
{
lean_object* v_a_1188_; lean_object* v___x_1190_; uint8_t v_isShared_1191_; uint8_t v_isSharedCheck_1206_; 
v_a_1188_ = lean_ctor_get(v___x_1187_, 0);
v_isSharedCheck_1206_ = !lean_is_exclusive(v___x_1187_);
if (v_isSharedCheck_1206_ == 0)
{
v___x_1190_ = v___x_1187_;
v_isShared_1191_ = v_isSharedCheck_1206_;
goto v_resetjp_1189_;
}
else
{
lean_inc(v_a_1188_);
lean_dec(v___x_1187_);
v___x_1190_ = lean_box(0);
v_isShared_1191_ = v_isSharedCheck_1206_;
goto v_resetjp_1189_;
}
v_resetjp_1189_:
{
lean_object* v_snd_1192_; uint8_t v___x_1193_; 
v_snd_1192_ = lean_ctor_get(v_a_1188_, 1);
lean_inc(v_snd_1192_);
lean_dec(v_a_1188_);
v___x_1193_ = l_Lean_NameSet_contains(v_fst_1177_, v_k_1183_);
if (v___x_1193_ == 0)
{
lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; uint8_t v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1203_; 
lean_dec(v_snd_1192_);
lean_dec(v_r_1185_);
v___x_1194_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__0));
v___x_1195_ = l_Lean_Name_toString(v_k_1183_, v___x_1193_);
v___x_1196_ = lean_string_append(v___x_1194_, v___x_1195_);
lean_dec_ref(v___x_1195_);
v___x_1197_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__1));
v___x_1198_ = lean_string_append(v___x_1196_, v___x_1197_);
v___x_1199_ = 3;
v___x_1200_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1200_, 0, v___x_1198_);
lean_ctor_set_uint8(v___x_1200_, sizeof(void*)*1, v___x_1199_);
lean_inc_ref(v___y_1181_);
v___x_1201_ = lean_apply_2(v___y_1181_, v___x_1200_, lean_box(0));
if (v_isShared_1191_ == 0)
{
lean_ctor_set_tag(v___x_1190_, 1);
lean_ctor_set(v___x_1190_, 0, v___x_1186_);
v___x_1203_ = v___x_1190_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v___x_1186_);
v___x_1203_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
return v___x_1203_;
}
}
else
{
lean_del_object(v___x_1190_);
lean_dec(v_k_1183_);
v_init_1178_ = v___x_1186_;
v_x_1179_ = v_r_1185_;
v___y_1180_ = v_snd_1192_;
goto _start;
}
}
}
else
{
lean_dec(v_r_1185_);
lean_dec(v_k_1183_);
return v___x_1187_;
}
}
else
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1207_, 0, v_init_1178_);
v___x_1208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1208_, 0, v___x_1207_);
lean_ctor_set(v___x_1208_, 1, v___y_1180_);
v___x_1209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1209_, 0, v___x_1208_);
return v___x_1209_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___boxed(lean_object* v_fst_1210_, lean_object* v_init_1211_, lean_object* v_x_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_){
_start:
{
lean_object* v_res_1216_; 
v_res_1216_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(v_fst_1210_, v_init_1211_, v_x_1212_, v___y_1213_, v___y_1214_);
lean_dec_ref(v___y_1214_);
lean_dec(v_fst_1210_);
return v_res_1216_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(lean_object* v_toUpdate_1217_, lean_object* v_depConfigs_1218_, lean_object* v___x_1219_, lean_object* v_entries_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_){
_start:
{
lean_object* v___y_1225_; 
if (lean_obj_tag(v_toUpdate_1217_) == 0)
{
lean_object* v___x_1267_; lean_object* v___x_1268_; uint8_t v___x_1269_; 
v___x_1267_ = l_Lean_NameSet_empty;
v___x_1268_ = lean_array_get_size(v_depConfigs_1218_);
v___x_1269_ = lean_nat_dec_lt(v___x_1219_, v___x_1268_);
if (v___x_1269_ == 0)
{
v___y_1225_ = v___x_1267_;
goto v___jp_1224_;
}
else
{
size_t v___x_1270_; size_t v___x_1271_; lean_object* v___x_1272_; 
v___x_1270_ = ((size_t)0ULL);
v___x_1271_ = lean_usize_of_nat(v___x_1268_);
v___x_1272_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2(v_depConfigs_1218_, v___x_1270_, v___x_1271_, v___x_1267_);
v___y_1225_ = v___x_1272_;
goto v___jp_1224_;
}
}
else
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; 
v___x_1273_ = lean_box(0);
v___x_1274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1273_);
lean_ctor_set(v___x_1274_, 1, v___y_1221_);
v___x_1275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1275_, 0, v___x_1274_);
return v___x_1275_;
}
v___jp_1224_:
{
size_t v_sz_1226_; size_t v___x_1227_; lean_object* v___x_1228_; 
v_sz_1226_ = lean_array_size(v_entries_1220_);
v___x_1227_ = ((size_t)0ULL);
v___x_1228_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(v_entries_1220_, v_sz_1226_, v___x_1227_, v___y_1225_, v___y_1221_);
if (lean_obj_tag(v___x_1228_) == 0)
{
lean_object* v_a_1229_; lean_object* v_fst_1230_; lean_object* v_snd_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
v_a_1229_ = lean_ctor_get(v___x_1228_, 0);
lean_inc(v_a_1229_);
lean_dec_ref_known(v___x_1228_, 1);
v_fst_1230_ = lean_ctor_get(v_a_1229_, 0);
lean_inc(v_fst_1230_);
v_snd_1231_ = lean_ctor_get(v_a_1229_, 1);
lean_inc(v_snd_1231_);
lean_dec(v_a_1229_);
v___x_1232_ = lean_box(0);
v___x_1233_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(v_fst_1230_, v___x_1232_, v_toUpdate_1217_, v_snd_1231_, v___y_1222_);
lean_dec(v_fst_1230_);
if (lean_obj_tag(v___x_1233_) == 0)
{
lean_object* v_a_1234_; lean_object* v___x_1236_; uint8_t v_isShared_1237_; uint8_t v_isSharedCheck_1250_; 
v_a_1234_ = lean_ctor_get(v___x_1233_, 0);
v_isSharedCheck_1250_ = !lean_is_exclusive(v___x_1233_);
if (v_isSharedCheck_1250_ == 0)
{
v___x_1236_ = v___x_1233_;
v_isShared_1237_ = v_isSharedCheck_1250_;
goto v_resetjp_1235_;
}
else
{
lean_inc(v_a_1234_);
lean_dec(v___x_1233_);
v___x_1236_ = lean_box(0);
v_isShared_1237_ = v_isSharedCheck_1250_;
goto v_resetjp_1235_;
}
v_resetjp_1235_:
{
lean_object* v_snd_1238_; lean_object* v___x_1240_; uint8_t v_isShared_1241_; uint8_t v_isSharedCheck_1248_; 
v_snd_1238_ = lean_ctor_get(v_a_1234_, 1);
v_isSharedCheck_1248_ = !lean_is_exclusive(v_a_1234_);
if (v_isSharedCheck_1248_ == 0)
{
lean_object* v_unused_1249_; 
v_unused_1249_ = lean_ctor_get(v_a_1234_, 0);
lean_dec(v_unused_1249_);
v___x_1240_ = v_a_1234_;
v_isShared_1241_ = v_isSharedCheck_1248_;
goto v_resetjp_1239_;
}
else
{
lean_inc(v_snd_1238_);
lean_dec(v_a_1234_);
v___x_1240_ = lean_box(0);
v_isShared_1241_ = v_isSharedCheck_1248_;
goto v_resetjp_1239_;
}
v_resetjp_1239_:
{
lean_object* v___x_1243_; 
if (v_isShared_1241_ == 0)
{
lean_ctor_set(v___x_1240_, 0, v___x_1232_);
v___x_1243_ = v___x_1240_;
goto v_reusejp_1242_;
}
else
{
lean_object* v_reuseFailAlloc_1247_; 
v_reuseFailAlloc_1247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1247_, 0, v___x_1232_);
lean_ctor_set(v_reuseFailAlloc_1247_, 1, v_snd_1238_);
v___x_1243_ = v_reuseFailAlloc_1247_;
goto v_reusejp_1242_;
}
v_reusejp_1242_:
{
lean_object* v___x_1245_; 
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 0, v___x_1243_);
v___x_1245_ = v___x_1236_;
goto v_reusejp_1244_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v___x_1243_);
v___x_1245_ = v_reuseFailAlloc_1246_;
goto v_reusejp_1244_;
}
v_reusejp_1244_:
{
return v___x_1245_;
}
}
}
}
}
else
{
lean_object* v_a_1251_; lean_object* v___x_1253_; uint8_t v_isShared_1254_; uint8_t v_isSharedCheck_1258_; 
v_a_1251_ = lean_ctor_get(v___x_1233_, 0);
v_isSharedCheck_1258_ = !lean_is_exclusive(v___x_1233_);
if (v_isSharedCheck_1258_ == 0)
{
v___x_1253_ = v___x_1233_;
v_isShared_1254_ = v_isSharedCheck_1258_;
goto v_resetjp_1252_;
}
else
{
lean_inc(v_a_1251_);
lean_dec(v___x_1233_);
v___x_1253_ = lean_box(0);
v_isShared_1254_ = v_isSharedCheck_1258_;
goto v_resetjp_1252_;
}
v_resetjp_1252_:
{
lean_object* v___x_1256_; 
if (v_isShared_1254_ == 0)
{
v___x_1256_ = v___x_1253_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v_a_1251_);
v___x_1256_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
return v___x_1256_;
}
}
}
}
else
{
lean_object* v_a_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1266_; 
lean_dec(v_toUpdate_1217_);
v_a_1259_ = lean_ctor_get(v___x_1228_, 0);
v_isSharedCheck_1266_ = !lean_is_exclusive(v___x_1228_);
if (v_isSharedCheck_1266_ == 0)
{
v___x_1261_ = v___x_1228_;
v_isShared_1262_ = v_isSharedCheck_1266_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_a_1259_);
lean_dec(v___x_1228_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1266_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
lean_object* v___x_1264_; 
if (v_isShared_1262_ == 0)
{
v___x_1264_ = v___x_1261_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v_a_1259_);
v___x_1264_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
return v___x_1264_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0___boxed(lean_object* v_toUpdate_1276_, lean_object* v_depConfigs_1277_, lean_object* v___x_1278_, lean_object* v_entries_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
lean_object* v_res_1283_; 
v_res_1283_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_1276_, v_depConfigs_1277_, v___x_1278_, v_entries_1279_, v___y_1280_, v___y_1281_);
lean_dec_ref(v___y_1281_);
lean_dec_ref(v_entries_1279_);
lean_dec(v___x_1278_);
lean_dec_ref(v_depConfigs_1277_);
return v_res_1283_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(lean_object* v_as_1284_, size_t v_i_1285_, size_t v_stop_1286_, lean_object* v_b_1287_, lean_object* v___y_1288_){
_start:
{
uint8_t v___x_1290_; 
v___x_1290_ = lean_usize_dec_eq(v_i_1285_, v_stop_1286_);
if (v___x_1290_ == 0)
{
lean_object* v___x_1291_; lean_object* v___x_1292_; size_t v___x_1293_; size_t v___x_1294_; 
v___x_1291_ = lean_array_uget_borrowed(v_as_1284_, v_i_1285_);
lean_inc_ref(v___y_1288_);
lean_inc(v___x_1291_);
v___x_1292_ = lean_apply_2(v___y_1288_, v___x_1291_, lean_box(0));
v___x_1293_ = ((size_t)1ULL);
v___x_1294_ = lean_usize_add(v_i_1285_, v___x_1293_);
v_i_1285_ = v___x_1294_;
v_b_1287_ = v___x_1292_;
goto _start;
}
else
{
lean_object* v___x_1296_; 
v___x_1296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1296_, 0, v_b_1287_);
return v___x_1296_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3___boxed(lean_object* v_as_1297_, lean_object* v_i_1298_, lean_object* v_stop_1299_, lean_object* v_b_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_){
_start:
{
size_t v_i_boxed_1303_; size_t v_stop_boxed_1304_; lean_object* v_res_1305_; 
v_i_boxed_1303_ = lean_unbox_usize(v_i_1298_);
lean_dec(v_i_1298_);
v_stop_boxed_1304_ = lean_unbox_usize(v_stop_1299_);
lean_dec(v_stop_1299_);
v_res_1305_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_as_1297_, v_i_boxed_1303_, v_stop_boxed_1304_, v_b_1300_, v___y_1301_);
lean_dec_ref(v___y_1301_);
lean_dec_ref(v_as_1297_);
return v_res_1305_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(lean_object* v_toUpdate_1306_, lean_object* v_as_1307_, size_t v_i_1308_, size_t v_stop_1309_, lean_object* v_b_1310_, lean_object* v___y_1311_){
_start:
{
lean_object* v_fst_1314_; lean_object* v_snd_1315_; uint8_t v___x_1321_; 
v___x_1321_ = lean_usize_dec_eq(v_i_1308_, v_stop_1309_);
if (v___x_1321_ == 0)
{
lean_object* v___x_1322_; uint8_t v_inherited_1323_; 
v___x_1322_ = lean_array_uget_borrowed(v_as_1307_, v_i_1308_);
v_inherited_1323_ = lean_ctor_get_uint8(v___x_1322_, sizeof(void*)*5);
if (v_inherited_1323_ == 0)
{
lean_object* v_name_1324_; uint8_t v___x_1325_; 
v_name_1324_ = lean_ctor_get(v___x_1322_, 0);
v___x_1325_ = l_Lean_NameSet_contains(v_toUpdate_1306_, v_name_1324_);
if (v___x_1325_ == 0)
{
lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1326_ = lean_box(0);
lean_inc(v___x_1322_);
lean_inc(v_name_1324_);
v___x_1327_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1324_, v___x_1322_, v___y_1311_);
v_fst_1314_ = v___x_1326_;
v_snd_1315_ = v___x_1327_;
goto v___jp_1313_;
}
else
{
goto v___jp_1319_;
}
}
else
{
goto v___jp_1319_;
}
}
else
{
lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1328_, 0, v_b_1310_);
lean_ctor_set(v___x_1328_, 1, v___y_1311_);
v___x_1329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1329_, 0, v___x_1328_);
return v___x_1329_;
}
v___jp_1313_:
{
size_t v___x_1316_; size_t v___x_1317_; 
v___x_1316_ = ((size_t)1ULL);
v___x_1317_ = lean_usize_add(v_i_1308_, v___x_1316_);
v_i_1308_ = v___x_1317_;
v_b_1310_ = v_fst_1314_;
v___y_1311_ = v_snd_1315_;
goto _start;
}
v___jp_1319_:
{
lean_object* v___x_1320_; 
v___x_1320_ = lean_box(0);
v_fst_1314_ = v___x_1320_;
v_snd_1315_ = v___y_1311_;
goto v___jp_1313_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg___boxed(lean_object* v_toUpdate_1330_, lean_object* v_as_1331_, lean_object* v_i_1332_, lean_object* v_stop_1333_, lean_object* v_b_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_){
_start:
{
size_t v_i_boxed_1337_; size_t v_stop_boxed_1338_; lean_object* v_res_1339_; 
v_i_boxed_1337_ = lean_unbox_usize(v_i_1332_);
lean_dec(v_i_1332_);
v_stop_boxed_1338_ = lean_unbox_usize(v_stop_1333_);
lean_dec(v_stop_1333_);
v_res_1339_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_1330_, v_as_1331_, v_i_boxed_1337_, v_stop_boxed_1338_, v_b_1334_, v___y_1335_);
lean_dec_ref(v_as_1331_);
lean_dec(v_toUpdate_1330_);
return v_res_1339_;
}
}
static lean_object* _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5(void){
_start:
{
lean_object* v___x_1346_; lean_object* v___x_1347_; 
v___x_1346_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_1347_ = lean_array_get_size(v___x_1346_);
return v___x_1347_;
}
}
static uint8_t _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6(void){
_start:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; uint8_t v___x_1350_; 
v___x_1348_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5);
v___x_1349_ = lean_unsigned_to_nat(0u);
v___x_1350_ = lean_nat_dec_lt(v___x_1349_, v___x_1348_);
return v___x_1350_;
}
}
static size_t _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7(void){
_start:
{
lean_object* v___x_1351_; size_t v___x_1352_; 
v___x_1351_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5);
v___x_1352_ = lean_usize_of_nat(v___x_1351_);
return v___x_1352_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest(lean_object* v_ws_1355_, lean_object* v_toUpdate_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_){
_start:
{
lean_object* v___y_1361_; lean_object* v___y_1366_; lean_object* v_fst_1367_; lean_object* v_snd_1368_; lean_object* v_packages_1387_; lean_object* v___x_1388_; lean_object* v___y_1390_; lean_object* v___y_1391_; lean_object* v___y_1392_; lean_object* v_val_1393_; lean_object* v___y_1409_; lean_object* v___y_1410_; lean_object* v___y_1411_; lean_object* v_a_1412_; lean_object* v___x_1414_; lean_object* v_baseName_1415_; lean_object* v_dir_1416_; lean_object* v_config_1417_; lean_object* v_relManifestFile_1418_; lean_object* v_depConfigs_1419_; lean_object* v___y_1421_; lean_object* v___y_1422_; lean_object* v___y_1423_; uint8_t v_fst_1424_; lean_object* v_snd_1425_; lean_object* v_packagesDir_x3f_1456_; lean_object* v___y_1457_; lean_object* v___y_1458_; uint8_t v___x_1479_; lean_object* v_rootName_1480_; lean_object* v_fst_1482_; lean_object* v_snd_1483_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v_val_1550_; lean_object* v___x_1564_; 
v_packages_1387_ = lean_ctor_get(v_ws_1355_, 4);
v___x_1388_ = lean_unsigned_to_nat(0u);
v___x_1414_ = lean_array_fget_borrowed(v_packages_1387_, v___x_1388_);
v_baseName_1415_ = lean_ctor_get(v___x_1414_, 1);
v_dir_1416_ = lean_ctor_get(v___x_1414_, 4);
v_config_1417_ = lean_ctor_get(v___x_1414_, 6);
v_relManifestFile_1418_ = lean_ctor_get(v___x_1414_, 9);
v_depConfigs_1419_ = lean_ctor_get(v___x_1414_, 12);
v___x_1479_ = 0;
lean_inc(v_baseName_1415_);
v_rootName_1480_ = l_Lean_Name_toString(v_baseName_1415_, v___x_1479_);
lean_inc_ref(v_relManifestFile_1418_);
lean_inc_ref(v_dir_1416_);
v___x_1547_ = l_Lake_joinRelative(v_dir_1416_, v_relManifestFile_1418_);
v___x_1548_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_1564_ = l_Lake_Manifest_load(v___x_1547_);
if (lean_obj_tag(v___x_1564_) == 0)
{
lean_object* v_a_1565_; lean_object* v___x_1567_; uint8_t v_isShared_1568_; uint8_t v_isSharedCheck_1572_; 
v_a_1565_ = lean_ctor_get(v___x_1564_, 0);
v_isSharedCheck_1572_ = !lean_is_exclusive(v___x_1564_);
if (v_isSharedCheck_1572_ == 0)
{
v___x_1567_ = v___x_1564_;
v_isShared_1568_ = v_isSharedCheck_1572_;
goto v_resetjp_1566_;
}
else
{
lean_inc(v_a_1565_);
lean_dec(v___x_1564_);
v___x_1567_ = lean_box(0);
v_isShared_1568_ = v_isSharedCheck_1572_;
goto v_resetjp_1566_;
}
v_resetjp_1566_:
{
lean_object* v___x_1570_; 
if (v_isShared_1568_ == 0)
{
lean_ctor_set_tag(v___x_1567_, 1);
v___x_1570_ = v___x_1567_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1571_; 
v_reuseFailAlloc_1571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1571_, 0, v_a_1565_);
v___x_1570_ = v_reuseFailAlloc_1571_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
v_val_1550_ = v___x_1570_;
goto v___jp_1549_;
}
}
}
else
{
lean_object* v_a_1573_; lean_object* v___x_1575_; uint8_t v_isShared_1576_; uint8_t v_isSharedCheck_1580_; 
v_a_1573_ = lean_ctor_get(v___x_1564_, 0);
v_isSharedCheck_1580_ = !lean_is_exclusive(v___x_1564_);
if (v_isSharedCheck_1580_ == 0)
{
v___x_1575_ = v___x_1564_;
v_isShared_1576_ = v_isSharedCheck_1580_;
goto v_resetjp_1574_;
}
else
{
lean_inc(v_a_1573_);
lean_dec(v___x_1564_);
v___x_1575_ = lean_box(0);
v_isShared_1576_ = v_isSharedCheck_1580_;
goto v_resetjp_1574_;
}
v_resetjp_1574_:
{
lean_object* v___x_1578_; 
if (v_isShared_1576_ == 0)
{
lean_ctor_set_tag(v___x_1575_, 0);
v___x_1578_ = v___x_1575_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1579_; 
v_reuseFailAlloc_1579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1579_, 0, v_a_1573_);
v___x_1578_ = v_reuseFailAlloc_1579_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
v_val_1550_ = v___x_1578_;
goto v___jp_1549_;
}
}
}
v___jp_1360_:
{
lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1362_ = lean_box(0);
v___x_1363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1363_, 0, v___x_1362_);
lean_ctor_set(v___x_1363_, 1, v___y_1361_);
v___x_1364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1363_);
return v___x_1364_;
}
v___jp_1365_:
{
if (lean_obj_tag(v_fst_1367_) == 0)
{
lean_object* v_a_1369_; lean_object* v___x_1371_; uint8_t v_isShared_1372_; uint8_t v_isSharedCheck_1383_; 
lean_dec(v_snd_1368_);
v_a_1369_ = lean_ctor_get(v_fst_1367_, 0);
v_isSharedCheck_1383_ = !lean_is_exclusive(v_fst_1367_);
if (v_isSharedCheck_1383_ == 0)
{
v___x_1371_ = v_fst_1367_;
v_isShared_1372_ = v_isSharedCheck_1383_;
goto v_resetjp_1370_;
}
else
{
lean_inc(v_a_1369_);
lean_dec(v_fst_1367_);
v___x_1371_ = lean_box(0);
v_isShared_1372_ = v_isSharedCheck_1383_;
goto v_resetjp_1370_;
}
v_resetjp_1370_:
{
lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; uint8_t v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1381_; 
v___x_1373_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__0));
v___x_1374_ = lean_io_error_to_string(v_a_1369_);
v___x_1375_ = lean_string_append(v___x_1373_, v___x_1374_);
lean_dec_ref(v___x_1374_);
v___x_1376_ = 3;
v___x_1377_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1377_, 0, v___x_1375_);
lean_ctor_set_uint8(v___x_1377_, sizeof(void*)*1, v___x_1376_);
lean_inc_ref(v___y_1366_);
v___x_1378_ = lean_apply_2(v___y_1366_, v___x_1377_, lean_box(0));
v___x_1379_ = lean_box(0);
if (v_isShared_1372_ == 0)
{
lean_ctor_set_tag(v___x_1371_, 1);
lean_ctor_set(v___x_1371_, 0, v___x_1379_);
v___x_1381_ = v___x_1371_;
goto v_reusejp_1380_;
}
else
{
lean_object* v_reuseFailAlloc_1382_; 
v_reuseFailAlloc_1382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1382_, 0, v___x_1379_);
v___x_1381_ = v_reuseFailAlloc_1382_;
goto v_reusejp_1380_;
}
v_reusejp_1380_:
{
return v___x_1381_;
}
}
}
else
{
lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
lean_dec_ref(v_fst_1367_);
v___x_1384_ = lean_box(0);
v___x_1385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1385_, 0, v___x_1384_);
lean_ctor_set(v___x_1385_, 1, v_snd_1368_);
v___x_1386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1386_, 0, v___x_1385_);
return v___x_1386_;
}
}
v___jp_1389_:
{
lean_object* v___x_1394_; uint8_t v___x_1395_; 
v___x_1394_ = lean_array_get_size(v___y_1392_);
v___x_1395_ = lean_nat_dec_lt(v___x_1388_, v___x_1394_);
if (v___x_1395_ == 0)
{
v___y_1366_ = v___y_1390_;
v_fst_1367_ = v_val_1393_;
v_snd_1368_ = v___y_1391_;
goto v___jp_1365_;
}
else
{
lean_object* v___x_1396_; size_t v___x_1397_; size_t v___x_1398_; lean_object* v___x_1399_; 
v___x_1396_ = lean_box(0);
v___x_1397_ = ((size_t)0ULL);
v___x_1398_ = lean_usize_of_nat(v___x_1394_);
v___x_1399_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_1392_, v___x_1397_, v___x_1398_, v___x_1396_, v___y_1390_);
if (lean_obj_tag(v___x_1399_) == 0)
{
lean_dec_ref_known(v___x_1399_, 1);
v___y_1366_ = v___y_1390_;
v_fst_1367_ = v_val_1393_;
v_snd_1368_ = v___y_1391_;
goto v___jp_1365_;
}
else
{
lean_object* v_a_1400_; lean_object* v___x_1402_; uint8_t v_isShared_1403_; uint8_t v_isSharedCheck_1407_; 
lean_dec_ref(v_val_1393_);
lean_dec(v___y_1391_);
v_a_1400_ = lean_ctor_get(v___x_1399_, 0);
v_isSharedCheck_1407_ = !lean_is_exclusive(v___x_1399_);
if (v_isSharedCheck_1407_ == 0)
{
v___x_1402_ = v___x_1399_;
v_isShared_1403_ = v_isSharedCheck_1407_;
goto v_resetjp_1401_;
}
else
{
lean_inc(v_a_1400_);
lean_dec(v___x_1399_);
v___x_1402_ = lean_box(0);
v_isShared_1403_ = v_isSharedCheck_1407_;
goto v_resetjp_1401_;
}
v_resetjp_1401_:
{
lean_object* v___x_1405_; 
if (v_isShared_1403_ == 0)
{
v___x_1405_ = v___x_1402_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1406_; 
v_reuseFailAlloc_1406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1406_, 0, v_a_1400_);
v___x_1405_ = v_reuseFailAlloc_1406_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
return v___x_1405_;
}
}
}
}
}
v___jp_1408_:
{
lean_object* v___x_1413_; 
v___x_1413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1413_, 0, v_a_1412_);
v___y_1390_ = v___y_1409_;
v___y_1391_ = v___y_1410_;
v___y_1392_ = v___y_1411_;
v_val_1393_ = v___x_1413_;
goto v___jp_1389_;
}
v___jp_1420_:
{
lean_object* v_toWorkspaceConfig_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; uint8_t v___x_1430_; 
v_toWorkspaceConfig_1426_ = lean_ctor_get(v_config_1417_, 0);
v___x_1427_ = l_System_FilePath_normalize(v___y_1423_);
lean_inc_ref(v_toWorkspaceConfig_1426_);
v___x_1428_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1426_);
lean_inc_ref(v___x_1428_);
v___x_1429_ = l_System_FilePath_normalize(v___x_1428_);
v___x_1430_ = lean_string_dec_eq(v___x_1427_, v___x_1429_);
lean_dec_ref(v___x_1429_);
lean_dec_ref(v___x_1427_);
if (v___x_1430_ == 0)
{
if (v_fst_1424_ == 0)
{
lean_dec_ref(v___x_1428_);
lean_dec_ref(v___y_1421_);
v___y_1361_ = v_snd_1425_;
goto v___jp_1360_;
}
else
{
lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; uint8_t v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; 
v___x_1431_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__1));
v___x_1432_ = lean_string_append(v___x_1431_, v___y_1421_);
v___x_1433_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__2));
v___x_1434_ = lean_string_append(v___x_1432_, v___x_1433_);
lean_inc_ref(v_dir_1416_);
v___x_1435_ = l_Lake_joinRelative(v_dir_1416_, v___x_1428_);
v___x_1436_ = lean_string_append(v___x_1434_, v___x_1435_);
v___x_1437_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_1438_ = lean_string_append(v___x_1436_, v___x_1437_);
v___x_1439_ = 1;
v___x_1440_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1440_, 0, v___x_1438_);
lean_ctor_set_uint8(v___x_1440_, sizeof(void*)*1, v___x_1439_);
lean_inc_ref(v___y_1422_);
v___x_1441_ = lean_apply_2(v___y_1422_, v___x_1440_, lean_box(0));
v___x_1442_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___x_1435_);
v___x_1443_ = l_Lake_createParentDirs(v___x_1435_);
if (lean_obj_tag(v___x_1443_) == 0)
{
lean_object* v___x_1444_; 
lean_dec_ref_known(v___x_1443_, 1);
v___x_1444_ = lean_io_rename(v___y_1421_, v___x_1435_);
lean_dec_ref(v___x_1435_);
lean_dec_ref(v___y_1421_);
if (lean_obj_tag(v___x_1444_) == 0)
{
lean_object* v_a_1445_; lean_object* v___x_1447_; uint8_t v_isShared_1448_; uint8_t v_isSharedCheck_1452_; 
v_a_1445_ = lean_ctor_get(v___x_1444_, 0);
v_isSharedCheck_1452_ = !lean_is_exclusive(v___x_1444_);
if (v_isSharedCheck_1452_ == 0)
{
v___x_1447_ = v___x_1444_;
v_isShared_1448_ = v_isSharedCheck_1452_;
goto v_resetjp_1446_;
}
else
{
lean_inc(v_a_1445_);
lean_dec(v___x_1444_);
v___x_1447_ = lean_box(0);
v_isShared_1448_ = v_isSharedCheck_1452_;
goto v_resetjp_1446_;
}
v_resetjp_1446_:
{
lean_object* v___x_1450_; 
if (v_isShared_1448_ == 0)
{
lean_ctor_set_tag(v___x_1447_, 1);
v___x_1450_ = v___x_1447_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v_a_1445_);
v___x_1450_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
v___y_1390_ = v___y_1422_;
v___y_1391_ = v_snd_1425_;
v___y_1392_ = v___x_1442_;
v_val_1393_ = v___x_1450_;
goto v___jp_1389_;
}
}
}
else
{
lean_object* v_a_1453_; 
v_a_1453_ = lean_ctor_get(v___x_1444_, 0);
lean_inc(v_a_1453_);
lean_dec_ref_known(v___x_1444_, 1);
v___y_1409_ = v___y_1422_;
v___y_1410_ = v_snd_1425_;
v___y_1411_ = v___x_1442_;
v_a_1412_ = v_a_1453_;
goto v___jp_1408_;
}
}
else
{
lean_object* v_a_1454_; 
lean_dec_ref(v___x_1435_);
lean_dec_ref(v___y_1421_);
v_a_1454_ = lean_ctor_get(v___x_1443_, 0);
lean_inc(v_a_1454_);
lean_dec_ref_known(v___x_1443_, 1);
v___y_1409_ = v___y_1422_;
v___y_1410_ = v_snd_1425_;
v___y_1411_ = v___x_1442_;
v_a_1412_ = v_a_1454_;
goto v___jp_1408_;
}
}
}
else
{
lean_dec_ref(v___x_1428_);
lean_dec_ref(v___y_1421_);
v___y_1361_ = v_snd_1425_;
goto v___jp_1360_;
}
}
v___jp_1455_:
{
if (lean_obj_tag(v_packagesDir_x3f_1456_) == 1)
{
lean_object* v_val_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; uint8_t v___x_1462_; uint8_t v___x_1463_; 
v_val_1459_ = lean_ctor_get(v_packagesDir_x3f_1456_, 0);
lean_inc_n(v_val_1459_, 2);
lean_dec_ref_known(v_packagesDir_x3f_1456_, 1);
lean_inc_ref(v_dir_1416_);
v___x_1460_ = l_Lake_joinRelative(v_dir_1416_, v_val_1459_);
v___x_1461_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_1462_ = l_System_FilePath_pathExists(v___x_1460_);
v___x_1463_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_1463_ == 0)
{
v___y_1421_ = v___x_1460_;
v___y_1422_ = v___y_1458_;
v___y_1423_ = v_val_1459_;
v_fst_1424_ = v___x_1462_;
v_snd_1425_ = v___y_1457_;
goto v___jp_1420_;
}
else
{
lean_object* v___x_1464_; size_t v___x_1465_; size_t v___x_1466_; lean_object* v___x_1467_; 
v___x_1464_ = lean_box(0);
v___x_1465_ = ((size_t)0ULL);
v___x_1466_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_1467_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_1461_, v___x_1465_, v___x_1466_, v___x_1464_, v___y_1458_);
if (lean_obj_tag(v___x_1467_) == 0)
{
lean_dec_ref_known(v___x_1467_, 1);
v___y_1421_ = v___x_1460_;
v___y_1422_ = v___y_1458_;
v___y_1423_ = v_val_1459_;
v_fst_1424_ = v___x_1462_;
v_snd_1425_ = v___y_1457_;
goto v___jp_1420_;
}
else
{
lean_object* v_a_1468_; lean_object* v___x_1470_; uint8_t v_isShared_1471_; uint8_t v_isSharedCheck_1475_; 
lean_dec_ref(v___x_1460_);
lean_dec(v_val_1459_);
lean_dec(v___y_1457_);
v_a_1468_ = lean_ctor_get(v___x_1467_, 0);
v_isSharedCheck_1475_ = !lean_is_exclusive(v___x_1467_);
if (v_isSharedCheck_1475_ == 0)
{
v___x_1470_ = v___x_1467_;
v_isShared_1471_ = v_isSharedCheck_1475_;
goto v_resetjp_1469_;
}
else
{
lean_inc(v_a_1468_);
lean_dec(v___x_1467_);
v___x_1470_ = lean_box(0);
v_isShared_1471_ = v_isSharedCheck_1475_;
goto v_resetjp_1469_;
}
v_resetjp_1469_:
{
lean_object* v___x_1473_; 
if (v_isShared_1471_ == 0)
{
v___x_1473_ = v___x_1470_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1474_; 
v_reuseFailAlloc_1474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1474_, 0, v_a_1468_);
v___x_1473_ = v_reuseFailAlloc_1474_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
return v___x_1473_;
}
}
}
}
}
else
{
lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
lean_dec(v_packagesDir_x3f_1456_);
v___x_1476_ = lean_box(0);
v___x_1477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1477_, 0, v___x_1476_);
lean_ctor_set(v___x_1477_, 1, v___y_1457_);
v___x_1478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1477_);
return v___x_1478_;
}
}
v___jp_1481_:
{
if (lean_obj_tag(v_fst_1482_) == 0)
{
lean_object* v_a_1484_; lean_object* v___x_1486_; uint8_t v_isShared_1487_; uint8_t v_isSharedCheck_1531_; 
v_a_1484_ = lean_ctor_get(v_fst_1482_, 0);
v_isSharedCheck_1531_ = !lean_is_exclusive(v_fst_1482_);
if (v_isSharedCheck_1531_ == 0)
{
v___x_1486_ = v_fst_1482_;
v_isShared_1487_ = v_isSharedCheck_1531_;
goto v_resetjp_1485_;
}
else
{
lean_inc(v_a_1484_);
lean_dec(v_fst_1482_);
v___x_1486_ = lean_box(0);
v_isShared_1487_ = v_isSharedCheck_1531_;
goto v_resetjp_1485_;
}
v_resetjp_1485_:
{
if (lean_obj_tag(v_a_1484_) == 11)
{
lean_object* v___x_1488_; lean_object* v___x_1489_; 
lean_dec_ref_known(v_a_1484_, 2);
lean_del_object(v___x_1486_);
v___x_1488_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_1489_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_1356_, v_depConfigs_1419_, v___x_1388_, v___x_1488_, v_snd_1483_, v_a_1358_);
if (lean_obj_tag(v___x_1489_) == 0)
{
lean_object* v_a_1490_; lean_object* v___x_1492_; uint8_t v_isShared_1493_; uint8_t v_isSharedCheck_1511_; 
v_a_1490_ = lean_ctor_get(v___x_1489_, 0);
v_isSharedCheck_1511_ = !lean_is_exclusive(v___x_1489_);
if (v_isSharedCheck_1511_ == 0)
{
v___x_1492_ = v___x_1489_;
v_isShared_1493_ = v_isSharedCheck_1511_;
goto v_resetjp_1491_;
}
else
{
lean_inc(v_a_1490_);
lean_dec(v___x_1489_);
v___x_1492_ = lean_box(0);
v_isShared_1493_ = v_isSharedCheck_1511_;
goto v_resetjp_1491_;
}
v_resetjp_1491_:
{
lean_object* v_snd_1494_; lean_object* v___x_1496_; uint8_t v_isShared_1497_; uint8_t v_isSharedCheck_1509_; 
v_snd_1494_ = lean_ctor_get(v_a_1490_, 1);
v_isSharedCheck_1509_ = !lean_is_exclusive(v_a_1490_);
if (v_isSharedCheck_1509_ == 0)
{
lean_object* v_unused_1510_; 
v_unused_1510_ = lean_ctor_get(v_a_1490_, 0);
lean_dec(v_unused_1510_);
v___x_1496_ = v_a_1490_;
v_isShared_1497_ = v_isSharedCheck_1509_;
goto v_resetjp_1495_;
}
else
{
lean_inc(v_snd_1494_);
lean_dec(v_a_1490_);
v___x_1496_ = lean_box(0);
v_isShared_1497_ = v_isSharedCheck_1509_;
goto v_resetjp_1495_;
}
v_resetjp_1495_:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; uint8_t v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1504_; 
v___x_1498_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__8));
v___x_1499_ = lean_string_append(v_rootName_1480_, v___x_1498_);
v___x_1500_ = 1;
v___x_1501_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1501_, 0, v___x_1499_);
lean_ctor_set_uint8(v___x_1501_, sizeof(void*)*1, v___x_1500_);
lean_inc_ref(v_a_1358_);
v___x_1502_ = lean_apply_2(v_a_1358_, v___x_1501_, lean_box(0));
if (v_isShared_1497_ == 0)
{
lean_ctor_set(v___x_1496_, 0, v___x_1502_);
v___x_1504_ = v___x_1496_;
goto v_reusejp_1503_;
}
else
{
lean_object* v_reuseFailAlloc_1508_; 
v_reuseFailAlloc_1508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1508_, 0, v___x_1502_);
lean_ctor_set(v_reuseFailAlloc_1508_, 1, v_snd_1494_);
v___x_1504_ = v_reuseFailAlloc_1508_;
goto v_reusejp_1503_;
}
v_reusejp_1503_:
{
lean_object* v___x_1506_; 
if (v_isShared_1493_ == 0)
{
lean_ctor_set(v___x_1492_, 0, v___x_1504_);
v___x_1506_ = v___x_1492_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1507_; 
v_reuseFailAlloc_1507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1507_, 0, v___x_1504_);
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
else
{
lean_dec_ref(v_rootName_1480_);
return v___x_1489_;
}
}
else
{
if (lean_obj_tag(v_toUpdate_1356_) == 0)
{
lean_object* v___x_1512_; uint8_t v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1518_; 
lean_dec_ref_known(v_toUpdate_1356_, 5);
lean_dec(v_snd_1483_);
lean_dec_ref(v_rootName_1480_);
v___x_1512_ = lean_io_error_to_string(v_a_1484_);
v___x_1513_ = 3;
v___x_1514_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1514_, 0, v___x_1512_);
lean_ctor_set_uint8(v___x_1514_, sizeof(void*)*1, v___x_1513_);
lean_inc_ref(v_a_1358_);
v___x_1515_ = lean_apply_2(v_a_1358_, v___x_1514_, lean_box(0));
v___x_1516_ = lean_box(0);
if (v_isShared_1487_ == 0)
{
lean_ctor_set_tag(v___x_1486_, 1);
lean_ctor_set(v___x_1486_, 0, v___x_1516_);
v___x_1518_ = v___x_1486_;
goto v_reusejp_1517_;
}
else
{
lean_object* v_reuseFailAlloc_1519_; 
v_reuseFailAlloc_1519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1519_, 0, v___x_1516_);
v___x_1518_ = v_reuseFailAlloc_1519_;
goto v_reusejp_1517_;
}
v_reusejp_1517_:
{
return v___x_1518_;
}
}
else
{
lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; uint8_t v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1529_; 
v___x_1520_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__9));
v___x_1521_ = lean_string_append(v_rootName_1480_, v___x_1520_);
v___x_1522_ = lean_io_error_to_string(v_a_1484_);
v___x_1523_ = lean_string_append(v___x_1521_, v___x_1522_);
lean_dec_ref(v___x_1522_);
v___x_1524_ = 2;
v___x_1525_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1525_, 0, v___x_1523_);
lean_ctor_set_uint8(v___x_1525_, sizeof(void*)*1, v___x_1524_);
lean_inc_ref(v_a_1358_);
v___x_1526_ = lean_apply_2(v_a_1358_, v___x_1525_, lean_box(0));
v___x_1527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1527_, 0, v___x_1526_);
lean_ctor_set(v___x_1527_, 1, v_snd_1483_);
if (v_isShared_1487_ == 0)
{
lean_ctor_set(v___x_1486_, 0, v___x_1527_);
v___x_1529_ = v___x_1486_;
goto v_reusejp_1528_;
}
else
{
lean_object* v_reuseFailAlloc_1530_; 
v_reuseFailAlloc_1530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1530_, 0, v___x_1527_);
v___x_1529_ = v_reuseFailAlloc_1530_;
goto v_reusejp_1528_;
}
v_reusejp_1528_:
{
return v___x_1529_;
}
}
}
}
}
else
{
lean_object* v_a_1532_; lean_object* v_packagesDir_x3f_1533_; lean_object* v_packages_1534_; lean_object* v___x_1535_; 
lean_dec_ref(v_rootName_1480_);
v_a_1532_ = lean_ctor_get(v_fst_1482_, 0);
lean_inc(v_a_1532_);
lean_dec_ref_known(v_fst_1482_, 1);
v_packagesDir_x3f_1533_ = lean_ctor_get(v_a_1532_, 2);
lean_inc(v_packagesDir_x3f_1533_);
v_packages_1534_ = lean_ctor_get(v_a_1532_, 3);
lean_inc_ref(v_packages_1534_);
lean_dec(v_a_1532_);
lean_inc(v_toUpdate_1356_);
v___x_1535_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_1356_, v_depConfigs_1419_, v___x_1388_, v_packages_1534_, v_snd_1483_, v_a_1358_);
if (lean_obj_tag(v___x_1535_) == 0)
{
lean_object* v_a_1536_; 
v_a_1536_ = lean_ctor_get(v___x_1535_, 0);
lean_inc(v_a_1536_);
lean_dec_ref_known(v___x_1535_, 1);
if (lean_obj_tag(v_toUpdate_1356_) == 0)
{
lean_object* v_snd_1537_; lean_object* v___x_1538_; uint8_t v___x_1539_; 
v_snd_1537_ = lean_ctor_get(v_a_1536_, 1);
lean_inc(v_snd_1537_);
lean_dec(v_a_1536_);
v___x_1538_ = lean_array_get_size(v_packages_1534_);
v___x_1539_ = lean_nat_dec_lt(v___x_1388_, v___x_1538_);
if (v___x_1539_ == 0)
{
lean_dec_ref_known(v_toUpdate_1356_, 5);
lean_dec_ref(v_packages_1534_);
v_packagesDir_x3f_1456_ = v_packagesDir_x3f_1533_;
v___y_1457_ = v_snd_1537_;
v___y_1458_ = v_a_1358_;
goto v___jp_1455_;
}
else
{
lean_object* v___x_1540_; size_t v___x_1541_; size_t v___x_1542_; lean_object* v___x_1543_; 
v___x_1540_ = lean_box(0);
v___x_1541_ = ((size_t)0ULL);
v___x_1542_ = lean_usize_of_nat(v___x_1538_);
v___x_1543_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_1356_, v_packages_1534_, v___x_1541_, v___x_1542_, v___x_1540_, v_snd_1537_);
lean_dec_ref(v_packages_1534_);
lean_dec_ref_known(v_toUpdate_1356_, 5);
if (lean_obj_tag(v___x_1543_) == 0)
{
lean_object* v_a_1544_; lean_object* v_snd_1545_; 
v_a_1544_ = lean_ctor_get(v___x_1543_, 0);
lean_inc(v_a_1544_);
lean_dec_ref_known(v___x_1543_, 1);
v_snd_1545_ = lean_ctor_get(v_a_1544_, 1);
lean_inc(v_snd_1545_);
lean_dec(v_a_1544_);
v_packagesDir_x3f_1456_ = v_packagesDir_x3f_1533_;
v___y_1457_ = v_snd_1545_;
v___y_1458_ = v_a_1358_;
goto v___jp_1455_;
}
else
{
lean_dec(v_packagesDir_x3f_1533_);
return v___x_1543_;
}
}
}
else
{
lean_object* v_snd_1546_; 
lean_dec_ref(v_packages_1534_);
v_snd_1546_ = lean_ctor_get(v_a_1536_, 1);
lean_inc(v_snd_1546_);
lean_dec(v_a_1536_);
v_packagesDir_x3f_1456_ = v_packagesDir_x3f_1533_;
v___y_1457_ = v_snd_1546_;
v___y_1458_ = v_a_1358_;
goto v___jp_1455_;
}
}
else
{
lean_dec_ref(v_packages_1534_);
lean_dec(v_packagesDir_x3f_1533_);
lean_dec(v_toUpdate_1356_);
return v___x_1535_;
}
}
}
v___jp_1549_:
{
uint8_t v___x_1551_; 
v___x_1551_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_1551_ == 0)
{
v_fst_1482_ = v_val_1550_;
v_snd_1483_ = v_a_1357_;
goto v___jp_1481_;
}
else
{
lean_object* v___x_1552_; size_t v___x_1553_; size_t v___x_1554_; lean_object* v___x_1555_; 
v___x_1552_ = lean_box(0);
v___x_1553_ = ((size_t)0ULL);
v___x_1554_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_1555_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_1548_, v___x_1553_, v___x_1554_, v___x_1552_, v_a_1358_);
if (lean_obj_tag(v___x_1555_) == 0)
{
lean_dec_ref_known(v___x_1555_, 1);
v_fst_1482_ = v_val_1550_;
v_snd_1483_ = v_a_1357_;
goto v___jp_1481_;
}
else
{
lean_object* v_a_1556_; lean_object* v___x_1558_; uint8_t v_isShared_1559_; uint8_t v_isSharedCheck_1563_; 
lean_dec_ref(v_val_1550_);
lean_dec_ref(v_rootName_1480_);
lean_dec(v_a_1357_);
lean_dec(v_toUpdate_1356_);
v_a_1556_ = lean_ctor_get(v___x_1555_, 0);
v_isSharedCheck_1563_ = !lean_is_exclusive(v___x_1555_);
if (v_isSharedCheck_1563_ == 0)
{
v___x_1558_ = v___x_1555_;
v_isShared_1559_ = v_isSharedCheck_1563_;
goto v_resetjp_1557_;
}
else
{
lean_inc(v_a_1556_);
lean_dec(v___x_1555_);
v___x_1558_ = lean_box(0);
v_isShared_1559_ = v_isSharedCheck_1563_;
goto v_resetjp_1557_;
}
v_resetjp_1557_:
{
lean_object* v___x_1561_; 
if (v_isShared_1559_ == 0)
{
v___x_1561_ = v___x_1558_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v_a_1556_);
v___x_1561_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
return v___x_1561_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___boxed(lean_object* v_ws_1581_, lean_object* v_toUpdate_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_){
_start:
{
lean_object* v_res_1586_; 
v_res_1586_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest(v_ws_1581_, v_toUpdate_1582_, v_a_1583_, v_a_1584_);
lean_dec_ref(v_a_1584_);
lean_dec_ref(v_ws_1581_);
return v_res_1586_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0(lean_object* v_as_1587_, size_t v_sz_1588_, size_t v_i_1589_, lean_object* v_b_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_){
_start:
{
lean_object* v___x_1594_; 
v___x_1594_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(v_as_1587_, v_sz_1588_, v_i_1589_, v_b_1590_, v___y_1591_);
return v___x_1594_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___boxed(lean_object* v_as_1595_, lean_object* v_sz_1596_, lean_object* v_i_1597_, lean_object* v_b_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_){
_start:
{
size_t v_sz_boxed_1602_; size_t v_i_boxed_1603_; lean_object* v_res_1604_; 
v_sz_boxed_1602_ = lean_unbox_usize(v_sz_1596_);
lean_dec(v_sz_1596_);
v_i_boxed_1603_ = lean_unbox_usize(v_i_1597_);
lean_dec(v_i_1597_);
v_res_1604_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0(v_as_1595_, v_sz_boxed_1602_, v_i_boxed_1603_, v_b_1598_, v___y_1599_, v___y_1600_);
lean_dec_ref(v___y_1600_);
lean_dec_ref(v_as_1595_);
return v_res_1604_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4(lean_object* v_toUpdate_1605_, lean_object* v_as_1606_, size_t v_i_1607_, size_t v_stop_1608_, lean_object* v_b_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_){
_start:
{
lean_object* v___x_1613_; 
v___x_1613_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_1605_, v_as_1606_, v_i_1607_, v_stop_1608_, v_b_1609_, v___y_1610_);
return v___x_1613_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___boxed(lean_object* v_toUpdate_1614_, lean_object* v_as_1615_, lean_object* v_i_1616_, lean_object* v_stop_1617_, lean_object* v_b_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_){
_start:
{
size_t v_i_boxed_1622_; size_t v_stop_boxed_1623_; lean_object* v_res_1624_; 
v_i_boxed_1622_ = lean_unbox_usize(v_i_1616_);
lean_dec(v_i_1616_);
v_stop_boxed_1623_ = lean_unbox_usize(v_stop_1617_);
lean_dec(v_stop_1617_);
v_res_1624_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4(v_toUpdate_1614_, v_as_1615_, v_i_boxed_1622_, v_stop_boxed_1623_, v_b_1618_, v___y_1619_, v___y_1620_);
lean_dec_ref(v___y_1620_);
lean_dec_ref(v_as_1615_);
lean_dec(v_toUpdate_1614_);
return v_res_1624_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(lean_object* v_dep_1625_, lean_object* v_as_1626_, size_t v_i_1627_, size_t v_stop_1628_, lean_object* v_b_1629_, lean_object* v___y_1630_){
_start:
{
lean_object* v_fst_1633_; lean_object* v_snd_1634_; lean_object* v___y_1639_; lean_object* v_name_1640_; uint8_t v___x_1643_; 
v___x_1643_ = lean_usize_dec_eq(v_i_1627_, v_stop_1628_);
if (v___x_1643_ == 0)
{
lean_object* v___x_1644_; lean_object* v_name_1645_; lean_object* v_scope_1646_; lean_object* v_configFile_1647_; lean_object* v_manifestFile_x3f_1648_; lean_object* v_src_1649_; lean_object* v___x_1651_; uint8_t v_isShared_1652_; uint8_t v_isSharedCheck_1676_; 
v___x_1644_ = lean_array_uget(v_as_1626_, v_i_1627_);
v_name_1645_ = lean_ctor_get(v___x_1644_, 0);
v_scope_1646_ = lean_ctor_get(v___x_1644_, 1);
v_configFile_1647_ = lean_ctor_get(v___x_1644_, 2);
v_manifestFile_x3f_1648_ = lean_ctor_get(v___x_1644_, 3);
v_src_1649_ = lean_ctor_get(v___x_1644_, 4);
v_isSharedCheck_1676_ = !lean_is_exclusive(v___x_1644_);
if (v_isSharedCheck_1676_ == 0)
{
v___x_1651_ = v___x_1644_;
v_isShared_1652_ = v_isSharedCheck_1676_;
goto v_resetjp_1650_;
}
else
{
lean_inc(v_src_1649_);
lean_inc(v_manifestFile_x3f_1648_);
lean_inc(v_configFile_1647_);
lean_inc(v_scope_1646_);
lean_inc(v_name_1645_);
lean_dec(v___x_1644_);
v___x_1651_ = lean_box(0);
v_isShared_1652_ = v_isSharedCheck_1676_;
goto v_resetjp_1650_;
}
v_resetjp_1650_:
{
uint8_t v___x_1653_; 
v___x_1653_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_name_1645_, v___y_1630_);
if (v___x_1653_ == 0)
{
uint8_t v___x_1654_; 
v___x_1654_ = 1;
if (lean_obj_tag(v_src_1649_) == 0)
{
uint8_t v_copy_1655_; 
v_copy_1655_ = lean_ctor_get_uint8(v_src_1649_, sizeof(void*)*1);
if (v_copy_1655_ == 0)
{
lean_object* v_dir_1656_; lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1668_; 
v_dir_1656_ = lean_ctor_get(v_src_1649_, 0);
v_isSharedCheck_1668_ = !lean_is_exclusive(v_src_1649_);
if (v_isSharedCheck_1668_ == 0)
{
v___x_1658_ = v_src_1649_;
v_isShared_1659_ = v_isSharedCheck_1668_;
goto v_resetjp_1657_;
}
else
{
lean_inc(v_dir_1656_);
lean_dec(v_src_1649_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1668_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
lean_object* v_relPkgDir_1660_; lean_object* v___x_1661_; lean_object* v___x_1663_; 
v_relPkgDir_1660_ = lean_ctor_get(v_dep_1625_, 1);
lean_inc_ref(v_relPkgDir_1660_);
v___x_1661_ = l_Lake_joinRelative(v_relPkgDir_1660_, v_dir_1656_);
if (v_isShared_1659_ == 0)
{
lean_ctor_set(v___x_1658_, 0, v___x_1661_);
v___x_1663_ = v___x_1658_;
goto v_reusejp_1662_;
}
else
{
lean_object* v_reuseFailAlloc_1667_; 
v_reuseFailAlloc_1667_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1667_, 0, v___x_1661_);
lean_ctor_set_uint8(v_reuseFailAlloc_1667_, sizeof(void*)*1, v_copy_1655_);
v___x_1663_ = v_reuseFailAlloc_1667_;
goto v_reusejp_1662_;
}
v_reusejp_1662_:
{
lean_object* v___x_1665_; 
lean_inc(v_name_1645_);
if (v_isShared_1652_ == 0)
{
lean_ctor_set(v___x_1651_, 4, v___x_1663_);
v___x_1665_ = v___x_1651_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v_name_1645_);
lean_ctor_set(v_reuseFailAlloc_1666_, 1, v_scope_1646_);
lean_ctor_set(v_reuseFailAlloc_1666_, 2, v_configFile_1647_);
lean_ctor_set(v_reuseFailAlloc_1666_, 3, v_manifestFile_x3f_1648_);
lean_ctor_set(v_reuseFailAlloc_1666_, 4, v___x_1663_);
v___x_1665_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
lean_ctor_set_uint8(v___x_1665_, sizeof(void*)*5, v___x_1654_);
v___y_1639_ = v___x_1665_;
v_name_1640_ = v_name_1645_;
goto v___jp_1638_;
}
}
}
}
else
{
lean_object* v___x_1670_; 
lean_inc(v_name_1645_);
if (v_isShared_1652_ == 0)
{
v___x_1670_ = v___x_1651_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v_name_1645_);
lean_ctor_set(v_reuseFailAlloc_1671_, 1, v_scope_1646_);
lean_ctor_set(v_reuseFailAlloc_1671_, 2, v_configFile_1647_);
lean_ctor_set(v_reuseFailAlloc_1671_, 3, v_manifestFile_x3f_1648_);
lean_ctor_set(v_reuseFailAlloc_1671_, 4, v_src_1649_);
v___x_1670_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
lean_ctor_set_uint8(v___x_1670_, sizeof(void*)*5, v___x_1654_);
v___y_1639_ = v___x_1670_;
v_name_1640_ = v_name_1645_;
goto v___jp_1638_;
}
}
}
else
{
lean_object* v___x_1673_; 
lean_inc(v_name_1645_);
if (v_isShared_1652_ == 0)
{
v___x_1673_ = v___x_1651_;
goto v_reusejp_1672_;
}
else
{
lean_object* v_reuseFailAlloc_1674_; 
v_reuseFailAlloc_1674_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1674_, 0, v_name_1645_);
lean_ctor_set(v_reuseFailAlloc_1674_, 1, v_scope_1646_);
lean_ctor_set(v_reuseFailAlloc_1674_, 2, v_configFile_1647_);
lean_ctor_set(v_reuseFailAlloc_1674_, 3, v_manifestFile_x3f_1648_);
lean_ctor_set(v_reuseFailAlloc_1674_, 4, v_src_1649_);
v___x_1673_ = v_reuseFailAlloc_1674_;
goto v_reusejp_1672_;
}
v_reusejp_1672_:
{
lean_ctor_set_uint8(v___x_1673_, sizeof(void*)*5, v___x_1654_);
v___y_1639_ = v___x_1673_;
v_name_1640_ = v_name_1645_;
goto v___jp_1638_;
}
}
}
else
{
lean_object* v___x_1675_; 
lean_del_object(v___x_1651_);
lean_dec_ref(v_src_1649_);
lean_dec(v_manifestFile_x3f_1648_);
lean_dec_ref(v_configFile_1647_);
lean_dec_ref(v_scope_1646_);
lean_dec(v_name_1645_);
v___x_1675_ = lean_box(0);
v_fst_1633_ = v___x_1675_;
v_snd_1634_ = v___y_1630_;
goto v___jp_1632_;
}
}
}
else
{
lean_object* v___x_1677_; lean_object* v___x_1678_; 
lean_dec_ref(v_dep_1625_);
v___x_1677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1677_, 0, v_b_1629_);
lean_ctor_set(v___x_1677_, 1, v___y_1630_);
v___x_1678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1678_, 0, v___x_1677_);
return v___x_1678_;
}
v___jp_1632_:
{
size_t v___x_1635_; size_t v___x_1636_; 
v___x_1635_ = ((size_t)1ULL);
v___x_1636_ = lean_usize_add(v_i_1627_, v___x_1635_);
v_i_1627_ = v___x_1636_;
v_b_1629_ = v_fst_1633_;
v___y_1630_ = v_snd_1634_;
goto _start;
}
v___jp_1638_:
{
lean_object* v___x_1641_; lean_object* v___x_1642_; 
v___x_1641_ = lean_box(0);
v___x_1642_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1640_, v___y_1639_, v___y_1630_);
v_fst_1633_ = v___x_1641_;
v_snd_1634_ = v___x_1642_;
goto v___jp_1632_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg___boxed(lean_object* v_dep_1679_, lean_object* v_as_1680_, lean_object* v_i_1681_, lean_object* v_stop_1682_, lean_object* v_b_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_){
_start:
{
size_t v_i_boxed_1686_; size_t v_stop_boxed_1687_; lean_object* v_res_1688_; 
v_i_boxed_1686_ = lean_unbox_usize(v_i_1681_);
lean_dec(v_i_1681_);
v_stop_boxed_1687_ = lean_unbox_usize(v_stop_1682_);
lean_dec(v_stop_1682_);
v_res_1688_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1679_, v_as_1680_, v_i_boxed_1686_, v_stop_boxed_1687_, v_b_1683_, v___y_1684_);
lean_dec_ref(v_as_1680_);
return v_res_1688_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(lean_object* v_dep_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_){
_start:
{
lean_object* v_manifestEntry_1695_; lean_object* v_pkgDir_1696_; lean_object* v_name_1697_; lean_object* v_manifestFile_x3f_1698_; lean_object* v___y_1700_; lean_object* v_fst_1701_; lean_object* v_snd_1702_; lean_object* v___y_1751_; lean_object* v___y_1752_; lean_object* v___y_1753_; lean_object* v_val_1754_; lean_object* v___y_1770_; 
v_manifestEntry_1695_ = lean_ctor_get(v_dep_1691_, 4);
v_pkgDir_1696_ = lean_ctor_get(v_dep_1691_, 0);
v_name_1697_ = lean_ctor_get(v_manifestEntry_1695_, 0);
v_manifestFile_x3f_1698_ = lean_ctor_get(v_manifestEntry_1695_, 3);
if (lean_obj_tag(v_manifestFile_x3f_1698_) == 0)
{
lean_object* v___x_1790_; lean_object* v___x_1791_; 
v___x_1790_ = l_Lake_defaultManifestFile;
lean_inc_ref(v_pkgDir_1696_);
v___x_1791_ = l_Lake_joinRelative(v_pkgDir_1696_, v___x_1790_);
v___y_1770_ = v___x_1791_;
goto v___jp_1769_;
}
else
{
lean_object* v_val_1792_; lean_object* v___x_1793_; 
v_val_1792_ = lean_ctor_get(v_manifestFile_x3f_1698_, 0);
lean_inc(v_val_1792_);
lean_inc_ref(v_pkgDir_1696_);
v___x_1793_ = l_Lake_joinRelative(v_pkgDir_1696_, v_val_1792_);
v___y_1770_ = v___x_1793_;
goto v___jp_1769_;
}
v___jp_1699_:
{
if (lean_obj_tag(v_fst_1701_) == 0)
{
lean_object* v_a_1703_; lean_object* v___x_1705_; uint8_t v_isShared_1706_; uint8_t v_isSharedCheck_1732_; 
lean_inc(v_name_1697_);
lean_dec_ref(v_dep_1691_);
v_a_1703_ = lean_ctor_get(v_fst_1701_, 0);
v_isSharedCheck_1732_ = !lean_is_exclusive(v_fst_1701_);
if (v_isSharedCheck_1732_ == 0)
{
v___x_1705_ = v_fst_1701_;
v_isShared_1706_ = v_isSharedCheck_1732_;
goto v_resetjp_1704_;
}
else
{
lean_inc(v_a_1703_);
lean_dec(v_fst_1701_);
v___x_1705_ = lean_box(0);
v_isShared_1706_ = v_isSharedCheck_1732_;
goto v_resetjp_1704_;
}
v_resetjp_1704_:
{
if (lean_obj_tag(v_a_1703_) == 11)
{
uint8_t v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; uint8_t v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1717_; 
lean_dec_ref_known(v_a_1703_, 2);
v___x_1707_ = 0;
v___x_1708_ = l_Lean_Name_toString(v_name_1697_, v___x_1707_);
v___x_1709_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0));
v___x_1710_ = lean_string_append(v___x_1708_, v___x_1709_);
v___x_1711_ = lean_string_append(v___x_1710_, v___y_1700_);
lean_dec_ref(v___y_1700_);
v___x_1712_ = 2;
v___x_1713_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1713_, 0, v___x_1711_);
lean_ctor_set_uint8(v___x_1713_, sizeof(void*)*1, v___x_1712_);
lean_inc_ref(v_a_1693_);
v___x_1714_ = lean_apply_2(v_a_1693_, v___x_1713_, lean_box(0));
v___x_1715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1715_, 0, v___x_1714_);
lean_ctor_set(v___x_1715_, 1, v_snd_1702_);
if (v_isShared_1706_ == 0)
{
lean_ctor_set(v___x_1705_, 0, v___x_1715_);
v___x_1717_ = v___x_1705_;
goto v_reusejp_1716_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v___x_1715_);
v___x_1717_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1716_;
}
v_reusejp_1716_:
{
return v___x_1717_;
}
}
else
{
uint8_t v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; uint8_t v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1730_; 
lean_dec_ref(v___y_1700_);
v___x_1719_ = 0;
v___x_1720_ = l_Lean_Name_toString(v_name_1697_, v___x_1719_);
v___x_1721_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1));
v___x_1722_ = lean_string_append(v___x_1720_, v___x_1721_);
v___x_1723_ = lean_io_error_to_string(v_a_1703_);
v___x_1724_ = lean_string_append(v___x_1722_, v___x_1723_);
lean_dec_ref(v___x_1723_);
v___x_1725_ = 2;
v___x_1726_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1726_, 0, v___x_1724_);
lean_ctor_set_uint8(v___x_1726_, sizeof(void*)*1, v___x_1725_);
lean_inc_ref(v_a_1693_);
v___x_1727_ = lean_apply_2(v_a_1693_, v___x_1726_, lean_box(0));
v___x_1728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1728_, 0, v___x_1727_);
lean_ctor_set(v___x_1728_, 1, v_snd_1702_);
if (v_isShared_1706_ == 0)
{
lean_ctor_set(v___x_1705_, 0, v___x_1728_);
v___x_1730_ = v___x_1705_;
goto v_reusejp_1729_;
}
else
{
lean_object* v_reuseFailAlloc_1731_; 
v_reuseFailAlloc_1731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1731_, 0, v___x_1728_);
v___x_1730_ = v_reuseFailAlloc_1731_;
goto v_reusejp_1729_;
}
v_reusejp_1729_:
{
return v___x_1730_;
}
}
}
}
else
{
lean_object* v_a_1733_; lean_object* v___x_1735_; uint8_t v_isShared_1736_; uint8_t v_isSharedCheck_1749_; 
lean_dec_ref(v___y_1700_);
v_a_1733_ = lean_ctor_get(v_fst_1701_, 0);
v_isSharedCheck_1749_ = !lean_is_exclusive(v_fst_1701_);
if (v_isSharedCheck_1749_ == 0)
{
v___x_1735_ = v_fst_1701_;
v_isShared_1736_ = v_isSharedCheck_1749_;
goto v_resetjp_1734_;
}
else
{
lean_inc(v_a_1733_);
lean_dec(v_fst_1701_);
v___x_1735_ = lean_box(0);
v_isShared_1736_ = v_isSharedCheck_1749_;
goto v_resetjp_1734_;
}
v_resetjp_1734_:
{
lean_object* v_packages_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; uint8_t v___x_1741_; 
v_packages_1737_ = lean_ctor_get(v_a_1733_, 3);
lean_inc_ref(v_packages_1737_);
lean_dec(v_a_1733_);
v___x_1738_ = lean_unsigned_to_nat(0u);
v___x_1739_ = lean_array_get_size(v_packages_1737_);
v___x_1740_ = lean_box(0);
v___x_1741_ = lean_nat_dec_lt(v___x_1738_, v___x_1739_);
if (v___x_1741_ == 0)
{
lean_object* v___x_1742_; lean_object* v___x_1744_; 
lean_dec_ref(v_packages_1737_);
lean_dec_ref(v_dep_1691_);
v___x_1742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1742_, 0, v___x_1740_);
lean_ctor_set(v___x_1742_, 1, v_snd_1702_);
if (v_isShared_1736_ == 0)
{
lean_ctor_set_tag(v___x_1735_, 0);
lean_ctor_set(v___x_1735_, 0, v___x_1742_);
v___x_1744_ = v___x_1735_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1745_; 
v_reuseFailAlloc_1745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1745_, 0, v___x_1742_);
v___x_1744_ = v_reuseFailAlloc_1745_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
return v___x_1744_;
}
}
else
{
size_t v___x_1746_; size_t v___x_1747_; lean_object* v___x_1748_; 
lean_del_object(v___x_1735_);
v___x_1746_ = ((size_t)0ULL);
v___x_1747_ = lean_usize_of_nat(v___x_1739_);
v___x_1748_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1691_, v_packages_1737_, v___x_1746_, v___x_1747_, v___x_1740_, v_snd_1702_);
lean_dec_ref(v_packages_1737_);
return v___x_1748_;
}
}
}
}
v___jp_1750_:
{
lean_object* v___x_1755_; uint8_t v___x_1756_; 
v___x_1755_ = lean_array_get_size(v___y_1752_);
v___x_1756_ = lean_nat_dec_lt(v___y_1753_, v___x_1755_);
if (v___x_1756_ == 0)
{
v___y_1700_ = v___y_1751_;
v_fst_1701_ = v_val_1754_;
v_snd_1702_ = v_a_1692_;
goto v___jp_1699_;
}
else
{
lean_object* v___x_1757_; size_t v___x_1758_; size_t v___x_1759_; lean_object* v___x_1760_; 
v___x_1757_ = lean_box(0);
v___x_1758_ = ((size_t)0ULL);
v___x_1759_ = lean_usize_of_nat(v___x_1755_);
v___x_1760_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_1752_, v___x_1758_, v___x_1759_, v___x_1757_, v_a_1693_);
if (lean_obj_tag(v___x_1760_) == 0)
{
lean_dec_ref_known(v___x_1760_, 1);
v___y_1700_ = v___y_1751_;
v_fst_1701_ = v_val_1754_;
v_snd_1702_ = v_a_1692_;
goto v___jp_1699_;
}
else
{
lean_object* v_a_1761_; lean_object* v___x_1763_; uint8_t v_isShared_1764_; uint8_t v_isSharedCheck_1768_; 
lean_dec_ref(v_val_1754_);
lean_dec_ref(v___y_1751_);
lean_dec(v_a_1692_);
lean_dec_ref(v_dep_1691_);
v_a_1761_ = lean_ctor_get(v___x_1760_, 0);
v_isSharedCheck_1768_ = !lean_is_exclusive(v___x_1760_);
if (v_isSharedCheck_1768_ == 0)
{
v___x_1763_ = v___x_1760_;
v_isShared_1764_ = v_isSharedCheck_1768_;
goto v_resetjp_1762_;
}
else
{
lean_inc(v_a_1761_);
lean_dec(v___x_1760_);
v___x_1763_ = lean_box(0);
v_isShared_1764_ = v_isSharedCheck_1768_;
goto v_resetjp_1762_;
}
v_resetjp_1762_:
{
lean_object* v___x_1766_; 
if (v_isShared_1764_ == 0)
{
v___x_1766_ = v___x_1763_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_a_1761_);
v___x_1766_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1765_;
}
v_reusejp_1765_:
{
return v___x_1766_;
}
}
}
}
}
v___jp_1769_:
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; 
v___x_1771_ = lean_unsigned_to_nat(0u);
v___x_1772_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___y_1770_);
v___x_1773_ = l_Lake_Manifest_load(v___y_1770_);
if (lean_obj_tag(v___x_1773_) == 0)
{
lean_object* v_a_1774_; lean_object* v___x_1776_; uint8_t v_isShared_1777_; uint8_t v_isSharedCheck_1781_; 
v_a_1774_ = lean_ctor_get(v___x_1773_, 0);
v_isSharedCheck_1781_ = !lean_is_exclusive(v___x_1773_);
if (v_isSharedCheck_1781_ == 0)
{
v___x_1776_ = v___x_1773_;
v_isShared_1777_ = v_isSharedCheck_1781_;
goto v_resetjp_1775_;
}
else
{
lean_inc(v_a_1774_);
lean_dec(v___x_1773_);
v___x_1776_ = lean_box(0);
v_isShared_1777_ = v_isSharedCheck_1781_;
goto v_resetjp_1775_;
}
v_resetjp_1775_:
{
lean_object* v___x_1779_; 
if (v_isShared_1777_ == 0)
{
lean_ctor_set_tag(v___x_1776_, 1);
v___x_1779_ = v___x_1776_;
goto v_reusejp_1778_;
}
else
{
lean_object* v_reuseFailAlloc_1780_; 
v_reuseFailAlloc_1780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1780_, 0, v_a_1774_);
v___x_1779_ = v_reuseFailAlloc_1780_;
goto v_reusejp_1778_;
}
v_reusejp_1778_:
{
v___y_1751_ = v___y_1770_;
v___y_1752_ = v___x_1772_;
v___y_1753_ = v___x_1771_;
v_val_1754_ = v___x_1779_;
goto v___jp_1750_;
}
}
}
else
{
lean_object* v_a_1782_; lean_object* v___x_1784_; uint8_t v_isShared_1785_; uint8_t v_isSharedCheck_1789_; 
v_a_1782_ = lean_ctor_get(v___x_1773_, 0);
v_isSharedCheck_1789_ = !lean_is_exclusive(v___x_1773_);
if (v_isSharedCheck_1789_ == 0)
{
v___x_1784_ = v___x_1773_;
v_isShared_1785_ = v_isSharedCheck_1789_;
goto v_resetjp_1783_;
}
else
{
lean_inc(v_a_1782_);
lean_dec(v___x_1773_);
v___x_1784_ = lean_box(0);
v_isShared_1785_ = v_isSharedCheck_1789_;
goto v_resetjp_1783_;
}
v_resetjp_1783_:
{
lean_object* v___x_1787_; 
if (v_isShared_1785_ == 0)
{
lean_ctor_set_tag(v___x_1784_, 0);
v___x_1787_ = v___x_1784_;
goto v_reusejp_1786_;
}
else
{
lean_object* v_reuseFailAlloc_1788_; 
v_reuseFailAlloc_1788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1788_, 0, v_a_1782_);
v___x_1787_ = v_reuseFailAlloc_1788_;
goto v_reusejp_1786_;
}
v_reusejp_1786_:
{
v___y_1751_ = v___y_1770_;
v___y_1752_ = v___x_1772_;
v___y_1753_ = v___x_1771_;
v_val_1754_ = v___x_1787_;
goto v___jp_1750_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___boxed(lean_object* v_dep_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_){
_start:
{
lean_object* v_res_1798_; 
v_res_1798_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v_dep_1794_, v_a_1795_, v_a_1796_);
lean_dec_ref(v_a_1796_);
return v_res_1798_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0(lean_object* v_dep_1799_, lean_object* v_as_1800_, size_t v_i_1801_, size_t v_stop_1802_, lean_object* v_b_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_){
_start:
{
lean_object* v___x_1807_; 
v___x_1807_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1799_, v_as_1800_, v_i_1801_, v_stop_1802_, v_b_1803_, v___y_1804_);
return v___x_1807_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___boxed(lean_object* v_dep_1808_, lean_object* v_as_1809_, lean_object* v_i_1810_, lean_object* v_stop_1811_, lean_object* v_b_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_){
_start:
{
size_t v_i_boxed_1816_; size_t v_stop_boxed_1817_; lean_object* v_res_1818_; 
v_i_boxed_1816_ = lean_unbox_usize(v_i_1810_);
lean_dec(v_i_1810_);
v_stop_boxed_1817_ = lean_unbox_usize(v_stop_1811_);
lean_dec(v_stop_1811_);
v_res_1818_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0(v_dep_1808_, v_as_1809_, v_i_boxed_1816_, v_stop_boxed_1817_, v_b_1812_, v___y_1813_, v___y_1814_);
lean_dec_ref(v___y_1814_);
lean_dec_ref(v_as_1809_);
return v_res_1818_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(lean_object* v_ws_1820_, lean_object* v_pkg_1821_, lean_object* v_dep_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_){
_start:
{
uint8_t v___y_1827_; lean_object* v___y_1828_; lean_object* v_name_1858_; lean_object* v___x_1859_; 
v_name_1858_ = lean_ctor_get(v_dep_1822_, 0);
v___x_1859_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_1823_, v_name_1858_);
if (lean_obj_tag(v___x_1859_) == 1)
{
lean_object* v_val_1860_; lean_object* v_lakeEnv_1861_; lean_object* v_packages_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v_config_1865_; lean_object* v_dir_1866_; lean_object* v_toWorkspaceConfig_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; 
lean_dec_ref(v_dep_1822_);
lean_dec_ref(v_pkg_1821_);
v_val_1860_ = lean_ctor_get(v___x_1859_, 0);
lean_inc(v_val_1860_);
lean_dec_ref_known(v___x_1859_, 1);
v_lakeEnv_1861_ = lean_ctor_get(v_ws_1820_, 0);
lean_inc_ref(v_lakeEnv_1861_);
v_packages_1862_ = lean_ctor_get(v_ws_1820_, 4);
lean_inc_ref(v_packages_1862_);
lean_dec_ref(v_ws_1820_);
v___x_1863_ = lean_unsigned_to_nat(0u);
v___x_1864_ = lean_array_fget(v_packages_1862_, v___x_1863_);
lean_dec_ref(v_packages_1862_);
v_config_1865_ = lean_ctor_get(v___x_1864_, 6);
lean_inc_ref(v_config_1865_);
v_dir_1866_ = lean_ctor_get(v___x_1864_, 4);
lean_inc_ref(v_dir_1866_);
lean_dec(v___x_1864_);
v_toWorkspaceConfig_1867_ = lean_ctor_get(v_config_1865_, 0);
lean_inc_ref(v_toWorkspaceConfig_1867_);
lean_dec_ref(v_config_1865_);
v___x_1868_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1867_);
v___x_1869_ = l_Lake_PackageEntry_materialize(v_val_1860_, v_lakeEnv_1861_, v_dir_1866_, v___x_1868_, v_a_1824_);
lean_dec_ref(v_lakeEnv_1861_);
if (lean_obj_tag(v___x_1869_) == 0)
{
lean_object* v_a_1870_; lean_object* v___x_1872_; uint8_t v_isShared_1873_; uint8_t v_isSharedCheck_1878_; 
v_a_1870_ = lean_ctor_get(v___x_1869_, 0);
v_isSharedCheck_1878_ = !lean_is_exclusive(v___x_1869_);
if (v_isSharedCheck_1878_ == 0)
{
v___x_1872_ = v___x_1869_;
v_isShared_1873_ = v_isSharedCheck_1878_;
goto v_resetjp_1871_;
}
else
{
lean_inc(v_a_1870_);
lean_dec(v___x_1869_);
v___x_1872_ = lean_box(0);
v_isShared_1873_ = v_isSharedCheck_1878_;
goto v_resetjp_1871_;
}
v_resetjp_1871_:
{
lean_object* v___x_1874_; lean_object* v___x_1876_; 
v___x_1874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1874_, 0, v_a_1870_);
lean_ctor_set(v___x_1874_, 1, v_a_1823_);
if (v_isShared_1873_ == 0)
{
lean_ctor_set(v___x_1872_, 0, v___x_1874_);
v___x_1876_ = v___x_1872_;
goto v_reusejp_1875_;
}
else
{
lean_object* v_reuseFailAlloc_1877_; 
v_reuseFailAlloc_1877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1877_, 0, v___x_1874_);
v___x_1876_ = v_reuseFailAlloc_1877_;
goto v_reusejp_1875_;
}
v_reusejp_1875_:
{
return v___x_1876_;
}
}
}
else
{
lean_object* v_a_1879_; lean_object* v___x_1881_; uint8_t v_isShared_1882_; uint8_t v_isSharedCheck_1886_; 
lean_dec(v_a_1823_);
v_a_1879_ = lean_ctor_get(v___x_1869_, 0);
v_isSharedCheck_1886_ = !lean_is_exclusive(v___x_1869_);
if (v_isSharedCheck_1886_ == 0)
{
v___x_1881_ = v___x_1869_;
v_isShared_1882_ = v_isSharedCheck_1886_;
goto v_resetjp_1880_;
}
else
{
lean_inc(v_a_1879_);
lean_dec(v___x_1869_);
v___x_1881_ = lean_box(0);
v_isShared_1882_ = v_isSharedCheck_1886_;
goto v_resetjp_1880_;
}
v_resetjp_1880_:
{
lean_object* v___x_1884_; 
if (v_isShared_1882_ == 0)
{
v___x_1884_ = v___x_1881_;
goto v_reusejp_1883_;
}
else
{
lean_object* v_reuseFailAlloc_1885_; 
v_reuseFailAlloc_1885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1885_, 0, v_a_1879_);
v___x_1884_ = v_reuseFailAlloc_1885_;
goto v_reusejp_1883_;
}
v_reusejp_1883_:
{
return v___x_1884_;
}
}
}
}
else
{
lean_object* v_wsIdx_1887_; lean_object* v_relDir_1888_; uint8_t v___y_1890_; lean_object* v___x_1894_; uint8_t v___x_1895_; 
lean_dec(v___x_1859_);
v_wsIdx_1887_ = lean_ctor_get(v_pkg_1821_, 0);
lean_inc(v_wsIdx_1887_);
v_relDir_1888_ = lean_ctor_get(v_pkg_1821_, 5);
lean_inc_ref(v_relDir_1888_);
lean_dec_ref(v_pkg_1821_);
v___x_1894_ = lean_unsigned_to_nat(0u);
v___x_1895_ = lean_nat_dec_eq(v_wsIdx_1887_, v___x_1894_);
lean_dec(v_wsIdx_1887_);
if (v___x_1895_ == 0)
{
uint8_t v___x_1896_; 
v___x_1896_ = 1;
v___y_1890_ = v___x_1896_;
goto v___jp_1889_;
}
else
{
uint8_t v___x_1897_; 
v___x_1897_ = 0;
v___y_1890_ = v___x_1897_;
goto v___jp_1889_;
}
v___jp_1889_:
{
lean_object* v___x_1891_; uint8_t v___x_1892_; 
v___x_1891_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0));
v___x_1892_ = lean_string_dec_eq(v_relDir_1888_, v___x_1891_);
if (v___x_1892_ == 0)
{
lean_object* v___x_1893_; 
v___x_1893_ = l_Lake_joinRelative(v_relDir_1888_, v___x_1891_);
v___y_1827_ = v___y_1890_;
v___y_1828_ = v___x_1893_;
goto v___jp_1826_;
}
else
{
v___y_1827_ = v___y_1890_;
v___y_1828_ = v_relDir_1888_;
goto v___jp_1826_;
}
}
}
v___jp_1826_:
{
lean_object* v_lakeEnv_1829_; lean_object* v_packages_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v_config_1833_; lean_object* v_dir_1834_; lean_object* v_toWorkspaceConfig_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; 
v_lakeEnv_1829_ = lean_ctor_get(v_ws_1820_, 0);
lean_inc_ref(v_lakeEnv_1829_);
v_packages_1830_ = lean_ctor_get(v_ws_1820_, 4);
lean_inc_ref(v_packages_1830_);
lean_dec_ref(v_ws_1820_);
v___x_1831_ = lean_unsigned_to_nat(0u);
v___x_1832_ = lean_array_fget(v_packages_1830_, v___x_1831_);
lean_dec_ref(v_packages_1830_);
v_config_1833_ = lean_ctor_get(v___x_1832_, 6);
lean_inc_ref(v_config_1833_);
v_dir_1834_ = lean_ctor_get(v___x_1832_, 4);
lean_inc_ref(v_dir_1834_);
lean_dec(v___x_1832_);
v_toWorkspaceConfig_1835_ = lean_ctor_get(v_config_1833_, 0);
lean_inc_ref(v_toWorkspaceConfig_1835_);
lean_dec_ref(v_config_1833_);
v___x_1836_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1835_);
v___x_1837_ = l_Lake_Dependency_materialize(v_dep_1822_, v___y_1827_, v_lakeEnv_1829_, v_dir_1834_, v___x_1836_, v___y_1828_, v_a_1824_);
if (lean_obj_tag(v___x_1837_) == 0)
{
lean_object* v_a_1838_; lean_object* v___x_1840_; uint8_t v_isShared_1841_; uint8_t v_isSharedCheck_1849_; 
v_a_1838_ = lean_ctor_get(v___x_1837_, 0);
v_isSharedCheck_1849_ = !lean_is_exclusive(v___x_1837_);
if (v_isSharedCheck_1849_ == 0)
{
v___x_1840_ = v___x_1837_;
v_isShared_1841_ = v_isSharedCheck_1849_;
goto v_resetjp_1839_;
}
else
{
lean_inc(v_a_1838_);
lean_dec(v___x_1837_);
v___x_1840_ = lean_box(0);
v_isShared_1841_ = v_isSharedCheck_1849_;
goto v_resetjp_1839_;
}
v_resetjp_1839_:
{
lean_object* v_manifestEntry_1842_; lean_object* v_name_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1847_; 
v_manifestEntry_1842_ = lean_ctor_get(v_a_1838_, 4);
v_name_1843_ = lean_ctor_get(v_manifestEntry_1842_, 0);
lean_inc_ref(v_manifestEntry_1842_);
lean_inc(v_name_1843_);
v___x_1844_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1843_, v_manifestEntry_1842_, v_a_1823_);
v___x_1845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1845_, 0, v_a_1838_);
lean_ctor_set(v___x_1845_, 1, v___x_1844_);
if (v_isShared_1841_ == 0)
{
lean_ctor_set(v___x_1840_, 0, v___x_1845_);
v___x_1847_ = v___x_1840_;
goto v_reusejp_1846_;
}
else
{
lean_object* v_reuseFailAlloc_1848_; 
v_reuseFailAlloc_1848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1848_, 0, v___x_1845_);
v___x_1847_ = v_reuseFailAlloc_1848_;
goto v_reusejp_1846_;
}
v_reusejp_1846_:
{
return v___x_1847_;
}
}
}
else
{
lean_object* v_a_1850_; lean_object* v___x_1852_; uint8_t v_isShared_1853_; uint8_t v_isSharedCheck_1857_; 
lean_dec(v_a_1823_);
v_a_1850_ = lean_ctor_get(v___x_1837_, 0);
v_isSharedCheck_1857_ = !lean_is_exclusive(v___x_1837_);
if (v_isSharedCheck_1857_ == 0)
{
v___x_1852_ = v___x_1837_;
v_isShared_1853_ = v_isSharedCheck_1857_;
goto v_resetjp_1851_;
}
else
{
lean_inc(v_a_1850_);
lean_dec(v___x_1837_);
v___x_1852_ = lean_box(0);
v_isShared_1853_ = v_isSharedCheck_1857_;
goto v_resetjp_1851_;
}
v_resetjp_1851_:
{
lean_object* v___x_1855_; 
if (v_isShared_1853_ == 0)
{
v___x_1855_ = v___x_1852_;
goto v_reusejp_1854_;
}
else
{
lean_object* v_reuseFailAlloc_1856_; 
v_reuseFailAlloc_1856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1856_, 0, v_a_1850_);
v___x_1855_ = v_reuseFailAlloc_1856_;
goto v_reusejp_1854_;
}
v_reusejp_1854_:
{
return v___x_1855_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___boxed(lean_object* v_ws_1898_, lean_object* v_pkg_1899_, lean_object* v_dep_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_){
_start:
{
lean_object* v_res_1904_; 
v_res_1904_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_1898_, v_pkg_1899_, v_dep_1900_, v_a_1901_, v_a_1902_);
lean_dec_ref(v_a_1902_);
return v_res_1904_;
}
}
static uint32_t _init_l_Lake_restartCode(void){
_start:
{
uint32_t v___x_1905_; 
v___x_1905_ = 4;
return v___x_1905_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace(lean_object* v_src_1906_, lean_object* v_tc_x3f_1907_, uint8_t v_fixed_1908_, lean_object* v_self_1909_){
_start:
{
lean_object* v_clashes_1910_; lean_object* v___x_1912_; uint8_t v_isShared_1913_; uint8_t v_isSharedCheck_1917_; 
v_clashes_1910_ = lean_ctor_get(v_self_1909_, 2);
v_isSharedCheck_1917_ = !lean_is_exclusive(v_self_1909_);
if (v_isSharedCheck_1917_ == 0)
{
lean_object* v_unused_1918_; lean_object* v_unused_1919_; 
v_unused_1918_ = lean_ctor_get(v_self_1909_, 1);
lean_dec(v_unused_1918_);
v_unused_1919_ = lean_ctor_get(v_self_1909_, 0);
lean_dec(v_unused_1919_);
v___x_1912_ = v_self_1909_;
v_isShared_1913_ = v_isSharedCheck_1917_;
goto v_resetjp_1911_;
}
else
{
lean_inc(v_clashes_1910_);
lean_dec(v_self_1909_);
v___x_1912_ = lean_box(0);
v_isShared_1913_ = v_isSharedCheck_1917_;
goto v_resetjp_1911_;
}
v_resetjp_1911_:
{
lean_object* v___x_1915_; 
if (v_isShared_1913_ == 0)
{
lean_ctor_set(v___x_1912_, 1, v_tc_x3f_1907_);
lean_ctor_set(v___x_1912_, 0, v_src_1906_);
v___x_1915_ = v___x_1912_;
goto v_reusejp_1914_;
}
else
{
lean_object* v_reuseFailAlloc_1916_; 
v_reuseFailAlloc_1916_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1916_, 0, v_src_1906_);
lean_ctor_set(v_reuseFailAlloc_1916_, 1, v_tc_x3f_1907_);
lean_ctor_set(v_reuseFailAlloc_1916_, 2, v_clashes_1910_);
v___x_1915_ = v_reuseFailAlloc_1916_;
goto v_reusejp_1914_;
}
v_reusejp_1914_:
{
lean_ctor_set_uint8(v___x_1915_, sizeof(void*)*3, v_fixed_1908_);
return v___x_1915_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace___boxed(lean_object* v_src_1920_, lean_object* v_tc_x3f_1921_, lean_object* v_fixed_1922_, lean_object* v_self_1923_){
_start:
{
uint8_t v_fixed_boxed_1924_; lean_object* v_res_1925_; 
v_fixed_boxed_1924_ = lean_unbox(v_fixed_1922_);
v_res_1925_ = l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace(v_src_1920_, v_tc_x3f_1921_, v_fixed_boxed_1924_, v_self_1923_);
return v_res_1925_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash(lean_object* v_src_1926_, lean_object* v_ver_1927_, uint8_t v_fixed_1928_, lean_object* v_self_1929_){
_start:
{
lean_object* v_src_1930_; lean_object* v_tc_x3f_1931_; lean_object* v_clashes_1932_; uint8_t v_fixed_1933_; lean_object* v___x_1935_; uint8_t v_isShared_1936_; uint8_t v_isSharedCheck_1942_; 
v_src_1930_ = lean_ctor_get(v_self_1929_, 0);
v_tc_x3f_1931_ = lean_ctor_get(v_self_1929_, 1);
v_clashes_1932_ = lean_ctor_get(v_self_1929_, 2);
v_fixed_1933_ = lean_ctor_get_uint8(v_self_1929_, sizeof(void*)*3);
v_isSharedCheck_1942_ = !lean_is_exclusive(v_self_1929_);
if (v_isSharedCheck_1942_ == 0)
{
v___x_1935_ = v_self_1929_;
v_isShared_1936_ = v_isSharedCheck_1942_;
goto v_resetjp_1934_;
}
else
{
lean_inc(v_clashes_1932_);
lean_inc(v_tc_x3f_1931_);
lean_inc(v_src_1930_);
lean_dec(v_self_1929_);
v___x_1935_ = lean_box(0);
v_isShared_1936_ = v_isSharedCheck_1942_;
goto v_resetjp_1934_;
}
v_resetjp_1934_:
{
lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1940_; 
v___x_1937_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1937_, 0, v_src_1926_);
lean_ctor_set(v___x_1937_, 1, v_ver_1927_);
lean_ctor_set_uint8(v___x_1937_, sizeof(void*)*2, v_fixed_1928_);
v___x_1938_ = lean_array_push(v_clashes_1932_, v___x_1937_);
if (v_isShared_1936_ == 0)
{
lean_ctor_set(v___x_1935_, 2, v___x_1938_);
v___x_1940_ = v___x_1935_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_1941_; 
v_reuseFailAlloc_1941_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1941_, 0, v_src_1930_);
lean_ctor_set(v_reuseFailAlloc_1941_, 1, v_tc_x3f_1931_);
lean_ctor_set(v_reuseFailAlloc_1941_, 2, v___x_1938_);
lean_ctor_set_uint8(v_reuseFailAlloc_1941_, sizeof(void*)*3, v_fixed_1933_);
v___x_1940_ = v_reuseFailAlloc_1941_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
return v___x_1940_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash___boxed(lean_object* v_src_1943_, lean_object* v_ver_1944_, lean_object* v_fixed_1945_, lean_object* v_self_1946_){
_start:
{
uint8_t v_fixed_boxed_1947_; lean_object* v_res_1948_; 
v_fixed_boxed_1947_ = lean_unbox(v_fixed_1945_);
v_res_1948_ = l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash(v_src_1943_, v_ver_1944_, v_fixed_boxed_1947_, v_self_1946_);
return v_res_1948_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(lean_object* v___x_1953_, lean_object* v_as_1954_, size_t v_i_1955_, size_t v_stop_1956_, lean_object* v_b_1957_){
_start:
{
uint8_t v___x_1958_; 
v___x_1958_ = lean_usize_dec_eq(v_i_1955_, v_stop_1956_);
if (v___x_1958_ == 0)
{
lean_object* v___x_1959_; lean_object* v_src_1960_; lean_object* v_ver_1961_; uint8_t v_fixed_1962_; lean_object* v___x_1963_; uint8_t v___x_1964_; lean_object* v___y_1966_; lean_object* v___y_1967_; lean_object* v___y_1968_; lean_object* v___y_1979_; 
v___x_1959_ = lean_array_uget_borrowed(v_as_1954_, v_i_1955_);
v_src_1960_ = lean_ctor_get(v___x_1959_, 0);
v_ver_1961_ = lean_ctor_get(v___x_1959_, 1);
v_fixed_1962_ = lean_ctor_get_uint8(v___x_1959_, sizeof(void*)*2);
v___x_1963_ = lean_unsigned_to_nat(0u);
v___x_1964_ = lean_nat_dec_lt(v___x_1963_, v___x_1953_);
if (v_fixed_1962_ == 0)
{
lean_object* v___x_1983_; 
v___x_1983_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_1979_ = v___x_1983_;
goto v___jp_1978_;
}
else
{
lean_object* v___x_1984_; 
v___x_1984_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_1979_ = v___x_1984_;
goto v___jp_1978_;
}
v___jp_1965_:
{
lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; size_t v___x_1975_; size_t v___x_1976_; 
v___x_1969_ = lean_string_append(v___y_1966_, v___y_1968_);
lean_dec_ref(v___y_1968_);
v___x_1970_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_1971_ = lean_string_append(v___x_1969_, v___x_1970_);
lean_inc(v_src_1960_);
v___x_1972_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_src_1960_, v___x_1964_);
v___x_1973_ = lean_string_append(v___x_1971_, v___x_1972_);
lean_dec_ref(v___x_1972_);
v___x_1974_ = lean_string_append(v___x_1973_, v___y_1967_);
v___x_1975_ = ((size_t)1ULL);
v___x_1976_ = lean_usize_add(v_i_1955_, v___x_1975_);
v_i_1955_ = v___x_1976_;
v_b_1957_ = v___x_1974_;
goto _start;
}
v___jp_1978_:
{
lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v_toString_1982_; 
v___x_1980_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__1));
v___x_1981_ = lean_string_append(v_b_1957_, v___x_1980_);
v_toString_1982_ = lean_ctor_get(v_ver_1961_, 0);
lean_inc_ref(v_toString_1982_);
v___y_1966_ = v___x_1981_;
v___y_1967_ = v___y_1979_;
v___y_1968_ = v_toString_1982_;
goto v___jp_1965_;
}
}
else
{
return v_b_1957_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___boxed(lean_object* v___x_1985_, lean_object* v_as_1986_, lean_object* v_i_1987_, lean_object* v_stop_1988_, lean_object* v_b_1989_){
_start:
{
size_t v_i_boxed_1990_; size_t v_stop_boxed_1991_; lean_object* v_res_1992_; 
v_i_boxed_1990_ = lean_unbox_usize(v_i_1987_);
lean_dec(v_i_1987_);
v_stop_boxed_1991_ = lean_unbox_usize(v_stop_1988_);
lean_dec(v_stop_1988_);
v_res_1992_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(v___x_1985_, v_as_1986_, v_i_boxed_1990_, v_stop_boxed_1991_, v_b_1989_);
lean_dec_ref(v_as_1986_);
lean_dec(v___x_1985_);
return v_res_1992_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(lean_object* v___x_1993_, lean_object* v_as_1994_, size_t v_i_1995_, size_t v_stop_1996_, lean_object* v_b_1997_){
_start:
{
uint8_t v___x_1998_; 
v___x_1998_ = lean_usize_dec_eq(v_i_1995_, v_stop_1996_);
if (v___x_1998_ == 0)
{
lean_object* v___x_1999_; lean_object* v_src_2000_; lean_object* v_ver_2001_; uint8_t v_fixed_2002_; lean_object* v___x_2003_; uint8_t v___x_2004_; lean_object* v___y_2006_; lean_object* v___y_2007_; lean_object* v___y_2008_; lean_object* v___y_2019_; 
v___x_1999_ = lean_array_uget_borrowed(v_as_1994_, v_i_1995_);
v_src_2000_ = lean_ctor_get(v___x_1999_, 0);
v_ver_2001_ = lean_ctor_get(v___x_1999_, 1);
v_fixed_2002_ = lean_ctor_get_uint8(v___x_1999_, sizeof(void*)*2);
v___x_2003_ = lean_unsigned_to_nat(0u);
v___x_2004_ = lean_nat_dec_lt(v___x_2003_, v___x_1993_);
if (v_fixed_2002_ == 0)
{
lean_object* v___x_2023_; 
v___x_2023_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_2019_ = v___x_2023_;
goto v___jp_2018_;
}
else
{
lean_object* v___x_2024_; 
v___x_2024_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_2019_ = v___x_2024_;
goto v___jp_2018_;
}
v___jp_2005_:
{
lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; size_t v___x_2015_; size_t v___x_2016_; lean_object* v___x_2017_; 
v___x_2009_ = lean_string_append(v___y_2006_, v___y_2008_);
lean_dec_ref(v___y_2008_);
v___x_2010_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_2011_ = lean_string_append(v___x_2009_, v___x_2010_);
lean_inc(v_src_2000_);
v___x_2012_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_src_2000_, v___x_2004_);
v___x_2013_ = lean_string_append(v___x_2011_, v___x_2012_);
lean_dec_ref(v___x_2012_);
v___x_2014_ = lean_string_append(v___x_2013_, v___y_2007_);
v___x_2015_ = ((size_t)1ULL);
v___x_2016_ = lean_usize_add(v_i_1995_, v___x_2015_);
v___x_2017_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(v___x_1993_, v_as_1994_, v___x_2016_, v_stop_1996_, v___x_2014_);
return v___x_2017_;
}
v___jp_2018_:
{
lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v_toString_2022_; 
v___x_2020_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__1));
v___x_2021_ = lean_string_append(v_b_1997_, v___x_2020_);
v_toString_2022_ = lean_ctor_get(v_ver_2001_, 0);
lean_inc_ref(v_toString_2022_);
v___y_2006_ = v___x_2021_;
v___y_2007_ = v___y_2019_;
v___y_2008_ = v_toString_2022_;
goto v___jp_2005_;
}
}
else
{
return v_b_1997_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0___boxed(lean_object* v___x_2025_, lean_object* v_as_2026_, lean_object* v_i_2027_, lean_object* v_stop_2028_, lean_object* v_b_2029_){
_start:
{
size_t v_i_boxed_2030_; size_t v_stop_boxed_2031_; lean_object* v_res_2032_; 
v_i_boxed_2030_ = lean_unbox_usize(v_i_2027_);
lean_dec(v_i_2027_);
v_stop_boxed_2031_ = lean_unbox_usize(v_stop_2028_);
lean_dec(v_stop_2028_);
v_res_2032_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___x_2025_, v_as_2026_, v_i_boxed_2030_, v_stop_boxed_2031_, v_b_2029_);
lean_dec_ref(v_as_2026_);
lean_dec(v___x_2025_);
return v_res_2032_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(lean_object* v___x_2033_, lean_object* v_as_2034_, size_t v_i_2035_, size_t v_stop_2036_, lean_object* v_b_2037_, lean_object* v___y_2038_){
_start:
{
lean_object* v_a_2041_; uint8_t v___x_2045_; 
v___x_2045_ = lean_usize_dec_eq(v_i_2035_, v_stop_2036_);
if (v___x_2045_ == 0)
{
lean_object* v___x_2046_; lean_object* v_relPkgDir_2047_; lean_object* v_manifestEntry_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___x_2046_ = lean_array_uget_borrowed(v_as_2034_, v_i_2035_);
v_relPkgDir_2047_ = lean_ctor_get(v___x_2046_, 1);
v_manifestEntry_2048_ = lean_ctor_get(v___x_2046_, 4);
lean_inc_ref(v_relPkgDir_2047_);
lean_inc_ref(v___x_2033_);
v___x_2049_ = l_Lake_joinRelative(v___x_2033_, v_relPkgDir_2047_);
v___x_2050_ = l_Lake_toolchainFileName;
v___x_2051_ = l_System_FilePath_join(v___x_2049_, v___x_2050_);
v___x_2052_ = l_Lake_ToolchainVer_ofFile_x3f(v___x_2051_);
lean_dec_ref(v___x_2051_);
if (lean_obj_tag(v___x_2052_) == 0)
{
lean_object* v_a_2053_; 
v_a_2053_ = lean_ctor_get(v___x_2052_, 0);
lean_inc(v_a_2053_);
lean_dec_ref_known(v___x_2052_, 1);
if (lean_obj_tag(v_a_2053_) == 1)
{
lean_object* v_tc_x3f_2054_; 
v_tc_x3f_2054_ = lean_ctor_get(v_b_2037_, 1);
if (lean_obj_tag(v_tc_x3f_2054_) == 1)
{
lean_object* v_val_2055_; lean_object* v_src_2056_; lean_object* v_clashes_2057_; uint8_t v_fixed_2058_; lean_object* v_val_2059_; uint8_t v___x_2060_; 
v_val_2055_ = lean_ctor_get(v_a_2053_, 0);
v_src_2056_ = lean_ctor_get(v_b_2037_, 0);
v_clashes_2057_ = lean_ctor_get(v_b_2037_, 2);
v_fixed_2058_ = lean_ctor_get_uint8(v_b_2037_, sizeof(void*)*3);
v_val_2059_ = lean_ctor_get(v_tc_x3f_2054_, 0);
v___x_2060_ = l_Lake_MaterializedDep_fixedToolchain(v___x_2046_);
if (v___x_2060_ == 0)
{
uint8_t v___x_2066_; 
v___x_2066_ = l_Lake_ToolchainVer_ble(v_val_2055_, v_val_2059_);
if (v___x_2066_ == 0)
{
lean_object* v___x_2068_; uint8_t v_isShared_2069_; uint8_t v_isSharedCheck_2075_; 
lean_inc_ref(v_clashes_2057_);
lean_inc(v_src_2056_);
lean_inc_ref(v_tc_x3f_2054_);
v_isSharedCheck_2075_ = !lean_is_exclusive(v_b_2037_);
if (v_isSharedCheck_2075_ == 0)
{
lean_object* v_unused_2076_; lean_object* v_unused_2077_; lean_object* v_unused_2078_; 
v_unused_2076_ = lean_ctor_get(v_b_2037_, 2);
lean_dec(v_unused_2076_);
v_unused_2077_ = lean_ctor_get(v_b_2037_, 1);
lean_dec(v_unused_2077_);
v_unused_2078_ = lean_ctor_get(v_b_2037_, 0);
lean_dec(v_unused_2078_);
v___x_2068_ = v_b_2037_;
v_isShared_2069_ = v_isSharedCheck_2075_;
goto v_resetjp_2067_;
}
else
{
lean_dec(v_b_2037_);
v___x_2068_ = lean_box(0);
v_isShared_2069_ = v_isSharedCheck_2075_;
goto v_resetjp_2067_;
}
v_resetjp_2067_:
{
if (v_fixed_2058_ == 0)
{
uint8_t v___x_2070_; 
v___x_2070_ = l_Lake_ToolchainVer_blt(v_val_2059_, v_val_2055_);
if (v___x_2070_ == 0)
{
lean_inc(v_val_2055_);
lean_del_object(v___x_2068_);
lean_dec_ref_known(v_a_2053_, 1);
goto v___jp_2061_;
}
else
{
lean_object* v_name_2071_; lean_object* v___x_2073_; 
lean_dec(v_src_2056_);
lean_dec_ref_known(v_tc_x3f_2054_, 1);
v_name_2071_ = lean_ctor_get(v_manifestEntry_2048_, 0);
lean_inc(v_name_2071_);
if (v_isShared_2069_ == 0)
{
lean_ctor_set(v___x_2068_, 1, v_a_2053_);
lean_ctor_set(v___x_2068_, 0, v_name_2071_);
v___x_2073_ = v___x_2068_;
goto v_reusejp_2072_;
}
else
{
lean_object* v_reuseFailAlloc_2074_; 
v_reuseFailAlloc_2074_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2074_, 0, v_name_2071_);
lean_ctor_set(v_reuseFailAlloc_2074_, 1, v_a_2053_);
lean_ctor_set(v_reuseFailAlloc_2074_, 2, v_clashes_2057_);
v___x_2073_ = v_reuseFailAlloc_2074_;
goto v_reusejp_2072_;
}
v_reusejp_2072_:
{
lean_ctor_set_uint8(v___x_2073_, sizeof(void*)*3, v___x_2060_);
v_a_2041_ = v___x_2073_;
goto v___jp_2040_;
}
}
}
else
{
lean_inc(v_val_2055_);
lean_del_object(v___x_2068_);
lean_dec_ref_known(v_a_2053_, 1);
goto v___jp_2061_;
}
}
}
else
{
lean_dec_ref_known(v_a_2053_, 1);
v_a_2041_ = v_b_2037_;
goto v___jp_2040_;
}
}
else
{
if (v_fixed_2058_ == 0)
{
lean_object* v___x_2080_; uint8_t v_isShared_2081_; uint8_t v_isSharedCheck_2093_; 
lean_inc_ref(v_clashes_2057_);
lean_inc(v_src_2056_);
lean_inc_ref(v_tc_x3f_2054_);
v_isSharedCheck_2093_ = !lean_is_exclusive(v_b_2037_);
if (v_isSharedCheck_2093_ == 0)
{
lean_object* v_unused_2094_; lean_object* v_unused_2095_; lean_object* v_unused_2096_; 
v_unused_2094_ = lean_ctor_get(v_b_2037_, 2);
lean_dec(v_unused_2094_);
v_unused_2095_ = lean_ctor_get(v_b_2037_, 1);
lean_dec(v_unused_2095_);
v_unused_2096_ = lean_ctor_get(v_b_2037_, 0);
lean_dec(v_unused_2096_);
v___x_2080_ = v_b_2037_;
v_isShared_2081_ = v_isSharedCheck_2093_;
goto v_resetjp_2079_;
}
else
{
lean_dec(v_b_2037_);
v___x_2080_ = lean_box(0);
v_isShared_2081_ = v_isSharedCheck_2093_;
goto v_resetjp_2079_;
}
v_resetjp_2079_:
{
uint8_t v___x_2082_; 
v___x_2082_ = l_Lake_ToolchainVer_ble(v_val_2059_, v_val_2055_);
if (v___x_2082_ == 0)
{
lean_object* v_name_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2087_; 
lean_inc(v_val_2055_);
lean_dec_ref_known(v_a_2053_, 1);
v_name_2083_ = lean_ctor_get(v_manifestEntry_2048_, 0);
lean_inc(v_name_2083_);
v___x_2084_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2084_, 0, v_name_2083_);
lean_ctor_set(v___x_2084_, 1, v_val_2055_);
lean_ctor_set_uint8(v___x_2084_, sizeof(void*)*2, v___x_2060_);
v___x_2085_ = lean_array_push(v_clashes_2057_, v___x_2084_);
if (v_isShared_2081_ == 0)
{
lean_ctor_set(v___x_2080_, 2, v___x_2085_);
v___x_2087_ = v___x_2080_;
goto v_reusejp_2086_;
}
else
{
lean_object* v_reuseFailAlloc_2088_; 
v_reuseFailAlloc_2088_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2088_, 0, v_src_2056_);
lean_ctor_set(v_reuseFailAlloc_2088_, 1, v_tc_x3f_2054_);
lean_ctor_set(v_reuseFailAlloc_2088_, 2, v___x_2085_);
lean_ctor_set_uint8(v_reuseFailAlloc_2088_, sizeof(void*)*3, v_fixed_2058_);
v___x_2087_ = v_reuseFailAlloc_2088_;
goto v_reusejp_2086_;
}
v_reusejp_2086_:
{
v_a_2041_ = v___x_2087_;
goto v___jp_2040_;
}
}
else
{
lean_object* v_name_2089_; lean_object* v___x_2091_; 
lean_dec(v_src_2056_);
lean_dec_ref_known(v_tc_x3f_2054_, 1);
v_name_2089_ = lean_ctor_get(v_manifestEntry_2048_, 0);
lean_inc(v_name_2089_);
if (v_isShared_2081_ == 0)
{
lean_ctor_set(v___x_2080_, 1, v_a_2053_);
lean_ctor_set(v___x_2080_, 0, v_name_2089_);
v___x_2091_ = v___x_2080_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2092_; 
v_reuseFailAlloc_2092_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2092_, 0, v_name_2089_);
lean_ctor_set(v_reuseFailAlloc_2092_, 1, v_a_2053_);
lean_ctor_set(v_reuseFailAlloc_2092_, 2, v_clashes_2057_);
v___x_2091_ = v_reuseFailAlloc_2092_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
lean_ctor_set_uint8(v___x_2091_, sizeof(void*)*3, v___x_2060_);
v_a_2041_ = v___x_2091_;
goto v___jp_2040_;
}
}
}
}
else
{
uint8_t v___x_2097_; 
lean_inc_n(v_val_2055_, 2);
lean_dec_ref_known(v_a_2053_, 1);
lean_inc(v_val_2059_);
v___x_2097_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_2059_, v_val_2055_);
if (v___x_2097_ == 0)
{
lean_object* v___x_2099_; uint8_t v_isShared_2100_; uint8_t v_isSharedCheck_2107_; 
lean_inc_ref(v_clashes_2057_);
lean_inc(v_src_2056_);
lean_inc_ref(v_tc_x3f_2054_);
v_isSharedCheck_2107_ = !lean_is_exclusive(v_b_2037_);
if (v_isSharedCheck_2107_ == 0)
{
lean_object* v_unused_2108_; lean_object* v_unused_2109_; lean_object* v_unused_2110_; 
v_unused_2108_ = lean_ctor_get(v_b_2037_, 2);
lean_dec(v_unused_2108_);
v_unused_2109_ = lean_ctor_get(v_b_2037_, 1);
lean_dec(v_unused_2109_);
v_unused_2110_ = lean_ctor_get(v_b_2037_, 0);
lean_dec(v_unused_2110_);
v___x_2099_ = v_b_2037_;
v_isShared_2100_ = v_isSharedCheck_2107_;
goto v_resetjp_2098_;
}
else
{
lean_dec(v_b_2037_);
v___x_2099_ = lean_box(0);
v_isShared_2100_ = v_isSharedCheck_2107_;
goto v_resetjp_2098_;
}
v_resetjp_2098_:
{
lean_object* v_name_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2105_; 
v_name_2101_ = lean_ctor_get(v_manifestEntry_2048_, 0);
lean_inc(v_name_2101_);
v___x_2102_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2102_, 0, v_name_2101_);
lean_ctor_set(v___x_2102_, 1, v_val_2055_);
lean_ctor_set_uint8(v___x_2102_, sizeof(void*)*2, v___x_2060_);
v___x_2103_ = lean_array_push(v_clashes_2057_, v___x_2102_);
if (v_isShared_2100_ == 0)
{
lean_ctor_set(v___x_2099_, 2, v___x_2103_);
v___x_2105_ = v___x_2099_;
goto v_reusejp_2104_;
}
else
{
lean_object* v_reuseFailAlloc_2106_; 
v_reuseFailAlloc_2106_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2106_, 0, v_src_2056_);
lean_ctor_set(v_reuseFailAlloc_2106_, 1, v_tc_x3f_2054_);
lean_ctor_set(v_reuseFailAlloc_2106_, 2, v___x_2103_);
lean_ctor_set_uint8(v_reuseFailAlloc_2106_, sizeof(void*)*3, v_fixed_2058_);
v___x_2105_ = v_reuseFailAlloc_2106_;
goto v_reusejp_2104_;
}
v_reusejp_2104_:
{
v_a_2041_ = v___x_2105_;
goto v___jp_2040_;
}
}
}
else
{
lean_dec(v_val_2055_);
v_a_2041_ = v_b_2037_;
goto v___jp_2040_;
}
}
}
v___jp_2061_:
{
lean_object* v_name_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; 
v_name_2062_ = lean_ctor_get(v_manifestEntry_2048_, 0);
lean_inc(v_name_2062_);
v___x_2063_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2063_, 0, v_name_2062_);
lean_ctor_set(v___x_2063_, 1, v_val_2055_);
lean_ctor_set_uint8(v___x_2063_, sizeof(void*)*2, v___x_2060_);
v___x_2064_ = lean_array_push(v_clashes_2057_, v___x_2063_);
v___x_2065_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2065_, 0, v_src_2056_);
lean_ctor_set(v___x_2065_, 1, v_tc_x3f_2054_);
lean_ctor_set(v___x_2065_, 2, v___x_2064_);
lean_ctor_set_uint8(v___x_2065_, sizeof(void*)*3, v_fixed_2058_);
v_a_2041_ = v___x_2065_;
goto v___jp_2040_;
}
}
else
{
lean_object* v_clashes_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2120_; 
v_clashes_2111_ = lean_ctor_get(v_b_2037_, 2);
v_isSharedCheck_2120_ = !lean_is_exclusive(v_b_2037_);
if (v_isSharedCheck_2120_ == 0)
{
lean_object* v_unused_2121_; lean_object* v_unused_2122_; 
v_unused_2121_ = lean_ctor_get(v_b_2037_, 1);
lean_dec(v_unused_2121_);
v_unused_2122_ = lean_ctor_get(v_b_2037_, 0);
lean_dec(v_unused_2122_);
v___x_2113_ = v_b_2037_;
v_isShared_2114_ = v_isSharedCheck_2120_;
goto v_resetjp_2112_;
}
else
{
lean_inc(v_clashes_2111_);
lean_dec(v_b_2037_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2120_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v_name_2115_; uint8_t v___x_2116_; lean_object* v___x_2118_; 
v_name_2115_ = lean_ctor_get(v_manifestEntry_2048_, 0);
v___x_2116_ = l_Lake_MaterializedDep_fixedToolchain(v___x_2046_);
lean_inc(v_name_2115_);
if (v_isShared_2114_ == 0)
{
lean_ctor_set(v___x_2113_, 1, v_a_2053_);
lean_ctor_set(v___x_2113_, 0, v_name_2115_);
v___x_2118_ = v___x_2113_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2119_; 
v_reuseFailAlloc_2119_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2119_, 0, v_name_2115_);
lean_ctor_set(v_reuseFailAlloc_2119_, 1, v_a_2053_);
lean_ctor_set(v_reuseFailAlloc_2119_, 2, v_clashes_2111_);
v___x_2118_ = v_reuseFailAlloc_2119_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
lean_ctor_set_uint8(v___x_2118_, sizeof(void*)*3, v___x_2116_);
v_a_2041_ = v___x_2118_;
goto v___jp_2040_;
}
}
}
}
else
{
lean_dec(v_a_2053_);
v_a_2041_ = v_b_2037_;
goto v___jp_2040_;
}
}
else
{
lean_object* v_a_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2135_; 
lean_dec_ref(v_b_2037_);
lean_dec_ref(v___x_2033_);
v_a_2123_ = lean_ctor_get(v___x_2052_, 0);
v_isSharedCheck_2135_ = !lean_is_exclusive(v___x_2052_);
if (v_isSharedCheck_2135_ == 0)
{
v___x_2125_ = v___x_2052_;
v_isShared_2126_ = v_isSharedCheck_2135_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_a_2123_);
lean_dec(v___x_2052_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2135_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
lean_object* v___x_2127_; uint8_t v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2133_; 
v___x_2127_ = lean_io_error_to_string(v_a_2123_);
v___x_2128_ = 3;
v___x_2129_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2129_, 0, v___x_2127_);
lean_ctor_set_uint8(v___x_2129_, sizeof(void*)*1, v___x_2128_);
lean_inc_ref(v___y_2038_);
v___x_2130_ = lean_apply_2(v___y_2038_, v___x_2129_, lean_box(0));
v___x_2131_ = lean_box(0);
if (v_isShared_2126_ == 0)
{
lean_ctor_set(v___x_2125_, 0, v___x_2131_);
v___x_2133_ = v___x_2125_;
goto v_reusejp_2132_;
}
else
{
lean_object* v_reuseFailAlloc_2134_; 
v_reuseFailAlloc_2134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2134_, 0, v___x_2131_);
v___x_2133_ = v_reuseFailAlloc_2134_;
goto v_reusejp_2132_;
}
v_reusejp_2132_:
{
return v___x_2133_;
}
}
}
}
else
{
lean_object* v___x_2136_; 
lean_dec_ref(v___x_2033_);
v___x_2136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2136_, 0, v_b_2037_);
return v___x_2136_;
}
v___jp_2040_:
{
size_t v___x_2042_; size_t v___x_2043_; 
v___x_2042_ = ((size_t)1ULL);
v___x_2043_ = lean_usize_add(v_i_2035_, v___x_2042_);
v_i_2035_ = v___x_2043_;
v_b_2037_ = v_a_2041_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1___boxed(lean_object* v___x_2137_, lean_object* v_as_2138_, lean_object* v_i_2139_, lean_object* v_stop_2140_, lean_object* v_b_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_){
_start:
{
size_t v_i_boxed_2144_; size_t v_stop_boxed_2145_; lean_object* v_res_2146_; 
v_i_boxed_2144_ = lean_unbox_usize(v_i_2139_);
lean_dec(v_i_2139_);
v_stop_boxed_2145_ = lean_unbox_usize(v_stop_2140_);
lean_dec(v_stop_2140_);
v_res_2146_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v___x_2137_, v_as_2138_, v_i_boxed_2144_, v_stop_boxed_2145_, v_b_2141_, v___y_2142_);
lean_dec_ref(v___y_2142_);
lean_dec_ref(v_as_2138_);
return v_res_2146_;
}
}
static lean_object* _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7(void){
_start:
{
lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2157_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__4));
v___x_2158_ = lean_unsigned_to_nat(4u);
v___x_2159_ = lean_mk_empty_array_with_capacity(v___x_2158_);
v___x_2160_ = lean_array_push(v___x_2159_, v___x_2157_);
return v___x_2160_;
}
}
static lean_object* _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8(void){
_start:
{
lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; 
v___x_2161_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__5));
v___x_2162_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7);
v___x_2163_ = lean_array_push(v___x_2162_, v___x_2161_);
return v___x_2163_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain(lean_object* v_ws_2184_, lean_object* v_rootDeps_2185_, lean_object* v_a_2186_){
_start:
{
lean_object* v___y_2189_; lean_object* v___y_2195_; lean_object* v___y_2196_; lean_object* v___y_2197_; uint8_t v___y_2202_; lean_object* v___y_2203_; lean_object* v___y_2204_; lean_object* v___y_2205_; lean_object* v___y_2206_; lean_object* v___y_2207_; lean_object* v___y_2208_; lean_object* v___y_2216_; uint8_t v___y_2217_; lean_object* v___y_2218_; lean_object* v___y_2219_; lean_object* v___y_2220_; lean_object* v___y_2221_; lean_object* v_lakeEnv_2224_; lean_object* v_lakeArgs_x3f_2225_; lean_object* v_packages_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v_baseName_2229_; lean_object* v_dir_2230_; lean_object* v_config_2231_; lean_object* v___x_2232_; lean_object* v_rootToolchainFile_2233_; uint8_t v___y_2235_; uint8_t v___y_2236_; lean_object* v___y_2237_; lean_object* v___y_2238_; lean_object* v___y_2382_; uint8_t v___y_2383_; lean_object* v___x_2387_; lean_object* v___x_2388_; 
v_lakeEnv_2224_ = lean_ctor_get(v_ws_2184_, 0);
lean_inc_ref(v_lakeEnv_2224_);
v_lakeArgs_x3f_2225_ = lean_ctor_get(v_ws_2184_, 3);
lean_inc(v_lakeArgs_x3f_2225_);
v_packages_2226_ = lean_ctor_get(v_ws_2184_, 4);
lean_inc_ref(v_packages_2226_);
lean_dec_ref(v_ws_2184_);
v___x_2227_ = lean_unsigned_to_nat(0u);
v___x_2228_ = lean_array_fget(v_packages_2226_, v___x_2227_);
lean_dec_ref(v_packages_2226_);
v_baseName_2229_ = lean_ctor_get(v___x_2228_, 1);
lean_inc(v_baseName_2229_);
v_dir_2230_ = lean_ctor_get(v___x_2228_, 4);
lean_inc_ref_n(v_dir_2230_, 3);
v_config_2231_ = lean_ctor_get(v___x_2228_, 6);
lean_inc_ref(v_config_2231_);
lean_dec(v___x_2228_);
v___x_2232_ = l_Lake_toolchainFileName;
v_rootToolchainFile_2233_ = l_Lake_joinRelative(v_dir_2230_, v___x_2232_);
v___x_2387_ = l_System_FilePath_join(v_dir_2230_, v___x_2232_);
v___x_2388_ = l_Lake_ToolchainVer_ofFile_x3f(v___x_2387_);
lean_dec_ref(v___x_2387_);
if (lean_obj_tag(v___x_2388_) == 0)
{
lean_object* v_a_2389_; lean_object* v___x_2391_; uint8_t v_isShared_2392_; uint8_t v_isSharedCheck_2441_; 
v_a_2389_ = lean_ctor_get(v___x_2388_, 0);
v_isSharedCheck_2441_ = !lean_is_exclusive(v___x_2388_);
if (v_isSharedCheck_2441_ == 0)
{
v___x_2391_ = v___x_2388_;
v_isShared_2392_ = v_isSharedCheck_2441_;
goto v_resetjp_2390_;
}
else
{
lean_inc(v_a_2389_);
lean_dec(v___x_2388_);
v___x_2391_ = lean_box(0);
v_isShared_2392_ = v_isSharedCheck_2441_;
goto v_resetjp_2390_;
}
v_resetjp_2390_:
{
lean_object* v_src_2394_; lean_object* v_tc_x3f_2395_; lean_object* v_clashes_2396_; uint8_t v_fixed_2397_; uint8_t v_fixedToolchain_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; uint8_t v___x_2423_; 
v_fixedToolchain_2420_ = lean_ctor_get_uint8(v_config_2231_, sizeof(void*)*29 + 6);
lean_dec_ref(v_config_2231_);
v___x_2421_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__19));
v___x_2422_ = lean_array_get_size(v_rootDeps_2185_);
v___x_2423_ = lean_nat_dec_lt(v___x_2227_, v___x_2422_);
if (v___x_2423_ == 0)
{
lean_dec_ref(v_dir_2230_);
lean_inc(v_a_2389_);
v_src_2394_ = v_baseName_2229_;
v_tc_x3f_2395_ = v_a_2389_;
v_clashes_2396_ = v___x_2421_;
v_fixed_2397_ = v_fixedToolchain_2420_;
goto v___jp_2393_;
}
else
{
lean_object* v___x_2424_; size_t v___x_2425_; size_t v___x_2426_; lean_object* v___x_2427_; 
lean_inc(v_a_2389_);
v___x_2424_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2424_, 0, v_baseName_2229_);
lean_ctor_set(v___x_2424_, 1, v_a_2389_);
lean_ctor_set(v___x_2424_, 2, v___x_2421_);
lean_ctor_set_uint8(v___x_2424_, sizeof(void*)*3, v_fixedToolchain_2420_);
v___x_2425_ = ((size_t)0ULL);
v___x_2426_ = lean_usize_of_nat(v___x_2422_);
v___x_2427_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v_dir_2230_, v_rootDeps_2185_, v___x_2425_, v___x_2426_, v___x_2424_, v_a_2186_);
if (lean_obj_tag(v___x_2427_) == 0)
{
lean_object* v_a_2428_; lean_object* v_src_2429_; lean_object* v_tc_x3f_2430_; lean_object* v_clashes_2431_; uint8_t v_fixed_2432_; 
v_a_2428_ = lean_ctor_get(v___x_2427_, 0);
lean_inc(v_a_2428_);
lean_dec_ref_known(v___x_2427_, 1);
v_src_2429_ = lean_ctor_get(v_a_2428_, 0);
lean_inc(v_src_2429_);
v_tc_x3f_2430_ = lean_ctor_get(v_a_2428_, 1);
lean_inc(v_tc_x3f_2430_);
v_clashes_2431_ = lean_ctor_get(v_a_2428_, 2);
lean_inc_ref(v_clashes_2431_);
v_fixed_2432_ = lean_ctor_get_uint8(v_a_2428_, sizeof(void*)*3);
lean_dec(v_a_2428_);
v_src_2394_ = v_src_2429_;
v_tc_x3f_2395_ = v_tc_x3f_2430_;
v_clashes_2396_ = v_clashes_2431_;
v_fixed_2397_ = v_fixed_2432_;
goto v___jp_2393_;
}
else
{
lean_object* v_a_2433_; lean_object* v___x_2435_; uint8_t v_isShared_2436_; uint8_t v_isSharedCheck_2440_; 
lean_del_object(v___x_2391_);
lean_dec(v_a_2389_);
lean_dec_ref(v_rootToolchainFile_2233_);
lean_dec(v_lakeArgs_x3f_2225_);
lean_dec_ref(v_lakeEnv_2224_);
v_a_2433_ = lean_ctor_get(v___x_2427_, 0);
v_isSharedCheck_2440_ = !lean_is_exclusive(v___x_2427_);
if (v_isSharedCheck_2440_ == 0)
{
v___x_2435_ = v___x_2427_;
v_isShared_2436_ = v_isSharedCheck_2440_;
goto v_resetjp_2434_;
}
else
{
lean_inc(v_a_2433_);
lean_dec(v___x_2427_);
v___x_2435_ = lean_box(0);
v_isShared_2436_ = v_isSharedCheck_2440_;
goto v_resetjp_2434_;
}
v_resetjp_2434_:
{
lean_object* v___x_2438_; 
if (v_isShared_2436_ == 0)
{
v___x_2438_ = v___x_2435_;
goto v_reusejp_2437_;
}
else
{
lean_object* v_reuseFailAlloc_2439_; 
v_reuseFailAlloc_2439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2439_, 0, v_a_2433_);
v___x_2438_ = v_reuseFailAlloc_2439_;
goto v_reusejp_2437_;
}
v_reusejp_2437_:
{
return v___x_2438_;
}
}
}
}
v___jp_2393_:
{
lean_object* v___x_2398_; uint8_t v___x_2399_; 
v___x_2398_ = lean_array_get_size(v_clashes_2396_);
v___x_2399_ = lean_nat_dec_lt(v___x_2227_, v___x_2398_);
if (v___x_2399_ == 0)
{
lean_dec_ref(v_clashes_2396_);
lean_dec(v_src_2394_);
if (lean_obj_tag(v_tc_x3f_2395_) == 1)
{
if (lean_obj_tag(v_a_2389_) == 0)
{
lean_object* v_val_2400_; 
lean_del_object(v___x_2391_);
v_val_2400_ = lean_ctor_get(v_tc_x3f_2395_, 0);
lean_inc(v_val_2400_);
lean_dec_ref_known(v_tc_x3f_2395_, 1);
v___y_2382_ = v_val_2400_;
v___y_2383_ = v___x_2399_;
goto v___jp_2381_;
}
else
{
lean_object* v_val_2401_; lean_object* v_val_2402_; uint8_t v___x_2403_; 
v_val_2401_ = lean_ctor_get(v_tc_x3f_2395_, 0);
lean_inc_n(v_val_2401_, 2);
lean_dec_ref_known(v_tc_x3f_2395_, 1);
v_val_2402_ = lean_ctor_get(v_a_2389_, 0);
lean_inc(v_val_2402_);
lean_dec_ref_known(v_a_2389_, 1);
v___x_2403_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_2402_, v_val_2401_);
if (v___x_2403_ == 0)
{
lean_del_object(v___x_2391_);
v___y_2382_ = v_val_2401_;
v___y_2383_ = v___x_2403_;
goto v___jp_2381_;
}
else
{
lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2408_; 
lean_dec(v_val_2401_);
lean_dec_ref(v_rootToolchainFile_2233_);
lean_dec(v_lakeArgs_x3f_2225_);
lean_dec_ref(v_lakeEnv_2224_);
v___x_2404_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15));
lean_inc_ref(v_a_2186_);
v___x_2405_ = lean_apply_2(v_a_2186_, v___x_2404_, lean_box(0));
v___x_2406_ = lean_box(0);
if (v_isShared_2392_ == 0)
{
lean_ctor_set(v___x_2391_, 0, v___x_2406_);
v___x_2408_ = v___x_2391_;
goto v_reusejp_2407_;
}
else
{
lean_object* v_reuseFailAlloc_2409_; 
v_reuseFailAlloc_2409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2409_, 0, v___x_2406_);
v___x_2408_ = v_reuseFailAlloc_2409_;
goto v_reusejp_2407_;
}
v_reusejp_2407_:
{
return v___x_2408_;
}
}
}
}
else
{
lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2413_; 
lean_dec(v_tc_x3f_2395_);
lean_dec(v_a_2389_);
lean_dec_ref(v_rootToolchainFile_2233_);
lean_dec(v_lakeArgs_x3f_2225_);
lean_dec_ref(v_lakeEnv_2224_);
v___x_2410_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__17));
lean_inc_ref(v_a_2186_);
v___x_2411_ = lean_apply_2(v_a_2186_, v___x_2410_, lean_box(0));
if (v_isShared_2392_ == 0)
{
lean_ctor_set(v___x_2391_, 0, v___x_2411_);
v___x_2413_ = v___x_2391_;
goto v_reusejp_2412_;
}
else
{
lean_object* v_reuseFailAlloc_2414_; 
v_reuseFailAlloc_2414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2414_, 0, v___x_2411_);
v___x_2413_ = v_reuseFailAlloc_2414_;
goto v_reusejp_2412_;
}
v_reusejp_2412_:
{
return v___x_2413_;
}
}
}
else
{
lean_del_object(v___x_2391_);
lean_dec(v_a_2389_);
lean_dec_ref(v_rootToolchainFile_2233_);
lean_dec(v_lakeArgs_x3f_2225_);
lean_dec_ref(v_lakeEnv_2224_);
if (lean_obj_tag(v_tc_x3f_2395_) == 1)
{
if (v_fixed_2397_ == 0)
{
lean_object* v_val_2415_; lean_object* v___x_2416_; 
v_val_2415_ = lean_ctor_get(v_tc_x3f_2395_, 0);
lean_inc(v_val_2415_);
lean_dec_ref_known(v_tc_x3f_2395_, 1);
v___x_2416_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_2216_ = v_val_2415_;
v___y_2217_ = v___x_2399_;
v___y_2218_ = v___x_2398_;
v___y_2219_ = v_clashes_2396_;
v___y_2220_ = v_src_2394_;
v___y_2221_ = v___x_2416_;
goto v___jp_2215_;
}
else
{
lean_object* v_val_2417_; lean_object* v___x_2418_; 
v_val_2417_ = lean_ctor_get(v_tc_x3f_2395_, 0);
lean_inc(v_val_2417_);
lean_dec_ref_known(v_tc_x3f_2395_, 1);
v___x_2418_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_2216_ = v_val_2417_;
v___y_2217_ = v___x_2399_;
v___y_2218_ = v___x_2398_;
v___y_2219_ = v_clashes_2396_;
v___y_2220_ = v_src_2394_;
v___y_2221_ = v___x_2418_;
goto v___jp_2215_;
}
}
else
{
lean_object* v___x_2419_; 
lean_dec(v_tc_x3f_2395_);
lean_dec(v_src_2394_);
v___x_2419_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__18));
v___y_2195_ = v___x_2398_;
v___y_2196_ = v_clashes_2396_;
v___y_2197_ = v___x_2419_;
goto v___jp_2194_;
}
}
}
}
}
else
{
lean_object* v_a_2442_; lean_object* v___x_2444_; uint8_t v_isShared_2445_; uint8_t v_isSharedCheck_2454_; 
lean_dec_ref(v_rootToolchainFile_2233_);
lean_dec_ref(v_config_2231_);
lean_dec_ref(v_dir_2230_);
lean_dec(v_baseName_2229_);
lean_dec(v_lakeArgs_x3f_2225_);
lean_dec_ref(v_lakeEnv_2224_);
v_a_2442_ = lean_ctor_get(v___x_2388_, 0);
v_isSharedCheck_2454_ = !lean_is_exclusive(v___x_2388_);
if (v_isSharedCheck_2454_ == 0)
{
v___x_2444_ = v___x_2388_;
v_isShared_2445_ = v_isSharedCheck_2454_;
goto v_resetjp_2443_;
}
else
{
lean_inc(v_a_2442_);
lean_dec(v___x_2388_);
v___x_2444_ = lean_box(0);
v_isShared_2445_ = v_isSharedCheck_2454_;
goto v_resetjp_2443_;
}
v_resetjp_2443_:
{
lean_object* v___x_2446_; uint8_t v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2452_; 
v___x_2446_ = lean_io_error_to_string(v_a_2442_);
v___x_2447_ = 3;
v___x_2448_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2448_, 0, v___x_2446_);
lean_ctor_set_uint8(v___x_2448_, sizeof(void*)*1, v___x_2447_);
lean_inc_ref(v_a_2186_);
v___x_2449_ = lean_apply_2(v_a_2186_, v___x_2448_, lean_box(0));
v___x_2450_ = lean_box(0);
if (v_isShared_2445_ == 0)
{
lean_ctor_set(v___x_2444_, 0, v___x_2450_);
v___x_2452_ = v___x_2444_;
goto v_reusejp_2451_;
}
else
{
lean_object* v_reuseFailAlloc_2453_; 
v_reuseFailAlloc_2453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2453_, 0, v___x_2450_);
v___x_2452_ = v_reuseFailAlloc_2453_;
goto v_reusejp_2451_;
}
v_reusejp_2451_:
{
return v___x_2452_;
}
}
}
v___jp_2188_:
{
uint8_t v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; 
v___x_2190_ = 2;
v___x_2191_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2191_, 0, v___y_2189_);
lean_ctor_set_uint8(v___x_2191_, sizeof(void*)*1, v___x_2190_);
lean_inc_ref(v_a_2186_);
v___x_2192_ = lean_apply_2(v_a_2186_, v___x_2191_, lean_box(0));
v___x_2193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2193_, 0, v___x_2192_);
return v___x_2193_;
}
v___jp_2194_:
{
size_t v___x_2198_; size_t v___x_2199_; lean_object* v___x_2200_; 
v___x_2198_ = ((size_t)0ULL);
v___x_2199_ = lean_usize_of_nat(v___y_2195_);
v___x_2200_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___y_2195_, v___y_2196_, v___x_2198_, v___x_2199_, v___y_2197_);
lean_dec_ref(v___y_2196_);
lean_dec(v___y_2195_);
v___y_2189_ = v___x_2200_;
goto v___jp_2188_;
}
v___jp_2201_:
{
lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; 
lean_inc_ref(v___y_2205_);
v___x_2209_ = lean_string_append(v___y_2205_, v___y_2208_);
lean_dec_ref(v___y_2208_);
v___x_2210_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_2211_ = lean_string_append(v___x_2209_, v___x_2210_);
v___x_2212_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_2207_, v___y_2202_);
v___x_2213_ = lean_string_append(v___x_2211_, v___x_2212_);
lean_dec_ref(v___x_2212_);
v___x_2214_ = lean_string_append(v___x_2213_, v___y_2204_);
if (v___y_2202_ == 0)
{
lean_dec_ref(v___y_2206_);
lean_dec(v___y_2203_);
v___y_2189_ = v___x_2214_;
goto v___jp_2188_;
}
else
{
v___y_2195_ = v___y_2203_;
v___y_2196_ = v___y_2206_;
v___y_2197_ = v___x_2214_;
goto v___jp_2194_;
}
}
v___jp_2215_:
{
lean_object* v___x_2222_; lean_object* v_toString_2223_; 
v___x_2222_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__0));
v_toString_2223_ = lean_ctor_get(v___y_2216_, 0);
lean_inc_ref(v_toString_2223_);
lean_dec_ref(v___y_2216_);
v___y_2202_ = v___y_2217_;
v___y_2203_ = v___y_2218_;
v___y_2204_ = v___y_2221_;
v___y_2205_ = v___x_2222_;
v___y_2206_ = v___y_2219_;
v___y_2207_ = v___y_2220_;
v___y_2208_ = v_toString_2223_;
goto v___jp_2201_;
}
v___jp_2234_:
{
lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; uint8_t v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; 
lean_inc_ref(v___y_2237_);
v___x_2239_ = lean_string_append(v___y_2237_, v___y_2238_);
v___x_2240_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_2241_ = lean_string_append(v___x_2239_, v___x_2240_);
v___x_2242_ = 1;
v___x_2243_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2243_, 0, v___x_2241_);
lean_ctor_set_uint8(v___x_2243_, sizeof(void*)*1, v___x_2242_);
lean_inc_ref(v_a_2186_);
v___x_2244_ = lean_apply_2(v_a_2186_, v___x_2243_, lean_box(0));
v___x_2245_ = l_IO_FS_writeFile(v_rootToolchainFile_2233_, v___y_2238_);
lean_dec_ref(v_rootToolchainFile_2233_);
if (lean_obj_tag(v___x_2245_) == 0)
{
lean_dec_ref_known(v___x_2245_, 1);
if (lean_obj_tag(v_lakeArgs_x3f_2225_) == 1)
{
lean_object* v_elan_x3f_2246_; 
v_elan_x3f_2246_ = lean_ctor_get(v_lakeEnv_2224_, 2);
if (lean_obj_tag(v_elan_x3f_2246_) == 1)
{
lean_object* v_val_2247_; lean_object* v_val_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v_elan_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; 
v_val_2247_ = lean_ctor_get(v_lakeArgs_x3f_2225_, 0);
lean_inc(v_val_2247_);
lean_dec_ref_known(v_lakeArgs_x3f_2225_, 1);
v_val_2248_ = lean_ctor_get(v_elan_x3f_2246_, 0);
v___x_2249_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2));
lean_inc_ref(v_a_2186_);
v___x_2250_ = lean_apply_2(v_a_2186_, v___x_2249_, lean_box(0));
v___x_2251_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3));
v_elan_2252_ = lean_ctor_get(v_val_2248_, 1);
lean_inc_ref(v_elan_2252_);
v___x_2253_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6));
v___x_2254_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8);
v___x_2255_ = lean_array_push(v___x_2254_, v___y_2238_);
v___x_2256_ = lean_array_push(v___x_2255_, v___x_2253_);
v___x_2257_ = l_Array_append___redArg(v___x_2256_, v_val_2247_);
lean_dec(v_val_2247_);
v___x_2258_ = lean_box(0);
v___x_2259_ = l_Lake_Env_noToolchainVars(v_lakeEnv_2224_);
v___x_2260_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_2260_, 0, v___x_2251_);
lean_ctor_set(v___x_2260_, 1, v_elan_2252_);
lean_ctor_set(v___x_2260_, 2, v___x_2257_);
lean_ctor_set(v___x_2260_, 3, v___x_2258_);
lean_ctor_set(v___x_2260_, 4, v___x_2259_);
lean_ctor_set_uint8(v___x_2260_, sizeof(void*)*5, v___y_2236_);
lean_ctor_set_uint8(v___x_2260_, sizeof(void*)*5 + 1, v___y_2235_);
v___x_2261_ = lean_io_process_spawn(v___x_2260_);
if (lean_obj_tag(v___x_2261_) == 0)
{
lean_object* v_a_2262_; lean_object* v___x_2263_; 
v_a_2262_ = lean_ctor_get(v___x_2261_, 0);
lean_inc(v_a_2262_);
lean_dec_ref_known(v___x_2261_, 1);
v___x_2263_ = l_IO_Process_Child_wait(v___x_2251_, v_a_2262_);
lean_dec(v_a_2262_);
if (lean_obj_tag(v___x_2263_) == 0)
{
lean_object* v_a_2264_; uint32_t v___x_2265_; uint8_t v___x_2266_; uint32_t v___x_2267_; lean_object* v___x_2268_; 
v_a_2264_ = lean_ctor_get(v___x_2263_, 0);
lean_inc(v_a_2264_);
lean_dec_ref_known(v___x_2263_, 1);
v___x_2265_ = lean_unbox_uint32(v_a_2264_);
lean_dec(v_a_2264_);
v___x_2266_ = lean_uint32_to_uint8(v___x_2265_);
v___x_2267_ = 2000;
v___x_2268_ = lean_io_exit(v___x_2266_, v___x_2267_);
if (lean_obj_tag(v___x_2268_) == 0)
{
lean_object* v_a_2269_; lean_object* v___x_2271_; uint8_t v_isShared_2272_; uint8_t v_isSharedCheck_2276_; 
v_a_2269_ = lean_ctor_get(v___x_2268_, 0);
v_isSharedCheck_2276_ = !lean_is_exclusive(v___x_2268_);
if (v_isSharedCheck_2276_ == 0)
{
v___x_2271_ = v___x_2268_;
v_isShared_2272_ = v_isSharedCheck_2276_;
goto v_resetjp_2270_;
}
else
{
lean_inc(v_a_2269_);
lean_dec(v___x_2268_);
v___x_2271_ = lean_box(0);
v_isShared_2272_ = v_isSharedCheck_2276_;
goto v_resetjp_2270_;
}
v_resetjp_2270_:
{
lean_object* v___x_2274_; 
if (v_isShared_2272_ == 0)
{
v___x_2274_ = v___x_2271_;
goto v_reusejp_2273_;
}
else
{
lean_object* v_reuseFailAlloc_2275_; 
v_reuseFailAlloc_2275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2275_, 0, v_a_2269_);
v___x_2274_ = v_reuseFailAlloc_2275_;
goto v_reusejp_2273_;
}
v_reusejp_2273_:
{
return v___x_2274_;
}
}
}
else
{
lean_object* v_a_2277_; lean_object* v___x_2279_; uint8_t v_isShared_2280_; uint8_t v_isSharedCheck_2289_; 
v_a_2277_ = lean_ctor_get(v___x_2268_, 0);
v_isSharedCheck_2289_ = !lean_is_exclusive(v___x_2268_);
if (v_isSharedCheck_2289_ == 0)
{
v___x_2279_ = v___x_2268_;
v_isShared_2280_ = v_isSharedCheck_2289_;
goto v_resetjp_2278_;
}
else
{
lean_inc(v_a_2277_);
lean_dec(v___x_2268_);
v___x_2279_ = lean_box(0);
v_isShared_2280_ = v_isSharedCheck_2289_;
goto v_resetjp_2278_;
}
v_resetjp_2278_:
{
lean_object* v___x_2281_; uint8_t v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2287_; 
v___x_2281_ = lean_io_error_to_string(v_a_2277_);
v___x_2282_ = 3;
v___x_2283_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2283_, 0, v___x_2281_);
lean_ctor_set_uint8(v___x_2283_, sizeof(void*)*1, v___x_2282_);
lean_inc_ref(v_a_2186_);
v___x_2284_ = lean_apply_2(v_a_2186_, v___x_2283_, lean_box(0));
v___x_2285_ = lean_box(0);
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 0, v___x_2285_);
v___x_2287_ = v___x_2279_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2288_; 
v_reuseFailAlloc_2288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2288_, 0, v___x_2285_);
v___x_2287_ = v_reuseFailAlloc_2288_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
return v___x_2287_;
}
}
}
}
else
{
lean_object* v_a_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2302_; 
v_a_2290_ = lean_ctor_get(v___x_2263_, 0);
v_isSharedCheck_2302_ = !lean_is_exclusive(v___x_2263_);
if (v_isSharedCheck_2302_ == 0)
{
v___x_2292_ = v___x_2263_;
v_isShared_2293_ = v_isSharedCheck_2302_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_a_2290_);
lean_dec(v___x_2263_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2302_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
lean_object* v___x_2294_; uint8_t v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2300_; 
v___x_2294_ = lean_io_error_to_string(v_a_2290_);
v___x_2295_ = 3;
v___x_2296_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2296_, 0, v___x_2294_);
lean_ctor_set_uint8(v___x_2296_, sizeof(void*)*1, v___x_2295_);
lean_inc_ref(v_a_2186_);
v___x_2297_ = lean_apply_2(v_a_2186_, v___x_2296_, lean_box(0));
v___x_2298_ = lean_box(0);
if (v_isShared_2293_ == 0)
{
lean_ctor_set(v___x_2292_, 0, v___x_2298_);
v___x_2300_ = v___x_2292_;
goto v_reusejp_2299_;
}
else
{
lean_object* v_reuseFailAlloc_2301_; 
v_reuseFailAlloc_2301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2301_, 0, v___x_2298_);
v___x_2300_ = v_reuseFailAlloc_2301_;
goto v_reusejp_2299_;
}
v_reusejp_2299_:
{
return v___x_2300_;
}
}
}
}
else
{
lean_object* v_a_2303_; lean_object* v___x_2305_; uint8_t v_isShared_2306_; uint8_t v_isSharedCheck_2315_; 
v_a_2303_ = lean_ctor_get(v___x_2261_, 0);
v_isSharedCheck_2315_ = !lean_is_exclusive(v___x_2261_);
if (v_isSharedCheck_2315_ == 0)
{
v___x_2305_ = v___x_2261_;
v_isShared_2306_ = v_isSharedCheck_2315_;
goto v_resetjp_2304_;
}
else
{
lean_inc(v_a_2303_);
lean_dec(v___x_2261_);
v___x_2305_ = lean_box(0);
v_isShared_2306_ = v_isSharedCheck_2315_;
goto v_resetjp_2304_;
}
v_resetjp_2304_:
{
lean_object* v___x_2307_; uint8_t v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2313_; 
v___x_2307_ = lean_io_error_to_string(v_a_2303_);
v___x_2308_ = 3;
v___x_2309_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2309_, 0, v___x_2307_);
lean_ctor_set_uint8(v___x_2309_, sizeof(void*)*1, v___x_2308_);
lean_inc_ref(v_a_2186_);
v___x_2310_ = lean_apply_2(v_a_2186_, v___x_2309_, lean_box(0));
v___x_2311_ = lean_box(0);
if (v_isShared_2306_ == 0)
{
lean_ctor_set(v___x_2305_, 0, v___x_2311_);
v___x_2313_ = v___x_2305_;
goto v_reusejp_2312_;
}
else
{
lean_object* v_reuseFailAlloc_2314_; 
v_reuseFailAlloc_2314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2314_, 0, v___x_2311_);
v___x_2313_ = v_reuseFailAlloc_2314_;
goto v_reusejp_2312_;
}
v_reusejp_2312_:
{
return v___x_2313_;
}
}
}
}
else
{
lean_object* v___x_2316_; lean_object* v___x_2317_; uint8_t v___x_2318_; uint32_t v___x_2319_; lean_object* v___x_2320_; 
lean_dec_ref_known(v_lakeArgs_x3f_2225_, 1);
lean_dec_ref(v___y_2238_);
lean_dec_ref(v_lakeEnv_2224_);
v___x_2316_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10));
lean_inc_ref(v_a_2186_);
v___x_2317_ = lean_apply_2(v_a_2186_, v___x_2316_, lean_box(0));
v___x_2318_ = 4;
v___x_2319_ = 2000;
v___x_2320_ = lean_io_exit(v___x_2318_, v___x_2319_);
if (lean_obj_tag(v___x_2320_) == 0)
{
lean_object* v_a_2321_; lean_object* v___x_2323_; uint8_t v_isShared_2324_; uint8_t v_isSharedCheck_2328_; 
v_a_2321_ = lean_ctor_get(v___x_2320_, 0);
v_isSharedCheck_2328_ = !lean_is_exclusive(v___x_2320_);
if (v_isSharedCheck_2328_ == 0)
{
v___x_2323_ = v___x_2320_;
v_isShared_2324_ = v_isSharedCheck_2328_;
goto v_resetjp_2322_;
}
else
{
lean_inc(v_a_2321_);
lean_dec(v___x_2320_);
v___x_2323_ = lean_box(0);
v_isShared_2324_ = v_isSharedCheck_2328_;
goto v_resetjp_2322_;
}
v_resetjp_2322_:
{
lean_object* v___x_2326_; 
if (v_isShared_2324_ == 0)
{
v___x_2326_ = v___x_2323_;
goto v_reusejp_2325_;
}
else
{
lean_object* v_reuseFailAlloc_2327_; 
v_reuseFailAlloc_2327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2327_, 0, v_a_2321_);
v___x_2326_ = v_reuseFailAlloc_2327_;
goto v_reusejp_2325_;
}
v_reusejp_2325_:
{
return v___x_2326_;
}
}
}
else
{
lean_object* v_a_2329_; lean_object* v___x_2331_; uint8_t v_isShared_2332_; uint8_t v_isSharedCheck_2341_; 
v_a_2329_ = lean_ctor_get(v___x_2320_, 0);
v_isSharedCheck_2341_ = !lean_is_exclusive(v___x_2320_);
if (v_isSharedCheck_2341_ == 0)
{
v___x_2331_ = v___x_2320_;
v_isShared_2332_ = v_isSharedCheck_2341_;
goto v_resetjp_2330_;
}
else
{
lean_inc(v_a_2329_);
lean_dec(v___x_2320_);
v___x_2331_ = lean_box(0);
v_isShared_2332_ = v_isSharedCheck_2341_;
goto v_resetjp_2330_;
}
v_resetjp_2330_:
{
lean_object* v___x_2333_; uint8_t v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2339_; 
v___x_2333_ = lean_io_error_to_string(v_a_2329_);
v___x_2334_ = 3;
v___x_2335_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2335_, 0, v___x_2333_);
lean_ctor_set_uint8(v___x_2335_, sizeof(void*)*1, v___x_2334_);
lean_inc_ref(v_a_2186_);
v___x_2336_ = lean_apply_2(v_a_2186_, v___x_2335_, lean_box(0));
v___x_2337_ = lean_box(0);
if (v_isShared_2332_ == 0)
{
lean_ctor_set(v___x_2331_, 0, v___x_2337_);
v___x_2339_ = v___x_2331_;
goto v_reusejp_2338_;
}
else
{
lean_object* v_reuseFailAlloc_2340_; 
v_reuseFailAlloc_2340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2340_, 0, v___x_2337_);
v___x_2339_ = v_reuseFailAlloc_2340_;
goto v_reusejp_2338_;
}
v_reusejp_2338_:
{
return v___x_2339_;
}
}
}
}
}
else
{
lean_object* v___x_2342_; lean_object* v___x_2343_; uint8_t v___x_2344_; uint32_t v___x_2345_; lean_object* v___x_2346_; 
lean_dec_ref(v___y_2238_);
lean_dec(v_lakeArgs_x3f_2225_);
lean_dec_ref(v_lakeEnv_2224_);
v___x_2342_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12));
lean_inc_ref(v_a_2186_);
v___x_2343_ = lean_apply_2(v_a_2186_, v___x_2342_, lean_box(0));
v___x_2344_ = 4;
v___x_2345_ = 2000;
v___x_2346_ = lean_io_exit(v___x_2344_, v___x_2345_);
if (lean_obj_tag(v___x_2346_) == 0)
{
lean_object* v_a_2347_; lean_object* v___x_2349_; uint8_t v_isShared_2350_; uint8_t v_isSharedCheck_2354_; 
v_a_2347_ = lean_ctor_get(v___x_2346_, 0);
v_isSharedCheck_2354_ = !lean_is_exclusive(v___x_2346_);
if (v_isSharedCheck_2354_ == 0)
{
v___x_2349_ = v___x_2346_;
v_isShared_2350_ = v_isSharedCheck_2354_;
goto v_resetjp_2348_;
}
else
{
lean_inc(v_a_2347_);
lean_dec(v___x_2346_);
v___x_2349_ = lean_box(0);
v_isShared_2350_ = v_isSharedCheck_2354_;
goto v_resetjp_2348_;
}
v_resetjp_2348_:
{
lean_object* v___x_2352_; 
if (v_isShared_2350_ == 0)
{
v___x_2352_ = v___x_2349_;
goto v_reusejp_2351_;
}
else
{
lean_object* v_reuseFailAlloc_2353_; 
v_reuseFailAlloc_2353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2353_, 0, v_a_2347_);
v___x_2352_ = v_reuseFailAlloc_2353_;
goto v_reusejp_2351_;
}
v_reusejp_2351_:
{
return v___x_2352_;
}
}
}
else
{
lean_object* v_a_2355_; lean_object* v___x_2357_; uint8_t v_isShared_2358_; uint8_t v_isSharedCheck_2367_; 
v_a_2355_ = lean_ctor_get(v___x_2346_, 0);
v_isSharedCheck_2367_ = !lean_is_exclusive(v___x_2346_);
if (v_isSharedCheck_2367_ == 0)
{
v___x_2357_ = v___x_2346_;
v_isShared_2358_ = v_isSharedCheck_2367_;
goto v_resetjp_2356_;
}
else
{
lean_inc(v_a_2355_);
lean_dec(v___x_2346_);
v___x_2357_ = lean_box(0);
v_isShared_2358_ = v_isSharedCheck_2367_;
goto v_resetjp_2356_;
}
v_resetjp_2356_:
{
lean_object* v___x_2359_; uint8_t v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2365_; 
v___x_2359_ = lean_io_error_to_string(v_a_2355_);
v___x_2360_ = 3;
v___x_2361_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2361_, 0, v___x_2359_);
lean_ctor_set_uint8(v___x_2361_, sizeof(void*)*1, v___x_2360_);
lean_inc_ref(v_a_2186_);
v___x_2362_ = lean_apply_2(v_a_2186_, v___x_2361_, lean_box(0));
v___x_2363_ = lean_box(0);
if (v_isShared_2358_ == 0)
{
lean_ctor_set(v___x_2357_, 0, v___x_2363_);
v___x_2365_ = v___x_2357_;
goto v_reusejp_2364_;
}
else
{
lean_object* v_reuseFailAlloc_2366_; 
v_reuseFailAlloc_2366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2366_, 0, v___x_2363_);
v___x_2365_ = v_reuseFailAlloc_2366_;
goto v_reusejp_2364_;
}
v_reusejp_2364_:
{
return v___x_2365_;
}
}
}
}
}
else
{
lean_object* v_a_2368_; lean_object* v___x_2370_; uint8_t v_isShared_2371_; uint8_t v_isSharedCheck_2380_; 
lean_dec_ref(v___y_2238_);
lean_dec(v_lakeArgs_x3f_2225_);
lean_dec_ref(v_lakeEnv_2224_);
v_a_2368_ = lean_ctor_get(v___x_2245_, 0);
v_isSharedCheck_2380_ = !lean_is_exclusive(v___x_2245_);
if (v_isSharedCheck_2380_ == 0)
{
v___x_2370_ = v___x_2245_;
v_isShared_2371_ = v_isSharedCheck_2380_;
goto v_resetjp_2369_;
}
else
{
lean_inc(v_a_2368_);
lean_dec(v___x_2245_);
v___x_2370_ = lean_box(0);
v_isShared_2371_ = v_isSharedCheck_2380_;
goto v_resetjp_2369_;
}
v_resetjp_2369_:
{
lean_object* v___x_2372_; uint8_t v___x_2373_; lean_object* v___x_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2378_; 
v___x_2372_ = lean_io_error_to_string(v_a_2368_);
v___x_2373_ = 3;
v___x_2374_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2374_, 0, v___x_2372_);
lean_ctor_set_uint8(v___x_2374_, sizeof(void*)*1, v___x_2373_);
lean_inc_ref(v_a_2186_);
v___x_2375_ = lean_apply_2(v_a_2186_, v___x_2374_, lean_box(0));
v___x_2376_ = lean_box(0);
if (v_isShared_2371_ == 0)
{
lean_ctor_set(v___x_2370_, 0, v___x_2376_);
v___x_2378_ = v___x_2370_;
goto v_reusejp_2377_;
}
else
{
lean_object* v_reuseFailAlloc_2379_; 
v_reuseFailAlloc_2379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2379_, 0, v___x_2376_);
v___x_2378_ = v_reuseFailAlloc_2379_;
goto v_reusejp_2377_;
}
v_reusejp_2377_:
{
return v___x_2378_;
}
}
}
}
v___jp_2381_:
{
uint8_t v___x_2384_; lean_object* v___x_2385_; lean_object* v_toString_2386_; 
v___x_2384_ = 1;
v___x_2385_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13));
v_toString_2386_ = lean_ctor_get(v___y_2382_, 0);
lean_inc_ref(v_toString_2386_);
lean_dec_ref(v___y_2382_);
v___y_2235_ = v___y_2383_;
v___y_2236_ = v___x_2384_;
v___y_2237_ = v___x_2385_;
v___y_2238_ = v_toString_2386_;
goto v___jp_2234_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___boxed(lean_object* v_ws_2455_, lean_object* v_rootDeps_2456_, lean_object* v_a_2457_, lean_object* v_a_2458_){
_start:
{
lean_object* v_res_2459_; 
v_res_2459_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain(v_ws_2455_, v_rootDeps_2456_, v_a_2457_);
lean_dec_ref(v_a_2457_);
lean_dec_ref(v_rootDeps_2456_);
return v_res_2459_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep(lean_object* v_pkg_2460_, lean_object* v_dep_2461_, lean_object* v_ws_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_){
_start:
{
lean_object* v___x_2466_; 
v___x_2466_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_2462_, v_pkg_2460_, v_dep_2461_, v_a_2463_, v_a_2464_);
if (lean_obj_tag(v___x_2466_) == 0)
{
lean_object* v_a_2467_; lean_object* v_fst_2468_; lean_object* v_snd_2469_; lean_object* v___x_2470_; 
v_a_2467_ = lean_ctor_get(v___x_2466_, 0);
lean_inc(v_a_2467_);
lean_dec_ref_known(v___x_2466_, 1);
v_fst_2468_ = lean_ctor_get(v_a_2467_, 0);
lean_inc_n(v_fst_2468_, 2);
v_snd_2469_ = lean_ctor_get(v_a_2467_, 1);
lean_inc(v_snd_2469_);
lean_dec(v_a_2467_);
v___x_2470_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v_fst_2468_, v_snd_2469_, v_a_2464_);
if (lean_obj_tag(v___x_2470_) == 0)
{
lean_object* v_a_2471_; lean_object* v___x_2473_; uint8_t v_isShared_2474_; uint8_t v_isSharedCheck_2487_; 
v_a_2471_ = lean_ctor_get(v___x_2470_, 0);
v_isSharedCheck_2487_ = !lean_is_exclusive(v___x_2470_);
if (v_isSharedCheck_2487_ == 0)
{
v___x_2473_ = v___x_2470_;
v_isShared_2474_ = v_isSharedCheck_2487_;
goto v_resetjp_2472_;
}
else
{
lean_inc(v_a_2471_);
lean_dec(v___x_2470_);
v___x_2473_ = lean_box(0);
v_isShared_2474_ = v_isSharedCheck_2487_;
goto v_resetjp_2472_;
}
v_resetjp_2472_:
{
lean_object* v_snd_2475_; lean_object* v___x_2477_; uint8_t v_isShared_2478_; uint8_t v_isSharedCheck_2485_; 
v_snd_2475_ = lean_ctor_get(v_a_2471_, 1);
v_isSharedCheck_2485_ = !lean_is_exclusive(v_a_2471_);
if (v_isSharedCheck_2485_ == 0)
{
lean_object* v_unused_2486_; 
v_unused_2486_ = lean_ctor_get(v_a_2471_, 0);
lean_dec(v_unused_2486_);
v___x_2477_ = v_a_2471_;
v_isShared_2478_ = v_isSharedCheck_2485_;
goto v_resetjp_2476_;
}
else
{
lean_inc(v_snd_2475_);
lean_dec(v_a_2471_);
v___x_2477_ = lean_box(0);
v_isShared_2478_ = v_isSharedCheck_2485_;
goto v_resetjp_2476_;
}
v_resetjp_2476_:
{
lean_object* v___x_2480_; 
if (v_isShared_2478_ == 0)
{
lean_ctor_set(v___x_2477_, 0, v_fst_2468_);
v___x_2480_ = v___x_2477_;
goto v_reusejp_2479_;
}
else
{
lean_object* v_reuseFailAlloc_2484_; 
v_reuseFailAlloc_2484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2484_, 0, v_fst_2468_);
lean_ctor_set(v_reuseFailAlloc_2484_, 1, v_snd_2475_);
v___x_2480_ = v_reuseFailAlloc_2484_;
goto v_reusejp_2479_;
}
v_reusejp_2479_:
{
lean_object* v___x_2482_; 
if (v_isShared_2474_ == 0)
{
lean_ctor_set(v___x_2473_, 0, v___x_2480_);
v___x_2482_ = v___x_2473_;
goto v_reusejp_2481_;
}
else
{
lean_object* v_reuseFailAlloc_2483_; 
v_reuseFailAlloc_2483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2483_, 0, v___x_2480_);
v___x_2482_ = v_reuseFailAlloc_2483_;
goto v_reusejp_2481_;
}
v_reusejp_2481_:
{
return v___x_2482_;
}
}
}
}
}
else
{
lean_object* v_a_2488_; lean_object* v___x_2490_; uint8_t v_isShared_2491_; uint8_t v_isSharedCheck_2495_; 
lean_dec(v_fst_2468_);
v_a_2488_ = lean_ctor_get(v___x_2470_, 0);
v_isSharedCheck_2495_ = !lean_is_exclusive(v___x_2470_);
if (v_isSharedCheck_2495_ == 0)
{
v___x_2490_ = v___x_2470_;
v_isShared_2491_ = v_isSharedCheck_2495_;
goto v_resetjp_2489_;
}
else
{
lean_inc(v_a_2488_);
lean_dec(v___x_2470_);
v___x_2490_ = lean_box(0);
v_isShared_2491_ = v_isSharedCheck_2495_;
goto v_resetjp_2489_;
}
v_resetjp_2489_:
{
lean_object* v___x_2493_; 
if (v_isShared_2491_ == 0)
{
v___x_2493_ = v___x_2490_;
goto v_reusejp_2492_;
}
else
{
lean_object* v_reuseFailAlloc_2494_; 
v_reuseFailAlloc_2494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2494_, 0, v_a_2488_);
v___x_2493_ = v_reuseFailAlloc_2494_;
goto v_reusejp_2492_;
}
v_reusejp_2492_:
{
return v___x_2493_;
}
}
}
}
else
{
return v___x_2466_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep___boxed(lean_object* v_pkg_2496_, lean_object* v_dep_2497_, lean_object* v_ws_2498_, lean_object* v_a_2499_, lean_object* v_a_2500_, lean_object* v_a_2501_){
_start:
{
lean_object* v_res_2502_; 
v_res_2502_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep(v_pkg_2496_, v_dep_2497_, v_ws_2498_, v_a_2499_, v_a_2500_);
lean_dec_ref(v_a_2500_);
return v_res_2502_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(lean_object* v___y_2503_, lean_object* v_ws_2504_, lean_object* v_pkg_2505_, lean_object* v_dep_2506_, lean_object* v_a_2507_){
_start:
{
uint8_t v___y_2510_; lean_object* v___y_2511_; lean_object* v_name_2541_; lean_object* v___x_2542_; 
v_name_2541_ = lean_ctor_get(v_dep_2506_, 0);
v___x_2542_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_2507_, v_name_2541_);
if (lean_obj_tag(v___x_2542_) == 1)
{
lean_object* v_val_2543_; lean_object* v_lakeEnv_2544_; lean_object* v_packages_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v_config_2548_; lean_object* v_dir_2549_; lean_object* v_toWorkspaceConfig_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; 
lean_dec_ref(v_dep_2506_);
lean_dec_ref(v_pkg_2505_);
v_val_2543_ = lean_ctor_get(v___x_2542_, 0);
lean_inc(v_val_2543_);
lean_dec_ref_known(v___x_2542_, 1);
v_lakeEnv_2544_ = lean_ctor_get(v_ws_2504_, 0);
lean_inc_ref(v_lakeEnv_2544_);
v_packages_2545_ = lean_ctor_get(v_ws_2504_, 4);
lean_inc_ref(v_packages_2545_);
lean_dec_ref(v_ws_2504_);
v___x_2546_ = lean_unsigned_to_nat(0u);
v___x_2547_ = lean_array_fget(v_packages_2545_, v___x_2546_);
lean_dec_ref(v_packages_2545_);
v_config_2548_ = lean_ctor_get(v___x_2547_, 6);
lean_inc_ref(v_config_2548_);
v_dir_2549_ = lean_ctor_get(v___x_2547_, 4);
lean_inc_ref(v_dir_2549_);
lean_dec(v___x_2547_);
v_toWorkspaceConfig_2550_ = lean_ctor_get(v_config_2548_, 0);
lean_inc_ref(v_toWorkspaceConfig_2550_);
lean_dec_ref(v_config_2548_);
v___x_2551_ = l_System_FilePath_normalize(v_toWorkspaceConfig_2550_);
v___x_2552_ = l_Lake_PackageEntry_materialize(v_val_2543_, v_lakeEnv_2544_, v_dir_2549_, v___x_2551_, v___y_2503_);
lean_dec_ref(v_lakeEnv_2544_);
if (lean_obj_tag(v___x_2552_) == 0)
{
lean_object* v_a_2553_; lean_object* v___x_2555_; uint8_t v_isShared_2556_; uint8_t v_isSharedCheck_2561_; 
v_a_2553_ = lean_ctor_get(v___x_2552_, 0);
v_isSharedCheck_2561_ = !lean_is_exclusive(v___x_2552_);
if (v_isSharedCheck_2561_ == 0)
{
v___x_2555_ = v___x_2552_;
v_isShared_2556_ = v_isSharedCheck_2561_;
goto v_resetjp_2554_;
}
else
{
lean_inc(v_a_2553_);
lean_dec(v___x_2552_);
v___x_2555_ = lean_box(0);
v_isShared_2556_ = v_isSharedCheck_2561_;
goto v_resetjp_2554_;
}
v_resetjp_2554_:
{
lean_object* v___x_2557_; lean_object* v___x_2559_; 
v___x_2557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2557_, 0, v_a_2553_);
lean_ctor_set(v___x_2557_, 1, v_a_2507_);
if (v_isShared_2556_ == 0)
{
lean_ctor_set(v___x_2555_, 0, v___x_2557_);
v___x_2559_ = v___x_2555_;
goto v_reusejp_2558_;
}
else
{
lean_object* v_reuseFailAlloc_2560_; 
v_reuseFailAlloc_2560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2560_, 0, v___x_2557_);
v___x_2559_ = v_reuseFailAlloc_2560_;
goto v_reusejp_2558_;
}
v_reusejp_2558_:
{
return v___x_2559_;
}
}
}
else
{
lean_object* v_a_2562_; lean_object* v___x_2564_; uint8_t v_isShared_2565_; uint8_t v_isSharedCheck_2569_; 
lean_dec(v_a_2507_);
v_a_2562_ = lean_ctor_get(v___x_2552_, 0);
v_isSharedCheck_2569_ = !lean_is_exclusive(v___x_2552_);
if (v_isSharedCheck_2569_ == 0)
{
v___x_2564_ = v___x_2552_;
v_isShared_2565_ = v_isSharedCheck_2569_;
goto v_resetjp_2563_;
}
else
{
lean_inc(v_a_2562_);
lean_dec(v___x_2552_);
v___x_2564_ = lean_box(0);
v_isShared_2565_ = v_isSharedCheck_2569_;
goto v_resetjp_2563_;
}
v_resetjp_2563_:
{
lean_object* v___x_2567_; 
if (v_isShared_2565_ == 0)
{
v___x_2567_ = v___x_2564_;
goto v_reusejp_2566_;
}
else
{
lean_object* v_reuseFailAlloc_2568_; 
v_reuseFailAlloc_2568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2568_, 0, v_a_2562_);
v___x_2567_ = v_reuseFailAlloc_2568_;
goto v_reusejp_2566_;
}
v_reusejp_2566_:
{
return v___x_2567_;
}
}
}
}
else
{
lean_object* v_wsIdx_2570_; lean_object* v_relDir_2571_; uint8_t v___y_2573_; lean_object* v___x_2577_; uint8_t v___x_2578_; 
lean_dec(v___x_2542_);
v_wsIdx_2570_ = lean_ctor_get(v_pkg_2505_, 0);
lean_inc(v_wsIdx_2570_);
v_relDir_2571_ = lean_ctor_get(v_pkg_2505_, 5);
lean_inc_ref(v_relDir_2571_);
lean_dec_ref(v_pkg_2505_);
v___x_2577_ = lean_unsigned_to_nat(0u);
v___x_2578_ = lean_nat_dec_eq(v_wsIdx_2570_, v___x_2577_);
lean_dec(v_wsIdx_2570_);
if (v___x_2578_ == 0)
{
uint8_t v___x_2579_; 
v___x_2579_ = 1;
v___y_2573_ = v___x_2579_;
goto v___jp_2572_;
}
else
{
uint8_t v___x_2580_; 
v___x_2580_ = 0;
v___y_2573_ = v___x_2580_;
goto v___jp_2572_;
}
v___jp_2572_:
{
lean_object* v___x_2574_; uint8_t v___x_2575_; 
v___x_2574_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0));
v___x_2575_ = lean_string_dec_eq(v_relDir_2571_, v___x_2574_);
if (v___x_2575_ == 0)
{
lean_object* v___x_2576_; 
v___x_2576_ = l_Lake_joinRelative(v_relDir_2571_, v___x_2574_);
v___y_2510_ = v___y_2573_;
v___y_2511_ = v___x_2576_;
goto v___jp_2509_;
}
else
{
v___y_2510_ = v___y_2573_;
v___y_2511_ = v_relDir_2571_;
goto v___jp_2509_;
}
}
}
v___jp_2509_:
{
lean_object* v_lakeEnv_2512_; lean_object* v_packages_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v_config_2516_; lean_object* v_dir_2517_; lean_object* v_toWorkspaceConfig_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; 
v_lakeEnv_2512_ = lean_ctor_get(v_ws_2504_, 0);
lean_inc_ref(v_lakeEnv_2512_);
v_packages_2513_ = lean_ctor_get(v_ws_2504_, 4);
lean_inc_ref(v_packages_2513_);
lean_dec_ref(v_ws_2504_);
v___x_2514_ = lean_unsigned_to_nat(0u);
v___x_2515_ = lean_array_fget(v_packages_2513_, v___x_2514_);
lean_dec_ref(v_packages_2513_);
v_config_2516_ = lean_ctor_get(v___x_2515_, 6);
lean_inc_ref(v_config_2516_);
v_dir_2517_ = lean_ctor_get(v___x_2515_, 4);
lean_inc_ref(v_dir_2517_);
lean_dec(v___x_2515_);
v_toWorkspaceConfig_2518_ = lean_ctor_get(v_config_2516_, 0);
lean_inc_ref(v_toWorkspaceConfig_2518_);
lean_dec_ref(v_config_2516_);
v___x_2519_ = l_System_FilePath_normalize(v_toWorkspaceConfig_2518_);
v___x_2520_ = l_Lake_Dependency_materialize(v_dep_2506_, v___y_2510_, v_lakeEnv_2512_, v_dir_2517_, v___x_2519_, v___y_2511_, v___y_2503_);
if (lean_obj_tag(v___x_2520_) == 0)
{
lean_object* v_a_2521_; lean_object* v___x_2523_; uint8_t v_isShared_2524_; uint8_t v_isSharedCheck_2532_; 
v_a_2521_ = lean_ctor_get(v___x_2520_, 0);
v_isSharedCheck_2532_ = !lean_is_exclusive(v___x_2520_);
if (v_isSharedCheck_2532_ == 0)
{
v___x_2523_ = v___x_2520_;
v_isShared_2524_ = v_isSharedCheck_2532_;
goto v_resetjp_2522_;
}
else
{
lean_inc(v_a_2521_);
lean_dec(v___x_2520_);
v___x_2523_ = lean_box(0);
v_isShared_2524_ = v_isSharedCheck_2532_;
goto v_resetjp_2522_;
}
v_resetjp_2522_:
{
lean_object* v_manifestEntry_2525_; lean_object* v_name_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2530_; 
v_manifestEntry_2525_ = lean_ctor_get(v_a_2521_, 4);
v_name_2526_ = lean_ctor_get(v_manifestEntry_2525_, 0);
lean_inc_ref(v_manifestEntry_2525_);
lean_inc(v_name_2526_);
v___x_2527_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_2526_, v_manifestEntry_2525_, v_a_2507_);
v___x_2528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2528_, 0, v_a_2521_);
lean_ctor_set(v___x_2528_, 1, v___x_2527_);
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 0, v___x_2528_);
v___x_2530_ = v___x_2523_;
goto v_reusejp_2529_;
}
else
{
lean_object* v_reuseFailAlloc_2531_; 
v_reuseFailAlloc_2531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2531_, 0, v___x_2528_);
v___x_2530_ = v_reuseFailAlloc_2531_;
goto v_reusejp_2529_;
}
v_reusejp_2529_:
{
return v___x_2530_;
}
}
}
else
{
lean_object* v_a_2533_; lean_object* v___x_2535_; uint8_t v_isShared_2536_; uint8_t v_isSharedCheck_2540_; 
lean_dec(v_a_2507_);
v_a_2533_ = lean_ctor_get(v___x_2520_, 0);
v_isSharedCheck_2540_ = !lean_is_exclusive(v___x_2520_);
if (v_isSharedCheck_2540_ == 0)
{
v___x_2535_ = v___x_2520_;
v_isShared_2536_ = v_isSharedCheck_2540_;
goto v_resetjp_2534_;
}
else
{
lean_inc(v_a_2533_);
lean_dec(v___x_2520_);
v___x_2535_ = lean_box(0);
v_isShared_2536_ = v_isSharedCheck_2540_;
goto v_resetjp_2534_;
}
v_resetjp_2534_:
{
lean_object* v___x_2538_; 
if (v_isShared_2536_ == 0)
{
v___x_2538_ = v___x_2535_;
goto v_reusejp_2537_;
}
else
{
lean_object* v_reuseFailAlloc_2539_; 
v_reuseFailAlloc_2539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2539_, 0, v_a_2533_);
v___x_2538_ = v_reuseFailAlloc_2539_;
goto v_reusejp_2537_;
}
v_reusejp_2537_:
{
return v___x_2538_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0___boxed(lean_object* v___y_2581_, lean_object* v_ws_2582_, lean_object* v_pkg_2583_, lean_object* v_dep_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_){
_start:
{
lean_object* v_res_2587_; 
v_res_2587_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(v___y_2581_, v_ws_2582_, v_pkg_2583_, v_dep_2584_, v_a_2585_);
lean_dec_ref(v___y_2581_);
return v_res_2587_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(lean_object* v___y_2588_, lean_object* v_dep_2589_, lean_object* v_a_2590_){
_start:
{
lean_object* v_manifestEntry_2592_; lean_object* v_pkgDir_2593_; lean_object* v_name_2594_; lean_object* v_manifestFile_x3f_2595_; lean_object* v___y_2597_; lean_object* v_fst_2598_; lean_object* v_snd_2599_; lean_object* v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v_val_2651_; lean_object* v___y_2667_; 
v_manifestEntry_2592_ = lean_ctor_get(v_dep_2589_, 4);
v_pkgDir_2593_ = lean_ctor_get(v_dep_2589_, 0);
v_name_2594_ = lean_ctor_get(v_manifestEntry_2592_, 0);
v_manifestFile_x3f_2595_ = lean_ctor_get(v_manifestEntry_2592_, 3);
if (lean_obj_tag(v_manifestFile_x3f_2595_) == 0)
{
lean_object* v___x_2687_; lean_object* v___x_2688_; 
v___x_2687_ = l_Lake_defaultManifestFile;
lean_inc_ref(v_pkgDir_2593_);
v___x_2688_ = l_Lake_joinRelative(v_pkgDir_2593_, v___x_2687_);
v___y_2667_ = v___x_2688_;
goto v___jp_2666_;
}
else
{
lean_object* v_val_2689_; lean_object* v___x_2690_; 
v_val_2689_ = lean_ctor_get(v_manifestFile_x3f_2595_, 0);
lean_inc(v_val_2689_);
lean_inc_ref(v_pkgDir_2593_);
v___x_2690_ = l_Lake_joinRelative(v_pkgDir_2593_, v_val_2689_);
v___y_2667_ = v___x_2690_;
goto v___jp_2666_;
}
v___jp_2596_:
{
if (lean_obj_tag(v_fst_2598_) == 0)
{
lean_object* v_a_2600_; lean_object* v___x_2602_; uint8_t v_isShared_2603_; uint8_t v_isSharedCheck_2629_; 
lean_inc(v_name_2594_);
lean_dec_ref(v_dep_2589_);
v_a_2600_ = lean_ctor_get(v_fst_2598_, 0);
v_isSharedCheck_2629_ = !lean_is_exclusive(v_fst_2598_);
if (v_isSharedCheck_2629_ == 0)
{
v___x_2602_ = v_fst_2598_;
v_isShared_2603_ = v_isSharedCheck_2629_;
goto v_resetjp_2601_;
}
else
{
lean_inc(v_a_2600_);
lean_dec(v_fst_2598_);
v___x_2602_ = lean_box(0);
v_isShared_2603_ = v_isSharedCheck_2629_;
goto v_resetjp_2601_;
}
v_resetjp_2601_:
{
if (lean_obj_tag(v_a_2600_) == 11)
{
uint8_t v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; uint8_t v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2614_; 
lean_dec_ref_known(v_a_2600_, 2);
v___x_2604_ = 0;
v___x_2605_ = l_Lean_Name_toString(v_name_2594_, v___x_2604_);
v___x_2606_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0));
v___x_2607_ = lean_string_append(v___x_2605_, v___x_2606_);
v___x_2608_ = lean_string_append(v___x_2607_, v___y_2597_);
lean_dec_ref(v___y_2597_);
v___x_2609_ = 2;
v___x_2610_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2610_, 0, v___x_2608_);
lean_ctor_set_uint8(v___x_2610_, sizeof(void*)*1, v___x_2609_);
v___x_2611_ = lean_apply_2(v___y_2588_, v___x_2610_, lean_box(0));
v___x_2612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2612_, 0, v___x_2611_);
lean_ctor_set(v___x_2612_, 1, v_snd_2599_);
if (v_isShared_2603_ == 0)
{
lean_ctor_set(v___x_2602_, 0, v___x_2612_);
v___x_2614_ = v___x_2602_;
goto v_reusejp_2613_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v___x_2612_);
v___x_2614_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2613_;
}
v_reusejp_2613_:
{
return v___x_2614_;
}
}
else
{
uint8_t v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; uint8_t v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2627_; 
lean_dec_ref(v___y_2597_);
v___x_2616_ = 0;
v___x_2617_ = l_Lean_Name_toString(v_name_2594_, v___x_2616_);
v___x_2618_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1));
v___x_2619_ = lean_string_append(v___x_2617_, v___x_2618_);
v___x_2620_ = lean_io_error_to_string(v_a_2600_);
v___x_2621_ = lean_string_append(v___x_2619_, v___x_2620_);
lean_dec_ref(v___x_2620_);
v___x_2622_ = 2;
v___x_2623_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2623_, 0, v___x_2621_);
lean_ctor_set_uint8(v___x_2623_, sizeof(void*)*1, v___x_2622_);
v___x_2624_ = lean_apply_2(v___y_2588_, v___x_2623_, lean_box(0));
v___x_2625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2625_, 0, v___x_2624_);
lean_ctor_set(v___x_2625_, 1, v_snd_2599_);
if (v_isShared_2603_ == 0)
{
lean_ctor_set(v___x_2602_, 0, v___x_2625_);
v___x_2627_ = v___x_2602_;
goto v_reusejp_2626_;
}
else
{
lean_object* v_reuseFailAlloc_2628_; 
v_reuseFailAlloc_2628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2628_, 0, v___x_2625_);
v___x_2627_ = v_reuseFailAlloc_2628_;
goto v_reusejp_2626_;
}
v_reusejp_2626_:
{
return v___x_2627_;
}
}
}
}
else
{
lean_object* v_a_2630_; lean_object* v___x_2632_; uint8_t v_isShared_2633_; uint8_t v_isSharedCheck_2646_; 
lean_dec_ref(v___y_2597_);
lean_dec_ref(v___y_2588_);
v_a_2630_ = lean_ctor_get(v_fst_2598_, 0);
v_isSharedCheck_2646_ = !lean_is_exclusive(v_fst_2598_);
if (v_isSharedCheck_2646_ == 0)
{
v___x_2632_ = v_fst_2598_;
v_isShared_2633_ = v_isSharedCheck_2646_;
goto v_resetjp_2631_;
}
else
{
lean_inc(v_a_2630_);
lean_dec(v_fst_2598_);
v___x_2632_ = lean_box(0);
v_isShared_2633_ = v_isSharedCheck_2646_;
goto v_resetjp_2631_;
}
v_resetjp_2631_:
{
lean_object* v_packages_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; uint8_t v___x_2638_; 
v_packages_2634_ = lean_ctor_get(v_a_2630_, 3);
lean_inc_ref(v_packages_2634_);
lean_dec(v_a_2630_);
v___x_2635_ = lean_unsigned_to_nat(0u);
v___x_2636_ = lean_array_get_size(v_packages_2634_);
v___x_2637_ = lean_box(0);
v___x_2638_ = lean_nat_dec_lt(v___x_2635_, v___x_2636_);
if (v___x_2638_ == 0)
{
lean_object* v___x_2639_; lean_object* v___x_2641_; 
lean_dec_ref(v_packages_2634_);
lean_dec_ref(v_dep_2589_);
v___x_2639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2639_, 0, v___x_2637_);
lean_ctor_set(v___x_2639_, 1, v_snd_2599_);
if (v_isShared_2633_ == 0)
{
lean_ctor_set_tag(v___x_2632_, 0);
lean_ctor_set(v___x_2632_, 0, v___x_2639_);
v___x_2641_ = v___x_2632_;
goto v_reusejp_2640_;
}
else
{
lean_object* v_reuseFailAlloc_2642_; 
v_reuseFailAlloc_2642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2642_, 0, v___x_2639_);
v___x_2641_ = v_reuseFailAlloc_2642_;
goto v_reusejp_2640_;
}
v_reusejp_2640_:
{
return v___x_2641_;
}
}
else
{
size_t v___x_2643_; size_t v___x_2644_; lean_object* v___x_2645_; 
lean_del_object(v___x_2632_);
v___x_2643_ = ((size_t)0ULL);
v___x_2644_ = lean_usize_of_nat(v___x_2636_);
v___x_2645_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_2589_, v_packages_2634_, v___x_2643_, v___x_2644_, v___x_2637_, v_snd_2599_);
lean_dec_ref(v_packages_2634_);
return v___x_2645_;
}
}
}
}
v___jp_2647_:
{
lean_object* v___x_2652_; uint8_t v___x_2653_; 
v___x_2652_ = lean_array_get_size(v___y_2649_);
v___x_2653_ = lean_nat_dec_lt(v___y_2650_, v___x_2652_);
if (v___x_2653_ == 0)
{
v___y_2597_ = v___y_2648_;
v_fst_2598_ = v_val_2651_;
v_snd_2599_ = v_a_2590_;
goto v___jp_2596_;
}
else
{
lean_object* v___x_2654_; size_t v___x_2655_; size_t v___x_2656_; lean_object* v___x_2657_; 
v___x_2654_ = lean_box(0);
v___x_2655_ = ((size_t)0ULL);
v___x_2656_ = lean_usize_of_nat(v___x_2652_);
v___x_2657_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_2649_, v___x_2655_, v___x_2656_, v___x_2654_, v___y_2588_);
if (lean_obj_tag(v___x_2657_) == 0)
{
lean_dec_ref_known(v___x_2657_, 1);
v___y_2597_ = v___y_2648_;
v_fst_2598_ = v_val_2651_;
v_snd_2599_ = v_a_2590_;
goto v___jp_2596_;
}
else
{
lean_object* v_a_2658_; lean_object* v___x_2660_; uint8_t v_isShared_2661_; uint8_t v_isSharedCheck_2665_; 
lean_dec_ref(v_val_2651_);
lean_dec_ref(v___y_2648_);
lean_dec(v_a_2590_);
lean_dec_ref(v_dep_2589_);
lean_dec_ref(v___y_2588_);
v_a_2658_ = lean_ctor_get(v___x_2657_, 0);
v_isSharedCheck_2665_ = !lean_is_exclusive(v___x_2657_);
if (v_isSharedCheck_2665_ == 0)
{
v___x_2660_ = v___x_2657_;
v_isShared_2661_ = v_isSharedCheck_2665_;
goto v_resetjp_2659_;
}
else
{
lean_inc(v_a_2658_);
lean_dec(v___x_2657_);
v___x_2660_ = lean_box(0);
v_isShared_2661_ = v_isSharedCheck_2665_;
goto v_resetjp_2659_;
}
v_resetjp_2659_:
{
lean_object* v___x_2663_; 
if (v_isShared_2661_ == 0)
{
v___x_2663_ = v___x_2660_;
goto v_reusejp_2662_;
}
else
{
lean_object* v_reuseFailAlloc_2664_; 
v_reuseFailAlloc_2664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2664_, 0, v_a_2658_);
v___x_2663_ = v_reuseFailAlloc_2664_;
goto v_reusejp_2662_;
}
v_reusejp_2662_:
{
return v___x_2663_;
}
}
}
}
}
v___jp_2666_:
{
lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; 
v___x_2668_ = lean_unsigned_to_nat(0u);
v___x_2669_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___y_2667_);
v___x_2670_ = l_Lake_Manifest_load(v___y_2667_);
if (lean_obj_tag(v___x_2670_) == 0)
{
lean_object* v_a_2671_; lean_object* v___x_2673_; uint8_t v_isShared_2674_; uint8_t v_isSharedCheck_2678_; 
v_a_2671_ = lean_ctor_get(v___x_2670_, 0);
v_isSharedCheck_2678_ = !lean_is_exclusive(v___x_2670_);
if (v_isSharedCheck_2678_ == 0)
{
v___x_2673_ = v___x_2670_;
v_isShared_2674_ = v_isSharedCheck_2678_;
goto v_resetjp_2672_;
}
else
{
lean_inc(v_a_2671_);
lean_dec(v___x_2670_);
v___x_2673_ = lean_box(0);
v_isShared_2674_ = v_isSharedCheck_2678_;
goto v_resetjp_2672_;
}
v_resetjp_2672_:
{
lean_object* v___x_2676_; 
if (v_isShared_2674_ == 0)
{
lean_ctor_set_tag(v___x_2673_, 1);
v___x_2676_ = v___x_2673_;
goto v_reusejp_2675_;
}
else
{
lean_object* v_reuseFailAlloc_2677_; 
v_reuseFailAlloc_2677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2677_, 0, v_a_2671_);
v___x_2676_ = v_reuseFailAlloc_2677_;
goto v_reusejp_2675_;
}
v_reusejp_2675_:
{
v___y_2648_ = v___y_2667_;
v___y_2649_ = v___x_2669_;
v___y_2650_ = v___x_2668_;
v_val_2651_ = v___x_2676_;
goto v___jp_2647_;
}
}
}
else
{
lean_object* v_a_2679_; lean_object* v___x_2681_; uint8_t v_isShared_2682_; uint8_t v_isSharedCheck_2686_; 
v_a_2679_ = lean_ctor_get(v___x_2670_, 0);
v_isSharedCheck_2686_ = !lean_is_exclusive(v___x_2670_);
if (v_isSharedCheck_2686_ == 0)
{
v___x_2681_ = v___x_2670_;
v_isShared_2682_ = v_isSharedCheck_2686_;
goto v_resetjp_2680_;
}
else
{
lean_inc(v_a_2679_);
lean_dec(v___x_2670_);
v___x_2681_ = lean_box(0);
v_isShared_2682_ = v_isSharedCheck_2686_;
goto v_resetjp_2680_;
}
v_resetjp_2680_:
{
lean_object* v___x_2684_; 
if (v_isShared_2682_ == 0)
{
lean_ctor_set_tag(v___x_2681_, 0);
v___x_2684_ = v___x_2681_;
goto v_reusejp_2683_;
}
else
{
lean_object* v_reuseFailAlloc_2685_; 
v_reuseFailAlloc_2685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2685_, 0, v_a_2679_);
v___x_2684_ = v_reuseFailAlloc_2685_;
goto v_reusejp_2683_;
}
v_reusejp_2683_:
{
v___y_2648_ = v___y_2667_;
v___y_2649_ = v___x_2669_;
v___y_2650_ = v___x_2668_;
v_val_2651_ = v___x_2684_;
goto v___jp_2647_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1___boxed(lean_object* v___y_2691_, lean_object* v_dep_2692_, lean_object* v_a_2693_, lean_object* v_a_2694_){
_start:
{
lean_object* v_res_2695_; 
v_res_2695_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(v___y_2691_, v_dep_2692_, v_a_2693_);
return v_res_2695_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_){
_start:
{
lean_object* v___x_2702_; 
v___x_2702_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(v___y_2700_, v___y_2698_, v___y_2696_, v___y_2697_, v___y_2699_);
if (lean_obj_tag(v___x_2702_) == 0)
{
lean_object* v_a_2703_; lean_object* v_fst_2704_; lean_object* v_snd_2705_; lean_object* v___x_2706_; 
v_a_2703_ = lean_ctor_get(v___x_2702_, 0);
lean_inc(v_a_2703_);
lean_dec_ref_known(v___x_2702_, 1);
v_fst_2704_ = lean_ctor_get(v_a_2703_, 0);
lean_inc_n(v_fst_2704_, 2);
v_snd_2705_ = lean_ctor_get(v_a_2703_, 1);
lean_inc(v_snd_2705_);
lean_dec(v_a_2703_);
v___x_2706_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(v___y_2700_, v_fst_2704_, v_snd_2705_);
if (lean_obj_tag(v___x_2706_) == 0)
{
lean_object* v_a_2707_; lean_object* v___x_2709_; uint8_t v_isShared_2710_; uint8_t v_isSharedCheck_2723_; 
v_a_2707_ = lean_ctor_get(v___x_2706_, 0);
v_isSharedCheck_2723_ = !lean_is_exclusive(v___x_2706_);
if (v_isSharedCheck_2723_ == 0)
{
v___x_2709_ = v___x_2706_;
v_isShared_2710_ = v_isSharedCheck_2723_;
goto v_resetjp_2708_;
}
else
{
lean_inc(v_a_2707_);
lean_dec(v___x_2706_);
v___x_2709_ = lean_box(0);
v_isShared_2710_ = v_isSharedCheck_2723_;
goto v_resetjp_2708_;
}
v_resetjp_2708_:
{
lean_object* v_snd_2711_; lean_object* v___x_2713_; uint8_t v_isShared_2714_; uint8_t v_isSharedCheck_2721_; 
v_snd_2711_ = lean_ctor_get(v_a_2707_, 1);
v_isSharedCheck_2721_ = !lean_is_exclusive(v_a_2707_);
if (v_isSharedCheck_2721_ == 0)
{
lean_object* v_unused_2722_; 
v_unused_2722_ = lean_ctor_get(v_a_2707_, 0);
lean_dec(v_unused_2722_);
v___x_2713_ = v_a_2707_;
v_isShared_2714_ = v_isSharedCheck_2721_;
goto v_resetjp_2712_;
}
else
{
lean_inc(v_snd_2711_);
lean_dec(v_a_2707_);
v___x_2713_ = lean_box(0);
v_isShared_2714_ = v_isSharedCheck_2721_;
goto v_resetjp_2712_;
}
v_resetjp_2712_:
{
lean_object* v___x_2716_; 
if (v_isShared_2714_ == 0)
{
lean_ctor_set(v___x_2713_, 0, v_fst_2704_);
v___x_2716_ = v___x_2713_;
goto v_reusejp_2715_;
}
else
{
lean_object* v_reuseFailAlloc_2720_; 
v_reuseFailAlloc_2720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2720_, 0, v_fst_2704_);
lean_ctor_set(v_reuseFailAlloc_2720_, 1, v_snd_2711_);
v___x_2716_ = v_reuseFailAlloc_2720_;
goto v_reusejp_2715_;
}
v_reusejp_2715_:
{
lean_object* v___x_2718_; 
if (v_isShared_2710_ == 0)
{
lean_ctor_set(v___x_2709_, 0, v___x_2716_);
v___x_2718_ = v___x_2709_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2719_; 
v_reuseFailAlloc_2719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2719_, 0, v___x_2716_);
v___x_2718_ = v_reuseFailAlloc_2719_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
return v___x_2718_;
}
}
}
}
}
else
{
lean_object* v_a_2724_; lean_object* v___x_2726_; uint8_t v_isShared_2727_; uint8_t v_isSharedCheck_2731_; 
lean_dec(v_fst_2704_);
v_a_2724_ = lean_ctor_get(v___x_2706_, 0);
v_isSharedCheck_2731_ = !lean_is_exclusive(v___x_2706_);
if (v_isSharedCheck_2731_ == 0)
{
v___x_2726_ = v___x_2706_;
v_isShared_2727_ = v_isSharedCheck_2731_;
goto v_resetjp_2725_;
}
else
{
lean_inc(v_a_2724_);
lean_dec(v___x_2706_);
v___x_2726_ = lean_box(0);
v_isShared_2727_ = v_isSharedCheck_2731_;
goto v_resetjp_2725_;
}
v_resetjp_2725_:
{
lean_object* v___x_2729_; 
if (v_isShared_2727_ == 0)
{
v___x_2729_ = v___x_2726_;
goto v_reusejp_2728_;
}
else
{
lean_object* v_reuseFailAlloc_2730_; 
v_reuseFailAlloc_2730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2730_, 0, v_a_2724_);
v___x_2729_ = v_reuseFailAlloc_2730_;
goto v_reusejp_2728_;
}
v_reusejp_2728_:
{
return v___x_2729_;
}
}
}
}
else
{
lean_dec_ref(v___y_2700_);
return v___x_2702_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0___boxed(lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_){
_start:
{
lean_object* v_res_2738_; 
v_res_2738_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
return v_res_2738_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(lean_object* v_a_2739_, lean_object* v_ws_2740_, lean_object* v_toUpdate_2741_, lean_object* v_a_2742_){
_start:
{
lean_object* v___y_2745_; lean_object* v___y_2750_; lean_object* v_fst_2751_; lean_object* v_snd_2752_; lean_object* v_packages_2771_; lean_object* v___x_2772_; lean_object* v___y_2774_; lean_object* v___y_2775_; lean_object* v___y_2776_; lean_object* v_val_2777_; lean_object* v___y_2793_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v_a_2796_; lean_object* v___x_2798_; lean_object* v_baseName_2799_; lean_object* v_dir_2800_; lean_object* v_config_2801_; lean_object* v_relManifestFile_2802_; lean_object* v_depConfigs_2803_; lean_object* v___y_2805_; lean_object* v___y_2806_; lean_object* v___y_2807_; uint8_t v_fst_2808_; lean_object* v_snd_2809_; lean_object* v_packagesDir_x3f_2840_; lean_object* v___y_2841_; lean_object* v___y_2842_; uint8_t v___x_2863_; lean_object* v_rootName_2864_; lean_object* v_fst_2866_; lean_object* v_snd_2867_; lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v_val_2934_; lean_object* v___x_2948_; 
v_packages_2771_ = lean_ctor_get(v_ws_2740_, 4);
v___x_2772_ = lean_unsigned_to_nat(0u);
v___x_2798_ = lean_array_fget_borrowed(v_packages_2771_, v___x_2772_);
v_baseName_2799_ = lean_ctor_get(v___x_2798_, 1);
v_dir_2800_ = lean_ctor_get(v___x_2798_, 4);
v_config_2801_ = lean_ctor_get(v___x_2798_, 6);
v_relManifestFile_2802_ = lean_ctor_get(v___x_2798_, 9);
v_depConfigs_2803_ = lean_ctor_get(v___x_2798_, 12);
v___x_2863_ = 0;
lean_inc(v_baseName_2799_);
v_rootName_2864_ = l_Lean_Name_toString(v_baseName_2799_, v___x_2863_);
lean_inc_ref(v_relManifestFile_2802_);
lean_inc_ref(v_dir_2800_);
v___x_2931_ = l_Lake_joinRelative(v_dir_2800_, v_relManifestFile_2802_);
v___x_2932_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_2948_ = l_Lake_Manifest_load(v___x_2931_);
if (lean_obj_tag(v___x_2948_) == 0)
{
lean_object* v_a_2949_; lean_object* v___x_2951_; uint8_t v_isShared_2952_; uint8_t v_isSharedCheck_2956_; 
v_a_2949_ = lean_ctor_get(v___x_2948_, 0);
v_isSharedCheck_2956_ = !lean_is_exclusive(v___x_2948_);
if (v_isSharedCheck_2956_ == 0)
{
v___x_2951_ = v___x_2948_;
v_isShared_2952_ = v_isSharedCheck_2956_;
goto v_resetjp_2950_;
}
else
{
lean_inc(v_a_2949_);
lean_dec(v___x_2948_);
v___x_2951_ = lean_box(0);
v_isShared_2952_ = v_isSharedCheck_2956_;
goto v_resetjp_2950_;
}
v_resetjp_2950_:
{
lean_object* v___x_2954_; 
if (v_isShared_2952_ == 0)
{
lean_ctor_set_tag(v___x_2951_, 1);
v___x_2954_ = v___x_2951_;
goto v_reusejp_2953_;
}
else
{
lean_object* v_reuseFailAlloc_2955_; 
v_reuseFailAlloc_2955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2955_, 0, v_a_2949_);
v___x_2954_ = v_reuseFailAlloc_2955_;
goto v_reusejp_2953_;
}
v_reusejp_2953_:
{
v_val_2934_ = v___x_2954_;
goto v___jp_2933_;
}
}
}
else
{
lean_object* v_a_2957_; lean_object* v___x_2959_; uint8_t v_isShared_2960_; uint8_t v_isSharedCheck_2964_; 
v_a_2957_ = lean_ctor_get(v___x_2948_, 0);
v_isSharedCheck_2964_ = !lean_is_exclusive(v___x_2948_);
if (v_isSharedCheck_2964_ == 0)
{
v___x_2959_ = v___x_2948_;
v_isShared_2960_ = v_isSharedCheck_2964_;
goto v_resetjp_2958_;
}
else
{
lean_inc(v_a_2957_);
lean_dec(v___x_2948_);
v___x_2959_ = lean_box(0);
v_isShared_2960_ = v_isSharedCheck_2964_;
goto v_resetjp_2958_;
}
v_resetjp_2958_:
{
lean_object* v___x_2962_; 
if (v_isShared_2960_ == 0)
{
lean_ctor_set_tag(v___x_2959_, 0);
v___x_2962_ = v___x_2959_;
goto v_reusejp_2961_;
}
else
{
lean_object* v_reuseFailAlloc_2963_; 
v_reuseFailAlloc_2963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2963_, 0, v_a_2957_);
v___x_2962_ = v_reuseFailAlloc_2963_;
goto v_reusejp_2961_;
}
v_reusejp_2961_:
{
v_val_2934_ = v___x_2962_;
goto v___jp_2933_;
}
}
}
v___jp_2744_:
{
lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; 
v___x_2746_ = lean_box(0);
v___x_2747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2747_, 0, v___x_2746_);
lean_ctor_set(v___x_2747_, 1, v___y_2745_);
v___x_2748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2748_, 0, v___x_2747_);
return v___x_2748_;
}
v___jp_2749_:
{
if (lean_obj_tag(v_fst_2751_) == 0)
{
lean_object* v_a_2753_; lean_object* v___x_2755_; uint8_t v_isShared_2756_; uint8_t v_isSharedCheck_2767_; 
lean_dec(v_snd_2752_);
v_a_2753_ = lean_ctor_get(v_fst_2751_, 0);
v_isSharedCheck_2767_ = !lean_is_exclusive(v_fst_2751_);
if (v_isSharedCheck_2767_ == 0)
{
v___x_2755_ = v_fst_2751_;
v_isShared_2756_ = v_isSharedCheck_2767_;
goto v_resetjp_2754_;
}
else
{
lean_inc(v_a_2753_);
lean_dec(v_fst_2751_);
v___x_2755_ = lean_box(0);
v_isShared_2756_ = v_isSharedCheck_2767_;
goto v_resetjp_2754_;
}
v_resetjp_2754_:
{
lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; uint8_t v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2765_; 
v___x_2757_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__0));
v___x_2758_ = lean_io_error_to_string(v_a_2753_);
v___x_2759_ = lean_string_append(v___x_2757_, v___x_2758_);
lean_dec_ref(v___x_2758_);
v___x_2760_ = 3;
v___x_2761_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2761_, 0, v___x_2759_);
lean_ctor_set_uint8(v___x_2761_, sizeof(void*)*1, v___x_2760_);
lean_inc_ref(v___y_2750_);
v___x_2762_ = lean_apply_2(v___y_2750_, v___x_2761_, lean_box(0));
v___x_2763_ = lean_box(0);
if (v_isShared_2756_ == 0)
{
lean_ctor_set_tag(v___x_2755_, 1);
lean_ctor_set(v___x_2755_, 0, v___x_2763_);
v___x_2765_ = v___x_2755_;
goto v_reusejp_2764_;
}
else
{
lean_object* v_reuseFailAlloc_2766_; 
v_reuseFailAlloc_2766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2766_, 0, v___x_2763_);
v___x_2765_ = v_reuseFailAlloc_2766_;
goto v_reusejp_2764_;
}
v_reusejp_2764_:
{
return v___x_2765_;
}
}
}
else
{
lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; 
lean_dec_ref(v_fst_2751_);
v___x_2768_ = lean_box(0);
v___x_2769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2769_, 0, v___x_2768_);
lean_ctor_set(v___x_2769_, 1, v_snd_2752_);
v___x_2770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2770_, 0, v___x_2769_);
return v___x_2770_;
}
}
v___jp_2773_:
{
lean_object* v___x_2778_; uint8_t v___x_2779_; 
v___x_2778_ = lean_array_get_size(v___y_2776_);
v___x_2779_ = lean_nat_dec_lt(v___x_2772_, v___x_2778_);
if (v___x_2779_ == 0)
{
v___y_2750_ = v___y_2775_;
v_fst_2751_ = v_val_2777_;
v_snd_2752_ = v___y_2774_;
goto v___jp_2749_;
}
else
{
lean_object* v___x_2780_; size_t v___x_2781_; size_t v___x_2782_; lean_object* v___x_2783_; 
v___x_2780_ = lean_box(0);
v___x_2781_ = ((size_t)0ULL);
v___x_2782_ = lean_usize_of_nat(v___x_2778_);
v___x_2783_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_2776_, v___x_2781_, v___x_2782_, v___x_2780_, v___y_2775_);
if (lean_obj_tag(v___x_2783_) == 0)
{
lean_dec_ref_known(v___x_2783_, 1);
v___y_2750_ = v___y_2775_;
v_fst_2751_ = v_val_2777_;
v_snd_2752_ = v___y_2774_;
goto v___jp_2749_;
}
else
{
lean_object* v_a_2784_; lean_object* v___x_2786_; uint8_t v_isShared_2787_; uint8_t v_isSharedCheck_2791_; 
lean_dec_ref(v_val_2777_);
lean_dec(v___y_2774_);
v_a_2784_ = lean_ctor_get(v___x_2783_, 0);
v_isSharedCheck_2791_ = !lean_is_exclusive(v___x_2783_);
if (v_isSharedCheck_2791_ == 0)
{
v___x_2786_ = v___x_2783_;
v_isShared_2787_ = v_isSharedCheck_2791_;
goto v_resetjp_2785_;
}
else
{
lean_inc(v_a_2784_);
lean_dec(v___x_2783_);
v___x_2786_ = lean_box(0);
v_isShared_2787_ = v_isSharedCheck_2791_;
goto v_resetjp_2785_;
}
v_resetjp_2785_:
{
lean_object* v___x_2789_; 
if (v_isShared_2787_ == 0)
{
v___x_2789_ = v___x_2786_;
goto v_reusejp_2788_;
}
else
{
lean_object* v_reuseFailAlloc_2790_; 
v_reuseFailAlloc_2790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2790_, 0, v_a_2784_);
v___x_2789_ = v_reuseFailAlloc_2790_;
goto v_reusejp_2788_;
}
v_reusejp_2788_:
{
return v___x_2789_;
}
}
}
}
}
v___jp_2792_:
{
lean_object* v___x_2797_; 
v___x_2797_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2797_, 0, v_a_2796_);
v___y_2774_ = v___y_2793_;
v___y_2775_ = v___y_2794_;
v___y_2776_ = v___y_2795_;
v_val_2777_ = v___x_2797_;
goto v___jp_2773_;
}
v___jp_2804_:
{
lean_object* v_toWorkspaceConfig_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; uint8_t v___x_2814_; 
v_toWorkspaceConfig_2810_ = lean_ctor_get(v_config_2801_, 0);
v___x_2811_ = l_System_FilePath_normalize(v___y_2807_);
lean_inc_ref(v_toWorkspaceConfig_2810_);
v___x_2812_ = l_System_FilePath_normalize(v_toWorkspaceConfig_2810_);
lean_inc_ref(v___x_2812_);
v___x_2813_ = l_System_FilePath_normalize(v___x_2812_);
v___x_2814_ = lean_string_dec_eq(v___x_2811_, v___x_2813_);
lean_dec_ref(v___x_2813_);
lean_dec_ref(v___x_2811_);
if (v___x_2814_ == 0)
{
if (v_fst_2808_ == 0)
{
lean_dec_ref(v___x_2812_);
lean_dec_ref(v___y_2806_);
v___y_2745_ = v_snd_2809_;
goto v___jp_2744_;
}
else
{
lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; uint8_t v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; 
v___x_2815_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__1));
v___x_2816_ = lean_string_append(v___x_2815_, v___y_2806_);
v___x_2817_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__2));
v___x_2818_ = lean_string_append(v___x_2816_, v___x_2817_);
lean_inc_ref(v_dir_2800_);
v___x_2819_ = l_Lake_joinRelative(v_dir_2800_, v___x_2812_);
v___x_2820_ = lean_string_append(v___x_2818_, v___x_2819_);
v___x_2821_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_2822_ = lean_string_append(v___x_2820_, v___x_2821_);
v___x_2823_ = 1;
v___x_2824_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2824_, 0, v___x_2822_);
lean_ctor_set_uint8(v___x_2824_, sizeof(void*)*1, v___x_2823_);
lean_inc_ref(v___y_2805_);
v___x_2825_ = lean_apply_2(v___y_2805_, v___x_2824_, lean_box(0));
v___x_2826_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___x_2819_);
v___x_2827_ = l_Lake_createParentDirs(v___x_2819_);
if (lean_obj_tag(v___x_2827_) == 0)
{
lean_object* v___x_2828_; 
lean_dec_ref_known(v___x_2827_, 1);
v___x_2828_ = lean_io_rename(v___y_2806_, v___x_2819_);
lean_dec_ref(v___x_2819_);
lean_dec_ref(v___y_2806_);
if (lean_obj_tag(v___x_2828_) == 0)
{
lean_object* v_a_2829_; lean_object* v___x_2831_; uint8_t v_isShared_2832_; uint8_t v_isSharedCheck_2836_; 
v_a_2829_ = lean_ctor_get(v___x_2828_, 0);
v_isSharedCheck_2836_ = !lean_is_exclusive(v___x_2828_);
if (v_isSharedCheck_2836_ == 0)
{
v___x_2831_ = v___x_2828_;
v_isShared_2832_ = v_isSharedCheck_2836_;
goto v_resetjp_2830_;
}
else
{
lean_inc(v_a_2829_);
lean_dec(v___x_2828_);
v___x_2831_ = lean_box(0);
v_isShared_2832_ = v_isSharedCheck_2836_;
goto v_resetjp_2830_;
}
v_resetjp_2830_:
{
lean_object* v___x_2834_; 
if (v_isShared_2832_ == 0)
{
lean_ctor_set_tag(v___x_2831_, 1);
v___x_2834_ = v___x_2831_;
goto v_reusejp_2833_;
}
else
{
lean_object* v_reuseFailAlloc_2835_; 
v_reuseFailAlloc_2835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2835_, 0, v_a_2829_);
v___x_2834_ = v_reuseFailAlloc_2835_;
goto v_reusejp_2833_;
}
v_reusejp_2833_:
{
v___y_2774_ = v_snd_2809_;
v___y_2775_ = v___y_2805_;
v___y_2776_ = v___x_2826_;
v_val_2777_ = v___x_2834_;
goto v___jp_2773_;
}
}
}
else
{
lean_object* v_a_2837_; 
v_a_2837_ = lean_ctor_get(v___x_2828_, 0);
lean_inc(v_a_2837_);
lean_dec_ref_known(v___x_2828_, 1);
v___y_2793_ = v_snd_2809_;
v___y_2794_ = v___y_2805_;
v___y_2795_ = v___x_2826_;
v_a_2796_ = v_a_2837_;
goto v___jp_2792_;
}
}
else
{
lean_object* v_a_2838_; 
lean_dec_ref(v___x_2819_);
lean_dec_ref(v___y_2806_);
v_a_2838_ = lean_ctor_get(v___x_2827_, 0);
lean_inc(v_a_2838_);
lean_dec_ref_known(v___x_2827_, 1);
v___y_2793_ = v_snd_2809_;
v___y_2794_ = v___y_2805_;
v___y_2795_ = v___x_2826_;
v_a_2796_ = v_a_2838_;
goto v___jp_2792_;
}
}
}
else
{
lean_dec_ref(v___x_2812_);
lean_dec_ref(v___y_2806_);
v___y_2745_ = v_snd_2809_;
goto v___jp_2744_;
}
}
v___jp_2839_:
{
if (lean_obj_tag(v_packagesDir_x3f_2840_) == 1)
{
lean_object* v_val_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; uint8_t v___x_2846_; uint8_t v___x_2847_; 
v_val_2843_ = lean_ctor_get(v_packagesDir_x3f_2840_, 0);
lean_inc_n(v_val_2843_, 2);
lean_dec_ref_known(v_packagesDir_x3f_2840_, 1);
lean_inc_ref(v_dir_2800_);
v___x_2844_ = l_Lake_joinRelative(v_dir_2800_, v_val_2843_);
v___x_2845_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_2846_ = l_System_FilePath_pathExists(v___x_2844_);
v___x_2847_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_2847_ == 0)
{
v___y_2805_ = v___y_2842_;
v___y_2806_ = v___x_2844_;
v___y_2807_ = v_val_2843_;
v_fst_2808_ = v___x_2846_;
v_snd_2809_ = v___y_2841_;
goto v___jp_2804_;
}
else
{
lean_object* v___x_2848_; size_t v___x_2849_; size_t v___x_2850_; lean_object* v___x_2851_; 
v___x_2848_ = lean_box(0);
v___x_2849_ = ((size_t)0ULL);
v___x_2850_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_2851_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_2845_, v___x_2849_, v___x_2850_, v___x_2848_, v___y_2842_);
if (lean_obj_tag(v___x_2851_) == 0)
{
lean_dec_ref_known(v___x_2851_, 1);
v___y_2805_ = v___y_2842_;
v___y_2806_ = v___x_2844_;
v___y_2807_ = v_val_2843_;
v_fst_2808_ = v___x_2846_;
v_snd_2809_ = v___y_2841_;
goto v___jp_2804_;
}
else
{
lean_object* v_a_2852_; lean_object* v___x_2854_; uint8_t v_isShared_2855_; uint8_t v_isSharedCheck_2859_; 
lean_dec_ref(v___x_2844_);
lean_dec(v_val_2843_);
lean_dec(v___y_2841_);
v_a_2852_ = lean_ctor_get(v___x_2851_, 0);
v_isSharedCheck_2859_ = !lean_is_exclusive(v___x_2851_);
if (v_isSharedCheck_2859_ == 0)
{
v___x_2854_ = v___x_2851_;
v_isShared_2855_ = v_isSharedCheck_2859_;
goto v_resetjp_2853_;
}
else
{
lean_inc(v_a_2852_);
lean_dec(v___x_2851_);
v___x_2854_ = lean_box(0);
v_isShared_2855_ = v_isSharedCheck_2859_;
goto v_resetjp_2853_;
}
v_resetjp_2853_:
{
lean_object* v___x_2857_; 
if (v_isShared_2855_ == 0)
{
v___x_2857_ = v___x_2854_;
goto v_reusejp_2856_;
}
else
{
lean_object* v_reuseFailAlloc_2858_; 
v_reuseFailAlloc_2858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2858_, 0, v_a_2852_);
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
else
{
lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; 
lean_dec(v_packagesDir_x3f_2840_);
v___x_2860_ = lean_box(0);
v___x_2861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2861_, 0, v___x_2860_);
lean_ctor_set(v___x_2861_, 1, v___y_2841_);
v___x_2862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2862_, 0, v___x_2861_);
return v___x_2862_;
}
}
v___jp_2865_:
{
if (lean_obj_tag(v_fst_2866_) == 0)
{
lean_object* v_a_2868_; lean_object* v___x_2870_; uint8_t v_isShared_2871_; uint8_t v_isSharedCheck_2915_; 
v_a_2868_ = lean_ctor_get(v_fst_2866_, 0);
v_isSharedCheck_2915_ = !lean_is_exclusive(v_fst_2866_);
if (v_isSharedCheck_2915_ == 0)
{
v___x_2870_ = v_fst_2866_;
v_isShared_2871_ = v_isSharedCheck_2915_;
goto v_resetjp_2869_;
}
else
{
lean_inc(v_a_2868_);
lean_dec(v_fst_2866_);
v___x_2870_ = lean_box(0);
v_isShared_2871_ = v_isSharedCheck_2915_;
goto v_resetjp_2869_;
}
v_resetjp_2869_:
{
if (lean_obj_tag(v_a_2868_) == 11)
{
lean_object* v___x_2872_; lean_object* v___x_2873_; 
lean_dec_ref_known(v_a_2868_, 2);
lean_del_object(v___x_2870_);
v___x_2872_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_2873_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_2741_, v_depConfigs_2803_, v___x_2772_, v___x_2872_, v_snd_2867_, v_a_2739_);
if (lean_obj_tag(v___x_2873_) == 0)
{
lean_object* v_a_2874_; lean_object* v___x_2876_; uint8_t v_isShared_2877_; uint8_t v_isSharedCheck_2895_; 
v_a_2874_ = lean_ctor_get(v___x_2873_, 0);
v_isSharedCheck_2895_ = !lean_is_exclusive(v___x_2873_);
if (v_isSharedCheck_2895_ == 0)
{
v___x_2876_ = v___x_2873_;
v_isShared_2877_ = v_isSharedCheck_2895_;
goto v_resetjp_2875_;
}
else
{
lean_inc(v_a_2874_);
lean_dec(v___x_2873_);
v___x_2876_ = lean_box(0);
v_isShared_2877_ = v_isSharedCheck_2895_;
goto v_resetjp_2875_;
}
v_resetjp_2875_:
{
lean_object* v_snd_2878_; lean_object* v___x_2880_; uint8_t v_isShared_2881_; uint8_t v_isSharedCheck_2893_; 
v_snd_2878_ = lean_ctor_get(v_a_2874_, 1);
v_isSharedCheck_2893_ = !lean_is_exclusive(v_a_2874_);
if (v_isSharedCheck_2893_ == 0)
{
lean_object* v_unused_2894_; 
v_unused_2894_ = lean_ctor_get(v_a_2874_, 0);
lean_dec(v_unused_2894_);
v___x_2880_ = v_a_2874_;
v_isShared_2881_ = v_isSharedCheck_2893_;
goto v_resetjp_2879_;
}
else
{
lean_inc(v_snd_2878_);
lean_dec(v_a_2874_);
v___x_2880_ = lean_box(0);
v_isShared_2881_ = v_isSharedCheck_2893_;
goto v_resetjp_2879_;
}
v_resetjp_2879_:
{
lean_object* v___x_2882_; lean_object* v___x_2883_; uint8_t v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2888_; 
v___x_2882_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__8));
v___x_2883_ = lean_string_append(v_rootName_2864_, v___x_2882_);
v___x_2884_ = 1;
v___x_2885_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2885_, 0, v___x_2883_);
lean_ctor_set_uint8(v___x_2885_, sizeof(void*)*1, v___x_2884_);
lean_inc_ref(v_a_2739_);
v___x_2886_ = lean_apply_2(v_a_2739_, v___x_2885_, lean_box(0));
if (v_isShared_2881_ == 0)
{
lean_ctor_set(v___x_2880_, 0, v___x_2886_);
v___x_2888_ = v___x_2880_;
goto v_reusejp_2887_;
}
else
{
lean_object* v_reuseFailAlloc_2892_; 
v_reuseFailAlloc_2892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2892_, 0, v___x_2886_);
lean_ctor_set(v_reuseFailAlloc_2892_, 1, v_snd_2878_);
v___x_2888_ = v_reuseFailAlloc_2892_;
goto v_reusejp_2887_;
}
v_reusejp_2887_:
{
lean_object* v___x_2890_; 
if (v_isShared_2877_ == 0)
{
lean_ctor_set(v___x_2876_, 0, v___x_2888_);
v___x_2890_ = v___x_2876_;
goto v_reusejp_2889_;
}
else
{
lean_object* v_reuseFailAlloc_2891_; 
v_reuseFailAlloc_2891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2891_, 0, v___x_2888_);
v___x_2890_ = v_reuseFailAlloc_2891_;
goto v_reusejp_2889_;
}
v_reusejp_2889_:
{
return v___x_2890_;
}
}
}
}
}
else
{
lean_dec_ref(v_rootName_2864_);
return v___x_2873_;
}
}
else
{
if (lean_obj_tag(v_toUpdate_2741_) == 0)
{
lean_object* v___x_2896_; uint8_t v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2902_; 
lean_dec_ref_known(v_toUpdate_2741_, 5);
lean_dec(v_snd_2867_);
lean_dec_ref(v_rootName_2864_);
v___x_2896_ = lean_io_error_to_string(v_a_2868_);
v___x_2897_ = 3;
v___x_2898_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2898_, 0, v___x_2896_);
lean_ctor_set_uint8(v___x_2898_, sizeof(void*)*1, v___x_2897_);
lean_inc_ref(v_a_2739_);
v___x_2899_ = lean_apply_2(v_a_2739_, v___x_2898_, lean_box(0));
v___x_2900_ = lean_box(0);
if (v_isShared_2871_ == 0)
{
lean_ctor_set_tag(v___x_2870_, 1);
lean_ctor_set(v___x_2870_, 0, v___x_2900_);
v___x_2902_ = v___x_2870_;
goto v_reusejp_2901_;
}
else
{
lean_object* v_reuseFailAlloc_2903_; 
v_reuseFailAlloc_2903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2903_, 0, v___x_2900_);
v___x_2902_ = v_reuseFailAlloc_2903_;
goto v_reusejp_2901_;
}
v_reusejp_2901_:
{
return v___x_2902_;
}
}
else
{
lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; uint8_t v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2913_; 
v___x_2904_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__9));
v___x_2905_ = lean_string_append(v_rootName_2864_, v___x_2904_);
v___x_2906_ = lean_io_error_to_string(v_a_2868_);
v___x_2907_ = lean_string_append(v___x_2905_, v___x_2906_);
lean_dec_ref(v___x_2906_);
v___x_2908_ = 2;
v___x_2909_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2909_, 0, v___x_2907_);
lean_ctor_set_uint8(v___x_2909_, sizeof(void*)*1, v___x_2908_);
lean_inc_ref(v_a_2739_);
v___x_2910_ = lean_apply_2(v_a_2739_, v___x_2909_, lean_box(0));
v___x_2911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2911_, 0, v___x_2910_);
lean_ctor_set(v___x_2911_, 1, v_snd_2867_);
if (v_isShared_2871_ == 0)
{
lean_ctor_set(v___x_2870_, 0, v___x_2911_);
v___x_2913_ = v___x_2870_;
goto v_reusejp_2912_;
}
else
{
lean_object* v_reuseFailAlloc_2914_; 
v_reuseFailAlloc_2914_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2914_, 0, v___x_2911_);
v___x_2913_ = v_reuseFailAlloc_2914_;
goto v_reusejp_2912_;
}
v_reusejp_2912_:
{
return v___x_2913_;
}
}
}
}
}
else
{
lean_object* v_a_2916_; lean_object* v_packagesDir_x3f_2917_; lean_object* v_packages_2918_; lean_object* v___x_2919_; 
lean_dec_ref(v_rootName_2864_);
v_a_2916_ = lean_ctor_get(v_fst_2866_, 0);
lean_inc(v_a_2916_);
lean_dec_ref_known(v_fst_2866_, 1);
v_packagesDir_x3f_2917_ = lean_ctor_get(v_a_2916_, 2);
lean_inc(v_packagesDir_x3f_2917_);
v_packages_2918_ = lean_ctor_get(v_a_2916_, 3);
lean_inc_ref(v_packages_2918_);
lean_dec(v_a_2916_);
lean_inc(v_toUpdate_2741_);
v___x_2919_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_2741_, v_depConfigs_2803_, v___x_2772_, v_packages_2918_, v_snd_2867_, v_a_2739_);
if (lean_obj_tag(v___x_2919_) == 0)
{
lean_object* v_a_2920_; 
v_a_2920_ = lean_ctor_get(v___x_2919_, 0);
lean_inc(v_a_2920_);
lean_dec_ref_known(v___x_2919_, 1);
if (lean_obj_tag(v_toUpdate_2741_) == 0)
{
lean_object* v_snd_2921_; lean_object* v___x_2922_; uint8_t v___x_2923_; 
v_snd_2921_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_snd_2921_);
lean_dec(v_a_2920_);
v___x_2922_ = lean_array_get_size(v_packages_2918_);
v___x_2923_ = lean_nat_dec_lt(v___x_2772_, v___x_2922_);
if (v___x_2923_ == 0)
{
lean_dec_ref_known(v_toUpdate_2741_, 5);
lean_dec_ref(v_packages_2918_);
v_packagesDir_x3f_2840_ = v_packagesDir_x3f_2917_;
v___y_2841_ = v_snd_2921_;
v___y_2842_ = v_a_2739_;
goto v___jp_2839_;
}
else
{
lean_object* v___x_2924_; size_t v___x_2925_; size_t v___x_2926_; lean_object* v___x_2927_; 
v___x_2924_ = lean_box(0);
v___x_2925_ = ((size_t)0ULL);
v___x_2926_ = lean_usize_of_nat(v___x_2922_);
v___x_2927_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_2741_, v_packages_2918_, v___x_2925_, v___x_2926_, v___x_2924_, v_snd_2921_);
lean_dec_ref(v_packages_2918_);
lean_dec_ref_known(v_toUpdate_2741_, 5);
if (lean_obj_tag(v___x_2927_) == 0)
{
lean_object* v_a_2928_; lean_object* v_snd_2929_; 
v_a_2928_ = lean_ctor_get(v___x_2927_, 0);
lean_inc(v_a_2928_);
lean_dec_ref_known(v___x_2927_, 1);
v_snd_2929_ = lean_ctor_get(v_a_2928_, 1);
lean_inc(v_snd_2929_);
lean_dec(v_a_2928_);
v_packagesDir_x3f_2840_ = v_packagesDir_x3f_2917_;
v___y_2841_ = v_snd_2929_;
v___y_2842_ = v_a_2739_;
goto v___jp_2839_;
}
else
{
lean_dec(v_packagesDir_x3f_2917_);
return v___x_2927_;
}
}
}
else
{
lean_object* v_snd_2930_; 
lean_dec_ref(v_packages_2918_);
v_snd_2930_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_snd_2930_);
lean_dec(v_a_2920_);
v_packagesDir_x3f_2840_ = v_packagesDir_x3f_2917_;
v___y_2841_ = v_snd_2930_;
v___y_2842_ = v_a_2739_;
goto v___jp_2839_;
}
}
else
{
lean_dec_ref(v_packages_2918_);
lean_dec(v_packagesDir_x3f_2917_);
lean_dec(v_toUpdate_2741_);
return v___x_2919_;
}
}
}
v___jp_2933_:
{
uint8_t v___x_2935_; 
v___x_2935_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_2935_ == 0)
{
v_fst_2866_ = v_val_2934_;
v_snd_2867_ = v_a_2742_;
goto v___jp_2865_;
}
else
{
lean_object* v___x_2936_; size_t v___x_2937_; size_t v___x_2938_; lean_object* v___x_2939_; 
v___x_2936_ = lean_box(0);
v___x_2937_ = ((size_t)0ULL);
v___x_2938_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_2939_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_2932_, v___x_2937_, v___x_2938_, v___x_2936_, v_a_2739_);
if (lean_obj_tag(v___x_2939_) == 0)
{
lean_dec_ref_known(v___x_2939_, 1);
v_fst_2866_ = v_val_2934_;
v_snd_2867_ = v_a_2742_;
goto v___jp_2865_;
}
else
{
lean_object* v_a_2940_; lean_object* v___x_2942_; uint8_t v_isShared_2943_; uint8_t v_isSharedCheck_2947_; 
lean_dec_ref(v_val_2934_);
lean_dec_ref(v_rootName_2864_);
lean_dec(v_a_2742_);
lean_dec(v_toUpdate_2741_);
v_a_2940_ = lean_ctor_get(v___x_2939_, 0);
v_isSharedCheck_2947_ = !lean_is_exclusive(v___x_2939_);
if (v_isSharedCheck_2947_ == 0)
{
v___x_2942_ = v___x_2939_;
v_isShared_2943_ = v_isSharedCheck_2947_;
goto v_resetjp_2941_;
}
else
{
lean_inc(v_a_2940_);
lean_dec(v___x_2939_);
v___x_2942_ = lean_box(0);
v_isShared_2943_ = v_isSharedCheck_2947_;
goto v_resetjp_2941_;
}
v_resetjp_2941_:
{
lean_object* v___x_2945_; 
if (v_isShared_2943_ == 0)
{
v___x_2945_ = v___x_2942_;
goto v_reusejp_2944_;
}
else
{
lean_object* v_reuseFailAlloc_2946_; 
v_reuseFailAlloc_2946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2946_, 0, v_a_2940_);
v___x_2945_ = v_reuseFailAlloc_2946_;
goto v_reusejp_2944_;
}
v_reusejp_2944_:
{
return v___x_2945_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3___boxed(lean_object* v_a_2965_, lean_object* v_ws_2966_, lean_object* v_toUpdate_2967_, lean_object* v_a_2968_, lean_object* v_a_2969_){
_start:
{
lean_object* v_res_2970_; 
v_res_2970_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_2965_, v_ws_2966_, v_toUpdate_2967_, v_a_2968_);
lean_dec_ref(v_ws_2966_);
lean_dec_ref(v_a_2965_);
return v_res_2970_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(lean_object* v_a_2971_, lean_object* v_ws_2972_, lean_object* v_rootDeps_2973_){
_start:
{
lean_object* v___y_2976_; lean_object* v___y_2982_; lean_object* v___y_2983_; lean_object* v___y_2984_; lean_object* v___y_2989_; lean_object* v___y_2990_; lean_object* v___y_2991_; lean_object* v___y_2992_; lean_object* v___y_2993_; uint8_t v___y_2994_; lean_object* v___y_2995_; lean_object* v___y_3003_; lean_object* v___y_3004_; lean_object* v___y_3005_; lean_object* v___y_3006_; uint8_t v___y_3007_; lean_object* v___y_3008_; lean_object* v_lakeEnv_3011_; lean_object* v_lakeArgs_x3f_3012_; lean_object* v_packages_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v_baseName_3016_; lean_object* v_dir_3017_; lean_object* v_config_3018_; lean_object* v___x_3019_; lean_object* v_rootToolchainFile_3020_; uint8_t v___y_3022_; lean_object* v___y_3023_; uint8_t v___y_3024_; lean_object* v___y_3025_; lean_object* v___y_3171_; uint8_t v___y_3172_; lean_object* v___x_3176_; lean_object* v___x_3177_; 
v_lakeEnv_3011_ = lean_ctor_get(v_ws_2972_, 0);
lean_inc_ref(v_lakeEnv_3011_);
v_lakeArgs_x3f_3012_ = lean_ctor_get(v_ws_2972_, 3);
lean_inc(v_lakeArgs_x3f_3012_);
v_packages_3013_ = lean_ctor_get(v_ws_2972_, 4);
lean_inc_ref(v_packages_3013_);
lean_dec_ref(v_ws_2972_);
v___x_3014_ = lean_unsigned_to_nat(0u);
v___x_3015_ = lean_array_fget(v_packages_3013_, v___x_3014_);
lean_dec_ref(v_packages_3013_);
v_baseName_3016_ = lean_ctor_get(v___x_3015_, 1);
lean_inc(v_baseName_3016_);
v_dir_3017_ = lean_ctor_get(v___x_3015_, 4);
lean_inc_ref_n(v_dir_3017_, 3);
v_config_3018_ = lean_ctor_get(v___x_3015_, 6);
lean_inc_ref(v_config_3018_);
lean_dec(v___x_3015_);
v___x_3019_ = l_Lake_toolchainFileName;
v_rootToolchainFile_3020_ = l_Lake_joinRelative(v_dir_3017_, v___x_3019_);
v___x_3176_ = l_System_FilePath_join(v_dir_3017_, v___x_3019_);
v___x_3177_ = l_Lake_ToolchainVer_ofFile_x3f(v___x_3176_);
lean_dec_ref(v___x_3176_);
if (lean_obj_tag(v___x_3177_) == 0)
{
lean_object* v_a_3178_; lean_object* v___x_3180_; uint8_t v_isShared_3181_; uint8_t v_isSharedCheck_3230_; 
v_a_3178_ = lean_ctor_get(v___x_3177_, 0);
v_isSharedCheck_3230_ = !lean_is_exclusive(v___x_3177_);
if (v_isSharedCheck_3230_ == 0)
{
v___x_3180_ = v___x_3177_;
v_isShared_3181_ = v_isSharedCheck_3230_;
goto v_resetjp_3179_;
}
else
{
lean_inc(v_a_3178_);
lean_dec(v___x_3177_);
v___x_3180_ = lean_box(0);
v_isShared_3181_ = v_isSharedCheck_3230_;
goto v_resetjp_3179_;
}
v_resetjp_3179_:
{
lean_object* v_src_3183_; lean_object* v_tc_x3f_3184_; lean_object* v_clashes_3185_; uint8_t v_fixed_3186_; uint8_t v_fixedToolchain_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; uint8_t v___x_3212_; 
v_fixedToolchain_3209_ = lean_ctor_get_uint8(v_config_3018_, sizeof(void*)*29 + 6);
lean_dec_ref(v_config_3018_);
v___x_3210_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__19));
v___x_3211_ = lean_array_get_size(v_rootDeps_2973_);
v___x_3212_ = lean_nat_dec_lt(v___x_3014_, v___x_3211_);
if (v___x_3212_ == 0)
{
lean_dec_ref(v_dir_3017_);
lean_inc(v_a_3178_);
v_src_3183_ = v_baseName_3016_;
v_tc_x3f_3184_ = v_a_3178_;
v_clashes_3185_ = v___x_3210_;
v_fixed_3186_ = v_fixedToolchain_3209_;
goto v___jp_3182_;
}
else
{
lean_object* v___x_3213_; size_t v___x_3214_; size_t v___x_3215_; lean_object* v___x_3216_; 
lean_inc(v_a_3178_);
v___x_3213_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3213_, 0, v_baseName_3016_);
lean_ctor_set(v___x_3213_, 1, v_a_3178_);
lean_ctor_set(v___x_3213_, 2, v___x_3210_);
lean_ctor_set_uint8(v___x_3213_, sizeof(void*)*3, v_fixedToolchain_3209_);
v___x_3214_ = ((size_t)0ULL);
v___x_3215_ = lean_usize_of_nat(v___x_3211_);
v___x_3216_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v_dir_3017_, v_rootDeps_2973_, v___x_3214_, v___x_3215_, v___x_3213_, v_a_2971_);
if (lean_obj_tag(v___x_3216_) == 0)
{
lean_object* v_a_3217_; lean_object* v_src_3218_; lean_object* v_tc_x3f_3219_; lean_object* v_clashes_3220_; uint8_t v_fixed_3221_; 
v_a_3217_ = lean_ctor_get(v___x_3216_, 0);
lean_inc(v_a_3217_);
lean_dec_ref_known(v___x_3216_, 1);
v_src_3218_ = lean_ctor_get(v_a_3217_, 0);
lean_inc(v_src_3218_);
v_tc_x3f_3219_ = lean_ctor_get(v_a_3217_, 1);
lean_inc(v_tc_x3f_3219_);
v_clashes_3220_ = lean_ctor_get(v_a_3217_, 2);
lean_inc_ref(v_clashes_3220_);
v_fixed_3221_ = lean_ctor_get_uint8(v_a_3217_, sizeof(void*)*3);
lean_dec(v_a_3217_);
v_src_3183_ = v_src_3218_;
v_tc_x3f_3184_ = v_tc_x3f_3219_;
v_clashes_3185_ = v_clashes_3220_;
v_fixed_3186_ = v_fixed_3221_;
goto v___jp_3182_;
}
else
{
lean_object* v_a_3222_; lean_object* v___x_3224_; uint8_t v_isShared_3225_; uint8_t v_isSharedCheck_3229_; 
lean_del_object(v___x_3180_);
lean_dec(v_a_3178_);
lean_dec_ref(v_rootToolchainFile_3020_);
lean_dec(v_lakeArgs_x3f_3012_);
lean_dec_ref(v_lakeEnv_3011_);
v_a_3222_ = lean_ctor_get(v___x_3216_, 0);
v_isSharedCheck_3229_ = !lean_is_exclusive(v___x_3216_);
if (v_isSharedCheck_3229_ == 0)
{
v___x_3224_ = v___x_3216_;
v_isShared_3225_ = v_isSharedCheck_3229_;
goto v_resetjp_3223_;
}
else
{
lean_inc(v_a_3222_);
lean_dec(v___x_3216_);
v___x_3224_ = lean_box(0);
v_isShared_3225_ = v_isSharedCheck_3229_;
goto v_resetjp_3223_;
}
v_resetjp_3223_:
{
lean_object* v___x_3227_; 
if (v_isShared_3225_ == 0)
{
v___x_3227_ = v___x_3224_;
goto v_reusejp_3226_;
}
else
{
lean_object* v_reuseFailAlloc_3228_; 
v_reuseFailAlloc_3228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3228_, 0, v_a_3222_);
v___x_3227_ = v_reuseFailAlloc_3228_;
goto v_reusejp_3226_;
}
v_reusejp_3226_:
{
return v___x_3227_;
}
}
}
}
v___jp_3182_:
{
lean_object* v___x_3187_; uint8_t v___x_3188_; 
v___x_3187_ = lean_array_get_size(v_clashes_3185_);
v___x_3188_ = lean_nat_dec_lt(v___x_3014_, v___x_3187_);
if (v___x_3188_ == 0)
{
lean_dec_ref(v_clashes_3185_);
lean_dec(v_src_3183_);
if (lean_obj_tag(v_tc_x3f_3184_) == 1)
{
if (lean_obj_tag(v_a_3178_) == 0)
{
lean_object* v_val_3189_; 
lean_del_object(v___x_3180_);
v_val_3189_ = lean_ctor_get(v_tc_x3f_3184_, 0);
lean_inc(v_val_3189_);
lean_dec_ref_known(v_tc_x3f_3184_, 1);
v___y_3171_ = v_val_3189_;
v___y_3172_ = v___x_3188_;
goto v___jp_3170_;
}
else
{
lean_object* v_val_3190_; lean_object* v_val_3191_; uint8_t v___x_3192_; 
v_val_3190_ = lean_ctor_get(v_tc_x3f_3184_, 0);
lean_inc_n(v_val_3190_, 2);
lean_dec_ref_known(v_tc_x3f_3184_, 1);
v_val_3191_ = lean_ctor_get(v_a_3178_, 0);
lean_inc(v_val_3191_);
lean_dec_ref_known(v_a_3178_, 1);
v___x_3192_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_3191_, v_val_3190_);
if (v___x_3192_ == 0)
{
lean_del_object(v___x_3180_);
v___y_3171_ = v_val_3190_;
v___y_3172_ = v___x_3192_;
goto v___jp_3170_;
}
else
{
lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3197_; 
lean_dec(v_val_3190_);
lean_dec_ref(v_rootToolchainFile_3020_);
lean_dec(v_lakeArgs_x3f_3012_);
lean_dec_ref(v_lakeEnv_3011_);
v___x_3193_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15));
lean_inc_ref(v_a_2971_);
v___x_3194_ = lean_apply_2(v_a_2971_, v___x_3193_, lean_box(0));
v___x_3195_ = lean_box(0);
if (v_isShared_3181_ == 0)
{
lean_ctor_set(v___x_3180_, 0, v___x_3195_);
v___x_3197_ = v___x_3180_;
goto v_reusejp_3196_;
}
else
{
lean_object* v_reuseFailAlloc_3198_; 
v_reuseFailAlloc_3198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3198_, 0, v___x_3195_);
v___x_3197_ = v_reuseFailAlloc_3198_;
goto v_reusejp_3196_;
}
v_reusejp_3196_:
{
return v___x_3197_;
}
}
}
}
else
{
lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3202_; 
lean_dec(v_tc_x3f_3184_);
lean_dec(v_a_3178_);
lean_dec_ref(v_rootToolchainFile_3020_);
lean_dec(v_lakeArgs_x3f_3012_);
lean_dec_ref(v_lakeEnv_3011_);
v___x_3199_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__17));
lean_inc_ref(v_a_2971_);
v___x_3200_ = lean_apply_2(v_a_2971_, v___x_3199_, lean_box(0));
if (v_isShared_3181_ == 0)
{
lean_ctor_set(v___x_3180_, 0, v___x_3200_);
v___x_3202_ = v___x_3180_;
goto v_reusejp_3201_;
}
else
{
lean_object* v_reuseFailAlloc_3203_; 
v_reuseFailAlloc_3203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3203_, 0, v___x_3200_);
v___x_3202_ = v_reuseFailAlloc_3203_;
goto v_reusejp_3201_;
}
v_reusejp_3201_:
{
return v___x_3202_;
}
}
}
else
{
lean_del_object(v___x_3180_);
lean_dec(v_a_3178_);
lean_dec_ref(v_rootToolchainFile_3020_);
lean_dec(v_lakeArgs_x3f_3012_);
lean_dec_ref(v_lakeEnv_3011_);
if (lean_obj_tag(v_tc_x3f_3184_) == 1)
{
if (v_fixed_3186_ == 0)
{
lean_object* v_val_3204_; lean_object* v___x_3205_; 
v_val_3204_ = lean_ctor_get(v_tc_x3f_3184_, 0);
lean_inc(v_val_3204_);
lean_dec_ref_known(v_tc_x3f_3184_, 1);
v___x_3205_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_3003_ = v___x_3187_;
v___y_3004_ = v_clashes_3185_;
v___y_3005_ = v_val_3204_;
v___y_3006_ = v_src_3183_;
v___y_3007_ = v___x_3188_;
v___y_3008_ = v___x_3205_;
goto v___jp_3002_;
}
else
{
lean_object* v_val_3206_; lean_object* v___x_3207_; 
v_val_3206_ = lean_ctor_get(v_tc_x3f_3184_, 0);
lean_inc(v_val_3206_);
lean_dec_ref_known(v_tc_x3f_3184_, 1);
v___x_3207_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_3003_ = v___x_3187_;
v___y_3004_ = v_clashes_3185_;
v___y_3005_ = v_val_3206_;
v___y_3006_ = v_src_3183_;
v___y_3007_ = v___x_3188_;
v___y_3008_ = v___x_3207_;
goto v___jp_3002_;
}
}
else
{
lean_object* v___x_3208_; 
lean_dec(v_tc_x3f_3184_);
lean_dec(v_src_3183_);
v___x_3208_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__18));
v___y_2982_ = v___x_3187_;
v___y_2983_ = v_clashes_3185_;
v___y_2984_ = v___x_3208_;
goto v___jp_2981_;
}
}
}
}
}
else
{
lean_object* v_a_3231_; lean_object* v___x_3233_; uint8_t v_isShared_3234_; uint8_t v_isSharedCheck_3243_; 
lean_dec_ref(v_rootToolchainFile_3020_);
lean_dec_ref(v_config_3018_);
lean_dec_ref(v_dir_3017_);
lean_dec(v_baseName_3016_);
lean_dec(v_lakeArgs_x3f_3012_);
lean_dec_ref(v_lakeEnv_3011_);
v_a_3231_ = lean_ctor_get(v___x_3177_, 0);
v_isSharedCheck_3243_ = !lean_is_exclusive(v___x_3177_);
if (v_isSharedCheck_3243_ == 0)
{
v___x_3233_ = v___x_3177_;
v_isShared_3234_ = v_isSharedCheck_3243_;
goto v_resetjp_3232_;
}
else
{
lean_inc(v_a_3231_);
lean_dec(v___x_3177_);
v___x_3233_ = lean_box(0);
v_isShared_3234_ = v_isSharedCheck_3243_;
goto v_resetjp_3232_;
}
v_resetjp_3232_:
{
lean_object* v___x_3235_; uint8_t v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3241_; 
v___x_3235_ = lean_io_error_to_string(v_a_3231_);
v___x_3236_ = 3;
v___x_3237_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3237_, 0, v___x_3235_);
lean_ctor_set_uint8(v___x_3237_, sizeof(void*)*1, v___x_3236_);
lean_inc_ref(v_a_2971_);
v___x_3238_ = lean_apply_2(v_a_2971_, v___x_3237_, lean_box(0));
v___x_3239_ = lean_box(0);
if (v_isShared_3234_ == 0)
{
lean_ctor_set(v___x_3233_, 0, v___x_3239_);
v___x_3241_ = v___x_3233_;
goto v_reusejp_3240_;
}
else
{
lean_object* v_reuseFailAlloc_3242_; 
v_reuseFailAlloc_3242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3242_, 0, v___x_3239_);
v___x_3241_ = v_reuseFailAlloc_3242_;
goto v_reusejp_3240_;
}
v_reusejp_3240_:
{
return v___x_3241_;
}
}
}
v___jp_2975_:
{
uint8_t v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; 
v___x_2977_ = 2;
v___x_2978_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2978_, 0, v___y_2976_);
lean_ctor_set_uint8(v___x_2978_, sizeof(void*)*1, v___x_2977_);
lean_inc_ref(v_a_2971_);
v___x_2979_ = lean_apply_2(v_a_2971_, v___x_2978_, lean_box(0));
v___x_2980_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2980_, 0, v___x_2979_);
return v___x_2980_;
}
v___jp_2981_:
{
size_t v___x_2985_; size_t v___x_2986_; lean_object* v___x_2987_; 
v___x_2985_ = ((size_t)0ULL);
v___x_2986_ = lean_usize_of_nat(v___y_2982_);
v___x_2987_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___y_2982_, v___y_2983_, v___x_2985_, v___x_2986_, v___y_2984_);
lean_dec_ref(v___y_2983_);
lean_dec(v___y_2982_);
v___y_2976_ = v___x_2987_;
goto v___jp_2975_;
}
v___jp_2988_:
{
lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; 
lean_inc_ref(v___y_2991_);
v___x_2996_ = lean_string_append(v___y_2991_, v___y_2995_);
lean_dec_ref(v___y_2995_);
v___x_2997_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_2998_ = lean_string_append(v___x_2996_, v___x_2997_);
v___x_2999_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_2992_, v___y_2994_);
v___x_3000_ = lean_string_append(v___x_2998_, v___x_2999_);
lean_dec_ref(v___x_2999_);
v___x_3001_ = lean_string_append(v___x_3000_, v___y_2993_);
if (v___y_2994_ == 0)
{
lean_dec_ref(v___y_2990_);
lean_dec(v___y_2989_);
v___y_2976_ = v___x_3001_;
goto v___jp_2975_;
}
else
{
v___y_2982_ = v___y_2989_;
v___y_2983_ = v___y_2990_;
v___y_2984_ = v___x_3001_;
goto v___jp_2981_;
}
}
v___jp_3002_:
{
lean_object* v___x_3009_; lean_object* v_toString_3010_; 
v___x_3009_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__0));
v_toString_3010_ = lean_ctor_get(v___y_3005_, 0);
lean_inc_ref(v_toString_3010_);
lean_dec_ref(v___y_3005_);
v___y_2989_ = v___y_3003_;
v___y_2990_ = v___y_3004_;
v___y_2991_ = v___x_3009_;
v___y_2992_ = v___y_3006_;
v___y_2993_ = v___y_3008_;
v___y_2994_ = v___y_3007_;
v___y_2995_ = v_toString_3010_;
goto v___jp_2988_;
}
v___jp_3021_:
{
lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; uint8_t v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; 
lean_inc_ref(v___y_3023_);
v___x_3026_ = lean_string_append(v___y_3023_, v___y_3025_);
v___x_3027_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_3028_ = lean_string_append(v___x_3026_, v___x_3027_);
v___x_3029_ = 1;
v___x_3030_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3030_, 0, v___x_3028_);
lean_ctor_set_uint8(v___x_3030_, sizeof(void*)*1, v___x_3029_);
lean_inc_ref(v_a_2971_);
v___x_3031_ = lean_apply_2(v_a_2971_, v___x_3030_, lean_box(0));
v___x_3032_ = l_IO_FS_writeFile(v_rootToolchainFile_3020_, v___y_3025_);
lean_dec_ref(v_rootToolchainFile_3020_);
if (lean_obj_tag(v___x_3032_) == 0)
{
lean_dec_ref_known(v___x_3032_, 1);
if (lean_obj_tag(v_lakeArgs_x3f_3012_) == 1)
{
lean_object* v_elan_x3f_3033_; 
v_elan_x3f_3033_ = lean_ctor_get(v_lakeEnv_3011_, 2);
if (lean_obj_tag(v_elan_x3f_3033_) == 1)
{
lean_object* v_val_3034_; lean_object* v_val_3035_; lean_object* v___x_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; lean_object* v_elan_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; 
v_val_3034_ = lean_ctor_get(v_lakeArgs_x3f_3012_, 0);
lean_inc(v_val_3034_);
lean_dec_ref_known(v_lakeArgs_x3f_3012_, 1);
v_val_3035_ = lean_ctor_get(v_elan_x3f_3033_, 0);
v___x_3036_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2));
lean_inc_ref(v_a_2971_);
v___x_3037_ = lean_apply_2(v_a_2971_, v___x_3036_, lean_box(0));
v___x_3038_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3));
v_elan_3039_ = lean_ctor_get(v_val_3035_, 1);
lean_inc_ref(v_elan_3039_);
v___x_3040_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6));
v___x_3041_ = lean_unsigned_to_nat(4u);
v___x_3042_ = lean_mk_empty_array_with_capacity(v___x_3041_);
lean_dec_ref(v___x_3042_);
v___x_3043_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8);
v___x_3044_ = lean_array_push(v___x_3043_, v___y_3025_);
v___x_3045_ = lean_array_push(v___x_3044_, v___x_3040_);
v___x_3046_ = l_Array_append___redArg(v___x_3045_, v_val_3034_);
lean_dec(v_val_3034_);
v___x_3047_ = lean_box(0);
v___x_3048_ = l_Lake_Env_noToolchainVars(v_lakeEnv_3011_);
v___x_3049_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_3049_, 0, v___x_3038_);
lean_ctor_set(v___x_3049_, 1, v_elan_3039_);
lean_ctor_set(v___x_3049_, 2, v___x_3046_);
lean_ctor_set(v___x_3049_, 3, v___x_3047_);
lean_ctor_set(v___x_3049_, 4, v___x_3048_);
lean_ctor_set_uint8(v___x_3049_, sizeof(void*)*5, v___y_3024_);
lean_ctor_set_uint8(v___x_3049_, sizeof(void*)*5 + 1, v___y_3022_);
v___x_3050_ = lean_io_process_spawn(v___x_3049_);
if (lean_obj_tag(v___x_3050_) == 0)
{
lean_object* v_a_3051_; lean_object* v___x_3052_; 
v_a_3051_ = lean_ctor_get(v___x_3050_, 0);
lean_inc(v_a_3051_);
lean_dec_ref_known(v___x_3050_, 1);
v___x_3052_ = l_IO_Process_Child_wait(v___x_3038_, v_a_3051_);
lean_dec(v_a_3051_);
if (lean_obj_tag(v___x_3052_) == 0)
{
lean_object* v_a_3053_; uint32_t v___x_3054_; uint8_t v___x_3055_; uint32_t v___x_3056_; lean_object* v___x_3057_; 
v_a_3053_ = lean_ctor_get(v___x_3052_, 0);
lean_inc(v_a_3053_);
lean_dec_ref_known(v___x_3052_, 1);
v___x_3054_ = lean_unbox_uint32(v_a_3053_);
lean_dec(v_a_3053_);
v___x_3055_ = lean_uint32_to_uint8(v___x_3054_);
v___x_3056_ = 2000;
v___x_3057_ = lean_io_exit(v___x_3055_, v___x_3056_);
if (lean_obj_tag(v___x_3057_) == 0)
{
lean_object* v_a_3058_; lean_object* v___x_3060_; uint8_t v_isShared_3061_; uint8_t v_isSharedCheck_3065_; 
v_a_3058_ = lean_ctor_get(v___x_3057_, 0);
v_isSharedCheck_3065_ = !lean_is_exclusive(v___x_3057_);
if (v_isSharedCheck_3065_ == 0)
{
v___x_3060_ = v___x_3057_;
v_isShared_3061_ = v_isSharedCheck_3065_;
goto v_resetjp_3059_;
}
else
{
lean_inc(v_a_3058_);
lean_dec(v___x_3057_);
v___x_3060_ = lean_box(0);
v_isShared_3061_ = v_isSharedCheck_3065_;
goto v_resetjp_3059_;
}
v_resetjp_3059_:
{
lean_object* v___x_3063_; 
if (v_isShared_3061_ == 0)
{
v___x_3063_ = v___x_3060_;
goto v_reusejp_3062_;
}
else
{
lean_object* v_reuseFailAlloc_3064_; 
v_reuseFailAlloc_3064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3064_, 0, v_a_3058_);
v___x_3063_ = v_reuseFailAlloc_3064_;
goto v_reusejp_3062_;
}
v_reusejp_3062_:
{
return v___x_3063_;
}
}
}
else
{
lean_object* v_a_3066_; lean_object* v___x_3068_; uint8_t v_isShared_3069_; uint8_t v_isSharedCheck_3078_; 
v_a_3066_ = lean_ctor_get(v___x_3057_, 0);
v_isSharedCheck_3078_ = !lean_is_exclusive(v___x_3057_);
if (v_isSharedCheck_3078_ == 0)
{
v___x_3068_ = v___x_3057_;
v_isShared_3069_ = v_isSharedCheck_3078_;
goto v_resetjp_3067_;
}
else
{
lean_inc(v_a_3066_);
lean_dec(v___x_3057_);
v___x_3068_ = lean_box(0);
v_isShared_3069_ = v_isSharedCheck_3078_;
goto v_resetjp_3067_;
}
v_resetjp_3067_:
{
lean_object* v___x_3070_; uint8_t v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; lean_object* v___x_3076_; 
v___x_3070_ = lean_io_error_to_string(v_a_3066_);
v___x_3071_ = 3;
v___x_3072_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3072_, 0, v___x_3070_);
lean_ctor_set_uint8(v___x_3072_, sizeof(void*)*1, v___x_3071_);
lean_inc_ref(v_a_2971_);
v___x_3073_ = lean_apply_2(v_a_2971_, v___x_3072_, lean_box(0));
v___x_3074_ = lean_box(0);
if (v_isShared_3069_ == 0)
{
lean_ctor_set(v___x_3068_, 0, v___x_3074_);
v___x_3076_ = v___x_3068_;
goto v_reusejp_3075_;
}
else
{
lean_object* v_reuseFailAlloc_3077_; 
v_reuseFailAlloc_3077_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3077_, 0, v___x_3074_);
v___x_3076_ = v_reuseFailAlloc_3077_;
goto v_reusejp_3075_;
}
v_reusejp_3075_:
{
return v___x_3076_;
}
}
}
}
else
{
lean_object* v_a_3079_; lean_object* v___x_3081_; uint8_t v_isShared_3082_; uint8_t v_isSharedCheck_3091_; 
v_a_3079_ = lean_ctor_get(v___x_3052_, 0);
v_isSharedCheck_3091_ = !lean_is_exclusive(v___x_3052_);
if (v_isSharedCheck_3091_ == 0)
{
v___x_3081_ = v___x_3052_;
v_isShared_3082_ = v_isSharedCheck_3091_;
goto v_resetjp_3080_;
}
else
{
lean_inc(v_a_3079_);
lean_dec(v___x_3052_);
v___x_3081_ = lean_box(0);
v_isShared_3082_ = v_isSharedCheck_3091_;
goto v_resetjp_3080_;
}
v_resetjp_3080_:
{
lean_object* v___x_3083_; uint8_t v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3089_; 
v___x_3083_ = lean_io_error_to_string(v_a_3079_);
v___x_3084_ = 3;
v___x_3085_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3085_, 0, v___x_3083_);
lean_ctor_set_uint8(v___x_3085_, sizeof(void*)*1, v___x_3084_);
lean_inc_ref(v_a_2971_);
v___x_3086_ = lean_apply_2(v_a_2971_, v___x_3085_, lean_box(0));
v___x_3087_ = lean_box(0);
if (v_isShared_3082_ == 0)
{
lean_ctor_set(v___x_3081_, 0, v___x_3087_);
v___x_3089_ = v___x_3081_;
goto v_reusejp_3088_;
}
else
{
lean_object* v_reuseFailAlloc_3090_; 
v_reuseFailAlloc_3090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3090_, 0, v___x_3087_);
v___x_3089_ = v_reuseFailAlloc_3090_;
goto v_reusejp_3088_;
}
v_reusejp_3088_:
{
return v___x_3089_;
}
}
}
}
else
{
lean_object* v_a_3092_; lean_object* v___x_3094_; uint8_t v_isShared_3095_; uint8_t v_isSharedCheck_3104_; 
v_a_3092_ = lean_ctor_get(v___x_3050_, 0);
v_isSharedCheck_3104_ = !lean_is_exclusive(v___x_3050_);
if (v_isSharedCheck_3104_ == 0)
{
v___x_3094_ = v___x_3050_;
v_isShared_3095_ = v_isSharedCheck_3104_;
goto v_resetjp_3093_;
}
else
{
lean_inc(v_a_3092_);
lean_dec(v___x_3050_);
v___x_3094_ = lean_box(0);
v_isShared_3095_ = v_isSharedCheck_3104_;
goto v_resetjp_3093_;
}
v_resetjp_3093_:
{
lean_object* v___x_3096_; uint8_t v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3102_; 
v___x_3096_ = lean_io_error_to_string(v_a_3092_);
v___x_3097_ = 3;
v___x_3098_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3098_, 0, v___x_3096_);
lean_ctor_set_uint8(v___x_3098_, sizeof(void*)*1, v___x_3097_);
lean_inc_ref(v_a_2971_);
v___x_3099_ = lean_apply_2(v_a_2971_, v___x_3098_, lean_box(0));
v___x_3100_ = lean_box(0);
if (v_isShared_3095_ == 0)
{
lean_ctor_set(v___x_3094_, 0, v___x_3100_);
v___x_3102_ = v___x_3094_;
goto v_reusejp_3101_;
}
else
{
lean_object* v_reuseFailAlloc_3103_; 
v_reuseFailAlloc_3103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3103_, 0, v___x_3100_);
v___x_3102_ = v_reuseFailAlloc_3103_;
goto v_reusejp_3101_;
}
v_reusejp_3101_:
{
return v___x_3102_;
}
}
}
}
else
{
lean_object* v___x_3105_; lean_object* v___x_3106_; uint8_t v___x_3107_; uint32_t v___x_3108_; lean_object* v___x_3109_; 
lean_dec_ref_known(v_lakeArgs_x3f_3012_, 1);
lean_dec_ref(v___y_3025_);
lean_dec_ref(v_lakeEnv_3011_);
v___x_3105_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10));
lean_inc_ref(v_a_2971_);
v___x_3106_ = lean_apply_2(v_a_2971_, v___x_3105_, lean_box(0));
v___x_3107_ = 4;
v___x_3108_ = 2000;
v___x_3109_ = lean_io_exit(v___x_3107_, v___x_3108_);
if (lean_obj_tag(v___x_3109_) == 0)
{
lean_object* v_a_3110_; lean_object* v___x_3112_; uint8_t v_isShared_3113_; uint8_t v_isSharedCheck_3117_; 
v_a_3110_ = lean_ctor_get(v___x_3109_, 0);
v_isSharedCheck_3117_ = !lean_is_exclusive(v___x_3109_);
if (v_isSharedCheck_3117_ == 0)
{
v___x_3112_ = v___x_3109_;
v_isShared_3113_ = v_isSharedCheck_3117_;
goto v_resetjp_3111_;
}
else
{
lean_inc(v_a_3110_);
lean_dec(v___x_3109_);
v___x_3112_ = lean_box(0);
v_isShared_3113_ = v_isSharedCheck_3117_;
goto v_resetjp_3111_;
}
v_resetjp_3111_:
{
lean_object* v___x_3115_; 
if (v_isShared_3113_ == 0)
{
v___x_3115_ = v___x_3112_;
goto v_reusejp_3114_;
}
else
{
lean_object* v_reuseFailAlloc_3116_; 
v_reuseFailAlloc_3116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3116_, 0, v_a_3110_);
v___x_3115_ = v_reuseFailAlloc_3116_;
goto v_reusejp_3114_;
}
v_reusejp_3114_:
{
return v___x_3115_;
}
}
}
else
{
lean_object* v_a_3118_; lean_object* v___x_3120_; uint8_t v_isShared_3121_; uint8_t v_isSharedCheck_3130_; 
v_a_3118_ = lean_ctor_get(v___x_3109_, 0);
v_isSharedCheck_3130_ = !lean_is_exclusive(v___x_3109_);
if (v_isSharedCheck_3130_ == 0)
{
v___x_3120_ = v___x_3109_;
v_isShared_3121_ = v_isSharedCheck_3130_;
goto v_resetjp_3119_;
}
else
{
lean_inc(v_a_3118_);
lean_dec(v___x_3109_);
v___x_3120_ = lean_box(0);
v_isShared_3121_ = v_isSharedCheck_3130_;
goto v_resetjp_3119_;
}
v_resetjp_3119_:
{
lean_object* v___x_3122_; uint8_t v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3128_; 
v___x_3122_ = lean_io_error_to_string(v_a_3118_);
v___x_3123_ = 3;
v___x_3124_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3124_, 0, v___x_3122_);
lean_ctor_set_uint8(v___x_3124_, sizeof(void*)*1, v___x_3123_);
lean_inc_ref(v_a_2971_);
v___x_3125_ = lean_apply_2(v_a_2971_, v___x_3124_, lean_box(0));
v___x_3126_ = lean_box(0);
if (v_isShared_3121_ == 0)
{
lean_ctor_set(v___x_3120_, 0, v___x_3126_);
v___x_3128_ = v___x_3120_;
goto v_reusejp_3127_;
}
else
{
lean_object* v_reuseFailAlloc_3129_; 
v_reuseFailAlloc_3129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3129_, 0, v___x_3126_);
v___x_3128_ = v_reuseFailAlloc_3129_;
goto v_reusejp_3127_;
}
v_reusejp_3127_:
{
return v___x_3128_;
}
}
}
}
}
else
{
lean_object* v___x_3131_; lean_object* v___x_3132_; uint8_t v___x_3133_; uint32_t v___x_3134_; lean_object* v___x_3135_; 
lean_dec_ref(v___y_3025_);
lean_dec(v_lakeArgs_x3f_3012_);
lean_dec_ref(v_lakeEnv_3011_);
v___x_3131_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12));
lean_inc_ref(v_a_2971_);
v___x_3132_ = lean_apply_2(v_a_2971_, v___x_3131_, lean_box(0));
v___x_3133_ = 4;
v___x_3134_ = 2000;
v___x_3135_ = lean_io_exit(v___x_3133_, v___x_3134_);
if (lean_obj_tag(v___x_3135_) == 0)
{
lean_object* v_a_3136_; lean_object* v___x_3138_; uint8_t v_isShared_3139_; uint8_t v_isSharedCheck_3143_; 
v_a_3136_ = lean_ctor_get(v___x_3135_, 0);
v_isSharedCheck_3143_ = !lean_is_exclusive(v___x_3135_);
if (v_isSharedCheck_3143_ == 0)
{
v___x_3138_ = v___x_3135_;
v_isShared_3139_ = v_isSharedCheck_3143_;
goto v_resetjp_3137_;
}
else
{
lean_inc(v_a_3136_);
lean_dec(v___x_3135_);
v___x_3138_ = lean_box(0);
v_isShared_3139_ = v_isSharedCheck_3143_;
goto v_resetjp_3137_;
}
v_resetjp_3137_:
{
lean_object* v___x_3141_; 
if (v_isShared_3139_ == 0)
{
v___x_3141_ = v___x_3138_;
goto v_reusejp_3140_;
}
else
{
lean_object* v_reuseFailAlloc_3142_; 
v_reuseFailAlloc_3142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3142_, 0, v_a_3136_);
v___x_3141_ = v_reuseFailAlloc_3142_;
goto v_reusejp_3140_;
}
v_reusejp_3140_:
{
return v___x_3141_;
}
}
}
else
{
lean_object* v_a_3144_; lean_object* v___x_3146_; uint8_t v_isShared_3147_; uint8_t v_isSharedCheck_3156_; 
v_a_3144_ = lean_ctor_get(v___x_3135_, 0);
v_isSharedCheck_3156_ = !lean_is_exclusive(v___x_3135_);
if (v_isSharedCheck_3156_ == 0)
{
v___x_3146_ = v___x_3135_;
v_isShared_3147_ = v_isSharedCheck_3156_;
goto v_resetjp_3145_;
}
else
{
lean_inc(v_a_3144_);
lean_dec(v___x_3135_);
v___x_3146_ = lean_box(0);
v_isShared_3147_ = v_isSharedCheck_3156_;
goto v_resetjp_3145_;
}
v_resetjp_3145_:
{
lean_object* v___x_3148_; uint8_t v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3154_; 
v___x_3148_ = lean_io_error_to_string(v_a_3144_);
v___x_3149_ = 3;
v___x_3150_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3150_, 0, v___x_3148_);
lean_ctor_set_uint8(v___x_3150_, sizeof(void*)*1, v___x_3149_);
lean_inc_ref(v_a_2971_);
v___x_3151_ = lean_apply_2(v_a_2971_, v___x_3150_, lean_box(0));
v___x_3152_ = lean_box(0);
if (v_isShared_3147_ == 0)
{
lean_ctor_set(v___x_3146_, 0, v___x_3152_);
v___x_3154_ = v___x_3146_;
goto v_reusejp_3153_;
}
else
{
lean_object* v_reuseFailAlloc_3155_; 
v_reuseFailAlloc_3155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3155_, 0, v___x_3152_);
v___x_3154_ = v_reuseFailAlloc_3155_;
goto v_reusejp_3153_;
}
v_reusejp_3153_:
{
return v___x_3154_;
}
}
}
}
}
else
{
lean_object* v_a_3157_; lean_object* v___x_3159_; uint8_t v_isShared_3160_; uint8_t v_isSharedCheck_3169_; 
lean_dec_ref(v___y_3025_);
lean_dec(v_lakeArgs_x3f_3012_);
lean_dec_ref(v_lakeEnv_3011_);
v_a_3157_ = lean_ctor_get(v___x_3032_, 0);
v_isSharedCheck_3169_ = !lean_is_exclusive(v___x_3032_);
if (v_isSharedCheck_3169_ == 0)
{
v___x_3159_ = v___x_3032_;
v_isShared_3160_ = v_isSharedCheck_3169_;
goto v_resetjp_3158_;
}
else
{
lean_inc(v_a_3157_);
lean_dec(v___x_3032_);
v___x_3159_ = lean_box(0);
v_isShared_3160_ = v_isSharedCheck_3169_;
goto v_resetjp_3158_;
}
v_resetjp_3158_:
{
lean_object* v___x_3161_; uint8_t v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3167_; 
v___x_3161_ = lean_io_error_to_string(v_a_3157_);
v___x_3162_ = 3;
v___x_3163_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3163_, 0, v___x_3161_);
lean_ctor_set_uint8(v___x_3163_, sizeof(void*)*1, v___x_3162_);
lean_inc_ref(v_a_2971_);
v___x_3164_ = lean_apply_2(v_a_2971_, v___x_3163_, lean_box(0));
v___x_3165_ = lean_box(0);
if (v_isShared_3160_ == 0)
{
lean_ctor_set(v___x_3159_, 0, v___x_3165_);
v___x_3167_ = v___x_3159_;
goto v_reusejp_3166_;
}
else
{
lean_object* v_reuseFailAlloc_3168_; 
v_reuseFailAlloc_3168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3168_, 0, v___x_3165_);
v___x_3167_ = v_reuseFailAlloc_3168_;
goto v_reusejp_3166_;
}
v_reusejp_3166_:
{
return v___x_3167_;
}
}
}
}
v___jp_3170_:
{
uint8_t v___x_3173_; lean_object* v___x_3174_; lean_object* v_toString_3175_; 
v___x_3173_ = 1;
v___x_3174_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13));
v_toString_3175_ = lean_ctor_get(v___y_3171_, 0);
lean_inc_ref(v_toString_3175_);
lean_dec_ref(v___y_3171_);
v___y_3022_ = v___y_3172_;
v___y_3023_ = v___x_3174_;
v___y_3024_ = v___x_3173_;
v___y_3025_ = v_toString_3175_;
goto v___jp_3021_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9___boxed(lean_object* v_a_3244_, lean_object* v_ws_3245_, lean_object* v_rootDeps_3246_, lean_object* v_a_3247_){
_start:
{
lean_object* v_res_3248_; 
v_res_3248_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_3244_, v_ws_3245_, v_rootDeps_3246_);
lean_dec_ref(v_rootDeps_3246_);
lean_dec_ref(v_a_3244_);
return v_res_3248_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(lean_object* v_msg_3249_){
_start:
{
lean_object* v___x_3250_; lean_object* v___x_3251_; 
v___x_3250_ = lean_box(1);
v___x_3251_ = lean_panic_fn_borrowed(v___x_3250_, v_msg_3249_);
return v___x_3251_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; 
v___x_3255_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__2));
v___x_3256_ = lean_unsigned_to_nat(35u);
v___x_3257_ = lean_unsigned_to_nat(182u);
v___x_3258_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__1));
v___x_3259_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3260_ = l_mkPanicMessageWithDecl(v___x_3259_, v___x_3258_, v___x_3257_, v___x_3256_, v___x_3255_);
return v___x_3260_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4(void){
_start:
{
lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; 
v___x_3261_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__2));
v___x_3262_ = lean_unsigned_to_nat(21u);
v___x_3263_ = lean_unsigned_to_nat(183u);
v___x_3264_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__1));
v___x_3265_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3266_ = l_mkPanicMessageWithDecl(v___x_3265_, v___x_3264_, v___x_3263_, v___x_3262_, v___x_3261_);
return v___x_3266_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7(void){
_start:
{
lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; 
v___x_3269_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__6));
v___x_3270_ = lean_unsigned_to_nat(35u);
v___x_3271_ = lean_unsigned_to_nat(276u);
v___x_3272_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__5));
v___x_3273_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3274_ = l_mkPanicMessageWithDecl(v___x_3273_, v___x_3272_, v___x_3271_, v___x_3270_, v___x_3269_);
return v___x_3274_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8(void){
_start:
{
lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; 
v___x_3275_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__6));
v___x_3276_ = lean_unsigned_to_nat(21u);
v___x_3277_ = lean_unsigned_to_nat(277u);
v___x_3278_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__5));
v___x_3279_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3280_ = l_mkPanicMessageWithDecl(v___x_3279_, v___x_3278_, v___x_3277_, v___x_3276_, v___x_3275_);
return v___x_3280_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(lean_object* v_k_3281_, lean_object* v_v_3282_, lean_object* v_t_3283_){
_start:
{
if (lean_obj_tag(v_t_3283_) == 0)
{
lean_object* v_size_3284_; lean_object* v_k_3285_; lean_object* v_v_3286_; lean_object* v_l_3287_; lean_object* v_r_3288_; lean_object* v___x_3290_; uint8_t v_isShared_3291_; uint8_t v_isSharedCheck_3644_; 
v_size_3284_ = lean_ctor_get(v_t_3283_, 0);
v_k_3285_ = lean_ctor_get(v_t_3283_, 1);
v_v_3286_ = lean_ctor_get(v_t_3283_, 2);
v_l_3287_ = lean_ctor_get(v_t_3283_, 3);
v_r_3288_ = lean_ctor_get(v_t_3283_, 4);
v_isSharedCheck_3644_ = !lean_is_exclusive(v_t_3283_);
if (v_isSharedCheck_3644_ == 0)
{
v___x_3290_ = v_t_3283_;
v_isShared_3291_ = v_isSharedCheck_3644_;
goto v_resetjp_3289_;
}
else
{
lean_inc(v_r_3288_);
lean_inc(v_l_3287_);
lean_inc(v_v_3286_);
lean_inc(v_k_3285_);
lean_inc(v_size_3284_);
lean_dec(v_t_3283_);
v___x_3290_ = lean_box(0);
v_isShared_3291_ = v_isSharedCheck_3644_;
goto v_resetjp_3289_;
}
v_resetjp_3289_:
{
uint8_t v___x_3292_; 
v___x_3292_ = lean_string_compare(v_k_3281_, v_k_3285_);
switch(v___x_3292_)
{
case 0:
{
lean_object* v___x_3293_; 
lean_dec(v_size_3284_);
v___x_3293_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_3281_, v_v_3282_, v_l_3287_);
if (lean_obj_tag(v_r_3288_) == 0)
{
if (lean_obj_tag(v___x_3293_) == 0)
{
lean_object* v_size_3294_; lean_object* v_size_3295_; lean_object* v_k_3296_; lean_object* v_v_3297_; lean_object* v_l_3298_; lean_object* v_r_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; uint8_t v___x_3302_; 
v_size_3294_ = lean_ctor_get(v_r_3288_, 0);
v_size_3295_ = lean_ctor_get(v___x_3293_, 0);
v_k_3296_ = lean_ctor_get(v___x_3293_, 1);
v_v_3297_ = lean_ctor_get(v___x_3293_, 2);
v_l_3298_ = lean_ctor_get(v___x_3293_, 3);
v_r_3299_ = lean_ctor_get(v___x_3293_, 4);
lean_inc(v_r_3299_);
v___x_3300_ = lean_unsigned_to_nat(3u);
v___x_3301_ = lean_nat_mul(v___x_3300_, v_size_3294_);
v___x_3302_ = lean_nat_dec_lt(v___x_3301_, v_size_3295_);
lean_dec(v___x_3301_);
if (v___x_3302_ == 0)
{
lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; lean_object* v___x_3307_; 
lean_dec(v_r_3299_);
v___x_3303_ = lean_unsigned_to_nat(1u);
v___x_3304_ = lean_nat_add(v___x_3303_, v_size_3295_);
v___x_3305_ = lean_nat_add(v___x_3304_, v_size_3294_);
lean_dec(v___x_3304_);
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 3, v___x_3293_);
lean_ctor_set(v___x_3290_, 0, v___x_3305_);
v___x_3307_ = v___x_3290_;
goto v_reusejp_3306_;
}
else
{
lean_object* v_reuseFailAlloc_3308_; 
v_reuseFailAlloc_3308_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3308_, 0, v___x_3305_);
lean_ctor_set(v_reuseFailAlloc_3308_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3308_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3308_, 3, v___x_3293_);
lean_ctor_set(v_reuseFailAlloc_3308_, 4, v_r_3288_);
v___x_3307_ = v_reuseFailAlloc_3308_;
goto v_reusejp_3306_;
}
v_reusejp_3306_:
{
return v___x_3307_;
}
}
else
{
lean_object* v___x_3310_; uint8_t v_isShared_3311_; uint8_t v_isSharedCheck_3380_; 
lean_inc(v_l_3298_);
lean_inc(v_v_3297_);
lean_inc(v_k_3296_);
lean_inc(v_size_3295_);
v_isSharedCheck_3380_ = !lean_is_exclusive(v___x_3293_);
if (v_isSharedCheck_3380_ == 0)
{
lean_object* v_unused_3381_; lean_object* v_unused_3382_; lean_object* v_unused_3383_; lean_object* v_unused_3384_; lean_object* v_unused_3385_; 
v_unused_3381_ = lean_ctor_get(v___x_3293_, 4);
lean_dec(v_unused_3381_);
v_unused_3382_ = lean_ctor_get(v___x_3293_, 3);
lean_dec(v_unused_3382_);
v_unused_3383_ = lean_ctor_get(v___x_3293_, 2);
lean_dec(v_unused_3383_);
v_unused_3384_ = lean_ctor_get(v___x_3293_, 1);
lean_dec(v_unused_3384_);
v_unused_3385_ = lean_ctor_get(v___x_3293_, 0);
lean_dec(v_unused_3385_);
v___x_3310_ = v___x_3293_;
v_isShared_3311_ = v_isSharedCheck_3380_;
goto v_resetjp_3309_;
}
else
{
lean_dec(v___x_3293_);
v___x_3310_ = lean_box(0);
v_isShared_3311_ = v_isSharedCheck_3380_;
goto v_resetjp_3309_;
}
v_resetjp_3309_:
{
if (lean_obj_tag(v_l_3298_) == 0)
{
if (lean_obj_tag(v_r_3299_) == 0)
{
lean_object* v_size_3312_; lean_object* v_size_3313_; lean_object* v_k_3314_; lean_object* v_v_3315_; lean_object* v_l_3316_; lean_object* v_r_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; uint8_t v___x_3320_; 
v_size_3312_ = lean_ctor_get(v_l_3298_, 0);
v_size_3313_ = lean_ctor_get(v_r_3299_, 0);
v_k_3314_ = lean_ctor_get(v_r_3299_, 1);
v_v_3315_ = lean_ctor_get(v_r_3299_, 2);
v_l_3316_ = lean_ctor_get(v_r_3299_, 3);
v_r_3317_ = lean_ctor_get(v_r_3299_, 4);
v___x_3318_ = lean_unsigned_to_nat(2u);
v___x_3319_ = lean_nat_mul(v___x_3318_, v_size_3312_);
v___x_3320_ = lean_nat_dec_lt(v_size_3313_, v___x_3319_);
lean_dec(v___x_3319_);
if (v___x_3320_ == 0)
{
lean_object* v___x_3322_; uint8_t v_isShared_3323_; uint8_t v_isSharedCheck_3350_; 
lean_inc(v_r_3317_);
lean_inc(v_l_3316_);
lean_inc(v_v_3315_);
lean_inc(v_k_3314_);
v_isSharedCheck_3350_ = !lean_is_exclusive(v_r_3299_);
if (v_isSharedCheck_3350_ == 0)
{
lean_object* v_unused_3351_; lean_object* v_unused_3352_; lean_object* v_unused_3353_; lean_object* v_unused_3354_; lean_object* v_unused_3355_; 
v_unused_3351_ = lean_ctor_get(v_r_3299_, 4);
lean_dec(v_unused_3351_);
v_unused_3352_ = lean_ctor_get(v_r_3299_, 3);
lean_dec(v_unused_3352_);
v_unused_3353_ = lean_ctor_get(v_r_3299_, 2);
lean_dec(v_unused_3353_);
v_unused_3354_ = lean_ctor_get(v_r_3299_, 1);
lean_dec(v_unused_3354_);
v_unused_3355_ = lean_ctor_get(v_r_3299_, 0);
lean_dec(v_unused_3355_);
v___x_3322_ = v_r_3299_;
v_isShared_3323_ = v_isSharedCheck_3350_;
goto v_resetjp_3321_;
}
else
{
lean_dec(v_r_3299_);
v___x_3322_ = lean_box(0);
v_isShared_3323_ = v_isSharedCheck_3350_;
goto v_resetjp_3321_;
}
v_resetjp_3321_:
{
lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___y_3328_; lean_object* v___y_3329_; lean_object* v___y_3330_; lean_object* v___x_3338_; lean_object* v___y_3340_; 
v___x_3324_ = lean_unsigned_to_nat(1u);
v___x_3325_ = lean_nat_add(v___x_3324_, v_size_3295_);
lean_dec(v_size_3295_);
v___x_3326_ = lean_nat_add(v___x_3325_, v_size_3294_);
lean_dec(v___x_3325_);
v___x_3338_ = lean_nat_add(v___x_3324_, v_size_3312_);
if (lean_obj_tag(v_l_3316_) == 0)
{
lean_object* v_size_3348_; 
v_size_3348_ = lean_ctor_get(v_l_3316_, 0);
lean_inc(v_size_3348_);
v___y_3340_ = v_size_3348_;
goto v___jp_3339_;
}
else
{
lean_object* v___x_3349_; 
v___x_3349_ = lean_unsigned_to_nat(0u);
v___y_3340_ = v___x_3349_;
goto v___jp_3339_;
}
v___jp_3327_:
{
lean_object* v___x_3331_; lean_object* v___x_3333_; 
v___x_3331_ = lean_nat_add(v___y_3329_, v___y_3330_);
lean_dec(v___y_3330_);
lean_dec(v___y_3329_);
if (v_isShared_3323_ == 0)
{
lean_ctor_set(v___x_3322_, 4, v_r_3288_);
lean_ctor_set(v___x_3322_, 3, v_r_3317_);
lean_ctor_set(v___x_3322_, 2, v_v_3286_);
lean_ctor_set(v___x_3322_, 1, v_k_3285_);
lean_ctor_set(v___x_3322_, 0, v___x_3331_);
v___x_3333_ = v___x_3322_;
goto v_reusejp_3332_;
}
else
{
lean_object* v_reuseFailAlloc_3337_; 
v_reuseFailAlloc_3337_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3337_, 0, v___x_3331_);
lean_ctor_set(v_reuseFailAlloc_3337_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3337_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3337_, 3, v_r_3317_);
lean_ctor_set(v_reuseFailAlloc_3337_, 4, v_r_3288_);
v___x_3333_ = v_reuseFailAlloc_3337_;
goto v_reusejp_3332_;
}
v_reusejp_3332_:
{
lean_object* v___x_3335_; 
if (v_isShared_3311_ == 0)
{
lean_ctor_set(v___x_3310_, 4, v___x_3333_);
lean_ctor_set(v___x_3310_, 3, v___y_3328_);
lean_ctor_set(v___x_3310_, 2, v_v_3315_);
lean_ctor_set(v___x_3310_, 1, v_k_3314_);
lean_ctor_set(v___x_3310_, 0, v___x_3326_);
v___x_3335_ = v___x_3310_;
goto v_reusejp_3334_;
}
else
{
lean_object* v_reuseFailAlloc_3336_; 
v_reuseFailAlloc_3336_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3336_, 0, v___x_3326_);
lean_ctor_set(v_reuseFailAlloc_3336_, 1, v_k_3314_);
lean_ctor_set(v_reuseFailAlloc_3336_, 2, v_v_3315_);
lean_ctor_set(v_reuseFailAlloc_3336_, 3, v___y_3328_);
lean_ctor_set(v_reuseFailAlloc_3336_, 4, v___x_3333_);
v___x_3335_ = v_reuseFailAlloc_3336_;
goto v_reusejp_3334_;
}
v_reusejp_3334_:
{
return v___x_3335_;
}
}
}
v___jp_3339_:
{
lean_object* v___x_3341_; lean_object* v___x_3343_; 
v___x_3341_ = lean_nat_add(v___x_3338_, v___y_3340_);
lean_dec(v___y_3340_);
lean_dec(v___x_3338_);
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 4, v_l_3316_);
lean_ctor_set(v___x_3290_, 3, v_l_3298_);
lean_ctor_set(v___x_3290_, 2, v_v_3297_);
lean_ctor_set(v___x_3290_, 1, v_k_3296_);
lean_ctor_set(v___x_3290_, 0, v___x_3341_);
v___x_3343_ = v___x_3290_;
goto v_reusejp_3342_;
}
else
{
lean_object* v_reuseFailAlloc_3347_; 
v_reuseFailAlloc_3347_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3347_, 0, v___x_3341_);
lean_ctor_set(v_reuseFailAlloc_3347_, 1, v_k_3296_);
lean_ctor_set(v_reuseFailAlloc_3347_, 2, v_v_3297_);
lean_ctor_set(v_reuseFailAlloc_3347_, 3, v_l_3298_);
lean_ctor_set(v_reuseFailAlloc_3347_, 4, v_l_3316_);
v___x_3343_ = v_reuseFailAlloc_3347_;
goto v_reusejp_3342_;
}
v_reusejp_3342_:
{
lean_object* v___x_3344_; 
v___x_3344_ = lean_nat_add(v___x_3324_, v_size_3294_);
if (lean_obj_tag(v_r_3317_) == 0)
{
lean_object* v_size_3345_; 
v_size_3345_ = lean_ctor_get(v_r_3317_, 0);
lean_inc(v_size_3345_);
v___y_3328_ = v___x_3343_;
v___y_3329_ = v___x_3344_;
v___y_3330_ = v_size_3345_;
goto v___jp_3327_;
}
else
{
lean_object* v___x_3346_; 
v___x_3346_ = lean_unsigned_to_nat(0u);
v___y_3328_ = v___x_3343_;
v___y_3329_ = v___x_3344_;
v___y_3330_ = v___x_3346_;
goto v___jp_3327_;
}
}
}
}
}
else
{
lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3362_; 
lean_del_object(v___x_3290_);
v___x_3356_ = lean_unsigned_to_nat(1u);
v___x_3357_ = lean_nat_add(v___x_3356_, v_size_3295_);
lean_dec(v_size_3295_);
v___x_3358_ = lean_nat_add(v___x_3357_, v_size_3294_);
lean_dec(v___x_3357_);
v___x_3359_ = lean_nat_add(v___x_3356_, v_size_3294_);
v___x_3360_ = lean_nat_add(v___x_3359_, v_size_3313_);
lean_dec(v___x_3359_);
lean_inc_ref(v_r_3288_);
if (v_isShared_3311_ == 0)
{
lean_ctor_set(v___x_3310_, 4, v_r_3288_);
lean_ctor_set(v___x_3310_, 3, v_r_3299_);
lean_ctor_set(v___x_3310_, 2, v_v_3286_);
lean_ctor_set(v___x_3310_, 1, v_k_3285_);
lean_ctor_set(v___x_3310_, 0, v___x_3360_);
v___x_3362_ = v___x_3310_;
goto v_reusejp_3361_;
}
else
{
lean_object* v_reuseFailAlloc_3375_; 
v_reuseFailAlloc_3375_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3375_, 0, v___x_3360_);
lean_ctor_set(v_reuseFailAlloc_3375_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3375_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3375_, 3, v_r_3299_);
lean_ctor_set(v_reuseFailAlloc_3375_, 4, v_r_3288_);
v___x_3362_ = v_reuseFailAlloc_3375_;
goto v_reusejp_3361_;
}
v_reusejp_3361_:
{
lean_object* v___x_3364_; uint8_t v_isShared_3365_; uint8_t v_isSharedCheck_3369_; 
v_isSharedCheck_3369_ = !lean_is_exclusive(v_r_3288_);
if (v_isSharedCheck_3369_ == 0)
{
lean_object* v_unused_3370_; lean_object* v_unused_3371_; lean_object* v_unused_3372_; lean_object* v_unused_3373_; lean_object* v_unused_3374_; 
v_unused_3370_ = lean_ctor_get(v_r_3288_, 4);
lean_dec(v_unused_3370_);
v_unused_3371_ = lean_ctor_get(v_r_3288_, 3);
lean_dec(v_unused_3371_);
v_unused_3372_ = lean_ctor_get(v_r_3288_, 2);
lean_dec(v_unused_3372_);
v_unused_3373_ = lean_ctor_get(v_r_3288_, 1);
lean_dec(v_unused_3373_);
v_unused_3374_ = lean_ctor_get(v_r_3288_, 0);
lean_dec(v_unused_3374_);
v___x_3364_ = v_r_3288_;
v_isShared_3365_ = v_isSharedCheck_3369_;
goto v_resetjp_3363_;
}
else
{
lean_dec(v_r_3288_);
v___x_3364_ = lean_box(0);
v_isShared_3365_ = v_isSharedCheck_3369_;
goto v_resetjp_3363_;
}
v_resetjp_3363_:
{
lean_object* v___x_3367_; 
if (v_isShared_3365_ == 0)
{
lean_ctor_set(v___x_3364_, 4, v___x_3362_);
lean_ctor_set(v___x_3364_, 3, v_l_3298_);
lean_ctor_set(v___x_3364_, 2, v_v_3297_);
lean_ctor_set(v___x_3364_, 1, v_k_3296_);
lean_ctor_set(v___x_3364_, 0, v___x_3358_);
v___x_3367_ = v___x_3364_;
goto v_reusejp_3366_;
}
else
{
lean_object* v_reuseFailAlloc_3368_; 
v_reuseFailAlloc_3368_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3368_, 0, v___x_3358_);
lean_ctor_set(v_reuseFailAlloc_3368_, 1, v_k_3296_);
lean_ctor_set(v_reuseFailAlloc_3368_, 2, v_v_3297_);
lean_ctor_set(v_reuseFailAlloc_3368_, 3, v_l_3298_);
lean_ctor_set(v_reuseFailAlloc_3368_, 4, v___x_3362_);
v___x_3367_ = v_reuseFailAlloc_3368_;
goto v_reusejp_3366_;
}
v_reusejp_3366_:
{
return v___x_3367_;
}
}
}
}
}
else
{
lean_object* v___x_3376_; lean_object* v___x_3377_; 
lean_dec_ref_known(v_l_3298_, 5);
lean_del_object(v___x_3310_);
lean_dec(v_v_3297_);
lean_dec(v_k_3296_);
lean_dec(v_size_3295_);
lean_dec_ref_known(v_r_3288_, 5);
lean_del_object(v___x_3290_);
lean_dec(v_v_3286_);
lean_dec(v_k_3285_);
v___x_3376_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3);
v___x_3377_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3376_);
return v___x_3377_;
}
}
else
{
lean_object* v___x_3378_; lean_object* v___x_3379_; 
lean_del_object(v___x_3310_);
lean_dec(v_r_3299_);
lean_dec(v_v_3297_);
lean_dec(v_k_3296_);
lean_dec(v_size_3295_);
lean_dec_ref_known(v_r_3288_, 5);
lean_del_object(v___x_3290_);
lean_dec(v_v_3286_);
lean_dec(v_k_3285_);
v___x_3378_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4);
v___x_3379_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3378_);
return v___x_3379_;
}
}
}
}
else
{
lean_object* v_size_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3390_; 
v_size_3386_ = lean_ctor_get(v_r_3288_, 0);
v___x_3387_ = lean_unsigned_to_nat(1u);
v___x_3388_ = lean_nat_add(v___x_3387_, v_size_3386_);
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 3, v___x_3293_);
lean_ctor_set(v___x_3290_, 0, v___x_3388_);
v___x_3390_ = v___x_3290_;
goto v_reusejp_3389_;
}
else
{
lean_object* v_reuseFailAlloc_3391_; 
v_reuseFailAlloc_3391_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3391_, 0, v___x_3388_);
lean_ctor_set(v_reuseFailAlloc_3391_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3391_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3391_, 3, v___x_3293_);
lean_ctor_set(v_reuseFailAlloc_3391_, 4, v_r_3288_);
v___x_3390_ = v_reuseFailAlloc_3391_;
goto v_reusejp_3389_;
}
v_reusejp_3389_:
{
return v___x_3390_;
}
}
}
else
{
if (lean_obj_tag(v___x_3293_) == 0)
{
lean_object* v_l_3392_; 
v_l_3392_ = lean_ctor_get(v___x_3293_, 3);
if (lean_obj_tag(v_l_3392_) == 0)
{
lean_object* v_r_3393_; 
lean_inc_ref(v_l_3392_);
v_r_3393_ = lean_ctor_get(v___x_3293_, 4);
lean_inc(v_r_3393_);
if (lean_obj_tag(v_r_3393_) == 0)
{
lean_object* v_size_3394_; lean_object* v_k_3395_; lean_object* v_v_3396_; lean_object* v___x_3398_; uint8_t v_isShared_3399_; uint8_t v_isSharedCheck_3410_; 
v_size_3394_ = lean_ctor_get(v___x_3293_, 0);
v_k_3395_ = lean_ctor_get(v___x_3293_, 1);
v_v_3396_ = lean_ctor_get(v___x_3293_, 2);
v_isSharedCheck_3410_ = !lean_is_exclusive(v___x_3293_);
if (v_isSharedCheck_3410_ == 0)
{
lean_object* v_unused_3411_; lean_object* v_unused_3412_; 
v_unused_3411_ = lean_ctor_get(v___x_3293_, 4);
lean_dec(v_unused_3411_);
v_unused_3412_ = lean_ctor_get(v___x_3293_, 3);
lean_dec(v_unused_3412_);
v___x_3398_ = v___x_3293_;
v_isShared_3399_ = v_isSharedCheck_3410_;
goto v_resetjp_3397_;
}
else
{
lean_inc(v_v_3396_);
lean_inc(v_k_3395_);
lean_inc(v_size_3394_);
lean_dec(v___x_3293_);
v___x_3398_ = lean_box(0);
v_isShared_3399_ = v_isSharedCheck_3410_;
goto v_resetjp_3397_;
}
v_resetjp_3397_:
{
lean_object* v_size_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3405_; 
v_size_3400_ = lean_ctor_get(v_r_3393_, 0);
v___x_3401_ = lean_unsigned_to_nat(1u);
v___x_3402_ = lean_nat_add(v___x_3401_, v_size_3394_);
lean_dec(v_size_3394_);
v___x_3403_ = lean_nat_add(v___x_3401_, v_size_3400_);
if (v_isShared_3399_ == 0)
{
lean_ctor_set(v___x_3398_, 4, v_r_3288_);
lean_ctor_set(v___x_3398_, 3, v_r_3393_);
lean_ctor_set(v___x_3398_, 2, v_v_3286_);
lean_ctor_set(v___x_3398_, 1, v_k_3285_);
lean_ctor_set(v___x_3398_, 0, v___x_3403_);
v___x_3405_ = v___x_3398_;
goto v_reusejp_3404_;
}
else
{
lean_object* v_reuseFailAlloc_3409_; 
v_reuseFailAlloc_3409_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3409_, 0, v___x_3403_);
lean_ctor_set(v_reuseFailAlloc_3409_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3409_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3409_, 3, v_r_3393_);
lean_ctor_set(v_reuseFailAlloc_3409_, 4, v_r_3288_);
v___x_3405_ = v_reuseFailAlloc_3409_;
goto v_reusejp_3404_;
}
v_reusejp_3404_:
{
lean_object* v___x_3407_; 
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 4, v___x_3405_);
lean_ctor_set(v___x_3290_, 3, v_l_3392_);
lean_ctor_set(v___x_3290_, 2, v_v_3396_);
lean_ctor_set(v___x_3290_, 1, v_k_3395_);
lean_ctor_set(v___x_3290_, 0, v___x_3402_);
v___x_3407_ = v___x_3290_;
goto v_reusejp_3406_;
}
else
{
lean_object* v_reuseFailAlloc_3408_; 
v_reuseFailAlloc_3408_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3408_, 0, v___x_3402_);
lean_ctor_set(v_reuseFailAlloc_3408_, 1, v_k_3395_);
lean_ctor_set(v_reuseFailAlloc_3408_, 2, v_v_3396_);
lean_ctor_set(v_reuseFailAlloc_3408_, 3, v_l_3392_);
lean_ctor_set(v_reuseFailAlloc_3408_, 4, v___x_3405_);
v___x_3407_ = v_reuseFailAlloc_3408_;
goto v_reusejp_3406_;
}
v_reusejp_3406_:
{
return v___x_3407_;
}
}
}
}
else
{
lean_object* v_k_3413_; lean_object* v_v_3414_; lean_object* v___x_3416_; uint8_t v_isShared_3417_; uint8_t v_isSharedCheck_3426_; 
v_k_3413_ = lean_ctor_get(v___x_3293_, 1);
v_v_3414_ = lean_ctor_get(v___x_3293_, 2);
v_isSharedCheck_3426_ = !lean_is_exclusive(v___x_3293_);
if (v_isSharedCheck_3426_ == 0)
{
lean_object* v_unused_3427_; lean_object* v_unused_3428_; lean_object* v_unused_3429_; 
v_unused_3427_ = lean_ctor_get(v___x_3293_, 4);
lean_dec(v_unused_3427_);
v_unused_3428_ = lean_ctor_get(v___x_3293_, 3);
lean_dec(v_unused_3428_);
v_unused_3429_ = lean_ctor_get(v___x_3293_, 0);
lean_dec(v_unused_3429_);
v___x_3416_ = v___x_3293_;
v_isShared_3417_ = v_isSharedCheck_3426_;
goto v_resetjp_3415_;
}
else
{
lean_inc(v_v_3414_);
lean_inc(v_k_3413_);
lean_dec(v___x_3293_);
v___x_3416_ = lean_box(0);
v_isShared_3417_ = v_isSharedCheck_3426_;
goto v_resetjp_3415_;
}
v_resetjp_3415_:
{
lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3421_; 
v___x_3418_ = lean_unsigned_to_nat(3u);
v___x_3419_ = lean_unsigned_to_nat(1u);
if (v_isShared_3417_ == 0)
{
lean_ctor_set(v___x_3416_, 3, v_r_3393_);
lean_ctor_set(v___x_3416_, 2, v_v_3286_);
lean_ctor_set(v___x_3416_, 1, v_k_3285_);
lean_ctor_set(v___x_3416_, 0, v___x_3419_);
v___x_3421_ = v___x_3416_;
goto v_reusejp_3420_;
}
else
{
lean_object* v_reuseFailAlloc_3425_; 
v_reuseFailAlloc_3425_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3425_, 0, v___x_3419_);
lean_ctor_set(v_reuseFailAlloc_3425_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3425_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3425_, 3, v_r_3393_);
lean_ctor_set(v_reuseFailAlloc_3425_, 4, v_r_3393_);
v___x_3421_ = v_reuseFailAlloc_3425_;
goto v_reusejp_3420_;
}
v_reusejp_3420_:
{
lean_object* v___x_3423_; 
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 4, v___x_3421_);
lean_ctor_set(v___x_3290_, 3, v_l_3392_);
lean_ctor_set(v___x_3290_, 2, v_v_3414_);
lean_ctor_set(v___x_3290_, 1, v_k_3413_);
lean_ctor_set(v___x_3290_, 0, v___x_3418_);
v___x_3423_ = v___x_3290_;
goto v_reusejp_3422_;
}
else
{
lean_object* v_reuseFailAlloc_3424_; 
v_reuseFailAlloc_3424_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3424_, 0, v___x_3418_);
lean_ctor_set(v_reuseFailAlloc_3424_, 1, v_k_3413_);
lean_ctor_set(v_reuseFailAlloc_3424_, 2, v_v_3414_);
lean_ctor_set(v_reuseFailAlloc_3424_, 3, v_l_3392_);
lean_ctor_set(v_reuseFailAlloc_3424_, 4, v___x_3421_);
v___x_3423_ = v_reuseFailAlloc_3424_;
goto v_reusejp_3422_;
}
v_reusejp_3422_:
{
return v___x_3423_;
}
}
}
}
}
else
{
lean_object* v_r_3430_; 
v_r_3430_ = lean_ctor_get(v___x_3293_, 4);
lean_inc(v_r_3430_);
if (lean_obj_tag(v_r_3430_) == 0)
{
lean_object* v_k_3431_; lean_object* v_v_3432_; lean_object* v___x_3434_; uint8_t v_isShared_3435_; uint8_t v_isSharedCheck_3456_; 
lean_inc(v_l_3392_);
v_k_3431_ = lean_ctor_get(v___x_3293_, 1);
v_v_3432_ = lean_ctor_get(v___x_3293_, 2);
v_isSharedCheck_3456_ = !lean_is_exclusive(v___x_3293_);
if (v_isSharedCheck_3456_ == 0)
{
lean_object* v_unused_3457_; lean_object* v_unused_3458_; lean_object* v_unused_3459_; 
v_unused_3457_ = lean_ctor_get(v___x_3293_, 4);
lean_dec(v_unused_3457_);
v_unused_3458_ = lean_ctor_get(v___x_3293_, 3);
lean_dec(v_unused_3458_);
v_unused_3459_ = lean_ctor_get(v___x_3293_, 0);
lean_dec(v_unused_3459_);
v___x_3434_ = v___x_3293_;
v_isShared_3435_ = v_isSharedCheck_3456_;
goto v_resetjp_3433_;
}
else
{
lean_inc(v_v_3432_);
lean_inc(v_k_3431_);
lean_dec(v___x_3293_);
v___x_3434_ = lean_box(0);
v_isShared_3435_ = v_isSharedCheck_3456_;
goto v_resetjp_3433_;
}
v_resetjp_3433_:
{
lean_object* v_k_3436_; lean_object* v_v_3437_; lean_object* v___x_3439_; uint8_t v_isShared_3440_; uint8_t v_isSharedCheck_3452_; 
v_k_3436_ = lean_ctor_get(v_r_3430_, 1);
v_v_3437_ = lean_ctor_get(v_r_3430_, 2);
v_isSharedCheck_3452_ = !lean_is_exclusive(v_r_3430_);
if (v_isSharedCheck_3452_ == 0)
{
lean_object* v_unused_3453_; lean_object* v_unused_3454_; lean_object* v_unused_3455_; 
v_unused_3453_ = lean_ctor_get(v_r_3430_, 4);
lean_dec(v_unused_3453_);
v_unused_3454_ = lean_ctor_get(v_r_3430_, 3);
lean_dec(v_unused_3454_);
v_unused_3455_ = lean_ctor_get(v_r_3430_, 0);
lean_dec(v_unused_3455_);
v___x_3439_ = v_r_3430_;
v_isShared_3440_ = v_isSharedCheck_3452_;
goto v_resetjp_3438_;
}
else
{
lean_inc(v_v_3437_);
lean_inc(v_k_3436_);
lean_dec(v_r_3430_);
v___x_3439_ = lean_box(0);
v_isShared_3440_ = v_isSharedCheck_3452_;
goto v_resetjp_3438_;
}
v_resetjp_3438_:
{
lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3444_; 
v___x_3441_ = lean_unsigned_to_nat(3u);
v___x_3442_ = lean_unsigned_to_nat(1u);
if (v_isShared_3440_ == 0)
{
lean_ctor_set(v___x_3439_, 4, v_l_3392_);
lean_ctor_set(v___x_3439_, 3, v_l_3392_);
lean_ctor_set(v___x_3439_, 2, v_v_3432_);
lean_ctor_set(v___x_3439_, 1, v_k_3431_);
lean_ctor_set(v___x_3439_, 0, v___x_3442_);
v___x_3444_ = v___x_3439_;
goto v_reusejp_3443_;
}
else
{
lean_object* v_reuseFailAlloc_3451_; 
v_reuseFailAlloc_3451_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3451_, 0, v___x_3442_);
lean_ctor_set(v_reuseFailAlloc_3451_, 1, v_k_3431_);
lean_ctor_set(v_reuseFailAlloc_3451_, 2, v_v_3432_);
lean_ctor_set(v_reuseFailAlloc_3451_, 3, v_l_3392_);
lean_ctor_set(v_reuseFailAlloc_3451_, 4, v_l_3392_);
v___x_3444_ = v_reuseFailAlloc_3451_;
goto v_reusejp_3443_;
}
v_reusejp_3443_:
{
lean_object* v___x_3446_; 
if (v_isShared_3435_ == 0)
{
lean_ctor_set(v___x_3434_, 4, v_l_3392_);
lean_ctor_set(v___x_3434_, 2, v_v_3286_);
lean_ctor_set(v___x_3434_, 1, v_k_3285_);
lean_ctor_set(v___x_3434_, 0, v___x_3442_);
v___x_3446_ = v___x_3434_;
goto v_reusejp_3445_;
}
else
{
lean_object* v_reuseFailAlloc_3450_; 
v_reuseFailAlloc_3450_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3450_, 0, v___x_3442_);
lean_ctor_set(v_reuseFailAlloc_3450_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3450_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3450_, 3, v_l_3392_);
lean_ctor_set(v_reuseFailAlloc_3450_, 4, v_l_3392_);
v___x_3446_ = v_reuseFailAlloc_3450_;
goto v_reusejp_3445_;
}
v_reusejp_3445_:
{
lean_object* v___x_3448_; 
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 4, v___x_3446_);
lean_ctor_set(v___x_3290_, 3, v___x_3444_);
lean_ctor_set(v___x_3290_, 2, v_v_3437_);
lean_ctor_set(v___x_3290_, 1, v_k_3436_);
lean_ctor_set(v___x_3290_, 0, v___x_3441_);
v___x_3448_ = v___x_3290_;
goto v_reusejp_3447_;
}
else
{
lean_object* v_reuseFailAlloc_3449_; 
v_reuseFailAlloc_3449_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3449_, 0, v___x_3441_);
lean_ctor_set(v_reuseFailAlloc_3449_, 1, v_k_3436_);
lean_ctor_set(v_reuseFailAlloc_3449_, 2, v_v_3437_);
lean_ctor_set(v_reuseFailAlloc_3449_, 3, v___x_3444_);
lean_ctor_set(v_reuseFailAlloc_3449_, 4, v___x_3446_);
v___x_3448_ = v_reuseFailAlloc_3449_;
goto v_reusejp_3447_;
}
v_reusejp_3447_:
{
return v___x_3448_;
}
}
}
}
}
}
else
{
lean_object* v___x_3460_; lean_object* v___x_3462_; 
v___x_3460_ = lean_unsigned_to_nat(2u);
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 4, v_r_3430_);
lean_ctor_set(v___x_3290_, 3, v___x_3293_);
lean_ctor_set(v___x_3290_, 0, v___x_3460_);
v___x_3462_ = v___x_3290_;
goto v_reusejp_3461_;
}
else
{
lean_object* v_reuseFailAlloc_3463_; 
v_reuseFailAlloc_3463_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3463_, 0, v___x_3460_);
lean_ctor_set(v_reuseFailAlloc_3463_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3463_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3463_, 3, v___x_3293_);
lean_ctor_set(v_reuseFailAlloc_3463_, 4, v_r_3430_);
v___x_3462_ = v_reuseFailAlloc_3463_;
goto v_reusejp_3461_;
}
v_reusejp_3461_:
{
return v___x_3462_;
}
}
}
}
else
{
lean_object* v___x_3464_; lean_object* v___x_3466_; 
v___x_3464_ = lean_unsigned_to_nat(1u);
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 4, v___x_3293_);
lean_ctor_set(v___x_3290_, 3, v___x_3293_);
lean_ctor_set(v___x_3290_, 0, v___x_3464_);
v___x_3466_ = v___x_3290_;
goto v_reusejp_3465_;
}
else
{
lean_object* v_reuseFailAlloc_3467_; 
v_reuseFailAlloc_3467_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3467_, 0, v___x_3464_);
lean_ctor_set(v_reuseFailAlloc_3467_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3467_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3467_, 3, v___x_3293_);
lean_ctor_set(v_reuseFailAlloc_3467_, 4, v___x_3293_);
v___x_3466_ = v_reuseFailAlloc_3467_;
goto v_reusejp_3465_;
}
v_reusejp_3465_:
{
return v___x_3466_;
}
}
}
}
case 1:
{
lean_object* v___x_3469_; 
lean_dec(v_v_3286_);
lean_dec(v_k_3285_);
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 2, v_v_3282_);
lean_ctor_set(v___x_3290_, 1, v_k_3281_);
v___x_3469_ = v___x_3290_;
goto v_reusejp_3468_;
}
else
{
lean_object* v_reuseFailAlloc_3470_; 
v_reuseFailAlloc_3470_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3470_, 0, v_size_3284_);
lean_ctor_set(v_reuseFailAlloc_3470_, 1, v_k_3281_);
lean_ctor_set(v_reuseFailAlloc_3470_, 2, v_v_3282_);
lean_ctor_set(v_reuseFailAlloc_3470_, 3, v_l_3287_);
lean_ctor_set(v_reuseFailAlloc_3470_, 4, v_r_3288_);
v___x_3469_ = v_reuseFailAlloc_3470_;
goto v_reusejp_3468_;
}
v_reusejp_3468_:
{
return v___x_3469_;
}
}
default: 
{
lean_object* v___x_3471_; 
lean_dec(v_size_3284_);
v___x_3471_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_3281_, v_v_3282_, v_r_3288_);
if (lean_obj_tag(v_l_3287_) == 0)
{
if (lean_obj_tag(v___x_3471_) == 0)
{
lean_object* v_size_3472_; lean_object* v_size_3473_; lean_object* v_k_3474_; lean_object* v_v_3475_; lean_object* v_l_3476_; lean_object* v_r_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; uint8_t v___x_3480_; 
v_size_3472_ = lean_ctor_get(v_l_3287_, 0);
v_size_3473_ = lean_ctor_get(v___x_3471_, 0);
v_k_3474_ = lean_ctor_get(v___x_3471_, 1);
v_v_3475_ = lean_ctor_get(v___x_3471_, 2);
v_l_3476_ = lean_ctor_get(v___x_3471_, 3);
lean_inc(v_l_3476_);
v_r_3477_ = lean_ctor_get(v___x_3471_, 4);
v___x_3478_ = lean_unsigned_to_nat(3u);
v___x_3479_ = lean_nat_mul(v___x_3478_, v_size_3472_);
v___x_3480_ = lean_nat_dec_lt(v___x_3479_, v_size_3473_);
lean_dec(v___x_3479_);
if (v___x_3480_ == 0)
{
lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; lean_object* v___x_3485_; 
lean_dec(v_l_3476_);
v___x_3481_ = lean_unsigned_to_nat(1u);
v___x_3482_ = lean_nat_add(v___x_3481_, v_size_3472_);
v___x_3483_ = lean_nat_add(v___x_3482_, v_size_3473_);
lean_dec(v___x_3482_);
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 4, v___x_3471_);
lean_ctor_set(v___x_3290_, 0, v___x_3483_);
v___x_3485_ = v___x_3290_;
goto v_reusejp_3484_;
}
else
{
lean_object* v_reuseFailAlloc_3486_; 
v_reuseFailAlloc_3486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3486_, 0, v___x_3483_);
lean_ctor_set(v_reuseFailAlloc_3486_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3486_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3486_, 3, v_l_3287_);
lean_ctor_set(v_reuseFailAlloc_3486_, 4, v___x_3471_);
v___x_3485_ = v_reuseFailAlloc_3486_;
goto v_reusejp_3484_;
}
v_reusejp_3484_:
{
return v___x_3485_;
}
}
else
{
lean_object* v___x_3488_; uint8_t v_isShared_3489_; uint8_t v_isSharedCheck_3556_; 
lean_inc(v_r_3477_);
lean_inc(v_v_3475_);
lean_inc(v_k_3474_);
lean_inc(v_size_3473_);
v_isSharedCheck_3556_ = !lean_is_exclusive(v___x_3471_);
if (v_isSharedCheck_3556_ == 0)
{
lean_object* v_unused_3557_; lean_object* v_unused_3558_; lean_object* v_unused_3559_; lean_object* v_unused_3560_; lean_object* v_unused_3561_; 
v_unused_3557_ = lean_ctor_get(v___x_3471_, 4);
lean_dec(v_unused_3557_);
v_unused_3558_ = lean_ctor_get(v___x_3471_, 3);
lean_dec(v_unused_3558_);
v_unused_3559_ = lean_ctor_get(v___x_3471_, 2);
lean_dec(v_unused_3559_);
v_unused_3560_ = lean_ctor_get(v___x_3471_, 1);
lean_dec(v_unused_3560_);
v_unused_3561_ = lean_ctor_get(v___x_3471_, 0);
lean_dec(v_unused_3561_);
v___x_3488_ = v___x_3471_;
v_isShared_3489_ = v_isSharedCheck_3556_;
goto v_resetjp_3487_;
}
else
{
lean_dec(v___x_3471_);
v___x_3488_ = lean_box(0);
v_isShared_3489_ = v_isSharedCheck_3556_;
goto v_resetjp_3487_;
}
v_resetjp_3487_:
{
if (lean_obj_tag(v_l_3476_) == 0)
{
if (lean_obj_tag(v_r_3477_) == 0)
{
lean_object* v_size_3490_; lean_object* v_k_3491_; lean_object* v_v_3492_; lean_object* v_l_3493_; lean_object* v_r_3494_; lean_object* v_size_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; uint8_t v___x_3498_; 
v_size_3490_ = lean_ctor_get(v_l_3476_, 0);
v_k_3491_ = lean_ctor_get(v_l_3476_, 1);
v_v_3492_ = lean_ctor_get(v_l_3476_, 2);
v_l_3493_ = lean_ctor_get(v_l_3476_, 3);
v_r_3494_ = lean_ctor_get(v_l_3476_, 4);
v_size_3495_ = lean_ctor_get(v_r_3477_, 0);
v___x_3496_ = lean_unsigned_to_nat(2u);
v___x_3497_ = lean_nat_mul(v___x_3496_, v_size_3495_);
v___x_3498_ = lean_nat_dec_lt(v_size_3490_, v___x_3497_);
lean_dec(v___x_3497_);
if (v___x_3498_ == 0)
{
lean_object* v___x_3500_; uint8_t v_isShared_3501_; uint8_t v_isSharedCheck_3527_; 
lean_inc(v_r_3494_);
lean_inc(v_l_3493_);
lean_inc(v_v_3492_);
lean_inc(v_k_3491_);
v_isSharedCheck_3527_ = !lean_is_exclusive(v_l_3476_);
if (v_isSharedCheck_3527_ == 0)
{
lean_object* v_unused_3528_; lean_object* v_unused_3529_; lean_object* v_unused_3530_; lean_object* v_unused_3531_; lean_object* v_unused_3532_; 
v_unused_3528_ = lean_ctor_get(v_l_3476_, 4);
lean_dec(v_unused_3528_);
v_unused_3529_ = lean_ctor_get(v_l_3476_, 3);
lean_dec(v_unused_3529_);
v_unused_3530_ = lean_ctor_get(v_l_3476_, 2);
lean_dec(v_unused_3530_);
v_unused_3531_ = lean_ctor_get(v_l_3476_, 1);
lean_dec(v_unused_3531_);
v_unused_3532_ = lean_ctor_get(v_l_3476_, 0);
lean_dec(v_unused_3532_);
v___x_3500_ = v_l_3476_;
v_isShared_3501_ = v_isSharedCheck_3527_;
goto v_resetjp_3499_;
}
else
{
lean_dec(v_l_3476_);
v___x_3500_ = lean_box(0);
v_isShared_3501_ = v_isSharedCheck_3527_;
goto v_resetjp_3499_;
}
v_resetjp_3499_:
{
lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v___y_3506_; lean_object* v___y_3507_; lean_object* v___y_3508_; lean_object* v___y_3517_; 
v___x_3502_ = lean_unsigned_to_nat(1u);
v___x_3503_ = lean_nat_add(v___x_3502_, v_size_3472_);
v___x_3504_ = lean_nat_add(v___x_3503_, v_size_3473_);
lean_dec(v_size_3473_);
if (lean_obj_tag(v_l_3493_) == 0)
{
lean_object* v_size_3525_; 
v_size_3525_ = lean_ctor_get(v_l_3493_, 0);
lean_inc(v_size_3525_);
v___y_3517_ = v_size_3525_;
goto v___jp_3516_;
}
else
{
lean_object* v___x_3526_; 
v___x_3526_ = lean_unsigned_to_nat(0u);
v___y_3517_ = v___x_3526_;
goto v___jp_3516_;
}
v___jp_3505_:
{
lean_object* v___x_3509_; lean_object* v___x_3511_; 
v___x_3509_ = lean_nat_add(v___y_3506_, v___y_3508_);
lean_dec(v___y_3508_);
lean_dec(v___y_3506_);
if (v_isShared_3501_ == 0)
{
lean_ctor_set(v___x_3500_, 4, v_r_3477_);
lean_ctor_set(v___x_3500_, 3, v_r_3494_);
lean_ctor_set(v___x_3500_, 2, v_v_3475_);
lean_ctor_set(v___x_3500_, 1, v_k_3474_);
lean_ctor_set(v___x_3500_, 0, v___x_3509_);
v___x_3511_ = v___x_3500_;
goto v_reusejp_3510_;
}
else
{
lean_object* v_reuseFailAlloc_3515_; 
v_reuseFailAlloc_3515_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3515_, 0, v___x_3509_);
lean_ctor_set(v_reuseFailAlloc_3515_, 1, v_k_3474_);
lean_ctor_set(v_reuseFailAlloc_3515_, 2, v_v_3475_);
lean_ctor_set(v_reuseFailAlloc_3515_, 3, v_r_3494_);
lean_ctor_set(v_reuseFailAlloc_3515_, 4, v_r_3477_);
v___x_3511_ = v_reuseFailAlloc_3515_;
goto v_reusejp_3510_;
}
v_reusejp_3510_:
{
lean_object* v___x_3513_; 
if (v_isShared_3489_ == 0)
{
lean_ctor_set(v___x_3488_, 4, v___x_3511_);
lean_ctor_set(v___x_3488_, 3, v___y_3507_);
lean_ctor_set(v___x_3488_, 2, v_v_3492_);
lean_ctor_set(v___x_3488_, 1, v_k_3491_);
lean_ctor_set(v___x_3488_, 0, v___x_3504_);
v___x_3513_ = v___x_3488_;
goto v_reusejp_3512_;
}
else
{
lean_object* v_reuseFailAlloc_3514_; 
v_reuseFailAlloc_3514_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3514_, 0, v___x_3504_);
lean_ctor_set(v_reuseFailAlloc_3514_, 1, v_k_3491_);
lean_ctor_set(v_reuseFailAlloc_3514_, 2, v_v_3492_);
lean_ctor_set(v_reuseFailAlloc_3514_, 3, v___y_3507_);
lean_ctor_set(v_reuseFailAlloc_3514_, 4, v___x_3511_);
v___x_3513_ = v_reuseFailAlloc_3514_;
goto v_reusejp_3512_;
}
v_reusejp_3512_:
{
return v___x_3513_;
}
}
}
v___jp_3516_:
{
lean_object* v___x_3518_; lean_object* v___x_3520_; 
v___x_3518_ = lean_nat_add(v___x_3503_, v___y_3517_);
lean_dec(v___y_3517_);
lean_dec(v___x_3503_);
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 4, v_l_3493_);
lean_ctor_set(v___x_3290_, 0, v___x_3518_);
v___x_3520_ = v___x_3290_;
goto v_reusejp_3519_;
}
else
{
lean_object* v_reuseFailAlloc_3524_; 
v_reuseFailAlloc_3524_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3524_, 0, v___x_3518_);
lean_ctor_set(v_reuseFailAlloc_3524_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3524_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3524_, 3, v_l_3287_);
lean_ctor_set(v_reuseFailAlloc_3524_, 4, v_l_3493_);
v___x_3520_ = v_reuseFailAlloc_3524_;
goto v_reusejp_3519_;
}
v_reusejp_3519_:
{
lean_object* v___x_3521_; 
v___x_3521_ = lean_nat_add(v___x_3502_, v_size_3495_);
if (lean_obj_tag(v_r_3494_) == 0)
{
lean_object* v_size_3522_; 
v_size_3522_ = lean_ctor_get(v_r_3494_, 0);
lean_inc(v_size_3522_);
v___y_3506_ = v___x_3521_;
v___y_3507_ = v___x_3520_;
v___y_3508_ = v_size_3522_;
goto v___jp_3505_;
}
else
{
lean_object* v___x_3523_; 
v___x_3523_ = lean_unsigned_to_nat(0u);
v___y_3506_ = v___x_3521_;
v___y_3507_ = v___x_3520_;
v___y_3508_ = v___x_3523_;
goto v___jp_3505_;
}
}
}
}
}
else
{
lean_object* v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3538_; 
lean_del_object(v___x_3290_);
v___x_3533_ = lean_unsigned_to_nat(1u);
v___x_3534_ = lean_nat_add(v___x_3533_, v_size_3472_);
v___x_3535_ = lean_nat_add(v___x_3534_, v_size_3473_);
lean_dec(v_size_3473_);
v___x_3536_ = lean_nat_add(v___x_3534_, v_size_3490_);
lean_dec(v___x_3534_);
lean_inc_ref(v_l_3287_);
if (v_isShared_3489_ == 0)
{
lean_ctor_set(v___x_3488_, 4, v_l_3476_);
lean_ctor_set(v___x_3488_, 3, v_l_3287_);
lean_ctor_set(v___x_3488_, 2, v_v_3286_);
lean_ctor_set(v___x_3488_, 1, v_k_3285_);
lean_ctor_set(v___x_3488_, 0, v___x_3536_);
v___x_3538_ = v___x_3488_;
goto v_reusejp_3537_;
}
else
{
lean_object* v_reuseFailAlloc_3551_; 
v_reuseFailAlloc_3551_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3551_, 0, v___x_3536_);
lean_ctor_set(v_reuseFailAlloc_3551_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3551_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3551_, 3, v_l_3287_);
lean_ctor_set(v_reuseFailAlloc_3551_, 4, v_l_3476_);
v___x_3538_ = v_reuseFailAlloc_3551_;
goto v_reusejp_3537_;
}
v_reusejp_3537_:
{
lean_object* v___x_3540_; uint8_t v_isShared_3541_; uint8_t v_isSharedCheck_3545_; 
v_isSharedCheck_3545_ = !lean_is_exclusive(v_l_3287_);
if (v_isSharedCheck_3545_ == 0)
{
lean_object* v_unused_3546_; lean_object* v_unused_3547_; lean_object* v_unused_3548_; lean_object* v_unused_3549_; lean_object* v_unused_3550_; 
v_unused_3546_ = lean_ctor_get(v_l_3287_, 4);
lean_dec(v_unused_3546_);
v_unused_3547_ = lean_ctor_get(v_l_3287_, 3);
lean_dec(v_unused_3547_);
v_unused_3548_ = lean_ctor_get(v_l_3287_, 2);
lean_dec(v_unused_3548_);
v_unused_3549_ = lean_ctor_get(v_l_3287_, 1);
lean_dec(v_unused_3549_);
v_unused_3550_ = lean_ctor_get(v_l_3287_, 0);
lean_dec(v_unused_3550_);
v___x_3540_ = v_l_3287_;
v_isShared_3541_ = v_isSharedCheck_3545_;
goto v_resetjp_3539_;
}
else
{
lean_dec(v_l_3287_);
v___x_3540_ = lean_box(0);
v_isShared_3541_ = v_isSharedCheck_3545_;
goto v_resetjp_3539_;
}
v_resetjp_3539_:
{
lean_object* v___x_3543_; 
if (v_isShared_3541_ == 0)
{
lean_ctor_set(v___x_3540_, 4, v_r_3477_);
lean_ctor_set(v___x_3540_, 3, v___x_3538_);
lean_ctor_set(v___x_3540_, 2, v_v_3475_);
lean_ctor_set(v___x_3540_, 1, v_k_3474_);
lean_ctor_set(v___x_3540_, 0, v___x_3535_);
v___x_3543_ = v___x_3540_;
goto v_reusejp_3542_;
}
else
{
lean_object* v_reuseFailAlloc_3544_; 
v_reuseFailAlloc_3544_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3544_, 0, v___x_3535_);
lean_ctor_set(v_reuseFailAlloc_3544_, 1, v_k_3474_);
lean_ctor_set(v_reuseFailAlloc_3544_, 2, v_v_3475_);
lean_ctor_set(v_reuseFailAlloc_3544_, 3, v___x_3538_);
lean_ctor_set(v_reuseFailAlloc_3544_, 4, v_r_3477_);
v___x_3543_ = v_reuseFailAlloc_3544_;
goto v_reusejp_3542_;
}
v_reusejp_3542_:
{
return v___x_3543_;
}
}
}
}
}
else
{
lean_object* v___x_3552_; lean_object* v___x_3553_; 
lean_dec_ref_known(v_l_3476_, 5);
lean_del_object(v___x_3488_);
lean_dec(v_v_3475_);
lean_dec(v_k_3474_);
lean_dec(v_size_3473_);
lean_dec_ref_known(v_l_3287_, 5);
lean_del_object(v___x_3290_);
lean_dec(v_v_3286_);
lean_dec(v_k_3285_);
v___x_3552_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7);
v___x_3553_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3552_);
return v___x_3553_;
}
}
else
{
lean_object* v___x_3554_; lean_object* v___x_3555_; 
lean_del_object(v___x_3488_);
lean_dec(v_r_3477_);
lean_dec(v_v_3475_);
lean_dec(v_k_3474_);
lean_dec(v_size_3473_);
lean_dec_ref_known(v_l_3287_, 5);
lean_del_object(v___x_3290_);
lean_dec(v_v_3286_);
lean_dec(v_k_3285_);
v___x_3554_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8);
v___x_3555_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3554_);
return v___x_3555_;
}
}
}
}
else
{
lean_object* v_size_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3566_; 
v_size_3562_ = lean_ctor_get(v_l_3287_, 0);
v___x_3563_ = lean_unsigned_to_nat(1u);
v___x_3564_ = lean_nat_add(v___x_3563_, v_size_3562_);
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 4, v___x_3471_);
lean_ctor_set(v___x_3290_, 0, v___x_3564_);
v___x_3566_ = v___x_3290_;
goto v_reusejp_3565_;
}
else
{
lean_object* v_reuseFailAlloc_3567_; 
v_reuseFailAlloc_3567_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3567_, 0, v___x_3564_);
lean_ctor_set(v_reuseFailAlloc_3567_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3567_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3567_, 3, v_l_3287_);
lean_ctor_set(v_reuseFailAlloc_3567_, 4, v___x_3471_);
v___x_3566_ = v_reuseFailAlloc_3567_;
goto v_reusejp_3565_;
}
v_reusejp_3565_:
{
return v___x_3566_;
}
}
}
else
{
if (lean_obj_tag(v___x_3471_) == 0)
{
lean_object* v_l_3568_; 
v_l_3568_ = lean_ctor_get(v___x_3471_, 3);
lean_inc(v_l_3568_);
if (lean_obj_tag(v_l_3568_) == 0)
{
lean_object* v_r_3569_; 
v_r_3569_ = lean_ctor_get(v___x_3471_, 4);
lean_inc(v_r_3569_);
if (lean_obj_tag(v_r_3569_) == 0)
{
lean_object* v_size_3570_; lean_object* v_k_3571_; lean_object* v_v_3572_; lean_object* v___x_3574_; uint8_t v_isShared_3575_; uint8_t v_isSharedCheck_3586_; 
v_size_3570_ = lean_ctor_get(v___x_3471_, 0);
v_k_3571_ = lean_ctor_get(v___x_3471_, 1);
v_v_3572_ = lean_ctor_get(v___x_3471_, 2);
v_isSharedCheck_3586_ = !lean_is_exclusive(v___x_3471_);
if (v_isSharedCheck_3586_ == 0)
{
lean_object* v_unused_3587_; lean_object* v_unused_3588_; 
v_unused_3587_ = lean_ctor_get(v___x_3471_, 4);
lean_dec(v_unused_3587_);
v_unused_3588_ = lean_ctor_get(v___x_3471_, 3);
lean_dec(v_unused_3588_);
v___x_3574_ = v___x_3471_;
v_isShared_3575_ = v_isSharedCheck_3586_;
goto v_resetjp_3573_;
}
else
{
lean_inc(v_v_3572_);
lean_inc(v_k_3571_);
lean_inc(v_size_3570_);
lean_dec(v___x_3471_);
v___x_3574_ = lean_box(0);
v_isShared_3575_ = v_isSharedCheck_3586_;
goto v_resetjp_3573_;
}
v_resetjp_3573_:
{
lean_object* v_size_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3581_; 
v_size_3576_ = lean_ctor_get(v_l_3568_, 0);
v___x_3577_ = lean_unsigned_to_nat(1u);
v___x_3578_ = lean_nat_add(v___x_3577_, v_size_3570_);
lean_dec(v_size_3570_);
v___x_3579_ = lean_nat_add(v___x_3577_, v_size_3576_);
if (v_isShared_3575_ == 0)
{
lean_ctor_set(v___x_3574_, 4, v_l_3568_);
lean_ctor_set(v___x_3574_, 3, v_l_3287_);
lean_ctor_set(v___x_3574_, 2, v_v_3286_);
lean_ctor_set(v___x_3574_, 1, v_k_3285_);
lean_ctor_set(v___x_3574_, 0, v___x_3579_);
v___x_3581_ = v___x_3574_;
goto v_reusejp_3580_;
}
else
{
lean_object* v_reuseFailAlloc_3585_; 
v_reuseFailAlloc_3585_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3585_, 0, v___x_3579_);
lean_ctor_set(v_reuseFailAlloc_3585_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3585_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3585_, 3, v_l_3287_);
lean_ctor_set(v_reuseFailAlloc_3585_, 4, v_l_3568_);
v___x_3581_ = v_reuseFailAlloc_3585_;
goto v_reusejp_3580_;
}
v_reusejp_3580_:
{
lean_object* v___x_3583_; 
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 4, v_r_3569_);
lean_ctor_set(v___x_3290_, 3, v___x_3581_);
lean_ctor_set(v___x_3290_, 2, v_v_3572_);
lean_ctor_set(v___x_3290_, 1, v_k_3571_);
lean_ctor_set(v___x_3290_, 0, v___x_3578_);
v___x_3583_ = v___x_3290_;
goto v_reusejp_3582_;
}
else
{
lean_object* v_reuseFailAlloc_3584_; 
v_reuseFailAlloc_3584_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3584_, 0, v___x_3578_);
lean_ctor_set(v_reuseFailAlloc_3584_, 1, v_k_3571_);
lean_ctor_set(v_reuseFailAlloc_3584_, 2, v_v_3572_);
lean_ctor_set(v_reuseFailAlloc_3584_, 3, v___x_3581_);
lean_ctor_set(v_reuseFailAlloc_3584_, 4, v_r_3569_);
v___x_3583_ = v_reuseFailAlloc_3584_;
goto v_reusejp_3582_;
}
v_reusejp_3582_:
{
return v___x_3583_;
}
}
}
}
else
{
lean_object* v_k_3589_; lean_object* v_v_3590_; lean_object* v___x_3592_; uint8_t v_isShared_3593_; uint8_t v_isSharedCheck_3614_; 
v_k_3589_ = lean_ctor_get(v___x_3471_, 1);
v_v_3590_ = lean_ctor_get(v___x_3471_, 2);
v_isSharedCheck_3614_ = !lean_is_exclusive(v___x_3471_);
if (v_isSharedCheck_3614_ == 0)
{
lean_object* v_unused_3615_; lean_object* v_unused_3616_; lean_object* v_unused_3617_; 
v_unused_3615_ = lean_ctor_get(v___x_3471_, 4);
lean_dec(v_unused_3615_);
v_unused_3616_ = lean_ctor_get(v___x_3471_, 3);
lean_dec(v_unused_3616_);
v_unused_3617_ = lean_ctor_get(v___x_3471_, 0);
lean_dec(v_unused_3617_);
v___x_3592_ = v___x_3471_;
v_isShared_3593_ = v_isSharedCheck_3614_;
goto v_resetjp_3591_;
}
else
{
lean_inc(v_v_3590_);
lean_inc(v_k_3589_);
lean_dec(v___x_3471_);
v___x_3592_ = lean_box(0);
v_isShared_3593_ = v_isSharedCheck_3614_;
goto v_resetjp_3591_;
}
v_resetjp_3591_:
{
lean_object* v_k_3594_; lean_object* v_v_3595_; lean_object* v___x_3597_; uint8_t v_isShared_3598_; uint8_t v_isSharedCheck_3610_; 
v_k_3594_ = lean_ctor_get(v_l_3568_, 1);
v_v_3595_ = lean_ctor_get(v_l_3568_, 2);
v_isSharedCheck_3610_ = !lean_is_exclusive(v_l_3568_);
if (v_isSharedCheck_3610_ == 0)
{
lean_object* v_unused_3611_; lean_object* v_unused_3612_; lean_object* v_unused_3613_; 
v_unused_3611_ = lean_ctor_get(v_l_3568_, 4);
lean_dec(v_unused_3611_);
v_unused_3612_ = lean_ctor_get(v_l_3568_, 3);
lean_dec(v_unused_3612_);
v_unused_3613_ = lean_ctor_get(v_l_3568_, 0);
lean_dec(v_unused_3613_);
v___x_3597_ = v_l_3568_;
v_isShared_3598_ = v_isSharedCheck_3610_;
goto v_resetjp_3596_;
}
else
{
lean_inc(v_v_3595_);
lean_inc(v_k_3594_);
lean_dec(v_l_3568_);
v___x_3597_ = lean_box(0);
v_isShared_3598_ = v_isSharedCheck_3610_;
goto v_resetjp_3596_;
}
v_resetjp_3596_:
{
lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3602_; 
v___x_3599_ = lean_unsigned_to_nat(3u);
v___x_3600_ = lean_unsigned_to_nat(1u);
if (v_isShared_3598_ == 0)
{
lean_ctor_set(v___x_3597_, 4, v_r_3569_);
lean_ctor_set(v___x_3597_, 3, v_r_3569_);
lean_ctor_set(v___x_3597_, 2, v_v_3286_);
lean_ctor_set(v___x_3597_, 1, v_k_3285_);
lean_ctor_set(v___x_3597_, 0, v___x_3600_);
v___x_3602_ = v___x_3597_;
goto v_reusejp_3601_;
}
else
{
lean_object* v_reuseFailAlloc_3609_; 
v_reuseFailAlloc_3609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3609_, 0, v___x_3600_);
lean_ctor_set(v_reuseFailAlloc_3609_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3609_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3609_, 3, v_r_3569_);
lean_ctor_set(v_reuseFailAlloc_3609_, 4, v_r_3569_);
v___x_3602_ = v_reuseFailAlloc_3609_;
goto v_reusejp_3601_;
}
v_reusejp_3601_:
{
lean_object* v___x_3604_; 
if (v_isShared_3593_ == 0)
{
lean_ctor_set(v___x_3592_, 3, v_r_3569_);
lean_ctor_set(v___x_3592_, 0, v___x_3600_);
v___x_3604_ = v___x_3592_;
goto v_reusejp_3603_;
}
else
{
lean_object* v_reuseFailAlloc_3608_; 
v_reuseFailAlloc_3608_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3608_, 0, v___x_3600_);
lean_ctor_set(v_reuseFailAlloc_3608_, 1, v_k_3589_);
lean_ctor_set(v_reuseFailAlloc_3608_, 2, v_v_3590_);
lean_ctor_set(v_reuseFailAlloc_3608_, 3, v_r_3569_);
lean_ctor_set(v_reuseFailAlloc_3608_, 4, v_r_3569_);
v___x_3604_ = v_reuseFailAlloc_3608_;
goto v_reusejp_3603_;
}
v_reusejp_3603_:
{
lean_object* v___x_3606_; 
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 4, v___x_3604_);
lean_ctor_set(v___x_3290_, 3, v___x_3602_);
lean_ctor_set(v___x_3290_, 2, v_v_3595_);
lean_ctor_set(v___x_3290_, 1, v_k_3594_);
lean_ctor_set(v___x_3290_, 0, v___x_3599_);
v___x_3606_ = v___x_3290_;
goto v_reusejp_3605_;
}
else
{
lean_object* v_reuseFailAlloc_3607_; 
v_reuseFailAlloc_3607_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3607_, 0, v___x_3599_);
lean_ctor_set(v_reuseFailAlloc_3607_, 1, v_k_3594_);
lean_ctor_set(v_reuseFailAlloc_3607_, 2, v_v_3595_);
lean_ctor_set(v_reuseFailAlloc_3607_, 3, v___x_3602_);
lean_ctor_set(v_reuseFailAlloc_3607_, 4, v___x_3604_);
v___x_3606_ = v_reuseFailAlloc_3607_;
goto v_reusejp_3605_;
}
v_reusejp_3605_:
{
return v___x_3606_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_3618_; 
v_r_3618_ = lean_ctor_get(v___x_3471_, 4);
lean_inc(v_r_3618_);
if (lean_obj_tag(v_r_3618_) == 0)
{
lean_object* v_k_3619_; lean_object* v_v_3620_; lean_object* v___x_3622_; uint8_t v_isShared_3623_; uint8_t v_isSharedCheck_3632_; 
v_k_3619_ = lean_ctor_get(v___x_3471_, 1);
v_v_3620_ = lean_ctor_get(v___x_3471_, 2);
v_isSharedCheck_3632_ = !lean_is_exclusive(v___x_3471_);
if (v_isSharedCheck_3632_ == 0)
{
lean_object* v_unused_3633_; lean_object* v_unused_3634_; lean_object* v_unused_3635_; 
v_unused_3633_ = lean_ctor_get(v___x_3471_, 4);
lean_dec(v_unused_3633_);
v_unused_3634_ = lean_ctor_get(v___x_3471_, 3);
lean_dec(v_unused_3634_);
v_unused_3635_ = lean_ctor_get(v___x_3471_, 0);
lean_dec(v_unused_3635_);
v___x_3622_ = v___x_3471_;
v_isShared_3623_ = v_isSharedCheck_3632_;
goto v_resetjp_3621_;
}
else
{
lean_inc(v_v_3620_);
lean_inc(v_k_3619_);
lean_dec(v___x_3471_);
v___x_3622_ = lean_box(0);
v_isShared_3623_ = v_isSharedCheck_3632_;
goto v_resetjp_3621_;
}
v_resetjp_3621_:
{
lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3627_; 
v___x_3624_ = lean_unsigned_to_nat(3u);
v___x_3625_ = lean_unsigned_to_nat(1u);
if (v_isShared_3623_ == 0)
{
lean_ctor_set(v___x_3622_, 4, v_l_3568_);
lean_ctor_set(v___x_3622_, 2, v_v_3286_);
lean_ctor_set(v___x_3622_, 1, v_k_3285_);
lean_ctor_set(v___x_3622_, 0, v___x_3625_);
v___x_3627_ = v___x_3622_;
goto v_reusejp_3626_;
}
else
{
lean_object* v_reuseFailAlloc_3631_; 
v_reuseFailAlloc_3631_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3631_, 0, v___x_3625_);
lean_ctor_set(v_reuseFailAlloc_3631_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3631_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3631_, 3, v_l_3568_);
lean_ctor_set(v_reuseFailAlloc_3631_, 4, v_l_3568_);
v___x_3627_ = v_reuseFailAlloc_3631_;
goto v_reusejp_3626_;
}
v_reusejp_3626_:
{
lean_object* v___x_3629_; 
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 4, v_r_3618_);
lean_ctor_set(v___x_3290_, 3, v___x_3627_);
lean_ctor_set(v___x_3290_, 2, v_v_3620_);
lean_ctor_set(v___x_3290_, 1, v_k_3619_);
lean_ctor_set(v___x_3290_, 0, v___x_3624_);
v___x_3629_ = v___x_3290_;
goto v_reusejp_3628_;
}
else
{
lean_object* v_reuseFailAlloc_3630_; 
v_reuseFailAlloc_3630_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3630_, 0, v___x_3624_);
lean_ctor_set(v_reuseFailAlloc_3630_, 1, v_k_3619_);
lean_ctor_set(v_reuseFailAlloc_3630_, 2, v_v_3620_);
lean_ctor_set(v_reuseFailAlloc_3630_, 3, v___x_3627_);
lean_ctor_set(v_reuseFailAlloc_3630_, 4, v_r_3618_);
v___x_3629_ = v_reuseFailAlloc_3630_;
goto v_reusejp_3628_;
}
v_reusejp_3628_:
{
return v___x_3629_;
}
}
}
}
else
{
lean_object* v___x_3636_; lean_object* v___x_3638_; 
v___x_3636_ = lean_unsigned_to_nat(2u);
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 4, v___x_3471_);
lean_ctor_set(v___x_3290_, 3, v_r_3618_);
lean_ctor_set(v___x_3290_, 0, v___x_3636_);
v___x_3638_ = v___x_3290_;
goto v_reusejp_3637_;
}
else
{
lean_object* v_reuseFailAlloc_3639_; 
v_reuseFailAlloc_3639_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3639_, 0, v___x_3636_);
lean_ctor_set(v_reuseFailAlloc_3639_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3639_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3639_, 3, v_r_3618_);
lean_ctor_set(v_reuseFailAlloc_3639_, 4, v___x_3471_);
v___x_3638_ = v_reuseFailAlloc_3639_;
goto v_reusejp_3637_;
}
v_reusejp_3637_:
{
return v___x_3638_;
}
}
}
}
else
{
lean_object* v___x_3640_; lean_object* v___x_3642_; 
v___x_3640_ = lean_unsigned_to_nat(1u);
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 4, v___x_3471_);
lean_ctor_set(v___x_3290_, 3, v___x_3471_);
lean_ctor_set(v___x_3290_, 0, v___x_3640_);
v___x_3642_ = v___x_3290_;
goto v_reusejp_3641_;
}
else
{
lean_object* v_reuseFailAlloc_3643_; 
v_reuseFailAlloc_3643_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3643_, 0, v___x_3640_);
lean_ctor_set(v_reuseFailAlloc_3643_, 1, v_k_3285_);
lean_ctor_set(v_reuseFailAlloc_3643_, 2, v_v_3286_);
lean_ctor_set(v_reuseFailAlloc_3643_, 3, v___x_3471_);
lean_ctor_set(v_reuseFailAlloc_3643_, 4, v___x_3471_);
v___x_3642_ = v_reuseFailAlloc_3643_;
goto v_reusejp_3641_;
}
v_reusejp_3641_:
{
return v___x_3642_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_3645_; lean_object* v___x_3646_; 
v___x_3645_ = lean_unsigned_to_nat(1u);
v___x_3646_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3646_, 0, v___x_3645_);
lean_ctor_set(v___x_3646_, 1, v_k_3281_);
lean_ctor_set(v___x_3646_, 2, v_v_3282_);
lean_ctor_set(v___x_3646_, 3, v_t_3283_);
lean_ctor_set(v___x_3646_, 4, v_t_3283_);
return v___x_3646_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(lean_object* v_init_3647_, lean_object* v_x_3648_){
_start:
{
if (lean_obj_tag(v_x_3648_) == 0)
{
lean_object* v_k_3649_; lean_object* v_v_3650_; lean_object* v_l_3651_; lean_object* v_r_3652_; lean_object* v___x_3653_; uint8_t v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; 
v_k_3649_ = lean_ctor_get(v_x_3648_, 1);
lean_inc(v_k_3649_);
v_v_3650_ = lean_ctor_get(v_x_3648_, 2);
lean_inc(v_v_3650_);
v_l_3651_ = lean_ctor_get(v_x_3648_, 3);
lean_inc(v_l_3651_);
v_r_3652_ = lean_ctor_get(v_x_3648_, 4);
lean_inc(v_r_3652_);
lean_dec_ref_known(v_x_3648_, 5);
v___x_3653_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v_init_3647_, v_l_3651_);
v___x_3654_ = 1;
v___x_3655_ = l_Lean_Name_toString(v_k_3649_, v___x_3654_);
v___x_3656_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3656_, 0, v_v_3650_);
v___x_3657_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v___x_3655_, v___x_3656_, v___x_3653_);
v_init_3647_ = v___x_3657_;
v_x_3648_ = v_r_3652_;
goto _start;
}
else
{
return v_init_3647_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4(lean_object* v_m_3659_){
_start:
{
lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; 
v___x_3660_ = lean_box(1);
v___x_3661_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v___x_3660_, v_m_3659_);
v___x_3662_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_3662_, 0, v___x_3661_);
return v___x_3662_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0(lean_object* v_baseName_3665_, lean_object* v_ws_3666_, lean_object* v___x_3667_, lean_object* v_dep_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_){
_start:
{
lean_object* v_name_3672_; lean_object* v_opts_3673_; uint8_t v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; uint8_t v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; uint8_t v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; 
v_name_3672_ = lean_ctor_get(v_dep_3668_, 0);
v_opts_3673_ = lean_ctor_get(v_dep_3668_, 4);
v___x_3674_ = 0;
v___x_3675_ = l_Lean_Name_toString(v_baseName_3665_, v___x_3674_);
v___x_3676_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__0));
v___x_3677_ = lean_string_append(v___x_3675_, v___x_3676_);
v___x_3678_ = 1;
lean_inc(v_name_3672_);
v___x_3679_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3672_, v___x_3678_);
v___x_3680_ = lean_string_append(v___x_3677_, v___x_3679_);
lean_dec_ref(v___x_3679_);
v___x_3681_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__1));
v___x_3682_ = lean_string_append(v___x_3680_, v___x_3681_);
lean_inc(v_opts_3673_);
v___x_3683_ = l_Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4(v_opts_3673_);
v___x_3684_ = lean_unsigned_to_nat(80u);
v___x_3685_ = l_Lean_Json_pretty(v___x_3683_, v___x_3684_);
v___x_3686_ = lean_string_append(v___x_3682_, v___x_3685_);
lean_dec_ref(v___x_3685_);
v___x_3687_ = 0;
v___x_3688_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3688_, 0, v___x_3686_);
lean_ctor_set_uint8(v___x_3688_, sizeof(void*)*1, v___x_3687_);
lean_inc_ref(v___y_3670_);
v___x_3689_ = lean_apply_2(v___y_3670_, v___x_3688_, lean_box(0));
v___x_3690_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_3666_, v___x_3667_, v_dep_3668_, v___y_3669_, v___y_3670_);
return v___x_3690_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed(lean_object* v_baseName_3691_, lean_object* v_ws_3692_, lean_object* v___x_3693_, lean_object* v_dep_3694_, lean_object* v___y_3695_, lean_object* v___y_3696_, lean_object* v___y_3697_){
_start:
{
lean_object* v_res_3698_; 
v_res_3698_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0(v_baseName_3691_, v_ws_3692_, v___x_3693_, v_dep_3694_, v___y_3695_, v___y_3696_);
lean_dec_ref(v___y_3696_);
return v_res_3698_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0(lean_object* v___x_3699_, lean_object* v_x_3700_){
_start:
{
lean_object* v_baseName_3701_; lean_object* v_name_3702_; uint8_t v___x_3703_; 
v_baseName_3701_ = lean_ctor_get(v_x_3700_, 1);
v_name_3702_ = lean_ctor_get(v___x_3699_, 0);
v___x_3703_ = lean_name_eq(v_baseName_3701_, v_name_3702_);
return v___x_3703_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed(lean_object* v___x_3704_, lean_object* v_x_3705_){
_start:
{
uint8_t v_res_3706_; lean_object* v_r_3707_; 
v_res_3706_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0(v___x_3704_, v_x_3705_);
lean_dec_ref(v_x_3705_);
lean_dec_ref(v___x_3704_);
v_r_3707_ = lean_box(v_res_3706_);
return v_r_3707_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(lean_object* v_pkg_3708_, lean_object* v_leanOpts_3709_, uint8_t v_reconfigure_3710_, lean_object* v_as_3711_, size_t v_i_3712_, size_t v_stop_3713_, lean_object* v_b_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_){
_start:
{
uint8_t v___x_3718_; 
v___x_3718_ = lean_usize_dec_eq(v_i_3712_, v_stop_3713_);
if (v___x_3718_ == 0)
{
lean_object* v_ws_3719_; lean_object* v_depIdxs_3720_; lean_object* v___x_3722_; uint8_t v_isShared_3723_; uint8_t v_isSharedCheck_3817_; 
v_ws_3719_ = lean_ctor_get(v_b_3714_, 0);
v_depIdxs_3720_ = lean_ctor_get(v_b_3714_, 1);
v_isSharedCheck_3817_ = !lean_is_exclusive(v_b_3714_);
if (v_isSharedCheck_3817_ == 0)
{
v___x_3722_ = v_b_3714_;
v_isShared_3723_ = v_isSharedCheck_3817_;
goto v_resetjp_3721_;
}
else
{
lean_inc(v_depIdxs_3720_);
lean_inc(v_ws_3719_);
lean_dec(v_b_3714_);
v___x_3722_ = lean_box(0);
v_isShared_3723_ = v_isSharedCheck_3817_;
goto v_resetjp_3721_;
}
v_resetjp_3721_:
{
lean_object* v_packages_3724_; size_t v___x_3725_; size_t v___x_3726_; lean_object* v___x_3727_; lean_object* v___f_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; 
v_packages_3724_ = lean_ctor_get(v_ws_3719_, 4);
v___x_3725_ = ((size_t)1ULL);
v___x_3726_ = lean_usize_sub(v_i_3712_, v___x_3725_);
v___x_3727_ = lean_array_uget_borrowed(v_as_3711_, v___x_3726_);
lean_inc(v___x_3727_);
v___f_3728_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3728_, 0, v___x_3727_);
v___x_3729_ = lean_unsigned_to_nat(0u);
v___x_3730_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_3728_, v_packages_3724_, v___x_3729_);
if (lean_obj_tag(v___x_3730_) == 1)
{
lean_object* v_val_3731_; lean_object* v___x_3732_; lean_object* v___x_3734_; 
v_val_3731_ = lean_ctor_get(v___x_3730_, 0);
lean_inc(v_val_3731_);
lean_dec_ref_known(v___x_3730_, 1);
v___x_3732_ = lean_array_push(v_depIdxs_3720_, v_val_3731_);
if (v_isShared_3723_ == 0)
{
lean_ctor_set(v___x_3722_, 1, v___x_3732_);
v___x_3734_ = v___x_3722_;
goto v_reusejp_3733_;
}
else
{
lean_object* v_reuseFailAlloc_3736_; 
v_reuseFailAlloc_3736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3736_, 0, v_ws_3719_);
lean_ctor_set(v_reuseFailAlloc_3736_, 1, v___x_3732_);
v___x_3734_ = v_reuseFailAlloc_3736_;
goto v_reusejp_3733_;
}
v_reusejp_3733_:
{
v_i_3712_ = v___x_3726_;
v_b_3714_ = v___x_3734_;
goto _start;
}
}
else
{
lean_object* v_baseName_3737_; lean_object* v_name_3738_; lean_object* v_opts_3739_; uint8_t v___x_3740_; 
lean_dec(v___x_3730_);
v_baseName_3737_ = lean_ctor_get(v_pkg_3708_, 1);
v_name_3738_ = lean_ctor_get(v___x_3727_, 0);
v_opts_3739_ = lean_ctor_get(v___x_3727_, 4);
v___x_3740_ = lean_name_eq(v_baseName_3737_, v_name_3738_);
if (v___x_3740_ == 0)
{
lean_object* v___x_3741_; 
lean_inc_ref(v___y_3716_);
lean_inc_ref(v_ws_3719_);
lean_inc(v___x_3727_);
lean_inc_ref(v_pkg_3708_);
v___x_3741_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(v_pkg_3708_, v___x_3727_, v_ws_3719_, v___y_3715_, v___y_3716_);
if (lean_obj_tag(v___x_3741_) == 0)
{
lean_object* v_a_3742_; lean_object* v___x_3744_; uint8_t v_isShared_3745_; uint8_t v_isSharedCheck_3800_; 
v_a_3742_ = lean_ctor_get(v___x_3741_, 0);
v_isSharedCheck_3800_ = !lean_is_exclusive(v___x_3741_);
if (v_isSharedCheck_3800_ == 0)
{
v___x_3744_ = v___x_3741_;
v_isShared_3745_ = v_isSharedCheck_3800_;
goto v_resetjp_3743_;
}
else
{
lean_inc(v_a_3742_);
lean_dec(v___x_3741_);
v___x_3744_ = lean_box(0);
v_isShared_3745_ = v_isSharedCheck_3800_;
goto v_resetjp_3743_;
}
v_resetjp_3743_:
{
lean_object* v_fst_3746_; lean_object* v_snd_3747_; lean_object* v___x_3748_; lean_object* v_wsIdx_3749_; lean_object* v___x_3750_; 
v_fst_3746_ = lean_ctor_get(v_a_3742_, 0);
lean_inc(v_fst_3746_);
v_snd_3747_ = lean_ctor_get(v_a_3742_, 1);
lean_inc(v_snd_3747_);
lean_dec(v_a_3742_);
v___x_3748_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_3749_ = lean_array_get_size(v_packages_3724_);
lean_inc_ref(v_leanOpts_3709_);
lean_inc(v_opts_3739_);
v___x_3750_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_3719_, v_fst_3746_, v_opts_3739_, v_leanOpts_3709_, v_reconfigure_3710_, v___x_3748_);
if (lean_obj_tag(v___x_3750_) == 0)
{
lean_object* v_a_3751_; lean_object* v_a_3752_; lean_object* v___x_3753_; lean_object* v___x_3755_; 
lean_del_object(v___x_3744_);
v_a_3751_ = lean_ctor_get(v___x_3750_, 0);
lean_inc(v_a_3751_);
v_a_3752_ = lean_ctor_get(v___x_3750_, 1);
lean_inc(v_a_3752_);
lean_dec_ref_known(v___x_3750_, 2);
v___x_3753_ = lean_array_push(v_depIdxs_3720_, v_wsIdx_3749_);
if (v_isShared_3723_ == 0)
{
lean_ctor_set(v___x_3722_, 1, v___x_3753_);
lean_ctor_set(v___x_3722_, 0, v_a_3751_);
v___x_3755_ = v___x_3722_;
goto v_reusejp_3754_;
}
else
{
lean_object* v_reuseFailAlloc_3772_; 
v_reuseFailAlloc_3772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3772_, 0, v_a_3751_);
lean_ctor_set(v_reuseFailAlloc_3772_, 1, v___x_3753_);
v___x_3755_ = v_reuseFailAlloc_3772_;
goto v_reusejp_3754_;
}
v_reusejp_3754_:
{
lean_object* v___x_3756_; uint8_t v___x_3757_; 
v___x_3756_ = lean_array_get_size(v_a_3752_);
v___x_3757_ = lean_nat_dec_lt(v___x_3729_, v___x_3756_);
if (v___x_3757_ == 0)
{
lean_dec(v_a_3752_);
v_i_3712_ = v___x_3726_;
v_b_3714_ = v___x_3755_;
v___y_3715_ = v_snd_3747_;
goto _start;
}
else
{
lean_object* v___x_3759_; size_t v___x_3760_; size_t v___x_3761_; lean_object* v___x_3762_; 
v___x_3759_ = lean_box(0);
v___x_3760_ = ((size_t)0ULL);
v___x_3761_ = lean_usize_of_nat(v___x_3756_);
v___x_3762_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3752_, v___x_3760_, v___x_3761_, v___x_3759_, v___y_3716_);
lean_dec(v_a_3752_);
if (lean_obj_tag(v___x_3762_) == 0)
{
lean_dec_ref_known(v___x_3762_, 1);
v_i_3712_ = v___x_3726_;
v_b_3714_ = v___x_3755_;
v___y_3715_ = v_snd_3747_;
goto _start;
}
else
{
lean_object* v_a_3764_; lean_object* v___x_3766_; uint8_t v_isShared_3767_; uint8_t v_isSharedCheck_3771_; 
lean_dec_ref(v___x_3755_);
lean_dec(v_snd_3747_);
lean_dec_ref(v_leanOpts_3709_);
lean_dec_ref(v_pkg_3708_);
v_a_3764_ = lean_ctor_get(v___x_3762_, 0);
v_isSharedCheck_3771_ = !lean_is_exclusive(v___x_3762_);
if (v_isSharedCheck_3771_ == 0)
{
v___x_3766_ = v___x_3762_;
v_isShared_3767_ = v_isSharedCheck_3771_;
goto v_resetjp_3765_;
}
else
{
lean_inc(v_a_3764_);
lean_dec(v___x_3762_);
v___x_3766_ = lean_box(0);
v_isShared_3767_ = v_isSharedCheck_3771_;
goto v_resetjp_3765_;
}
v_resetjp_3765_:
{
lean_object* v___x_3769_; 
if (v_isShared_3767_ == 0)
{
v___x_3769_ = v___x_3766_;
goto v_reusejp_3768_;
}
else
{
lean_object* v_reuseFailAlloc_3770_; 
v_reuseFailAlloc_3770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3770_, 0, v_a_3764_);
v___x_3769_ = v_reuseFailAlloc_3770_;
goto v_reusejp_3768_;
}
v_reusejp_3768_:
{
return v___x_3769_;
}
}
}
}
}
}
else
{
lean_object* v_a_3773_; lean_object* v___x_3774_; uint8_t v___x_3775_; 
lean_dec(v_snd_3747_);
lean_del_object(v___x_3722_);
lean_dec_ref(v_depIdxs_3720_);
lean_dec_ref(v_leanOpts_3709_);
lean_dec_ref(v_pkg_3708_);
v_a_3773_ = lean_ctor_get(v___x_3750_, 1);
lean_inc(v_a_3773_);
lean_dec_ref_known(v___x_3750_, 2);
v___x_3774_ = lean_array_get_size(v_a_3773_);
v___x_3775_ = lean_nat_dec_lt(v___x_3729_, v___x_3774_);
if (v___x_3775_ == 0)
{
lean_object* v___x_3776_; lean_object* v___x_3778_; 
lean_dec(v_a_3773_);
v___x_3776_ = lean_box(0);
if (v_isShared_3745_ == 0)
{
lean_ctor_set_tag(v___x_3744_, 1);
lean_ctor_set(v___x_3744_, 0, v___x_3776_);
v___x_3778_ = v___x_3744_;
goto v_reusejp_3777_;
}
else
{
lean_object* v_reuseFailAlloc_3779_; 
v_reuseFailAlloc_3779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3779_, 0, v___x_3776_);
v___x_3778_ = v_reuseFailAlloc_3779_;
goto v_reusejp_3777_;
}
v_reusejp_3777_:
{
return v___x_3778_;
}
}
else
{
lean_object* v___x_3780_; size_t v___x_3781_; size_t v___x_3782_; lean_object* v___x_3783_; 
lean_del_object(v___x_3744_);
v___x_3780_ = lean_box(0);
v___x_3781_ = ((size_t)0ULL);
v___x_3782_ = lean_usize_of_nat(v___x_3774_);
v___x_3783_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3773_, v___x_3781_, v___x_3782_, v___x_3780_, v___y_3716_);
lean_dec(v_a_3773_);
if (lean_obj_tag(v___x_3783_) == 0)
{
lean_object* v___x_3785_; uint8_t v_isShared_3786_; uint8_t v_isSharedCheck_3790_; 
v_isSharedCheck_3790_ = !lean_is_exclusive(v___x_3783_);
if (v_isSharedCheck_3790_ == 0)
{
lean_object* v_unused_3791_; 
v_unused_3791_ = lean_ctor_get(v___x_3783_, 0);
lean_dec(v_unused_3791_);
v___x_3785_ = v___x_3783_;
v_isShared_3786_ = v_isSharedCheck_3790_;
goto v_resetjp_3784_;
}
else
{
lean_dec(v___x_3783_);
v___x_3785_ = lean_box(0);
v_isShared_3786_ = v_isSharedCheck_3790_;
goto v_resetjp_3784_;
}
v_resetjp_3784_:
{
lean_object* v___x_3788_; 
if (v_isShared_3786_ == 0)
{
lean_ctor_set_tag(v___x_3785_, 1);
lean_ctor_set(v___x_3785_, 0, v___x_3780_);
v___x_3788_ = v___x_3785_;
goto v_reusejp_3787_;
}
else
{
lean_object* v_reuseFailAlloc_3789_; 
v_reuseFailAlloc_3789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3789_, 0, v___x_3780_);
v___x_3788_ = v_reuseFailAlloc_3789_;
goto v_reusejp_3787_;
}
v_reusejp_3787_:
{
return v___x_3788_;
}
}
}
else
{
lean_object* v_a_3792_; lean_object* v___x_3794_; uint8_t v_isShared_3795_; uint8_t v_isSharedCheck_3799_; 
v_a_3792_ = lean_ctor_get(v___x_3783_, 0);
v_isSharedCheck_3799_ = !lean_is_exclusive(v___x_3783_);
if (v_isSharedCheck_3799_ == 0)
{
v___x_3794_ = v___x_3783_;
v_isShared_3795_ = v_isSharedCheck_3799_;
goto v_resetjp_3793_;
}
else
{
lean_inc(v_a_3792_);
lean_dec(v___x_3783_);
v___x_3794_ = lean_box(0);
v_isShared_3795_ = v_isSharedCheck_3799_;
goto v_resetjp_3793_;
}
v_resetjp_3793_:
{
lean_object* v___x_3797_; 
if (v_isShared_3795_ == 0)
{
v___x_3797_ = v___x_3794_;
goto v_reusejp_3796_;
}
else
{
lean_object* v_reuseFailAlloc_3798_; 
v_reuseFailAlloc_3798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3798_, 0, v_a_3792_);
v___x_3797_ = v_reuseFailAlloc_3798_;
goto v_reusejp_3796_;
}
v_reusejp_3796_:
{
return v___x_3797_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3801_; lean_object* v___x_3803_; uint8_t v_isShared_3804_; uint8_t v_isSharedCheck_3808_; 
lean_del_object(v___x_3722_);
lean_dec_ref(v_depIdxs_3720_);
lean_dec_ref(v_ws_3719_);
lean_dec_ref(v_leanOpts_3709_);
lean_dec_ref(v_pkg_3708_);
v_a_3801_ = lean_ctor_get(v___x_3741_, 0);
v_isSharedCheck_3808_ = !lean_is_exclusive(v___x_3741_);
if (v_isSharedCheck_3808_ == 0)
{
v___x_3803_ = v___x_3741_;
v_isShared_3804_ = v_isSharedCheck_3808_;
goto v_resetjp_3802_;
}
else
{
lean_inc(v_a_3801_);
lean_dec(v___x_3741_);
v___x_3803_ = lean_box(0);
v_isShared_3804_ = v_isSharedCheck_3808_;
goto v_resetjp_3802_;
}
v_resetjp_3802_:
{
lean_object* v___x_3806_; 
if (v_isShared_3804_ == 0)
{
v___x_3806_ = v___x_3803_;
goto v_reusejp_3805_;
}
else
{
lean_object* v_reuseFailAlloc_3807_; 
v_reuseFailAlloc_3807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3807_, 0, v_a_3801_);
v___x_3806_ = v_reuseFailAlloc_3807_;
goto v_reusejp_3805_;
}
v_reusejp_3805_:
{
return v___x_3806_;
}
}
}
}
else
{
lean_object* v___x_3809_; lean_object* v___x_3810_; lean_object* v___x_3811_; uint8_t v___x_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; 
lean_inc(v_baseName_3737_);
lean_del_object(v___x_3722_);
lean_dec_ref(v_depIdxs_3720_);
lean_dec_ref(v_ws_3719_);
lean_dec(v___y_3715_);
lean_dec_ref(v_leanOpts_3709_);
lean_dec_ref(v_pkg_3708_);
v___x_3809_ = l_Lean_Name_toString(v_baseName_3737_, v___x_3718_);
v___x_3810_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_3811_ = lean_string_append(v___x_3809_, v___x_3810_);
v___x_3812_ = 3;
v___x_3813_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3813_, 0, v___x_3811_);
lean_ctor_set_uint8(v___x_3813_, sizeof(void*)*1, v___x_3812_);
lean_inc_ref(v___y_3716_);
v___x_3814_ = lean_apply_2(v___y_3716_, v___x_3813_, lean_box(0));
v___x_3815_ = lean_box(0);
v___x_3816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3816_, 0, v___x_3815_);
return v___x_3816_;
}
}
}
}
else
{
lean_object* v___x_3818_; lean_object* v___x_3819_; 
lean_dec_ref(v_leanOpts_3709_);
lean_dec_ref(v_pkg_3708_);
v___x_3818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3818_, 0, v_b_3714_);
lean_ctor_set(v___x_3818_, 1, v___y_3715_);
v___x_3819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3819_, 0, v___x_3818_);
return v___x_3819_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___boxed(lean_object* v_pkg_3820_, lean_object* v_leanOpts_3821_, lean_object* v_reconfigure_3822_, lean_object* v_as_3823_, lean_object* v_i_3824_, lean_object* v_stop_3825_, lean_object* v_b_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_){
_start:
{
uint8_t v_reconfigure_boxed_3830_; size_t v_i_boxed_3831_; size_t v_stop_boxed_3832_; lean_object* v_res_3833_; 
v_reconfigure_boxed_3830_ = lean_unbox(v_reconfigure_3822_);
v_i_boxed_3831_ = lean_unbox_usize(v_i_3824_);
lean_dec(v_i_3824_);
v_stop_boxed_3832_ = lean_unbox_usize(v_stop_3825_);
lean_dec(v_stop_3825_);
v_res_3833_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3820_, v_leanOpts_3821_, v_reconfigure_boxed_3830_, v_as_3823_, v_i_boxed_3831_, v_stop_boxed_3832_, v_b_3826_, v___y_3827_, v___y_3828_);
lean_dec_ref(v___y_3828_);
lean_dec_ref(v_as_3823_);
return v_res_3833_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(lean_object* v_leanOpts_3834_, uint8_t v_reconfigure_3835_, lean_object* v_ws_3836_, lean_object* v_i_3837_, lean_object* v_next_3838_, lean_object* v___y_3839_, lean_object* v___y_3840_){
_start:
{
lean_object* v_packages_3842_; lean_object* v_pkg_3843_; lean_object* v_ws_3845_; lean_object* v_depIdxs_3846_; lean_object* v___y_3847_; lean_object* v___y_3848_; lean_object* v_____x_3859_; lean_object* v___y_3860_; lean_object* v___y_3861_; lean_object* v_depConfigs_3864_; lean_object* v___x_3865_; lean_object* v___x_3866_; lean_object* v_s_3867_; lean_object* v___x_3868_; uint8_t v___x_3869_; 
v_packages_3842_ = lean_ctor_get(v_ws_3836_, 4);
v_pkg_3843_ = lean_array_fget(v_packages_3842_, v_i_3837_);
lean_dec(v_i_3837_);
v_depConfigs_3864_ = lean_ctor_get(v_pkg_3843_, 12);
v___x_3865_ = lean_array_get_size(v_depConfigs_3864_);
v___x_3866_ = lean_mk_empty_array_with_capacity(v___x_3865_);
lean_inc_ref(v___x_3866_);
lean_inc_ref(v_ws_3836_);
v_s_3867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_3867_, 0, v_ws_3836_);
lean_ctor_set(v_s_3867_, 1, v___x_3866_);
v___x_3868_ = lean_unsigned_to_nat(0u);
v___x_3869_ = lean_nat_dec_le(v___x_3865_, v___x_3865_);
if (v___x_3869_ == 0)
{
uint8_t v___x_3870_; 
v___x_3870_ = lean_nat_dec_lt(v___x_3868_, v___x_3865_);
if (v___x_3870_ == 0)
{
lean_object* v_ws_3871_; lean_object* v_packages_3872_; lean_object* v___x_3873_; uint8_t v___x_3874_; 
lean_dec_ref_known(v_s_3867_, 2);
v_ws_3871_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_3836_, v_pkg_3843_, v___x_3866_);
v_packages_3872_ = lean_ctor_get(v_ws_3871_, 4);
v___x_3873_ = lean_array_get_size(v_packages_3872_);
v___x_3874_ = lean_nat_dec_lt(v_next_3838_, v___x_3873_);
if (v___x_3874_ == 0)
{
lean_object* v___x_3875_; lean_object* v___x_3876_; 
lean_dec(v_next_3838_);
lean_dec_ref(v_leanOpts_3834_);
v___x_3875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3875_, 0, v_ws_3871_);
lean_ctor_set(v___x_3875_, 1, v___y_3839_);
v___x_3876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3876_, 0, v___x_3875_);
return v___x_3876_;
}
else
{
lean_object* v___x_3877_; lean_object* v___x_3878_; 
v___x_3877_ = lean_unsigned_to_nat(1u);
v___x_3878_ = lean_nat_add(v_next_3838_, v___x_3877_);
v_ws_3836_ = v_ws_3871_;
v_i_3837_ = v_next_3838_;
v_next_3838_ = v___x_3878_;
goto _start;
}
}
else
{
size_t v___x_3880_; size_t v___x_3881_; lean_object* v___x_3882_; 
lean_dec_ref(v___x_3866_);
lean_dec_ref(v_ws_3836_);
v___x_3880_ = lean_usize_of_nat(v___x_3865_);
v___x_3881_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_3834_);
lean_inc(v_pkg_3843_);
v___x_3882_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3843_, v_leanOpts_3834_, v_reconfigure_3835_, v_depConfigs_3864_, v___x_3880_, v___x_3881_, v_s_3867_, v___y_3839_, v___y_3840_);
if (lean_obj_tag(v___x_3882_) == 0)
{
lean_object* v_a_3883_; lean_object* v_fst_3884_; lean_object* v_snd_3885_; 
v_a_3883_ = lean_ctor_get(v___x_3882_, 0);
lean_inc(v_a_3883_);
lean_dec_ref_known(v___x_3882_, 1);
v_fst_3884_ = lean_ctor_get(v_a_3883_, 0);
lean_inc(v_fst_3884_);
v_snd_3885_ = lean_ctor_get(v_a_3883_, 1);
lean_inc(v_snd_3885_);
lean_dec(v_a_3883_);
v_____x_3859_ = v_fst_3884_;
v___y_3860_ = v_snd_3885_;
v___y_3861_ = v___y_3840_;
goto v___jp_3858_;
}
else
{
lean_object* v_a_3886_; lean_object* v___x_3888_; uint8_t v_isShared_3889_; uint8_t v_isSharedCheck_3893_; 
lean_dec(v_pkg_3843_);
lean_dec(v_next_3838_);
lean_dec_ref(v_leanOpts_3834_);
v_a_3886_ = lean_ctor_get(v___x_3882_, 0);
v_isSharedCheck_3893_ = !lean_is_exclusive(v___x_3882_);
if (v_isSharedCheck_3893_ == 0)
{
v___x_3888_ = v___x_3882_;
v_isShared_3889_ = v_isSharedCheck_3893_;
goto v_resetjp_3887_;
}
else
{
lean_inc(v_a_3886_);
lean_dec(v___x_3882_);
v___x_3888_ = lean_box(0);
v_isShared_3889_ = v_isSharedCheck_3893_;
goto v_resetjp_3887_;
}
v_resetjp_3887_:
{
lean_object* v___x_3891_; 
if (v_isShared_3889_ == 0)
{
v___x_3891_ = v___x_3888_;
goto v_reusejp_3890_;
}
else
{
lean_object* v_reuseFailAlloc_3892_; 
v_reuseFailAlloc_3892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3892_, 0, v_a_3886_);
v___x_3891_ = v_reuseFailAlloc_3892_;
goto v_reusejp_3890_;
}
v_reusejp_3890_:
{
return v___x_3891_;
}
}
}
}
}
else
{
uint8_t v___x_3894_; 
v___x_3894_ = lean_nat_dec_lt(v___x_3868_, v___x_3865_);
if (v___x_3894_ == 0)
{
lean_dec_ref_known(v_s_3867_, 2);
v_ws_3845_ = v_ws_3836_;
v_depIdxs_3846_ = v___x_3866_;
v___y_3847_ = v___y_3839_;
v___y_3848_ = v___y_3840_;
goto v___jp_3844_;
}
else
{
size_t v___x_3895_; size_t v___x_3896_; lean_object* v___x_3897_; 
lean_dec_ref(v___x_3866_);
lean_dec_ref(v_ws_3836_);
v___x_3895_ = lean_usize_of_nat(v___x_3865_);
v___x_3896_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_3834_);
lean_inc(v_pkg_3843_);
v___x_3897_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3843_, v_leanOpts_3834_, v_reconfigure_3835_, v_depConfigs_3864_, v___x_3895_, v___x_3896_, v_s_3867_, v___y_3839_, v___y_3840_);
if (lean_obj_tag(v___x_3897_) == 0)
{
lean_object* v_a_3898_; lean_object* v_fst_3899_; lean_object* v_snd_3900_; 
v_a_3898_ = lean_ctor_get(v___x_3897_, 0);
lean_inc(v_a_3898_);
lean_dec_ref_known(v___x_3897_, 1);
v_fst_3899_ = lean_ctor_get(v_a_3898_, 0);
lean_inc(v_fst_3899_);
v_snd_3900_ = lean_ctor_get(v_a_3898_, 1);
lean_inc(v_snd_3900_);
lean_dec(v_a_3898_);
v_____x_3859_ = v_fst_3899_;
v___y_3860_ = v_snd_3900_;
v___y_3861_ = v___y_3840_;
goto v___jp_3858_;
}
else
{
lean_object* v_a_3901_; lean_object* v___x_3903_; uint8_t v_isShared_3904_; uint8_t v_isSharedCheck_3908_; 
lean_dec(v_pkg_3843_);
lean_dec(v_next_3838_);
lean_dec_ref(v_leanOpts_3834_);
v_a_3901_ = lean_ctor_get(v___x_3897_, 0);
v_isSharedCheck_3908_ = !lean_is_exclusive(v___x_3897_);
if (v_isSharedCheck_3908_ == 0)
{
v___x_3903_ = v___x_3897_;
v_isShared_3904_ = v_isSharedCheck_3908_;
goto v_resetjp_3902_;
}
else
{
lean_inc(v_a_3901_);
lean_dec(v___x_3897_);
v___x_3903_ = lean_box(0);
v_isShared_3904_ = v_isSharedCheck_3908_;
goto v_resetjp_3902_;
}
v_resetjp_3902_:
{
lean_object* v___x_3906_; 
if (v_isShared_3904_ == 0)
{
v___x_3906_ = v___x_3903_;
goto v_reusejp_3905_;
}
else
{
lean_object* v_reuseFailAlloc_3907_; 
v_reuseFailAlloc_3907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3907_, 0, v_a_3901_);
v___x_3906_ = v_reuseFailAlloc_3907_;
goto v_reusejp_3905_;
}
v_reusejp_3905_:
{
return v___x_3906_;
}
}
}
}
}
v___jp_3844_:
{
lean_object* v_ws_3849_; lean_object* v_packages_3850_; lean_object* v___x_3851_; uint8_t v___x_3852_; 
v_ws_3849_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_3845_, v_pkg_3843_, v_depIdxs_3846_);
v_packages_3850_ = lean_ctor_get(v_ws_3849_, 4);
v___x_3851_ = lean_array_get_size(v_packages_3850_);
v___x_3852_ = lean_nat_dec_lt(v_next_3838_, v___x_3851_);
if (v___x_3852_ == 0)
{
lean_object* v___x_3853_; lean_object* v___x_3854_; 
lean_dec(v_next_3838_);
lean_dec_ref(v_leanOpts_3834_);
v___x_3853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3853_, 0, v_ws_3849_);
lean_ctor_set(v___x_3853_, 1, v___y_3847_);
v___x_3854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3854_, 0, v___x_3853_);
return v___x_3854_;
}
else
{
lean_object* v___x_3855_; lean_object* v___x_3856_; 
v___x_3855_ = lean_unsigned_to_nat(1u);
v___x_3856_ = lean_nat_add(v_next_3838_, v___x_3855_);
v_ws_3836_ = v_ws_3849_;
v_i_3837_ = v_next_3838_;
v_next_3838_ = v___x_3856_;
v___y_3839_ = v___y_3847_;
v___y_3840_ = v___y_3848_;
goto _start;
}
}
v___jp_3858_:
{
lean_object* v_ws_3862_; lean_object* v_depIdxs_3863_; 
v_ws_3862_ = lean_ctor_get(v_____x_3859_, 0);
lean_inc_ref(v_ws_3862_);
v_depIdxs_3863_ = lean_ctor_get(v_____x_3859_, 1);
lean_inc_ref(v_depIdxs_3863_);
lean_dec_ref(v_____x_3859_);
v_ws_3845_ = v_ws_3862_;
v_depIdxs_3846_ = v_depIdxs_3863_;
v___y_3847_ = v___y_3860_;
v___y_3848_ = v___y_3861_;
goto v___jp_3844_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg___boxed(lean_object* v_leanOpts_3909_, lean_object* v_reconfigure_3910_, lean_object* v_ws_3911_, lean_object* v_i_3912_, lean_object* v_next_3913_, lean_object* v___y_3914_, lean_object* v___y_3915_, lean_object* v___y_3916_){
_start:
{
uint8_t v_reconfigure_boxed_3917_; lean_object* v_res_3918_; 
v_reconfigure_boxed_3917_ = lean_unbox(v_reconfigure_3910_);
v_res_3918_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_3909_, v_reconfigure_boxed_3917_, v_ws_3911_, v_i_3912_, v_next_3913_, v___y_3914_, v___y_3915_);
lean_dec_ref(v___y_3915_);
return v_res_3918_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(lean_object* v_n_3919_, lean_object* v_f_3920_, lean_object* v_xs_3921_, lean_object* v_k_3922_, lean_object* v_acc_3923_, lean_object* v___y_3924_, lean_object* v___y_3925_){
_start:
{
uint8_t v___x_3927_; 
v___x_3927_ = lean_nat_dec_lt(v_k_3922_, v_n_3919_);
if (v___x_3927_ == 0)
{
lean_object* v___x_3928_; lean_object* v___x_3929_; 
lean_dec(v_k_3922_);
lean_dec_ref(v_f_3920_);
v___x_3928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3928_, 0, v_acc_3923_);
lean_ctor_set(v___x_3928_, 1, v___y_3924_);
v___x_3929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3929_, 0, v___x_3928_);
return v___x_3929_;
}
else
{
lean_object* v___x_3930_; lean_object* v___x_3931_; 
v___x_3930_ = lean_array_fget_borrowed(v_xs_3921_, v_k_3922_);
lean_inc_ref(v_f_3920_);
lean_inc_ref(v___y_3925_);
lean_inc(v___x_3930_);
v___x_3931_ = lean_apply_4(v_f_3920_, v___x_3930_, v___y_3924_, v___y_3925_, lean_box(0));
if (lean_obj_tag(v___x_3931_) == 0)
{
lean_object* v_a_3932_; lean_object* v_fst_3933_; lean_object* v_snd_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; lean_object* v___x_3937_; 
v_a_3932_ = lean_ctor_get(v___x_3931_, 0);
lean_inc(v_a_3932_);
lean_dec_ref_known(v___x_3931_, 1);
v_fst_3933_ = lean_ctor_get(v_a_3932_, 0);
lean_inc(v_fst_3933_);
v_snd_3934_ = lean_ctor_get(v_a_3932_, 1);
lean_inc(v_snd_3934_);
lean_dec(v_a_3932_);
v___x_3935_ = lean_unsigned_to_nat(1u);
v___x_3936_ = lean_nat_add(v_k_3922_, v___x_3935_);
lean_dec(v_k_3922_);
v___x_3937_ = lean_array_push(v_acc_3923_, v_fst_3933_);
v_k_3922_ = v___x_3936_;
v_acc_3923_ = v___x_3937_;
v___y_3924_ = v_snd_3934_;
goto _start;
}
else
{
lean_object* v_a_3939_; lean_object* v___x_3941_; uint8_t v_isShared_3942_; uint8_t v_isSharedCheck_3946_; 
lean_dec_ref(v_acc_3923_);
lean_dec(v_k_3922_);
lean_dec_ref(v_f_3920_);
v_a_3939_ = lean_ctor_get(v___x_3931_, 0);
v_isSharedCheck_3946_ = !lean_is_exclusive(v___x_3931_);
if (v_isSharedCheck_3946_ == 0)
{
v___x_3941_ = v___x_3931_;
v_isShared_3942_ = v_isSharedCheck_3946_;
goto v_resetjp_3940_;
}
else
{
lean_inc(v_a_3939_);
lean_dec(v___x_3931_);
v___x_3941_ = lean_box(0);
v_isShared_3942_ = v_isSharedCheck_3946_;
goto v_resetjp_3940_;
}
v_resetjp_3940_:
{
lean_object* v___x_3944_; 
if (v_isShared_3942_ == 0)
{
v___x_3944_ = v___x_3941_;
goto v_reusejp_3943_;
}
else
{
lean_object* v_reuseFailAlloc_3945_; 
v_reuseFailAlloc_3945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3945_, 0, v_a_3939_);
v___x_3944_ = v_reuseFailAlloc_3945_;
goto v_reusejp_3943_;
}
v_reusejp_3943_:
{
return v___x_3944_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg___boxed(lean_object* v_n_3947_, lean_object* v_f_3948_, lean_object* v_xs_3949_, lean_object* v_k_3950_, lean_object* v_acc_3951_, lean_object* v___y_3952_, lean_object* v___y_3953_, lean_object* v___y_3954_){
_start:
{
lean_object* v_res_3955_; 
v_res_3955_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v_n_3947_, v_f_3948_, v_xs_3949_, v_k_3950_, v_acc_3951_, v___y_3952_, v___y_3953_);
lean_dec_ref(v___y_3953_);
lean_dec_ref(v_xs_3949_);
lean_dec(v_n_3947_);
return v_res_3955_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(lean_object* v_upperBound_3956_, lean_object* v_fst_3957_, lean_object* v___x_3958_, lean_object* v_leanOpts_3959_, lean_object* v_a_3960_, lean_object* v_b_3961_, lean_object* v___y_3962_, lean_object* v___y_3963_){
_start:
{
lean_object* v_fst_3966_; lean_object* v_snd_3967_; uint8_t v___x_3971_; 
v___x_3971_ = lean_nat_dec_lt(v_a_3960_, v_upperBound_3956_);
if (v___x_3971_ == 0)
{
lean_object* v___x_3972_; lean_object* v___x_3973_; 
lean_dec(v_a_3960_);
lean_dec_ref(v_leanOpts_3959_);
v___x_3972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3972_, 0, v_b_3961_);
lean_ctor_set(v___x_3972_, 1, v___y_3962_);
v___x_3973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3973_, 0, v___x_3972_);
return v___x_3973_;
}
else
{
lean_object* v___x_3974_; lean_object* v___x_3975_; 
v___x_3974_ = lean_array_fget_borrowed(v_fst_3957_, v_a_3960_);
lean_inc(v___x_3974_);
v___x_3975_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v___x_3974_, v___y_3962_, v___y_3963_);
if (lean_obj_tag(v___x_3975_) == 0)
{
lean_object* v_a_3976_; lean_object* v___x_3978_; uint8_t v_isShared_3979_; uint8_t v_isSharedCheck_4029_; 
v_a_3976_ = lean_ctor_get(v___x_3975_, 0);
v_isSharedCheck_4029_ = !lean_is_exclusive(v___x_3975_);
if (v_isSharedCheck_4029_ == 0)
{
v___x_3978_ = v___x_3975_;
v_isShared_3979_ = v_isSharedCheck_4029_;
goto v_resetjp_3977_;
}
else
{
lean_inc(v_a_3976_);
lean_dec(v___x_3975_);
v___x_3978_ = lean_box(0);
v_isShared_3979_ = v_isSharedCheck_4029_;
goto v_resetjp_3977_;
}
v_resetjp_3977_:
{
lean_object* v_snd_3980_; lean_object* v___x_3981_; lean_object* v_opts_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; 
v_snd_3980_ = lean_ctor_get(v_a_3976_, 1);
lean_inc(v_snd_3980_);
lean_dec(v_a_3976_);
v___x_3981_ = lean_array_fget_borrowed(v___x_3958_, v_a_3960_);
v_opts_3982_ = lean_ctor_get(v___x_3981_, 4);
v___x_3983_ = lean_unsigned_to_nat(0u);
v___x_3984_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v_leanOpts_3959_);
lean_inc(v_opts_3982_);
lean_inc(v___x_3974_);
v___x_3985_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_b_3961_, v___x_3974_, v_opts_3982_, v_leanOpts_3959_, v___x_3971_, v___x_3984_);
if (lean_obj_tag(v___x_3985_) == 0)
{
lean_object* v_a_3986_; lean_object* v_a_3987_; lean_object* v___x_3988_; uint8_t v___x_3989_; 
lean_del_object(v___x_3978_);
v_a_3986_ = lean_ctor_get(v___x_3985_, 0);
lean_inc(v_a_3986_);
v_a_3987_ = lean_ctor_get(v___x_3985_, 1);
lean_inc(v_a_3987_);
lean_dec_ref_known(v___x_3985_, 2);
v___x_3988_ = lean_array_get_size(v_a_3987_);
v___x_3989_ = lean_nat_dec_lt(v___x_3983_, v___x_3988_);
if (v___x_3989_ == 0)
{
lean_dec(v_a_3987_);
v_fst_3966_ = v_a_3986_;
v_snd_3967_ = v_snd_3980_;
goto v___jp_3965_;
}
else
{
lean_object* v___x_3990_; size_t v___x_3991_; size_t v___x_3992_; lean_object* v___x_3993_; 
v___x_3990_ = lean_box(0);
v___x_3991_ = ((size_t)0ULL);
v___x_3992_ = lean_usize_of_nat(v___x_3988_);
v___x_3993_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3987_, v___x_3991_, v___x_3992_, v___x_3990_, v___y_3963_);
lean_dec(v_a_3987_);
if (lean_obj_tag(v___x_3993_) == 0)
{
lean_dec_ref_known(v___x_3993_, 1);
v_fst_3966_ = v_a_3986_;
v_snd_3967_ = v_snd_3980_;
goto v___jp_3965_;
}
else
{
lean_object* v_a_3994_; lean_object* v___x_3996_; uint8_t v_isShared_3997_; uint8_t v_isSharedCheck_4001_; 
lean_dec(v_a_3986_);
lean_dec(v_snd_3980_);
lean_dec(v_a_3960_);
lean_dec_ref(v_leanOpts_3959_);
v_a_3994_ = lean_ctor_get(v___x_3993_, 0);
v_isSharedCheck_4001_ = !lean_is_exclusive(v___x_3993_);
if (v_isSharedCheck_4001_ == 0)
{
v___x_3996_ = v___x_3993_;
v_isShared_3997_ = v_isSharedCheck_4001_;
goto v_resetjp_3995_;
}
else
{
lean_inc(v_a_3994_);
lean_dec(v___x_3993_);
v___x_3996_ = lean_box(0);
v_isShared_3997_ = v_isSharedCheck_4001_;
goto v_resetjp_3995_;
}
v_resetjp_3995_:
{
lean_object* v___x_3999_; 
if (v_isShared_3997_ == 0)
{
v___x_3999_ = v___x_3996_;
goto v_reusejp_3998_;
}
else
{
lean_object* v_reuseFailAlloc_4000_; 
v_reuseFailAlloc_4000_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4000_, 0, v_a_3994_);
v___x_3999_ = v_reuseFailAlloc_4000_;
goto v_reusejp_3998_;
}
v_reusejp_3998_:
{
return v___x_3999_;
}
}
}
}
}
else
{
lean_object* v_a_4002_; lean_object* v___x_4003_; uint8_t v___x_4004_; 
lean_dec(v_snd_3980_);
lean_dec(v_a_3960_);
lean_dec_ref(v_leanOpts_3959_);
v_a_4002_ = lean_ctor_get(v___x_3985_, 1);
lean_inc(v_a_4002_);
lean_dec_ref_known(v___x_3985_, 2);
v___x_4003_ = lean_array_get_size(v_a_4002_);
v___x_4004_ = lean_nat_dec_lt(v___x_3983_, v___x_4003_);
if (v___x_4004_ == 0)
{
lean_object* v___x_4005_; lean_object* v___x_4007_; 
lean_dec(v_a_4002_);
v___x_4005_ = lean_box(0);
if (v_isShared_3979_ == 0)
{
lean_ctor_set_tag(v___x_3978_, 1);
lean_ctor_set(v___x_3978_, 0, v___x_4005_);
v___x_4007_ = v___x_3978_;
goto v_reusejp_4006_;
}
else
{
lean_object* v_reuseFailAlloc_4008_; 
v_reuseFailAlloc_4008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4008_, 0, v___x_4005_);
v___x_4007_ = v_reuseFailAlloc_4008_;
goto v_reusejp_4006_;
}
v_reusejp_4006_:
{
return v___x_4007_;
}
}
else
{
lean_object* v___x_4009_; size_t v___x_4010_; size_t v___x_4011_; lean_object* v___x_4012_; 
lean_del_object(v___x_3978_);
v___x_4009_ = lean_box(0);
v___x_4010_ = ((size_t)0ULL);
v___x_4011_ = lean_usize_of_nat(v___x_4003_);
v___x_4012_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4002_, v___x_4010_, v___x_4011_, v___x_4009_, v___y_3963_);
lean_dec(v_a_4002_);
if (lean_obj_tag(v___x_4012_) == 0)
{
lean_object* v___x_4014_; uint8_t v_isShared_4015_; uint8_t v_isSharedCheck_4019_; 
v_isSharedCheck_4019_ = !lean_is_exclusive(v___x_4012_);
if (v_isSharedCheck_4019_ == 0)
{
lean_object* v_unused_4020_; 
v_unused_4020_ = lean_ctor_get(v___x_4012_, 0);
lean_dec(v_unused_4020_);
v___x_4014_ = v___x_4012_;
v_isShared_4015_ = v_isSharedCheck_4019_;
goto v_resetjp_4013_;
}
else
{
lean_dec(v___x_4012_);
v___x_4014_ = lean_box(0);
v_isShared_4015_ = v_isSharedCheck_4019_;
goto v_resetjp_4013_;
}
v_resetjp_4013_:
{
lean_object* v___x_4017_; 
if (v_isShared_4015_ == 0)
{
lean_ctor_set_tag(v___x_4014_, 1);
lean_ctor_set(v___x_4014_, 0, v___x_4009_);
v___x_4017_ = v___x_4014_;
goto v_reusejp_4016_;
}
else
{
lean_object* v_reuseFailAlloc_4018_; 
v_reuseFailAlloc_4018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4018_, 0, v___x_4009_);
v___x_4017_ = v_reuseFailAlloc_4018_;
goto v_reusejp_4016_;
}
v_reusejp_4016_:
{
return v___x_4017_;
}
}
}
else
{
lean_object* v_a_4021_; lean_object* v___x_4023_; uint8_t v_isShared_4024_; uint8_t v_isSharedCheck_4028_; 
v_a_4021_ = lean_ctor_get(v___x_4012_, 0);
v_isSharedCheck_4028_ = !lean_is_exclusive(v___x_4012_);
if (v_isSharedCheck_4028_ == 0)
{
v___x_4023_ = v___x_4012_;
v_isShared_4024_ = v_isSharedCheck_4028_;
goto v_resetjp_4022_;
}
else
{
lean_inc(v_a_4021_);
lean_dec(v___x_4012_);
v___x_4023_ = lean_box(0);
v_isShared_4024_ = v_isSharedCheck_4028_;
goto v_resetjp_4022_;
}
v_resetjp_4022_:
{
lean_object* v___x_4026_; 
if (v_isShared_4024_ == 0)
{
v___x_4026_ = v___x_4023_;
goto v_reusejp_4025_;
}
else
{
lean_object* v_reuseFailAlloc_4027_; 
v_reuseFailAlloc_4027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4027_, 0, v_a_4021_);
v___x_4026_ = v_reuseFailAlloc_4027_;
goto v_reusejp_4025_;
}
v_reusejp_4025_:
{
return v___x_4026_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4030_; lean_object* v___x_4032_; uint8_t v_isShared_4033_; uint8_t v_isSharedCheck_4037_; 
lean_dec_ref(v_b_3961_);
lean_dec(v_a_3960_);
lean_dec_ref(v_leanOpts_3959_);
v_a_4030_ = lean_ctor_get(v___x_3975_, 0);
v_isSharedCheck_4037_ = !lean_is_exclusive(v___x_3975_);
if (v_isSharedCheck_4037_ == 0)
{
v___x_4032_ = v___x_3975_;
v_isShared_4033_ = v_isSharedCheck_4037_;
goto v_resetjp_4031_;
}
else
{
lean_inc(v_a_4030_);
lean_dec(v___x_3975_);
v___x_4032_ = lean_box(0);
v_isShared_4033_ = v_isSharedCheck_4037_;
goto v_resetjp_4031_;
}
v_resetjp_4031_:
{
lean_object* v___x_4035_; 
if (v_isShared_4033_ == 0)
{
v___x_4035_ = v___x_4032_;
goto v_reusejp_4034_;
}
else
{
lean_object* v_reuseFailAlloc_4036_; 
v_reuseFailAlloc_4036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4036_, 0, v_a_4030_);
v___x_4035_ = v_reuseFailAlloc_4036_;
goto v_reusejp_4034_;
}
v_reusejp_4034_:
{
return v___x_4035_;
}
}
}
}
v___jp_3965_:
{
lean_object* v___x_3968_; lean_object* v___x_3969_; 
v___x_3968_ = lean_unsigned_to_nat(1u);
v___x_3969_ = lean_nat_add(v_a_3960_, v___x_3968_);
lean_dec(v_a_3960_);
v_a_3960_ = v___x_3969_;
v_b_3961_ = v_fst_3966_;
v___y_3962_ = v_snd_3967_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg___boxed(lean_object* v_upperBound_4038_, lean_object* v_fst_4039_, lean_object* v___x_4040_, lean_object* v_leanOpts_4041_, lean_object* v_a_4042_, lean_object* v_b_4043_, lean_object* v___y_4044_, lean_object* v___y_4045_, lean_object* v___y_4046_){
_start:
{
lean_object* v_res_4047_; 
v_res_4047_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v_upperBound_4038_, v_fst_4039_, v___x_4040_, v_leanOpts_4041_, v_a_4042_, v_b_4043_, v___y_4044_, v___y_4045_);
lean_dec_ref(v___y_4045_);
lean_dec_ref(v___x_4040_);
lean_dec_ref(v_fst_4039_);
lean_dec(v_upperBound_4038_);
return v_res_4047_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(lean_object* v_a_4048_, lean_object* v_b_4049_){
_start:
{
lean_object* v_next_4050_; 
v_next_4050_ = lean_ctor_get(v_a_4048_, 0);
lean_inc(v_next_4050_);
if (lean_obj_tag(v_next_4050_) == 0)
{
lean_dec_ref(v_a_4048_);
return v_b_4049_;
}
else
{
lean_object* v_upperBound_4051_; lean_object* v___x_4053_; uint8_t v_isShared_4054_; uint8_t v_isSharedCheck_4071_; 
v_upperBound_4051_ = lean_ctor_get(v_a_4048_, 1);
v_isSharedCheck_4071_ = !lean_is_exclusive(v_a_4048_);
if (v_isSharedCheck_4071_ == 0)
{
lean_object* v_unused_4072_; 
v_unused_4072_ = lean_ctor_get(v_a_4048_, 0);
lean_dec(v_unused_4072_);
v___x_4053_ = v_a_4048_;
v_isShared_4054_ = v_isSharedCheck_4071_;
goto v_resetjp_4052_;
}
else
{
lean_inc(v_upperBound_4051_);
lean_dec(v_a_4048_);
v___x_4053_ = lean_box(0);
v_isShared_4054_ = v_isSharedCheck_4071_;
goto v_resetjp_4052_;
}
v_resetjp_4052_:
{
lean_object* v_val_4055_; lean_object* v___x_4057_; uint8_t v_isShared_4058_; uint8_t v_isSharedCheck_4070_; 
v_val_4055_ = lean_ctor_get(v_next_4050_, 0);
v_isSharedCheck_4070_ = !lean_is_exclusive(v_next_4050_);
if (v_isSharedCheck_4070_ == 0)
{
v___x_4057_ = v_next_4050_;
v_isShared_4058_ = v_isSharedCheck_4070_;
goto v_resetjp_4056_;
}
else
{
lean_inc(v_val_4055_);
lean_dec(v_next_4050_);
v___x_4057_ = lean_box(0);
v_isShared_4058_ = v_isSharedCheck_4070_;
goto v_resetjp_4056_;
}
v_resetjp_4056_:
{
uint8_t v___x_4059_; 
v___x_4059_ = lean_nat_dec_lt(v_val_4055_, v_upperBound_4051_);
if (v___x_4059_ == 0)
{
lean_del_object(v___x_4057_);
lean_dec(v_val_4055_);
lean_del_object(v___x_4053_);
lean_dec(v_upperBound_4051_);
return v_b_4049_;
}
else
{
lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4063_; 
v___x_4060_ = lean_unsigned_to_nat(1u);
v___x_4061_ = lean_nat_add(v_val_4055_, v___x_4060_);
if (v_isShared_4058_ == 0)
{
lean_ctor_set(v___x_4057_, 0, v___x_4061_);
v___x_4063_ = v___x_4057_;
goto v_reusejp_4062_;
}
else
{
lean_object* v_reuseFailAlloc_4069_; 
v_reuseFailAlloc_4069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4069_, 0, v___x_4061_);
v___x_4063_ = v_reuseFailAlloc_4069_;
goto v_reusejp_4062_;
}
v_reusejp_4062_:
{
lean_object* v___x_4065_; 
if (v_isShared_4054_ == 0)
{
lean_ctor_set(v___x_4053_, 0, v___x_4063_);
v___x_4065_ = v___x_4053_;
goto v_reusejp_4064_;
}
else
{
lean_object* v_reuseFailAlloc_4068_; 
v_reuseFailAlloc_4068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4068_, 0, v___x_4063_);
lean_ctor_set(v_reuseFailAlloc_4068_, 1, v_upperBound_4051_);
v___x_4065_ = v_reuseFailAlloc_4068_;
goto v_reusejp_4064_;
}
v_reusejp_4064_:
{
lean_object* v___x_4066_; 
v___x_4066_ = lean_array_push(v_b_4049_, v_val_4055_);
v_a_4048_ = v___x_4065_;
v_b_4049_ = v___x_4066_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore(lean_object* v_ws_4075_, lean_object* v_toUpdate_4076_, lean_object* v_leanOpts_4077_, uint8_t v_updateToolchain_4078_, lean_object* v_a_4079_){
_start:
{
lean_object* v___x_4081_; lean_object* v___x_4082_; 
v___x_4081_ = lean_box(1);
v___x_4082_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_4079_, v_ws_4075_, v_toUpdate_4076_, v___x_4081_);
if (lean_obj_tag(v___x_4082_) == 0)
{
lean_object* v_a_4083_; lean_object* v_snd_4084_; lean_object* v_packages_4085_; lean_object* v___x_4086_; lean_object* v___x_4087_; lean_object* v_baseName_4088_; lean_object* v_depConfigs_4089_; lean_object* v___f_4090_; lean_object* v___x_4091_; lean_object* v___x_4092_; lean_object* v___x_4093_; lean_object* v___x_4094_; 
v_a_4083_ = lean_ctor_get(v___x_4082_, 0);
lean_inc(v_a_4083_);
lean_dec_ref_known(v___x_4082_, 1);
v_snd_4084_ = lean_ctor_get(v_a_4083_, 1);
lean_inc(v_snd_4084_);
lean_dec(v_a_4083_);
v_packages_4085_ = lean_ctor_get(v_ws_4075_, 4);
v___x_4086_ = lean_unsigned_to_nat(0u);
v___x_4087_ = lean_array_fget_borrowed(v_packages_4085_, v___x_4086_);
v_baseName_4088_ = lean_ctor_get(v___x_4087_, 1);
v_depConfigs_4089_ = lean_ctor_get(v___x_4087_, 12);
lean_inc(v___x_4087_);
lean_inc_ref(v_ws_4075_);
lean_inc(v_baseName_4088_);
v___f_4090_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed), 7, 3);
lean_closure_set(v___f_4090_, 0, v_baseName_4088_);
lean_closure_set(v___f_4090_, 1, v_ws_4075_);
lean_closure_set(v___f_4090_, 2, v___x_4087_);
v___x_4091_ = lean_array_get_size(v_depConfigs_4089_);
lean_inc_ref(v_depConfigs_4089_);
v___x_4092_ = l_Array_reverse___redArg(v_depConfigs_4089_);
v___x_4093_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0));
v___x_4094_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v___x_4091_, v___f_4090_, v___x_4092_, v___x_4086_, v___x_4093_, v_snd_4084_, v_a_4079_);
if (lean_obj_tag(v___x_4094_) == 0)
{
lean_object* v_a_4095_; lean_object* v_fst_4096_; lean_object* v_snd_4097_; lean_object* v___x_4099_; uint8_t v_isShared_4100_; uint8_t v_isSharedCheck_4172_; 
v_a_4095_ = lean_ctor_get(v___x_4094_, 0);
lean_inc(v_a_4095_);
lean_dec_ref_known(v___x_4094_, 1);
v_fst_4096_ = lean_ctor_get(v_a_4095_, 0);
v_snd_4097_ = lean_ctor_get(v_a_4095_, 1);
v_isSharedCheck_4172_ = !lean_is_exclusive(v_a_4095_);
if (v_isSharedCheck_4172_ == 0)
{
v___x_4099_ = v_a_4095_;
v_isShared_4100_ = v_isSharedCheck_4172_;
goto v_resetjp_4098_;
}
else
{
lean_inc(v_snd_4097_);
lean_inc(v_fst_4096_);
lean_dec(v_a_4095_);
v___x_4099_ = lean_box(0);
v_isShared_4100_ = v_isSharedCheck_4172_;
goto v_resetjp_4098_;
}
v_resetjp_4098_:
{
lean_object* v___y_4102_; 
if (v_updateToolchain_4078_ == 0)
{
v___y_4102_ = v_a_4079_;
goto v___jp_4101_;
}
else
{
lean_object* v___x_4163_; 
lean_inc_ref(v_ws_4075_);
v___x_4163_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_4079_, v_ws_4075_, v_fst_4096_);
if (lean_obj_tag(v___x_4163_) == 0)
{
lean_dec_ref_known(v___x_4163_, 1);
v___y_4102_ = v_a_4079_;
goto v___jp_4101_;
}
else
{
lean_object* v_a_4164_; lean_object* v___x_4166_; uint8_t v_isShared_4167_; uint8_t v_isSharedCheck_4171_; 
lean_del_object(v___x_4099_);
lean_dec(v_snd_4097_);
lean_dec(v_fst_4096_);
lean_dec_ref(v___x_4092_);
lean_dec_ref(v_leanOpts_4077_);
lean_dec_ref(v_ws_4075_);
v_a_4164_ = lean_ctor_get(v___x_4163_, 0);
v_isSharedCheck_4171_ = !lean_is_exclusive(v___x_4163_);
if (v_isSharedCheck_4171_ == 0)
{
v___x_4166_ = v___x_4163_;
v_isShared_4167_ = v_isSharedCheck_4171_;
goto v_resetjp_4165_;
}
else
{
lean_inc(v_a_4164_);
lean_dec(v___x_4163_);
v___x_4166_ = lean_box(0);
v_isShared_4167_ = v_isSharedCheck_4171_;
goto v_resetjp_4165_;
}
v_resetjp_4165_:
{
lean_object* v___x_4169_; 
if (v_isShared_4167_ == 0)
{
v___x_4169_ = v___x_4166_;
goto v_reusejp_4168_;
}
else
{
lean_object* v_reuseFailAlloc_4170_; 
v_reuseFailAlloc_4170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4170_, 0, v_a_4164_);
v___x_4169_ = v_reuseFailAlloc_4170_;
goto v_reusejp_4168_;
}
v_reusejp_4168_:
{
return v___x_4169_;
}
}
}
}
v___jp_4101_:
{
lean_object* v___x_4103_; lean_object* v___x_4104_; 
v___x_4103_ = lean_array_get_size(v_packages_4085_);
lean_inc_ref(v_leanOpts_4077_);
v___x_4104_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v___x_4091_, v_fst_4096_, v___x_4092_, v_leanOpts_4077_, v___x_4086_, v_ws_4075_, v_snd_4097_, v___y_4102_);
lean_dec_ref(v___x_4092_);
lean_dec(v_fst_4096_);
if (lean_obj_tag(v___x_4104_) == 0)
{
lean_object* v_a_4105_; lean_object* v___x_4107_; uint8_t v_isShared_4108_; uint8_t v_isSharedCheck_4154_; 
v_a_4105_ = lean_ctor_get(v___x_4104_, 0);
v_isSharedCheck_4154_ = !lean_is_exclusive(v___x_4104_);
if (v_isSharedCheck_4154_ == 0)
{
v___x_4107_ = v___x_4104_;
v_isShared_4108_ = v_isSharedCheck_4154_;
goto v_resetjp_4106_;
}
else
{
lean_inc(v_a_4105_);
lean_dec(v___x_4104_);
v___x_4107_ = lean_box(0);
v_isShared_4108_ = v_isSharedCheck_4154_;
goto v_resetjp_4106_;
}
v_resetjp_4106_:
{
lean_object* v_fst_4109_; lean_object* v_snd_4110_; lean_object* v___x_4112_; uint8_t v_isShared_4113_; uint8_t v_isSharedCheck_4153_; 
v_fst_4109_ = lean_ctor_get(v_a_4105_, 0);
v_snd_4110_ = lean_ctor_get(v_a_4105_, 1);
v_isSharedCheck_4153_ = !lean_is_exclusive(v_a_4105_);
if (v_isSharedCheck_4153_ == 0)
{
v___x_4112_ = v_a_4105_;
v_isShared_4113_ = v_isSharedCheck_4153_;
goto v_resetjp_4111_;
}
else
{
lean_inc(v_snd_4110_);
lean_inc(v_fst_4109_);
lean_dec(v_a_4105_);
v___x_4112_ = lean_box(0);
v_isShared_4113_ = v_isSharedCheck_4153_;
goto v_resetjp_4111_;
}
v_resetjp_4111_:
{
lean_object* v_packages_4114_; lean_object* v___x_4115_; lean_object* v___x_4116_; lean_object* v___x_4117_; lean_object* v___x_4119_; 
v_packages_4114_ = lean_ctor_get(v_fst_4109_, 4);
v___x_4115_ = lean_array_get_size(v_packages_4114_);
v___x_4116_ = lean_array_fget(v_packages_4114_, v___x_4086_);
v___x_4117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4117_, 0, v___x_4103_);
if (v_isShared_4100_ == 0)
{
lean_ctor_set(v___x_4099_, 1, v___x_4115_);
lean_ctor_set(v___x_4099_, 0, v___x_4117_);
v___x_4119_ = v___x_4099_;
goto v_reusejp_4118_;
}
else
{
lean_object* v_reuseFailAlloc_4152_; 
v_reuseFailAlloc_4152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4152_, 0, v___x_4117_);
lean_ctor_set(v_reuseFailAlloc_4152_, 1, v___x_4115_);
v___x_4119_ = v_reuseFailAlloc_4152_;
goto v_reusejp_4118_;
}
v_reusejp_4118_:
{
lean_object* v___x_4120_; lean_object* v___x_4121_; uint8_t v___x_4122_; 
v___x_4120_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v___x_4119_, v___x_4093_);
v___x_4121_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_fst_4109_, v___x_4116_, v___x_4120_);
v___x_4122_ = lean_nat_dec_eq(v___x_4103_, v___x_4115_);
if (v___x_4122_ == 0)
{
uint8_t v___x_4123_; lean_object* v___x_4124_; lean_object* v___x_4125_; lean_object* v___x_4126_; 
lean_del_object(v___x_4112_);
lean_del_object(v___x_4107_);
v___x_4123_ = 1;
v___x_4124_ = lean_unsigned_to_nat(1u);
v___x_4125_ = lean_nat_add(v___x_4103_, v___x_4124_);
v___x_4126_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_4077_, v___x_4123_, v___x_4121_, v___x_4103_, v___x_4125_, v_snd_4110_, v___y_4102_);
if (lean_obj_tag(v___x_4126_) == 0)
{
lean_object* v_a_4127_; lean_object* v___x_4129_; uint8_t v_isShared_4130_; uint8_t v_isSharedCheck_4144_; 
v_a_4127_ = lean_ctor_get(v___x_4126_, 0);
v_isSharedCheck_4144_ = !lean_is_exclusive(v___x_4126_);
if (v_isSharedCheck_4144_ == 0)
{
v___x_4129_ = v___x_4126_;
v_isShared_4130_ = v_isSharedCheck_4144_;
goto v_resetjp_4128_;
}
else
{
lean_inc(v_a_4127_);
lean_dec(v___x_4126_);
v___x_4129_ = lean_box(0);
v_isShared_4130_ = v_isSharedCheck_4144_;
goto v_resetjp_4128_;
}
v_resetjp_4128_:
{
lean_object* v_fst_4131_; lean_object* v_snd_4132_; lean_object* v___x_4134_; uint8_t v_isShared_4135_; uint8_t v_isSharedCheck_4143_; 
v_fst_4131_ = lean_ctor_get(v_a_4127_, 0);
v_snd_4132_ = lean_ctor_get(v_a_4127_, 1);
v_isSharedCheck_4143_ = !lean_is_exclusive(v_a_4127_);
if (v_isSharedCheck_4143_ == 0)
{
v___x_4134_ = v_a_4127_;
v_isShared_4135_ = v_isSharedCheck_4143_;
goto v_resetjp_4133_;
}
else
{
lean_inc(v_snd_4132_);
lean_inc(v_fst_4131_);
lean_dec(v_a_4127_);
v___x_4134_ = lean_box(0);
v_isShared_4135_ = v_isSharedCheck_4143_;
goto v_resetjp_4133_;
}
v_resetjp_4133_:
{
lean_object* v___x_4136_; lean_object* v___x_4138_; 
v___x_4136_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v_fst_4131_);
if (v_isShared_4135_ == 0)
{
lean_ctor_set(v___x_4134_, 0, v___x_4136_);
v___x_4138_ = v___x_4134_;
goto v_reusejp_4137_;
}
else
{
lean_object* v_reuseFailAlloc_4142_; 
v_reuseFailAlloc_4142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4142_, 0, v___x_4136_);
lean_ctor_set(v_reuseFailAlloc_4142_, 1, v_snd_4132_);
v___x_4138_ = v_reuseFailAlloc_4142_;
goto v_reusejp_4137_;
}
v_reusejp_4137_:
{
lean_object* v___x_4140_; 
if (v_isShared_4130_ == 0)
{
lean_ctor_set(v___x_4129_, 0, v___x_4138_);
v___x_4140_ = v___x_4129_;
goto v_reusejp_4139_;
}
else
{
lean_object* v_reuseFailAlloc_4141_; 
v_reuseFailAlloc_4141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4141_, 0, v___x_4138_);
v___x_4140_ = v_reuseFailAlloc_4141_;
goto v_reusejp_4139_;
}
v_reusejp_4139_:
{
return v___x_4140_;
}
}
}
}
}
else
{
return v___x_4126_;
}
}
else
{
lean_object* v___x_4145_; lean_object* v___x_4147_; 
lean_dec_ref(v_leanOpts_4077_);
v___x_4145_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v___x_4121_);
if (v_isShared_4113_ == 0)
{
lean_ctor_set(v___x_4112_, 0, v___x_4145_);
v___x_4147_ = v___x_4112_;
goto v_reusejp_4146_;
}
else
{
lean_object* v_reuseFailAlloc_4151_; 
v_reuseFailAlloc_4151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4151_, 0, v___x_4145_);
lean_ctor_set(v_reuseFailAlloc_4151_, 1, v_snd_4110_);
v___x_4147_ = v_reuseFailAlloc_4151_;
goto v_reusejp_4146_;
}
v_reusejp_4146_:
{
lean_object* v___x_4149_; 
if (v_isShared_4108_ == 0)
{
lean_ctor_set(v___x_4107_, 0, v___x_4147_);
v___x_4149_ = v___x_4107_;
goto v_reusejp_4148_;
}
else
{
lean_object* v_reuseFailAlloc_4150_; 
v_reuseFailAlloc_4150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4150_, 0, v___x_4147_);
v___x_4149_ = v_reuseFailAlloc_4150_;
goto v_reusejp_4148_;
}
v_reusejp_4148_:
{
return v___x_4149_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4155_; lean_object* v___x_4157_; uint8_t v_isShared_4158_; uint8_t v_isSharedCheck_4162_; 
lean_del_object(v___x_4099_);
lean_dec_ref(v_leanOpts_4077_);
v_a_4155_ = lean_ctor_get(v___x_4104_, 0);
v_isSharedCheck_4162_ = !lean_is_exclusive(v___x_4104_);
if (v_isSharedCheck_4162_ == 0)
{
v___x_4157_ = v___x_4104_;
v_isShared_4158_ = v_isSharedCheck_4162_;
goto v_resetjp_4156_;
}
else
{
lean_inc(v_a_4155_);
lean_dec(v___x_4104_);
v___x_4157_ = lean_box(0);
v_isShared_4158_ = v_isSharedCheck_4162_;
goto v_resetjp_4156_;
}
v_resetjp_4156_:
{
lean_object* v___x_4160_; 
if (v_isShared_4158_ == 0)
{
v___x_4160_ = v___x_4157_;
goto v_reusejp_4159_;
}
else
{
lean_object* v_reuseFailAlloc_4161_; 
v_reuseFailAlloc_4161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4161_, 0, v_a_4155_);
v___x_4160_ = v_reuseFailAlloc_4161_;
goto v_reusejp_4159_;
}
v_reusejp_4159_:
{
return v___x_4160_;
}
}
}
}
}
}
else
{
lean_object* v_a_4173_; lean_object* v___x_4175_; uint8_t v_isShared_4176_; uint8_t v_isSharedCheck_4180_; 
lean_dec_ref(v___x_4092_);
lean_dec_ref(v_leanOpts_4077_);
lean_dec_ref(v_ws_4075_);
v_a_4173_ = lean_ctor_get(v___x_4094_, 0);
v_isSharedCheck_4180_ = !lean_is_exclusive(v___x_4094_);
if (v_isSharedCheck_4180_ == 0)
{
v___x_4175_ = v___x_4094_;
v_isShared_4176_ = v_isSharedCheck_4180_;
goto v_resetjp_4174_;
}
else
{
lean_inc(v_a_4173_);
lean_dec(v___x_4094_);
v___x_4175_ = lean_box(0);
v_isShared_4176_ = v_isSharedCheck_4180_;
goto v_resetjp_4174_;
}
v_resetjp_4174_:
{
lean_object* v___x_4178_; 
if (v_isShared_4176_ == 0)
{
v___x_4178_ = v___x_4175_;
goto v_reusejp_4177_;
}
else
{
lean_object* v_reuseFailAlloc_4179_; 
v_reuseFailAlloc_4179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4179_, 0, v_a_4173_);
v___x_4178_ = v_reuseFailAlloc_4179_;
goto v_reusejp_4177_;
}
v_reusejp_4177_:
{
return v___x_4178_;
}
}
}
}
else
{
lean_object* v_a_4181_; lean_object* v___x_4183_; uint8_t v_isShared_4184_; uint8_t v_isSharedCheck_4188_; 
lean_dec_ref(v_leanOpts_4077_);
lean_dec_ref(v_ws_4075_);
v_a_4181_ = lean_ctor_get(v___x_4082_, 0);
v_isSharedCheck_4188_ = !lean_is_exclusive(v___x_4082_);
if (v_isSharedCheck_4188_ == 0)
{
v___x_4183_ = v___x_4082_;
v_isShared_4184_ = v_isSharedCheck_4188_;
goto v_resetjp_4182_;
}
else
{
lean_inc(v_a_4181_);
lean_dec(v___x_4082_);
v___x_4183_ = lean_box(0);
v_isShared_4184_ = v_isSharedCheck_4188_;
goto v_resetjp_4182_;
}
v_resetjp_4182_:
{
lean_object* v___x_4186_; 
if (v_isShared_4184_ == 0)
{
v___x_4186_ = v___x_4183_;
goto v_reusejp_4185_;
}
else
{
lean_object* v_reuseFailAlloc_4187_; 
v_reuseFailAlloc_4187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4187_, 0, v_a_4181_);
v___x_4186_ = v_reuseFailAlloc_4187_;
goto v_reusejp_4185_;
}
v_reusejp_4185_:
{
return v___x_4186_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___boxed(lean_object* v_ws_4189_, lean_object* v_toUpdate_4190_, lean_object* v_leanOpts_4191_, lean_object* v_updateToolchain_4192_, lean_object* v_a_4193_, lean_object* v_a_4194_){
_start:
{
uint8_t v_updateToolchain_boxed_4195_; lean_object* v_res_4196_; 
v_updateToolchain_boxed_4195_ = lean_unbox(v_updateToolchain_4192_);
v_res_4196_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore(v_ws_4189_, v_toUpdate_4190_, v_leanOpts_4191_, v_updateToolchain_boxed_4195_, v_a_4193_);
lean_dec_ref(v_a_4193_);
return v_res_4196_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5(lean_object* v_00_u03b1_4197_, lean_object* v_00_u03b2_4198_, lean_object* v_n_4199_, lean_object* v_f_4200_, lean_object* v_xs_4201_, lean_object* v_k_4202_, lean_object* v_h_4203_, lean_object* v_acc_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_){
_start:
{
lean_object* v___x_4208_; 
v___x_4208_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v_n_4199_, v_f_4200_, v_xs_4201_, v_k_4202_, v_acc_4204_, v___y_4205_, v___y_4206_);
return v___x_4208_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___boxed(lean_object* v_00_u03b1_4209_, lean_object* v_00_u03b2_4210_, lean_object* v_n_4211_, lean_object* v_f_4212_, lean_object* v_xs_4213_, lean_object* v_k_4214_, lean_object* v_h_4215_, lean_object* v_acc_4216_, lean_object* v___y_4217_, lean_object* v___y_4218_, lean_object* v___y_4219_){
_start:
{
lean_object* v_res_4220_; 
v_res_4220_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5(v_00_u03b1_4209_, v_00_u03b2_4210_, v_n_4211_, v_f_4212_, v_xs_4213_, v_k_4214_, v_h_4215_, v_acc_4216_, v___y_4217_, v___y_4218_);
lean_dec_ref(v___y_4218_);
lean_dec_ref(v_xs_4213_);
lean_dec(v_n_4211_);
return v_res_4220_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6(lean_object* v_inst_4221_, lean_object* v_R_4222_, lean_object* v_a_4223_, lean_object* v_b_4224_){
_start:
{
lean_object* v___x_4225_; 
v___x_4225_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v_a_4223_, v_b_4224_);
return v___x_4225_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7(lean_object* v_leanOpts_4226_, uint8_t v_reconfigure_4227_, lean_object* v_ws_4228_, lean_object* v_i_4229_, lean_object* v_i__lt_4230_, lean_object* v_next_4231_, lean_object* v_lt__next_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_){
_start:
{
lean_object* v___x_4236_; 
v___x_4236_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_4226_, v_reconfigure_4227_, v_ws_4228_, v_i_4229_, v_next_4231_, v___y_4233_, v___y_4234_);
return v___x_4236_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___boxed(lean_object* v_leanOpts_4237_, lean_object* v_reconfigure_4238_, lean_object* v_ws_4239_, lean_object* v_i_4240_, lean_object* v_i__lt_4241_, lean_object* v_next_4242_, lean_object* v_lt__next_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_){
_start:
{
uint8_t v_reconfigure_boxed_4247_; lean_object* v_res_4248_; 
v_reconfigure_boxed_4247_ = lean_unbox(v_reconfigure_4238_);
v_res_4248_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7(v_leanOpts_4237_, v_reconfigure_boxed_4247_, v_ws_4239_, v_i_4240_, v_i__lt_4241_, v_next_4242_, v_lt__next_4243_, v___y_4244_, v___y_4245_);
lean_dec_ref(v___y_4245_);
return v_res_4248_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8(lean_object* v_upperBound_4249_, lean_object* v_fst_4250_, lean_object* v___x_4251_, lean_object* v_leanOpts_4252_, lean_object* v_inst_4253_, lean_object* v_R_4254_, lean_object* v_a_4255_, lean_object* v_b_4256_, lean_object* v_c_4257_, lean_object* v___y_4258_, lean_object* v___y_4259_){
_start:
{
lean_object* v___x_4261_; 
v___x_4261_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v_upperBound_4249_, v_fst_4250_, v___x_4251_, v_leanOpts_4252_, v_a_4255_, v_b_4256_, v___y_4258_, v___y_4259_);
return v___x_4261_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___boxed(lean_object* v_upperBound_4262_, lean_object* v_fst_4263_, lean_object* v___x_4264_, lean_object* v_leanOpts_4265_, lean_object* v_inst_4266_, lean_object* v_R_4267_, lean_object* v_a_4268_, lean_object* v_b_4269_, lean_object* v_c_4270_, lean_object* v___y_4271_, lean_object* v___y_4272_, lean_object* v___y_4273_){
_start:
{
lean_object* v_res_4274_; 
v_res_4274_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8(v_upperBound_4262_, v_fst_4263_, v___x_4264_, v_leanOpts_4265_, v_inst_4266_, v_R_4267_, v_a_4268_, v_b_4269_, v_c_4270_, v___y_4271_, v___y_4272_);
lean_dec_ref(v___y_4272_);
lean_dec_ref(v___x_4264_);
lean_dec_ref(v_fst_4263_);
lean_dec(v_upperBound_4262_);
return v_res_4274_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6(lean_object* v_00_u03b2_4275_, lean_object* v_msg_4276_){
_start:
{
lean_object* v___x_4277_; 
v___x_4277_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v_msg_4276_);
return v___x_4277_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4(lean_object* v_00_u03b2_4278_, lean_object* v_k_4279_, lean_object* v_v_4280_, lean_object* v_t_4281_){
_start:
{
lean_object* v___x_4282_; 
v___x_4282_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_4279_, v_v_4280_, v_t_4281_);
return v___x_4282_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5(lean_object* v_init_4283_, lean_object* v_t_4284_){
_start:
{
lean_object* v___x_4285_; 
v___x_4285_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v_init_4283_, v_t_4284_);
return v___x_4285_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9(lean_object* v_start_4286_, lean_object* v_pkg_4287_, lean_object* v_leanOpts_4288_, uint8_t v_reconfigure_4289_, lean_object* v_as_4290_, size_t v_i_4291_, size_t v_stop_4292_, lean_object* v_b_4293_, lean_object* v___y_4294_, lean_object* v___y_4295_){
_start:
{
lean_object* v___x_4297_; 
v___x_4297_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_4287_, v_leanOpts_4288_, v_reconfigure_4289_, v_as_4290_, v_i_4291_, v_stop_4292_, v_b_4293_, v___y_4294_, v___y_4295_);
return v___x_4297_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___boxed(lean_object* v_start_4298_, lean_object* v_pkg_4299_, lean_object* v_leanOpts_4300_, lean_object* v_reconfigure_4301_, lean_object* v_as_4302_, lean_object* v_i_4303_, lean_object* v_stop_4304_, lean_object* v_b_4305_, lean_object* v___y_4306_, lean_object* v___y_4307_, lean_object* v___y_4308_){
_start:
{
uint8_t v_reconfigure_boxed_4309_; size_t v_i_boxed_4310_; size_t v_stop_boxed_4311_; lean_object* v_res_4312_; 
v_reconfigure_boxed_4309_ = lean_unbox(v_reconfigure_4301_);
v_i_boxed_4310_ = lean_unbox_usize(v_i_4303_);
lean_dec(v_i_4303_);
v_stop_boxed_4311_ = lean_unbox_usize(v_stop_4304_);
lean_dec(v_stop_4304_);
v_res_4312_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9(v_start_4298_, v_pkg_4299_, v_leanOpts_4300_, v_reconfigure_boxed_4309_, v_as_4302_, v_i_boxed_4310_, v_stop_boxed_4311_, v_b_4305_, v___y_4306_, v___y_4307_);
lean_dec_ref(v___y_4307_);
lean_dec_ref(v_as_4302_);
lean_dec(v_start_4298_);
return v_res_4312_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(lean_object* v_entries_4313_, lean_object* v_as_4314_, size_t v_i_4315_, size_t v_stop_4316_, lean_object* v_b_4317_){
_start:
{
lean_object* v___y_4319_; uint8_t v___x_4323_; 
v___x_4323_ = lean_usize_dec_eq(v_i_4315_, v_stop_4316_);
if (v___x_4323_ == 0)
{
lean_object* v___x_4324_; lean_object* v_baseName_4325_; lean_object* v_relConfigFile_4326_; lean_object* v_relManifestFile_4327_; lean_object* v___x_4328_; 
v___x_4324_ = lean_array_uget_borrowed(v_as_4314_, v_i_4315_);
v_baseName_4325_ = lean_ctor_get(v___x_4324_, 1);
v_relConfigFile_4326_ = lean_ctor_get(v___x_4324_, 8);
v_relManifestFile_4327_ = lean_ctor_get(v___x_4324_, 9);
v___x_4328_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_entries_4313_, v_baseName_4325_);
if (lean_obj_tag(v___x_4328_) == 0)
{
v___y_4319_ = v_b_4317_;
goto v___jp_4318_;
}
else
{
lean_object* v_val_4329_; lean_object* v___x_4331_; uint8_t v_isShared_4332_; uint8_t v_isSharedCheck_4350_; 
v_val_4329_ = lean_ctor_get(v___x_4328_, 0);
v_isSharedCheck_4350_ = !lean_is_exclusive(v___x_4328_);
if (v_isSharedCheck_4350_ == 0)
{
v___x_4331_ = v___x_4328_;
v_isShared_4332_ = v_isSharedCheck_4350_;
goto v_resetjp_4330_;
}
else
{
lean_inc(v_val_4329_);
lean_dec(v___x_4328_);
v___x_4331_ = lean_box(0);
v_isShared_4332_ = v_isSharedCheck_4350_;
goto v_resetjp_4330_;
}
v_resetjp_4330_:
{
lean_object* v_name_4333_; lean_object* v_scope_4334_; uint8_t v_inherited_4335_; lean_object* v_src_4336_; lean_object* v___x_4338_; uint8_t v_isShared_4339_; uint8_t v_isSharedCheck_4347_; 
v_name_4333_ = lean_ctor_get(v_val_4329_, 0);
v_scope_4334_ = lean_ctor_get(v_val_4329_, 1);
v_inherited_4335_ = lean_ctor_get_uint8(v_val_4329_, sizeof(void*)*5);
v_src_4336_ = lean_ctor_get(v_val_4329_, 4);
v_isSharedCheck_4347_ = !lean_is_exclusive(v_val_4329_);
if (v_isSharedCheck_4347_ == 0)
{
lean_object* v_unused_4348_; lean_object* v_unused_4349_; 
v_unused_4348_ = lean_ctor_get(v_val_4329_, 3);
lean_dec(v_unused_4348_);
v_unused_4349_ = lean_ctor_get(v_val_4329_, 2);
lean_dec(v_unused_4349_);
v___x_4338_ = v_val_4329_;
v_isShared_4339_ = v_isSharedCheck_4347_;
goto v_resetjp_4337_;
}
else
{
lean_inc(v_src_4336_);
lean_inc(v_scope_4334_);
lean_inc(v_name_4333_);
lean_dec(v_val_4329_);
v___x_4338_ = lean_box(0);
v_isShared_4339_ = v_isSharedCheck_4347_;
goto v_resetjp_4337_;
}
v_resetjp_4337_:
{
lean_object* v___x_4341_; 
lean_inc_ref(v_relManifestFile_4327_);
if (v_isShared_4332_ == 0)
{
lean_ctor_set(v___x_4331_, 0, v_relManifestFile_4327_);
v___x_4341_ = v___x_4331_;
goto v_reusejp_4340_;
}
else
{
lean_object* v_reuseFailAlloc_4346_; 
v_reuseFailAlloc_4346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4346_, 0, v_relManifestFile_4327_);
v___x_4341_ = v_reuseFailAlloc_4346_;
goto v_reusejp_4340_;
}
v_reusejp_4340_:
{
lean_object* v___x_4343_; 
lean_inc_ref(v_relConfigFile_4326_);
if (v_isShared_4339_ == 0)
{
lean_ctor_set(v___x_4338_, 3, v___x_4341_);
lean_ctor_set(v___x_4338_, 2, v_relConfigFile_4326_);
v___x_4343_ = v___x_4338_;
goto v_reusejp_4342_;
}
else
{
lean_object* v_reuseFailAlloc_4345_; 
v_reuseFailAlloc_4345_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4345_, 0, v_name_4333_);
lean_ctor_set(v_reuseFailAlloc_4345_, 1, v_scope_4334_);
lean_ctor_set(v_reuseFailAlloc_4345_, 2, v_relConfigFile_4326_);
lean_ctor_set(v_reuseFailAlloc_4345_, 3, v___x_4341_);
lean_ctor_set(v_reuseFailAlloc_4345_, 4, v_src_4336_);
lean_ctor_set_uint8(v_reuseFailAlloc_4345_, sizeof(void*)*5, v_inherited_4335_);
v___x_4343_ = v_reuseFailAlloc_4345_;
goto v_reusejp_4342_;
}
v_reusejp_4342_:
{
lean_object* v___x_4344_; 
v___x_4344_ = lean_array_push(v_b_4317_, v___x_4343_);
v___y_4319_ = v___x_4344_;
goto v___jp_4318_;
}
}
}
}
}
}
else
{
return v_b_4317_;
}
v___jp_4318_:
{
size_t v___x_4320_; size_t v___x_4321_; 
v___x_4320_ = ((size_t)1ULL);
v___x_4321_ = lean_usize_add(v_i_4315_, v___x_4320_);
v_i_4315_ = v___x_4321_;
v_b_4317_ = v___y_4319_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0___boxed(lean_object* v_entries_4351_, lean_object* v_as_4352_, lean_object* v_i_4353_, lean_object* v_stop_4354_, lean_object* v_b_4355_){
_start:
{
size_t v_i_boxed_4356_; size_t v_stop_boxed_4357_; lean_object* v_res_4358_; 
v_i_boxed_4356_ = lean_unbox_usize(v_i_4353_);
lean_dec(v_i_4353_);
v_stop_boxed_4357_ = lean_unbox_usize(v_stop_4354_);
lean_dec(v_stop_4354_);
v_res_4358_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(v_entries_4351_, v_as_4352_, v_i_boxed_4356_, v_stop_boxed_4357_, v_b_4355_);
lean_dec_ref(v_as_4352_);
lean_dec(v_entries_4351_);
return v_res_4358_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(lean_object* v_ws_4359_, lean_object* v_entries_4360_){
_start:
{
lean_object* v_packages_4362_; lean_object* v___y_4364_; lean_object* v___x_4379_; lean_object* v___x_4380_; lean_object* v___x_4381_; uint8_t v___x_4382_; 
v_packages_4362_ = lean_ctor_get(v_ws_4359_, 4);
v___x_4379_ = lean_unsigned_to_nat(0u);
v___x_4380_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_4381_ = lean_array_get_size(v_packages_4362_);
v___x_4382_ = lean_nat_dec_lt(v___x_4379_, v___x_4381_);
if (v___x_4382_ == 0)
{
v___y_4364_ = v___x_4380_;
goto v___jp_4363_;
}
else
{
size_t v___x_4383_; size_t v___x_4384_; lean_object* v___x_4385_; 
v___x_4383_ = ((size_t)0ULL);
v___x_4384_ = lean_usize_of_nat(v___x_4381_);
v___x_4385_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(v_entries_4360_, v_packages_4362_, v___x_4383_, v___x_4384_, v___x_4380_);
v___y_4364_ = v___x_4385_;
goto v___jp_4363_;
}
v___jp_4363_:
{
lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v_config_4367_; lean_object* v_baseName_4368_; lean_object* v_dir_4369_; lean_object* v_relManifestFile_4370_; lean_object* v_toWorkspaceConfig_4371_; uint8_t v_fixedToolchain_4372_; lean_object* v___x_4373_; lean_object* v___x_4374_; lean_object* v___x_4375_; lean_object* v_manifest_4376_; lean_object* v___x_4377_; lean_object* v___x_4378_; 
v___x_4365_ = lean_unsigned_to_nat(0u);
v___x_4366_ = lean_array_fget_borrowed(v_packages_4362_, v___x_4365_);
v_config_4367_ = lean_ctor_get(v___x_4366_, 6);
v_baseName_4368_ = lean_ctor_get(v___x_4366_, 1);
v_dir_4369_ = lean_ctor_get(v___x_4366_, 4);
v_relManifestFile_4370_ = lean_ctor_get(v___x_4366_, 9);
v_toWorkspaceConfig_4371_ = lean_ctor_get(v_config_4367_, 0);
v_fixedToolchain_4372_ = lean_ctor_get_uint8(v_config_4367_, sizeof(void*)*29 + 6);
v___x_4373_ = l_Lake_defaultLakeDir;
lean_inc_ref(v_toWorkspaceConfig_4371_);
v___x_4374_ = l_System_FilePath_normalize(v_toWorkspaceConfig_4371_);
v___x_4375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4375_, 0, v___x_4374_);
lean_inc(v_baseName_4368_);
v_manifest_4376_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_manifest_4376_, 0, v_baseName_4368_);
lean_ctor_set(v_manifest_4376_, 1, v___x_4373_);
lean_ctor_set(v_manifest_4376_, 2, v___x_4375_);
lean_ctor_set(v_manifest_4376_, 3, v___y_4364_);
lean_ctor_set_uint8(v_manifest_4376_, sizeof(void*)*4, v_fixedToolchain_4372_);
lean_inc_ref(v_relManifestFile_4370_);
lean_inc_ref(v_dir_4369_);
v___x_4377_ = l_Lake_joinRelative(v_dir_4369_, v_relManifestFile_4370_);
v___x_4378_ = l_Lake_Manifest_save(v_manifest_4376_, v___x_4377_);
lean_dec_ref(v___x_4377_);
return v___x_4378_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest___boxed(lean_object* v_ws_4386_, lean_object* v_entries_4387_, lean_object* v_a_4388_){
_start:
{
lean_object* v_res_4389_; 
v_res_4389_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(v_ws_4386_, v_entries_4387_);
lean_dec(v_entries_4387_);
lean_dec_ref(v_ws_4386_);
return v_res_4389_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(lean_object* v_pkg_4390_, lean_object* v_as_4391_, size_t v_i_4392_, size_t v_stop_4393_, lean_object* v_b_4394_, lean_object* v___y_4395_, lean_object* v___y_4396_){
_start:
{
lean_object* v_a_4399_; uint8_t v___x_4403_; 
v___x_4403_ = lean_usize_dec_eq(v_i_4392_, v_stop_4393_);
if (v___x_4403_ == 0)
{
lean_object* v___x_4404_; lean_object* v___x_4405_; lean_object* v___x_6568__overap_4406_; lean_object* v___x_4407_; 
v___x_4404_ = lean_unsigned_to_nat(0u);
v___x_4405_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_6568__overap_4406_ = lean_array_uget_borrowed(v_as_4391_, v_i_4392_);
lean_inc(v___x_6568__overap_4406_);
lean_inc(v___y_4395_);
lean_inc_ref(v_pkg_4390_);
v___x_4407_ = lean_apply_4(v___x_6568__overap_4406_, v_pkg_4390_, v___y_4395_, v___x_4405_, lean_box(0));
if (lean_obj_tag(v___x_4407_) == 0)
{
lean_object* v_a_4408_; lean_object* v_a_4409_; lean_object* v___x_4410_; uint8_t v___x_4411_; 
v_a_4408_ = lean_ctor_get(v___x_4407_, 0);
lean_inc(v_a_4408_);
v_a_4409_ = lean_ctor_get(v___x_4407_, 1);
lean_inc(v_a_4409_);
lean_dec_ref_known(v___x_4407_, 2);
v___x_4410_ = lean_array_get_size(v_a_4409_);
v___x_4411_ = lean_nat_dec_lt(v___x_4404_, v___x_4410_);
if (v___x_4411_ == 0)
{
lean_dec(v_a_4409_);
v_a_4399_ = v_a_4408_;
goto v___jp_4398_;
}
else
{
lean_object* v___x_4412_; size_t v___x_4413_; size_t v___x_4414_; lean_object* v___x_4415_; 
v___x_4412_ = lean_box(0);
v___x_4413_ = ((size_t)0ULL);
v___x_4414_ = lean_usize_of_nat(v___x_4410_);
v___x_4415_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4409_, v___x_4413_, v___x_4414_, v___x_4412_, v___y_4396_);
lean_dec(v_a_4409_);
if (lean_obj_tag(v___x_4415_) == 0)
{
lean_dec_ref_known(v___x_4415_, 1);
v_a_4399_ = v_a_4408_;
goto v___jp_4398_;
}
else
{
lean_dec(v_a_4408_);
lean_dec_ref(v_pkg_4390_);
return v___x_4415_;
}
}
}
else
{
lean_object* v_a_4416_; lean_object* v___x_4417_; uint8_t v___x_4418_; 
lean_dec_ref(v_pkg_4390_);
v_a_4416_ = lean_ctor_get(v___x_4407_, 1);
lean_inc(v_a_4416_);
lean_dec_ref_known(v___x_4407_, 2);
v___x_4417_ = lean_array_get_size(v_a_4416_);
v___x_4418_ = lean_nat_dec_lt(v___x_4404_, v___x_4417_);
if (v___x_4418_ == 0)
{
lean_object* v___x_4419_; lean_object* v___x_4420_; 
lean_dec(v_a_4416_);
v___x_4419_ = lean_box(0);
v___x_4420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4420_, 0, v___x_4419_);
return v___x_4420_;
}
else
{
lean_object* v___x_4421_; size_t v___x_4422_; size_t v___x_4423_; lean_object* v___x_4424_; 
v___x_4421_ = lean_box(0);
v___x_4422_ = ((size_t)0ULL);
v___x_4423_ = lean_usize_of_nat(v___x_4417_);
v___x_4424_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4416_, v___x_4422_, v___x_4423_, v___x_4421_, v___y_4396_);
lean_dec(v_a_4416_);
if (lean_obj_tag(v___x_4424_) == 0)
{
lean_object* v___x_4426_; uint8_t v_isShared_4427_; uint8_t v_isSharedCheck_4431_; 
v_isSharedCheck_4431_ = !lean_is_exclusive(v___x_4424_);
if (v_isSharedCheck_4431_ == 0)
{
lean_object* v_unused_4432_; 
v_unused_4432_ = lean_ctor_get(v___x_4424_, 0);
lean_dec(v_unused_4432_);
v___x_4426_ = v___x_4424_;
v_isShared_4427_ = v_isSharedCheck_4431_;
goto v_resetjp_4425_;
}
else
{
lean_dec(v___x_4424_);
v___x_4426_ = lean_box(0);
v_isShared_4427_ = v_isSharedCheck_4431_;
goto v_resetjp_4425_;
}
v_resetjp_4425_:
{
lean_object* v___x_4429_; 
if (v_isShared_4427_ == 0)
{
lean_ctor_set_tag(v___x_4426_, 1);
lean_ctor_set(v___x_4426_, 0, v___x_4421_);
v___x_4429_ = v___x_4426_;
goto v_reusejp_4428_;
}
else
{
lean_object* v_reuseFailAlloc_4430_; 
v_reuseFailAlloc_4430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4430_, 0, v___x_4421_);
v___x_4429_ = v_reuseFailAlloc_4430_;
goto v_reusejp_4428_;
}
v_reusejp_4428_:
{
return v___x_4429_;
}
}
}
else
{
return v___x_4424_;
}
}
}
}
else
{
lean_object* v___x_4433_; 
lean_dec_ref(v_pkg_4390_);
v___x_4433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4433_, 0, v_b_4394_);
return v___x_4433_;
}
v___jp_4398_:
{
size_t v___x_4400_; size_t v___x_4401_; 
v___x_4400_ = ((size_t)1ULL);
v___x_4401_ = lean_usize_add(v_i_4392_, v___x_4400_);
v_i_4392_ = v___x_4401_;
v_b_4394_ = v_a_4399_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0___boxed(lean_object* v_pkg_4434_, lean_object* v_as_4435_, lean_object* v_i_4436_, lean_object* v_stop_4437_, lean_object* v_b_4438_, lean_object* v___y_4439_, lean_object* v___y_4440_, lean_object* v___y_4441_){
_start:
{
size_t v_i_boxed_4442_; size_t v_stop_boxed_4443_; lean_object* v_res_4444_; 
v_i_boxed_4442_ = lean_unbox_usize(v_i_4436_);
lean_dec(v_i_4436_);
v_stop_boxed_4443_ = lean_unbox_usize(v_stop_4437_);
lean_dec(v_stop_4437_);
v_res_4444_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(v_pkg_4434_, v_as_4435_, v_i_boxed_4442_, v_stop_boxed_4443_, v_b_4438_, v___y_4439_, v___y_4440_);
lean_dec_ref(v___y_4440_);
lean_dec(v___y_4439_);
lean_dec_ref(v_as_4435_);
return v_res_4444_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(lean_object* v_pkg_4446_, lean_object* v_a_4447_, lean_object* v_a_4448_){
_start:
{
lean_object* v_baseName_4450_; lean_object* v_postUpdateHooks_4451_; lean_object* v___x_4452_; lean_object* v___x_4453_; uint8_t v___x_4454_; 
v_baseName_4450_ = lean_ctor_get(v_pkg_4446_, 1);
v_postUpdateHooks_4451_ = lean_ctor_get(v_pkg_4446_, 21);
lean_inc_ref(v_postUpdateHooks_4451_);
v___x_4452_ = lean_array_get_size(v_postUpdateHooks_4451_);
v___x_4453_ = lean_unsigned_to_nat(0u);
v___x_4454_ = lean_nat_dec_eq(v___x_4452_, v___x_4453_);
if (v___x_4454_ == 0)
{
lean_object* v___x_4455_; lean_object* v___x_4456_; lean_object* v___x_4457_; uint8_t v___x_4458_; lean_object* v___x_4459_; lean_object* v___x_4460_; lean_object* v___x_4461_; uint8_t v___x_4462_; 
lean_inc(v_baseName_4450_);
v___x_4455_ = l_Lean_Name_toString(v_baseName_4450_, v___x_4454_);
v___x_4456_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___closed__0));
v___x_4457_ = lean_string_append(v___x_4455_, v___x_4456_);
v___x_4458_ = 1;
v___x_4459_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4459_, 0, v___x_4457_);
lean_ctor_set_uint8(v___x_4459_, sizeof(void*)*1, v___x_4458_);
lean_inc_ref(v_a_4448_);
v___x_4460_ = lean_apply_2(v_a_4448_, v___x_4459_, lean_box(0));
v___x_4461_ = lean_box(0);
v___x_4462_ = lean_nat_dec_lt(v___x_4453_, v___x_4452_);
if (v___x_4462_ == 0)
{
lean_object* v___x_4463_; 
lean_dec_ref(v_postUpdateHooks_4451_);
lean_dec_ref(v_pkg_4446_);
v___x_4463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4463_, 0, v___x_4461_);
return v___x_4463_;
}
else
{
size_t v___x_4464_; size_t v___x_4465_; lean_object* v___x_4466_; 
v___x_4464_ = ((size_t)0ULL);
v___x_4465_ = lean_usize_of_nat(v___x_4452_);
v___x_4466_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(v_pkg_4446_, v_postUpdateHooks_4451_, v___x_4464_, v___x_4465_, v___x_4461_, v_a_4447_, v_a_4448_);
lean_dec_ref(v_postUpdateHooks_4451_);
return v___x_4466_;
}
}
else
{
lean_object* v___x_4467_; lean_object* v___x_4468_; 
lean_dec_ref(v_postUpdateHooks_4451_);
lean_dec_ref(v_pkg_4446_);
v___x_4467_ = lean_box(0);
v___x_4468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4468_, 0, v___x_4467_);
return v___x_4468_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___boxed(lean_object* v_pkg_4469_, lean_object* v_a_4470_, lean_object* v_a_4471_, lean_object* v_a_4472_){
_start:
{
lean_object* v_res_4473_; 
v_res_4473_ = l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(v_pkg_4469_, v_a_4470_, v_a_4471_);
lean_dec_ref(v_a_4471_);
lean_dec(v_a_4470_);
return v_res_4473_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(lean_object* v_a_4474_, lean_object* v_ws_4475_, lean_object* v_toUpdate_4476_, lean_object* v_leanOpts_4477_, uint8_t v_updateToolchain_4478_){
_start:
{
lean_object* v___x_4480_; lean_object* v___x_4481_; 
v___x_4480_ = lean_box(1);
v___x_4481_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_4474_, v_ws_4475_, v_toUpdate_4476_, v___x_4480_);
if (lean_obj_tag(v___x_4481_) == 0)
{
lean_object* v_a_4482_; lean_object* v_snd_4483_; lean_object* v_packages_4484_; lean_object* v___x_4485_; lean_object* v___x_4486_; lean_object* v_baseName_4487_; lean_object* v_depConfigs_4488_; lean_object* v___f_4489_; lean_object* v___x_4490_; lean_object* v___x_4491_; lean_object* v___x_4492_; lean_object* v___x_4493_; 
v_a_4482_ = lean_ctor_get(v___x_4481_, 0);
lean_inc(v_a_4482_);
lean_dec_ref_known(v___x_4481_, 1);
v_snd_4483_ = lean_ctor_get(v_a_4482_, 1);
lean_inc(v_snd_4483_);
lean_dec(v_a_4482_);
v_packages_4484_ = lean_ctor_get(v_ws_4475_, 4);
v___x_4485_ = lean_unsigned_to_nat(0u);
v___x_4486_ = lean_array_fget_borrowed(v_packages_4484_, v___x_4485_);
v_baseName_4487_ = lean_ctor_get(v___x_4486_, 1);
v_depConfigs_4488_ = lean_ctor_get(v___x_4486_, 12);
lean_inc(v___x_4486_);
lean_inc_ref(v_ws_4475_);
lean_inc(v_baseName_4487_);
v___f_4489_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed), 7, 3);
lean_closure_set(v___f_4489_, 0, v_baseName_4487_);
lean_closure_set(v___f_4489_, 1, v_ws_4475_);
lean_closure_set(v___f_4489_, 2, v___x_4486_);
v___x_4490_ = lean_array_get_size(v_depConfigs_4488_);
lean_inc_ref(v_depConfigs_4488_);
v___x_4491_ = l_Array_reverse___redArg(v_depConfigs_4488_);
v___x_4492_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0));
v___x_4493_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v___x_4490_, v___f_4489_, v___x_4491_, v___x_4485_, v___x_4492_, v_snd_4483_, v_a_4474_);
if (lean_obj_tag(v___x_4493_) == 0)
{
lean_object* v_a_4494_; lean_object* v_fst_4495_; lean_object* v_snd_4496_; lean_object* v___x_4498_; uint8_t v_isShared_4499_; uint8_t v_isSharedCheck_4571_; 
v_a_4494_ = lean_ctor_get(v___x_4493_, 0);
lean_inc(v_a_4494_);
lean_dec_ref_known(v___x_4493_, 1);
v_fst_4495_ = lean_ctor_get(v_a_4494_, 0);
v_snd_4496_ = lean_ctor_get(v_a_4494_, 1);
v_isSharedCheck_4571_ = !lean_is_exclusive(v_a_4494_);
if (v_isSharedCheck_4571_ == 0)
{
v___x_4498_ = v_a_4494_;
v_isShared_4499_ = v_isSharedCheck_4571_;
goto v_resetjp_4497_;
}
else
{
lean_inc(v_snd_4496_);
lean_inc(v_fst_4495_);
lean_dec(v_a_4494_);
v___x_4498_ = lean_box(0);
v_isShared_4499_ = v_isSharedCheck_4571_;
goto v_resetjp_4497_;
}
v_resetjp_4497_:
{
lean_object* v___y_4501_; 
if (v_updateToolchain_4478_ == 0)
{
v___y_4501_ = v_a_4474_;
goto v___jp_4500_;
}
else
{
lean_object* v___x_4562_; 
lean_inc_ref(v_ws_4475_);
v___x_4562_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_4474_, v_ws_4475_, v_fst_4495_);
if (lean_obj_tag(v___x_4562_) == 0)
{
lean_dec_ref_known(v___x_4562_, 1);
v___y_4501_ = v_a_4474_;
goto v___jp_4500_;
}
else
{
lean_object* v_a_4563_; lean_object* v___x_4565_; uint8_t v_isShared_4566_; uint8_t v_isSharedCheck_4570_; 
lean_del_object(v___x_4498_);
lean_dec(v_snd_4496_);
lean_dec(v_fst_4495_);
lean_dec_ref(v___x_4491_);
lean_dec_ref(v_leanOpts_4477_);
lean_dec_ref(v_ws_4475_);
v_a_4563_ = lean_ctor_get(v___x_4562_, 0);
v_isSharedCheck_4570_ = !lean_is_exclusive(v___x_4562_);
if (v_isSharedCheck_4570_ == 0)
{
v___x_4565_ = v___x_4562_;
v_isShared_4566_ = v_isSharedCheck_4570_;
goto v_resetjp_4564_;
}
else
{
lean_inc(v_a_4563_);
lean_dec(v___x_4562_);
v___x_4565_ = lean_box(0);
v_isShared_4566_ = v_isSharedCheck_4570_;
goto v_resetjp_4564_;
}
v_resetjp_4564_:
{
lean_object* v___x_4568_; 
if (v_isShared_4566_ == 0)
{
v___x_4568_ = v___x_4565_;
goto v_reusejp_4567_;
}
else
{
lean_object* v_reuseFailAlloc_4569_; 
v_reuseFailAlloc_4569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4569_, 0, v_a_4563_);
v___x_4568_ = v_reuseFailAlloc_4569_;
goto v_reusejp_4567_;
}
v_reusejp_4567_:
{
return v___x_4568_;
}
}
}
}
v___jp_4500_:
{
lean_object* v___x_4502_; lean_object* v___x_4503_; 
v___x_4502_ = lean_array_get_size(v_packages_4484_);
lean_inc_ref(v_leanOpts_4477_);
v___x_4503_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v___x_4490_, v_fst_4495_, v___x_4491_, v_leanOpts_4477_, v___x_4485_, v_ws_4475_, v_snd_4496_, v___y_4501_);
lean_dec_ref(v___x_4491_);
lean_dec(v_fst_4495_);
if (lean_obj_tag(v___x_4503_) == 0)
{
lean_object* v_a_4504_; lean_object* v___x_4506_; uint8_t v_isShared_4507_; uint8_t v_isSharedCheck_4553_; 
v_a_4504_ = lean_ctor_get(v___x_4503_, 0);
v_isSharedCheck_4553_ = !lean_is_exclusive(v___x_4503_);
if (v_isSharedCheck_4553_ == 0)
{
v___x_4506_ = v___x_4503_;
v_isShared_4507_ = v_isSharedCheck_4553_;
goto v_resetjp_4505_;
}
else
{
lean_inc(v_a_4504_);
lean_dec(v___x_4503_);
v___x_4506_ = lean_box(0);
v_isShared_4507_ = v_isSharedCheck_4553_;
goto v_resetjp_4505_;
}
v_resetjp_4505_:
{
lean_object* v_fst_4508_; lean_object* v_snd_4509_; lean_object* v___x_4511_; uint8_t v_isShared_4512_; uint8_t v_isSharedCheck_4552_; 
v_fst_4508_ = lean_ctor_get(v_a_4504_, 0);
v_snd_4509_ = lean_ctor_get(v_a_4504_, 1);
v_isSharedCheck_4552_ = !lean_is_exclusive(v_a_4504_);
if (v_isSharedCheck_4552_ == 0)
{
v___x_4511_ = v_a_4504_;
v_isShared_4512_ = v_isSharedCheck_4552_;
goto v_resetjp_4510_;
}
else
{
lean_inc(v_snd_4509_);
lean_inc(v_fst_4508_);
lean_dec(v_a_4504_);
v___x_4511_ = lean_box(0);
v_isShared_4512_ = v_isSharedCheck_4552_;
goto v_resetjp_4510_;
}
v_resetjp_4510_:
{
lean_object* v_packages_4513_; lean_object* v___x_4514_; lean_object* v___x_4515_; lean_object* v___x_4516_; lean_object* v___x_4518_; 
v_packages_4513_ = lean_ctor_get(v_fst_4508_, 4);
v___x_4514_ = lean_array_get_size(v_packages_4513_);
v___x_4515_ = lean_array_fget(v_packages_4513_, v___x_4485_);
v___x_4516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4516_, 0, v___x_4502_);
if (v_isShared_4499_ == 0)
{
lean_ctor_set(v___x_4498_, 1, v___x_4514_);
lean_ctor_set(v___x_4498_, 0, v___x_4516_);
v___x_4518_ = v___x_4498_;
goto v_reusejp_4517_;
}
else
{
lean_object* v_reuseFailAlloc_4551_; 
v_reuseFailAlloc_4551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4551_, 0, v___x_4516_);
lean_ctor_set(v_reuseFailAlloc_4551_, 1, v___x_4514_);
v___x_4518_ = v_reuseFailAlloc_4551_;
goto v_reusejp_4517_;
}
v_reusejp_4517_:
{
lean_object* v___x_4519_; lean_object* v___x_4520_; uint8_t v___x_4521_; 
v___x_4519_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v___x_4518_, v___x_4492_);
v___x_4520_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_fst_4508_, v___x_4515_, v___x_4519_);
v___x_4521_ = lean_nat_dec_eq(v___x_4502_, v___x_4514_);
if (v___x_4521_ == 0)
{
uint8_t v___x_4522_; lean_object* v___x_4523_; lean_object* v___x_4524_; lean_object* v___x_4525_; 
lean_del_object(v___x_4511_);
lean_del_object(v___x_4506_);
v___x_4522_ = 1;
v___x_4523_ = lean_unsigned_to_nat(1u);
v___x_4524_ = lean_nat_add(v___x_4502_, v___x_4523_);
v___x_4525_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_4477_, v___x_4522_, v___x_4520_, v___x_4502_, v___x_4524_, v_snd_4509_, v___y_4501_);
if (lean_obj_tag(v___x_4525_) == 0)
{
lean_object* v_a_4526_; lean_object* v___x_4528_; uint8_t v_isShared_4529_; uint8_t v_isSharedCheck_4543_; 
v_a_4526_ = lean_ctor_get(v___x_4525_, 0);
v_isSharedCheck_4543_ = !lean_is_exclusive(v___x_4525_);
if (v_isSharedCheck_4543_ == 0)
{
v___x_4528_ = v___x_4525_;
v_isShared_4529_ = v_isSharedCheck_4543_;
goto v_resetjp_4527_;
}
else
{
lean_inc(v_a_4526_);
lean_dec(v___x_4525_);
v___x_4528_ = lean_box(0);
v_isShared_4529_ = v_isSharedCheck_4543_;
goto v_resetjp_4527_;
}
v_resetjp_4527_:
{
lean_object* v_fst_4530_; lean_object* v_snd_4531_; lean_object* v___x_4533_; uint8_t v_isShared_4534_; uint8_t v_isSharedCheck_4542_; 
v_fst_4530_ = lean_ctor_get(v_a_4526_, 0);
v_snd_4531_ = lean_ctor_get(v_a_4526_, 1);
v_isSharedCheck_4542_ = !lean_is_exclusive(v_a_4526_);
if (v_isSharedCheck_4542_ == 0)
{
v___x_4533_ = v_a_4526_;
v_isShared_4534_ = v_isSharedCheck_4542_;
goto v_resetjp_4532_;
}
else
{
lean_inc(v_snd_4531_);
lean_inc(v_fst_4530_);
lean_dec(v_a_4526_);
v___x_4533_ = lean_box(0);
v_isShared_4534_ = v_isSharedCheck_4542_;
goto v_resetjp_4532_;
}
v_resetjp_4532_:
{
lean_object* v___x_4535_; lean_object* v___x_4537_; 
v___x_4535_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v_fst_4530_);
if (v_isShared_4534_ == 0)
{
lean_ctor_set(v___x_4533_, 0, v___x_4535_);
v___x_4537_ = v___x_4533_;
goto v_reusejp_4536_;
}
else
{
lean_object* v_reuseFailAlloc_4541_; 
v_reuseFailAlloc_4541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4541_, 0, v___x_4535_);
lean_ctor_set(v_reuseFailAlloc_4541_, 1, v_snd_4531_);
v___x_4537_ = v_reuseFailAlloc_4541_;
goto v_reusejp_4536_;
}
v_reusejp_4536_:
{
lean_object* v___x_4539_; 
if (v_isShared_4529_ == 0)
{
lean_ctor_set(v___x_4528_, 0, v___x_4537_);
v___x_4539_ = v___x_4528_;
goto v_reusejp_4538_;
}
else
{
lean_object* v_reuseFailAlloc_4540_; 
v_reuseFailAlloc_4540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4540_, 0, v___x_4537_);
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
}
else
{
return v___x_4525_;
}
}
else
{
lean_object* v___x_4544_; lean_object* v___x_4546_; 
lean_dec_ref(v_leanOpts_4477_);
v___x_4544_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v___x_4520_);
if (v_isShared_4512_ == 0)
{
lean_ctor_set(v___x_4511_, 0, v___x_4544_);
v___x_4546_ = v___x_4511_;
goto v_reusejp_4545_;
}
else
{
lean_object* v_reuseFailAlloc_4550_; 
v_reuseFailAlloc_4550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4550_, 0, v___x_4544_);
lean_ctor_set(v_reuseFailAlloc_4550_, 1, v_snd_4509_);
v___x_4546_ = v_reuseFailAlloc_4550_;
goto v_reusejp_4545_;
}
v_reusejp_4545_:
{
lean_object* v___x_4548_; 
if (v_isShared_4507_ == 0)
{
lean_ctor_set(v___x_4506_, 0, v___x_4546_);
v___x_4548_ = v___x_4506_;
goto v_reusejp_4547_;
}
else
{
lean_object* v_reuseFailAlloc_4549_; 
v_reuseFailAlloc_4549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4549_, 0, v___x_4546_);
v___x_4548_ = v_reuseFailAlloc_4549_;
goto v_reusejp_4547_;
}
v_reusejp_4547_:
{
return v___x_4548_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4554_; lean_object* v___x_4556_; uint8_t v_isShared_4557_; uint8_t v_isSharedCheck_4561_; 
lean_del_object(v___x_4498_);
lean_dec_ref(v_leanOpts_4477_);
v_a_4554_ = lean_ctor_get(v___x_4503_, 0);
v_isSharedCheck_4561_ = !lean_is_exclusive(v___x_4503_);
if (v_isSharedCheck_4561_ == 0)
{
v___x_4556_ = v___x_4503_;
v_isShared_4557_ = v_isSharedCheck_4561_;
goto v_resetjp_4555_;
}
else
{
lean_inc(v_a_4554_);
lean_dec(v___x_4503_);
v___x_4556_ = lean_box(0);
v_isShared_4557_ = v_isSharedCheck_4561_;
goto v_resetjp_4555_;
}
v_resetjp_4555_:
{
lean_object* v___x_4559_; 
if (v_isShared_4557_ == 0)
{
v___x_4559_ = v___x_4556_;
goto v_reusejp_4558_;
}
else
{
lean_object* v_reuseFailAlloc_4560_; 
v_reuseFailAlloc_4560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4560_, 0, v_a_4554_);
v___x_4559_ = v_reuseFailAlloc_4560_;
goto v_reusejp_4558_;
}
v_reusejp_4558_:
{
return v___x_4559_;
}
}
}
}
}
}
else
{
lean_object* v_a_4572_; lean_object* v___x_4574_; uint8_t v_isShared_4575_; uint8_t v_isSharedCheck_4579_; 
lean_dec_ref(v___x_4491_);
lean_dec_ref(v_leanOpts_4477_);
lean_dec_ref(v_ws_4475_);
v_a_4572_ = lean_ctor_get(v___x_4493_, 0);
v_isSharedCheck_4579_ = !lean_is_exclusive(v___x_4493_);
if (v_isSharedCheck_4579_ == 0)
{
v___x_4574_ = v___x_4493_;
v_isShared_4575_ = v_isSharedCheck_4579_;
goto v_resetjp_4573_;
}
else
{
lean_inc(v_a_4572_);
lean_dec(v___x_4493_);
v___x_4574_ = lean_box(0);
v_isShared_4575_ = v_isSharedCheck_4579_;
goto v_resetjp_4573_;
}
v_resetjp_4573_:
{
lean_object* v___x_4577_; 
if (v_isShared_4575_ == 0)
{
v___x_4577_ = v___x_4574_;
goto v_reusejp_4576_;
}
else
{
lean_object* v_reuseFailAlloc_4578_; 
v_reuseFailAlloc_4578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4578_, 0, v_a_4572_);
v___x_4577_ = v_reuseFailAlloc_4578_;
goto v_reusejp_4576_;
}
v_reusejp_4576_:
{
return v___x_4577_;
}
}
}
}
else
{
lean_object* v_a_4580_; lean_object* v___x_4582_; uint8_t v_isShared_4583_; uint8_t v_isSharedCheck_4587_; 
lean_dec_ref(v_leanOpts_4477_);
lean_dec_ref(v_ws_4475_);
v_a_4580_ = lean_ctor_get(v___x_4481_, 0);
v_isSharedCheck_4587_ = !lean_is_exclusive(v___x_4481_);
if (v_isSharedCheck_4587_ == 0)
{
v___x_4582_ = v___x_4481_;
v_isShared_4583_ = v_isSharedCheck_4587_;
goto v_resetjp_4581_;
}
else
{
lean_inc(v_a_4580_);
lean_dec(v___x_4481_);
v___x_4582_ = lean_box(0);
v_isShared_4583_ = v_isSharedCheck_4587_;
goto v_resetjp_4581_;
}
v_resetjp_4581_:
{
lean_object* v___x_4585_; 
if (v_isShared_4583_ == 0)
{
v___x_4585_ = v___x_4582_;
goto v_reusejp_4584_;
}
else
{
lean_object* v_reuseFailAlloc_4586_; 
v_reuseFailAlloc_4586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4586_, 0, v_a_4580_);
v___x_4585_ = v_reuseFailAlloc_4586_;
goto v_reusejp_4584_;
}
v_reusejp_4584_:
{
return v___x_4585_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0___boxed(lean_object* v_a_4588_, lean_object* v_ws_4589_, lean_object* v_toUpdate_4590_, lean_object* v_leanOpts_4591_, lean_object* v_updateToolchain_4592_, lean_object* v_a_4593_){
_start:
{
uint8_t v_updateToolchain_boxed_4594_; lean_object* v_res_4595_; 
v_updateToolchain_boxed_4594_ = lean_unbox(v_updateToolchain_4592_);
v_res_4595_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(v_a_4588_, v_ws_4589_, v_toUpdate_4590_, v_leanOpts_4591_, v_updateToolchain_boxed_4594_);
lean_dec_ref(v_a_4588_);
return v_res_4595_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(lean_object* v_as_4596_, size_t v_i_4597_, size_t v_stop_4598_, lean_object* v_b_4599_, lean_object* v___y_4600_, lean_object* v___y_4601_){
_start:
{
uint8_t v___x_4603_; 
v___x_4603_ = lean_usize_dec_eq(v_i_4597_, v_stop_4598_);
if (v___x_4603_ == 0)
{
lean_object* v___x_4604_; lean_object* v___x_4605_; 
v___x_4604_ = lean_array_uget_borrowed(v_as_4596_, v_i_4597_);
lean_inc(v___x_4604_);
v___x_4605_ = l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(v___x_4604_, v___y_4600_, v___y_4601_);
if (lean_obj_tag(v___x_4605_) == 0)
{
lean_object* v_a_4606_; size_t v___x_4607_; size_t v___x_4608_; 
v_a_4606_ = lean_ctor_get(v___x_4605_, 0);
lean_inc(v_a_4606_);
lean_dec_ref_known(v___x_4605_, 1);
v___x_4607_ = ((size_t)1ULL);
v___x_4608_ = lean_usize_add(v_i_4597_, v___x_4607_);
v_i_4597_ = v___x_4608_;
v_b_4599_ = v_a_4606_;
goto _start;
}
else
{
return v___x_4605_;
}
}
else
{
lean_object* v___x_4610_; 
v___x_4610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4610_, 0, v_b_4599_);
return v___x_4610_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1___boxed(lean_object* v_as_4611_, lean_object* v_i_4612_, lean_object* v_stop_4613_, lean_object* v_b_4614_, lean_object* v___y_4615_, lean_object* v___y_4616_, lean_object* v___y_4617_){
_start:
{
size_t v_i_boxed_4618_; size_t v_stop_boxed_4619_; lean_object* v_res_4620_; 
v_i_boxed_4618_ = lean_unbox_usize(v_i_4612_);
lean_dec(v_i_4612_);
v_stop_boxed_4619_ = lean_unbox_usize(v_stop_4613_);
lean_dec(v_stop_4613_);
v_res_4620_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(v_as_4611_, v_i_boxed_4618_, v_stop_boxed_4619_, v_b_4614_, v___y_4615_, v___y_4616_);
lean_dec_ref(v___y_4616_);
lean_dec(v___y_4615_);
lean_dec_ref(v_as_4611_);
return v_res_4620_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_updateAndMaterialize(lean_object* v_ws_4621_, lean_object* v_toUpdate_4622_, lean_object* v_leanOpts_4623_, uint8_t v_updateToolchain_4624_, lean_object* v_a_4625_){
_start:
{
lean_object* v___x_4627_; 
v___x_4627_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(v_a_4625_, v_ws_4621_, v_toUpdate_4622_, v_leanOpts_4623_, v_updateToolchain_4624_);
if (lean_obj_tag(v___x_4627_) == 0)
{
lean_object* v_a_4628_; lean_object* v_fst_4629_; lean_object* v_snd_4630_; lean_object* v___x_4631_; 
v_a_4628_ = lean_ctor_get(v___x_4627_, 0);
lean_inc(v_a_4628_);
lean_dec_ref_known(v___x_4627_, 1);
v_fst_4629_ = lean_ctor_get(v_a_4628_, 0);
lean_inc(v_fst_4629_);
v_snd_4630_ = lean_ctor_get(v_a_4628_, 1);
lean_inc(v_snd_4630_);
lean_dec(v_a_4628_);
v___x_4631_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(v_fst_4629_, v_snd_4630_);
lean_dec(v_snd_4630_);
if (lean_obj_tag(v___x_4631_) == 0)
{
lean_object* v___x_4633_; uint8_t v_isShared_4634_; uint8_t v_isSharedCheck_4662_; 
v_isSharedCheck_4662_ = !lean_is_exclusive(v___x_4631_);
if (v_isSharedCheck_4662_ == 0)
{
lean_object* v_unused_4663_; 
v_unused_4663_ = lean_ctor_get(v___x_4631_, 0);
lean_dec(v_unused_4663_);
v___x_4633_ = v___x_4631_;
v_isShared_4634_ = v_isSharedCheck_4662_;
goto v_resetjp_4632_;
}
else
{
lean_dec(v___x_4631_);
v___x_4633_ = lean_box(0);
v_isShared_4634_ = v_isSharedCheck_4662_;
goto v_resetjp_4632_;
}
v_resetjp_4632_:
{
lean_object* v_packages_4635_; lean_object* v___x_4636_; lean_object* v___x_4637_; uint8_t v___x_4638_; 
v_packages_4635_ = lean_ctor_get(v_fst_4629_, 4);
v___x_4636_ = lean_unsigned_to_nat(0u);
v___x_4637_ = lean_array_get_size(v_packages_4635_);
v___x_4638_ = lean_nat_dec_lt(v___x_4636_, v___x_4637_);
if (v___x_4638_ == 0)
{
lean_object* v___x_4640_; 
if (v_isShared_4634_ == 0)
{
lean_ctor_set(v___x_4633_, 0, v_fst_4629_);
v___x_4640_ = v___x_4633_;
goto v_reusejp_4639_;
}
else
{
lean_object* v_reuseFailAlloc_4641_; 
v_reuseFailAlloc_4641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4641_, 0, v_fst_4629_);
v___x_4640_ = v_reuseFailAlloc_4641_;
goto v_reusejp_4639_;
}
v_reusejp_4639_:
{
return v___x_4640_;
}
}
else
{
lean_object* v___x_4642_; size_t v___x_4643_; size_t v___x_4644_; lean_object* v___x_4645_; 
lean_del_object(v___x_4633_);
v___x_4642_ = lean_box(0);
v___x_4643_ = ((size_t)0ULL);
v___x_4644_ = lean_usize_of_nat(v___x_4637_);
v___x_4645_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(v_packages_4635_, v___x_4643_, v___x_4644_, v___x_4642_, v_fst_4629_, v_a_4625_);
if (lean_obj_tag(v___x_4645_) == 0)
{
lean_object* v___x_4647_; uint8_t v_isShared_4648_; uint8_t v_isSharedCheck_4652_; 
v_isSharedCheck_4652_ = !lean_is_exclusive(v___x_4645_);
if (v_isSharedCheck_4652_ == 0)
{
lean_object* v_unused_4653_; 
v_unused_4653_ = lean_ctor_get(v___x_4645_, 0);
lean_dec(v_unused_4653_);
v___x_4647_ = v___x_4645_;
v_isShared_4648_ = v_isSharedCheck_4652_;
goto v_resetjp_4646_;
}
else
{
lean_dec(v___x_4645_);
v___x_4647_ = lean_box(0);
v_isShared_4648_ = v_isSharedCheck_4652_;
goto v_resetjp_4646_;
}
v_resetjp_4646_:
{
lean_object* v___x_4650_; 
if (v_isShared_4648_ == 0)
{
lean_ctor_set(v___x_4647_, 0, v_fst_4629_);
v___x_4650_ = v___x_4647_;
goto v_reusejp_4649_;
}
else
{
lean_object* v_reuseFailAlloc_4651_; 
v_reuseFailAlloc_4651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4651_, 0, v_fst_4629_);
v___x_4650_ = v_reuseFailAlloc_4651_;
goto v_reusejp_4649_;
}
v_reusejp_4649_:
{
return v___x_4650_;
}
}
}
else
{
lean_object* v_a_4654_; lean_object* v___x_4656_; uint8_t v_isShared_4657_; uint8_t v_isSharedCheck_4661_; 
lean_dec(v_fst_4629_);
v_a_4654_ = lean_ctor_get(v___x_4645_, 0);
v_isSharedCheck_4661_ = !lean_is_exclusive(v___x_4645_);
if (v_isSharedCheck_4661_ == 0)
{
v___x_4656_ = v___x_4645_;
v_isShared_4657_ = v_isSharedCheck_4661_;
goto v_resetjp_4655_;
}
else
{
lean_inc(v_a_4654_);
lean_dec(v___x_4645_);
v___x_4656_ = lean_box(0);
v_isShared_4657_ = v_isSharedCheck_4661_;
goto v_resetjp_4655_;
}
v_resetjp_4655_:
{
lean_object* v___x_4659_; 
if (v_isShared_4657_ == 0)
{
v___x_4659_ = v___x_4656_;
goto v_reusejp_4658_;
}
else
{
lean_object* v_reuseFailAlloc_4660_; 
v_reuseFailAlloc_4660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4660_, 0, v_a_4654_);
v___x_4659_ = v_reuseFailAlloc_4660_;
goto v_reusejp_4658_;
}
v_reusejp_4658_:
{
return v___x_4659_;
}
}
}
}
}
}
else
{
lean_object* v_a_4664_; lean_object* v___x_4666_; uint8_t v_isShared_4667_; uint8_t v_isSharedCheck_4676_; 
lean_dec(v_fst_4629_);
v_a_4664_ = lean_ctor_get(v___x_4631_, 0);
v_isSharedCheck_4676_ = !lean_is_exclusive(v___x_4631_);
if (v_isSharedCheck_4676_ == 0)
{
v___x_4666_ = v___x_4631_;
v_isShared_4667_ = v_isSharedCheck_4676_;
goto v_resetjp_4665_;
}
else
{
lean_inc(v_a_4664_);
lean_dec(v___x_4631_);
v___x_4666_ = lean_box(0);
v_isShared_4667_ = v_isSharedCheck_4676_;
goto v_resetjp_4665_;
}
v_resetjp_4665_:
{
lean_object* v___x_4668_; uint8_t v___x_4669_; lean_object* v___x_4670_; lean_object* v___x_4671_; lean_object* v___x_4672_; lean_object* v___x_4674_; 
v___x_4668_ = lean_io_error_to_string(v_a_4664_);
v___x_4669_ = 3;
v___x_4670_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4670_, 0, v___x_4668_);
lean_ctor_set_uint8(v___x_4670_, sizeof(void*)*1, v___x_4669_);
lean_inc_ref(v_a_4625_);
v___x_4671_ = lean_apply_2(v_a_4625_, v___x_4670_, lean_box(0));
v___x_4672_ = lean_box(0);
if (v_isShared_4667_ == 0)
{
lean_ctor_set(v___x_4666_, 0, v___x_4672_);
v___x_4674_ = v___x_4666_;
goto v_reusejp_4673_;
}
else
{
lean_object* v_reuseFailAlloc_4675_; 
v_reuseFailAlloc_4675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4675_, 0, v___x_4672_);
v___x_4674_ = v_reuseFailAlloc_4675_;
goto v_reusejp_4673_;
}
v_reusejp_4673_:
{
return v___x_4674_;
}
}
}
}
else
{
lean_object* v_a_4677_; lean_object* v___x_4679_; uint8_t v_isShared_4680_; uint8_t v_isSharedCheck_4684_; 
v_a_4677_ = lean_ctor_get(v___x_4627_, 0);
v_isSharedCheck_4684_ = !lean_is_exclusive(v___x_4627_);
if (v_isSharedCheck_4684_ == 0)
{
v___x_4679_ = v___x_4627_;
v_isShared_4680_ = v_isSharedCheck_4684_;
goto v_resetjp_4678_;
}
else
{
lean_inc(v_a_4677_);
lean_dec(v___x_4627_);
v___x_4679_ = lean_box(0);
v_isShared_4680_ = v_isSharedCheck_4684_;
goto v_resetjp_4678_;
}
v_resetjp_4678_:
{
lean_object* v___x_4682_; 
if (v_isShared_4680_ == 0)
{
v___x_4682_ = v___x_4679_;
goto v_reusejp_4681_;
}
else
{
lean_object* v_reuseFailAlloc_4683_; 
v_reuseFailAlloc_4683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4683_, 0, v_a_4677_);
v___x_4682_ = v_reuseFailAlloc_4683_;
goto v_reusejp_4681_;
}
v_reusejp_4681_:
{
return v___x_4682_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_updateAndMaterialize___boxed(lean_object* v_ws_4685_, lean_object* v_toUpdate_4686_, lean_object* v_leanOpts_4687_, lean_object* v_updateToolchain_4688_, lean_object* v_a_4689_, lean_object* v_a_4690_){
_start:
{
uint8_t v_updateToolchain_boxed_4691_; lean_object* v_res_4692_; 
v_updateToolchain_boxed_4691_ = lean_unbox(v_updateToolchain_4688_);
v_res_4692_ = l_Lake_Workspace_updateAndMaterialize(v_ws_4685_, v_toUpdate_4686_, v_leanOpts_4687_, v_updateToolchain_boxed_4691_, v_a_4689_);
lean_dec_ref(v_a_4689_);
return v_res_4692_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(lean_object* v_name_4697_, lean_object* v_what_4698_, lean_object* v___y_4699_){
_start:
{
lean_object* v___x_4701_; lean_object* v___x_4702_; lean_object* v___x_4703_; lean_object* v___x_4704_; uint8_t v___x_4705_; lean_object* v___x_4706_; lean_object* v___x_4707_; lean_object* v___x_4708_; lean_object* v___x_4709_; lean_object* v___x_4710_; lean_object* v___x_4711_; lean_object* v___x_4712_; uint8_t v___x_4713_; lean_object* v___x_4714_; lean_object* v___x_4715_; lean_object* v___x_4716_; 
v___x_4701_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__0));
v___x_4702_ = lean_string_append(v___x_4701_, v_what_4698_);
v___x_4703_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__1));
v___x_4704_ = lean_string_append(v___x_4702_, v___x_4703_);
v___x_4705_ = 1;
v___x_4706_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4697_, v___x_4705_);
v___x_4707_ = lean_string_append(v___x_4704_, v___x_4706_);
v___x_4708_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__2));
v___x_4709_ = lean_string_append(v___x_4707_, v___x_4708_);
v___x_4710_ = lean_string_append(v___x_4709_, v___x_4706_);
lean_dec_ref(v___x_4706_);
v___x_4711_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__3));
v___x_4712_ = lean_string_append(v___x_4710_, v___x_4711_);
v___x_4713_ = 2;
v___x_4714_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4714_, 0, v___x_4712_);
lean_ctor_set_uint8(v___x_4714_, sizeof(void*)*1, v___x_4713_);
lean_inc_ref(v___y_4699_);
v___x_4715_ = lean_apply_2(v___y_4699_, v___x_4714_, lean_box(0));
v___x_4716_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4716_, 0, v___x_4715_);
return v___x_4716_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___boxed(lean_object* v_name_4717_, lean_object* v_what_4718_, lean_object* v___y_4719_, lean_object* v___y_4720_){
_start:
{
lean_object* v_res_4721_; 
v_res_4721_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4717_, v_what_4718_, v___y_4719_);
lean_dec_ref(v___y_4719_);
lean_dec_ref(v_what_4718_);
return v_res_4721_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(lean_object* v_pkgEntries_4725_, lean_object* v_as_4726_, size_t v_i_4727_, size_t v_stop_4728_, lean_object* v_b_4729_, lean_object* v___y_4730_){
_start:
{
lean_object* v_a_4733_; lean_object* v___y_4738_; uint8_t v___x_4740_; 
v___x_4740_ = lean_usize_dec_eq(v_i_4727_, v_stop_4728_);
if (v___x_4740_ == 0)
{
lean_object* v___x_4741_; lean_object* v_src_x3f_4742_; 
v___x_4741_ = lean_array_uget_borrowed(v_as_4726_, v_i_4727_);
v_src_x3f_4742_ = lean_ctor_get(v___x_4741_, 3);
if (lean_obj_tag(v_src_x3f_4742_) == 1)
{
lean_object* v_name_4743_; lean_object* v_val_4744_; lean_object* v___x_4745_; 
v_name_4743_ = lean_ctor_get(v___x_4741_, 0);
v_val_4744_ = lean_ctor_get(v_src_x3f_4742_, 0);
v___x_4745_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_pkgEntries_4725_, v_name_4743_);
if (lean_obj_tag(v___x_4745_) == 1)
{
lean_object* v_val_4746_; lean_object* v___y_4748_; 
v_val_4746_ = lean_ctor_get(v___x_4745_, 0);
lean_inc(v_val_4746_);
lean_dec_ref_known(v___x_4745_, 1);
if (lean_obj_tag(v_val_4744_) == 0)
{
lean_object* v_src_4751_; 
v_src_4751_ = lean_ctor_get(v_val_4746_, 4);
lean_inc_ref(v_src_4751_);
lean_dec(v_val_4746_);
if (lean_obj_tag(v_src_4751_) == 0)
{
lean_object* v___x_4752_; 
lean_dec_ref_known(v_src_4751_, 1);
v___x_4752_ = lean_box(0);
v_a_4733_ = v___x_4752_;
goto v___jp_4732_;
}
else
{
lean_dec_ref(v_src_4751_);
v___y_4748_ = v___y_4730_;
goto v___jp_4747_;
}
}
else
{
lean_object* v_src_4753_; 
v_src_4753_ = lean_ctor_get(v_val_4746_, 4);
lean_inc_ref(v_src_4753_);
lean_dec(v_val_4746_);
if (lean_obj_tag(v_src_4753_) == 1)
{
lean_object* v_url_4754_; lean_object* v_rev_4755_; lean_object* v_url_4756_; lean_object* v_inputRev_x3f_4757_; lean_object* v___y_4759_; uint8_t v___x_4765_; 
v_url_4754_ = lean_ctor_get(v_val_4744_, 0);
v_rev_4755_ = lean_ctor_get(v_val_4744_, 1);
v_url_4756_ = lean_ctor_get(v_src_4753_, 0);
lean_inc_ref(v_url_4756_);
v_inputRev_x3f_4757_ = lean_ctor_get(v_src_4753_, 2);
lean_inc(v_inputRev_x3f_4757_);
lean_dec_ref_known(v_src_4753_, 4);
v___x_4765_ = lean_string_dec_eq(v_url_4754_, v_url_4756_);
lean_dec_ref(v_url_4756_);
if (v___x_4765_ == 0)
{
lean_object* v___x_4766_; lean_object* v___x_4767_; 
v___x_4766_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__2));
lean_inc(v_name_4743_);
v___x_4767_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4743_, v___x_4766_, v___y_4730_);
if (lean_obj_tag(v___x_4767_) == 0)
{
lean_dec_ref_known(v___x_4767_, 1);
v___y_4759_ = v___y_4730_;
goto v___jp_4758_;
}
else
{
lean_dec(v_inputRev_x3f_4757_);
return v___x_4767_;
}
}
else
{
v___y_4759_ = v___y_4730_;
goto v___jp_4758_;
}
v___jp_4758_:
{
lean_object* v___x_4760_; uint8_t v___x_4761_; 
v___x_4760_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
lean_inc(v_rev_4755_);
v___x_4761_ = l_Option_instDecidableEq___redArg(v___x_4760_, v_rev_4755_, v_inputRev_x3f_4757_);
if (v___x_4761_ == 0)
{
lean_object* v___x_4762_; lean_object* v___x_4763_; 
v___x_4762_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__1));
lean_inc(v_name_4743_);
v___x_4763_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4743_, v___x_4762_, v___y_4759_);
v___y_4738_ = v___x_4763_;
goto v___jp_4737_;
}
else
{
lean_object* v___x_4764_; 
v___x_4764_ = lean_box(0);
v_a_4733_ = v___x_4764_;
goto v___jp_4732_;
}
}
}
else
{
lean_dec_ref(v_src_4753_);
v___y_4748_ = v___y_4730_;
goto v___jp_4747_;
}
}
v___jp_4747_:
{
lean_object* v___x_4749_; lean_object* v___x_4750_; 
v___x_4749_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__0));
lean_inc(v_name_4743_);
v___x_4750_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4743_, v___x_4749_, v___y_4748_);
v___y_4738_ = v___x_4750_;
goto v___jp_4737_;
}
}
else
{
lean_object* v___x_4768_; 
lean_dec(v___x_4745_);
v___x_4768_ = lean_box(0);
v_a_4733_ = v___x_4768_;
goto v___jp_4732_;
}
}
else
{
lean_object* v___x_4769_; 
v___x_4769_ = lean_box(0);
v_a_4733_ = v___x_4769_;
goto v___jp_4732_;
}
}
else
{
lean_object* v___x_4770_; 
v___x_4770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4770_, 0, v_b_4729_);
return v___x_4770_;
}
v___jp_4732_:
{
size_t v___x_4734_; size_t v___x_4735_; 
v___x_4734_ = ((size_t)1ULL);
v___x_4735_ = lean_usize_add(v_i_4727_, v___x_4734_);
v_i_4727_ = v___x_4735_;
v_b_4729_ = v_a_4733_;
goto _start;
}
v___jp_4737_:
{
if (lean_obj_tag(v___y_4738_) == 0)
{
lean_object* v_a_4739_; 
v_a_4739_ = lean_ctor_get(v___y_4738_, 0);
lean_inc(v_a_4739_);
lean_dec_ref_known(v___y_4738_, 1);
v_a_4733_ = v_a_4739_;
goto v___jp_4732_;
}
else
{
return v___y_4738_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___boxed(lean_object* v_pkgEntries_4771_, lean_object* v_as_4772_, lean_object* v_i_4773_, lean_object* v_stop_4774_, lean_object* v_b_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_){
_start:
{
size_t v_i_boxed_4778_; size_t v_stop_boxed_4779_; lean_object* v_res_4780_; 
v_i_boxed_4778_ = lean_unbox_usize(v_i_4773_);
lean_dec(v_i_4773_);
v_stop_boxed_4779_ = lean_unbox_usize(v_stop_4774_);
lean_dec(v_stop_4774_);
v_res_4780_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(v_pkgEntries_4771_, v_as_4772_, v_i_boxed_4778_, v_stop_boxed_4779_, v_b_4775_, v___y_4776_);
lean_dec_ref(v___y_4776_);
lean_dec_ref(v_as_4772_);
lean_dec(v_pkgEntries_4771_);
return v_res_4780_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_validateManifest(lean_object* v_pkgEntries_4781_, lean_object* v_deps_4782_, lean_object* v_a_4783_){
_start:
{
lean_object* v___x_4785_; lean_object* v___x_4786_; lean_object* v___x_4787_; uint8_t v___x_4788_; 
v___x_4785_ = lean_unsigned_to_nat(0u);
v___x_4786_ = lean_array_get_size(v_deps_4782_);
v___x_4787_ = lean_box(0);
v___x_4788_ = lean_nat_dec_lt(v___x_4785_, v___x_4786_);
if (v___x_4788_ == 0)
{
lean_object* v___x_4789_; 
v___x_4789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4789_, 0, v___x_4787_);
return v___x_4789_;
}
else
{
size_t v___x_4790_; size_t v___x_4791_; lean_object* v___x_4792_; 
v___x_4790_ = ((size_t)0ULL);
v___x_4791_ = lean_usize_of_nat(v___x_4786_);
v___x_4792_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(v_pkgEntries_4781_, v_deps_4782_, v___x_4790_, v___x_4791_, v___x_4787_, v_a_4783_);
return v___x_4792_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_validateManifest___boxed(lean_object* v_pkgEntries_4793_, lean_object* v_deps_4794_, lean_object* v_a_4795_, lean_object* v_a_4796_){
_start:
{
lean_object* v_res_4797_; 
v_res_4797_ = l___private_Lake_Load_Resolve_0__Lake_validateManifest(v_pkgEntries_4793_, v_deps_4794_, v_a_4795_);
lean_dec_ref(v_a_4795_);
lean_dec_ref(v_deps_4794_);
lean_dec(v_pkgEntries_4793_);
return v_res_4797_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(lean_object* v_x_4798_, lean_object* v_x_4799_){
_start:
{
if (lean_obj_tag(v_x_4798_) == 0)
{
if (lean_obj_tag(v_x_4799_) == 0)
{
uint8_t v___x_4800_; 
v___x_4800_ = 1;
return v___x_4800_;
}
else
{
uint8_t v___x_4801_; 
v___x_4801_ = 0;
return v___x_4801_;
}
}
else
{
if (lean_obj_tag(v_x_4799_) == 0)
{
uint8_t v___x_4802_; 
v___x_4802_ = 0;
return v___x_4802_;
}
else
{
lean_object* v_val_4803_; lean_object* v_val_4804_; uint8_t v___x_4805_; 
v_val_4803_ = lean_ctor_get(v_x_4798_, 0);
v_val_4804_ = lean_ctor_get(v_x_4799_, 0);
v___x_4805_ = lean_string_dec_eq(v_val_4803_, v_val_4804_);
return v___x_4805_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2___boxed(lean_object* v_x_4806_, lean_object* v_x_4807_){
_start:
{
uint8_t v_res_4808_; lean_object* v_r_4809_; 
v_res_4808_ = l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(v_x_4806_, v_x_4807_);
lean_dec(v_x_4807_);
lean_dec(v_x_4806_);
v_r_4809_ = lean_box(v_res_4808_);
return v_r_4809_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(lean_object* v_pkg_4815_, lean_object* v___y_4816_, lean_object* v___y_4817_, lean_object* v_leanOpts_4818_, uint8_t v_reconfigure_4819_, lean_object* v_as_4820_, size_t v_i_4821_, size_t v_stop_4822_, lean_object* v_b_4823_, lean_object* v___y_4824_){
_start:
{
uint8_t v___x_4826_; 
v___x_4826_ = lean_usize_dec_eq(v_i_4821_, v_stop_4822_);
if (v___x_4826_ == 0)
{
lean_object* v_ws_4827_; lean_object* v_depIdxs_4828_; lean_object* v___x_4830_; uint8_t v_isShared_4831_; uint8_t v_isSharedCheck_4958_; 
v_ws_4827_ = lean_ctor_get(v_b_4823_, 0);
v_depIdxs_4828_ = lean_ctor_get(v_b_4823_, 1);
v_isSharedCheck_4958_ = !lean_is_exclusive(v_b_4823_);
if (v_isSharedCheck_4958_ == 0)
{
v___x_4830_ = v_b_4823_;
v_isShared_4831_ = v_isSharedCheck_4958_;
goto v_resetjp_4829_;
}
else
{
lean_inc(v_depIdxs_4828_);
lean_inc(v_ws_4827_);
lean_dec(v_b_4823_);
v___x_4830_ = lean_box(0);
v_isShared_4831_ = v_isSharedCheck_4958_;
goto v_resetjp_4829_;
}
v_resetjp_4829_:
{
lean_object* v_lakeEnv_4832_; lean_object* v_packages_4833_; size_t v___x_4834_; size_t v___x_4835_; lean_object* v___x_4836_; lean_object* v___f_4837_; lean_object* v___x_4838_; lean_object* v___x_4839_; 
v_lakeEnv_4832_ = lean_ctor_get(v_ws_4827_, 0);
v_packages_4833_ = lean_ctor_get(v_ws_4827_, 4);
v___x_4834_ = ((size_t)1ULL);
v___x_4835_ = lean_usize_sub(v_i_4821_, v___x_4834_);
v___x_4836_ = lean_array_uget_borrowed(v_as_4820_, v___x_4835_);
lean_inc(v___x_4836_);
v___f_4837_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4837_, 0, v___x_4836_);
v___x_4838_ = lean_unsigned_to_nat(0u);
v___x_4839_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_4837_, v_packages_4833_, v___x_4838_);
if (lean_obj_tag(v___x_4839_) == 1)
{
lean_object* v_val_4840_; lean_object* v___x_4841_; lean_object* v___x_4843_; 
v_val_4840_ = lean_ctor_get(v___x_4839_, 0);
lean_inc(v_val_4840_);
lean_dec_ref_known(v___x_4839_, 1);
v___x_4841_ = lean_array_push(v_depIdxs_4828_, v_val_4840_);
if (v_isShared_4831_ == 0)
{
lean_ctor_set(v___x_4830_, 1, v___x_4841_);
v___x_4843_ = v___x_4830_;
goto v_reusejp_4842_;
}
else
{
lean_object* v_reuseFailAlloc_4845_; 
v_reuseFailAlloc_4845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4845_, 0, v_ws_4827_);
lean_ctor_set(v_reuseFailAlloc_4845_, 1, v___x_4841_);
v___x_4843_ = v_reuseFailAlloc_4845_;
goto v_reusejp_4842_;
}
v_reusejp_4842_:
{
v_i_4821_ = v___x_4835_;
v_b_4823_ = v___x_4843_;
goto _start;
}
}
else
{
lean_object* v_wsIdx_4846_; lean_object* v_baseName_4847_; lean_object* v_name_4848_; lean_object* v_opts_4849_; uint8_t v___x_4850_; 
lean_dec(v___x_4839_);
v_wsIdx_4846_ = lean_ctor_get(v_pkg_4815_, 0);
v_baseName_4847_ = lean_ctor_get(v_pkg_4815_, 1);
v_name_4848_ = lean_ctor_get(v___x_4836_, 0);
v_opts_4849_ = lean_ctor_get(v___x_4836_, 4);
v___x_4850_ = lean_name_eq(v_baseName_4847_, v_name_4848_);
if (v___x_4850_ == 0)
{
lean_object* v___x_4851_; 
v___x_4851_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___y_4816_, v_name_4848_);
if (lean_obj_tag(v___x_4851_) == 1)
{
lean_object* v_val_4852_; lean_object* v___x_4853_; lean_object* v_dir_4854_; lean_object* v___x_4855_; 
v_val_4852_ = lean_ctor_get(v___x_4851_, 0);
lean_inc(v_val_4852_);
lean_dec_ref_known(v___x_4851_, 1);
v___x_4853_ = lean_array_fget_borrowed(v_packages_4833_, v___x_4838_);
v_dir_4854_ = lean_ctor_get(v___x_4853_, 4);
lean_inc_ref(v___y_4817_);
lean_inc_ref(v_dir_4854_);
v___x_4855_ = l_Lake_PackageEntry_materialize(v_val_4852_, v_lakeEnv_4832_, v_dir_4854_, v___y_4817_, v___y_4824_);
if (lean_obj_tag(v___x_4855_) == 0)
{
lean_object* v_a_4856_; lean_object* v___x_4858_; uint8_t v_isShared_4859_; uint8_t v_isSharedCheck_4912_; 
v_a_4856_ = lean_ctor_get(v___x_4855_, 0);
v_isSharedCheck_4912_ = !lean_is_exclusive(v___x_4855_);
if (v_isSharedCheck_4912_ == 0)
{
v___x_4858_ = v___x_4855_;
v_isShared_4859_ = v_isSharedCheck_4912_;
goto v_resetjp_4857_;
}
else
{
lean_inc(v_a_4856_);
lean_dec(v___x_4855_);
v___x_4858_ = lean_box(0);
v_isShared_4859_ = v_isSharedCheck_4912_;
goto v_resetjp_4857_;
}
v_resetjp_4857_:
{
lean_object* v___x_4860_; lean_object* v_wsIdx_4861_; lean_object* v___x_4862_; 
v___x_4860_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_4861_ = lean_array_get_size(v_packages_4833_);
lean_inc_ref(v_leanOpts_4818_);
lean_inc(v_opts_4849_);
v___x_4862_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_4827_, v_a_4856_, v_opts_4849_, v_leanOpts_4818_, v_reconfigure_4819_, v___x_4860_);
if (lean_obj_tag(v___x_4862_) == 0)
{
lean_object* v_a_4863_; lean_object* v_a_4864_; lean_object* v___x_4865_; lean_object* v___x_4867_; 
lean_del_object(v___x_4858_);
v_a_4863_ = lean_ctor_get(v___x_4862_, 0);
lean_inc(v_a_4863_);
v_a_4864_ = lean_ctor_get(v___x_4862_, 1);
lean_inc(v_a_4864_);
lean_dec_ref_known(v___x_4862_, 2);
v___x_4865_ = lean_array_push(v_depIdxs_4828_, v_wsIdx_4861_);
if (v_isShared_4831_ == 0)
{
lean_ctor_set(v___x_4830_, 1, v___x_4865_);
lean_ctor_set(v___x_4830_, 0, v_a_4863_);
v___x_4867_ = v___x_4830_;
goto v_reusejp_4866_;
}
else
{
lean_object* v_reuseFailAlloc_4884_; 
v_reuseFailAlloc_4884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4884_, 0, v_a_4863_);
lean_ctor_set(v_reuseFailAlloc_4884_, 1, v___x_4865_);
v___x_4867_ = v_reuseFailAlloc_4884_;
goto v_reusejp_4866_;
}
v_reusejp_4866_:
{
lean_object* v___x_4868_; uint8_t v___x_4869_; 
v___x_4868_ = lean_array_get_size(v_a_4864_);
v___x_4869_ = lean_nat_dec_lt(v___x_4838_, v___x_4868_);
if (v___x_4869_ == 0)
{
lean_dec(v_a_4864_);
v_i_4821_ = v___x_4835_;
v_b_4823_ = v___x_4867_;
goto _start;
}
else
{
lean_object* v___x_4871_; size_t v___x_4872_; size_t v___x_4873_; lean_object* v___x_4874_; 
v___x_4871_ = lean_box(0);
v___x_4872_ = ((size_t)0ULL);
v___x_4873_ = lean_usize_of_nat(v___x_4868_);
v___x_4874_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4864_, v___x_4872_, v___x_4873_, v___x_4871_, v___y_4824_);
lean_dec(v_a_4864_);
if (lean_obj_tag(v___x_4874_) == 0)
{
lean_dec_ref_known(v___x_4874_, 1);
v_i_4821_ = v___x_4835_;
v_b_4823_ = v___x_4867_;
goto _start;
}
else
{
lean_object* v_a_4876_; lean_object* v___x_4878_; uint8_t v_isShared_4879_; uint8_t v_isSharedCheck_4883_; 
lean_dec_ref(v___x_4867_);
lean_dec_ref(v_leanOpts_4818_);
lean_dec_ref(v___y_4817_);
lean_dec_ref(v_pkg_4815_);
v_a_4876_ = lean_ctor_get(v___x_4874_, 0);
v_isSharedCheck_4883_ = !lean_is_exclusive(v___x_4874_);
if (v_isSharedCheck_4883_ == 0)
{
v___x_4878_ = v___x_4874_;
v_isShared_4879_ = v_isSharedCheck_4883_;
goto v_resetjp_4877_;
}
else
{
lean_inc(v_a_4876_);
lean_dec(v___x_4874_);
v___x_4878_ = lean_box(0);
v_isShared_4879_ = v_isSharedCheck_4883_;
goto v_resetjp_4877_;
}
v_resetjp_4877_:
{
lean_object* v___x_4881_; 
if (v_isShared_4879_ == 0)
{
v___x_4881_ = v___x_4878_;
goto v_reusejp_4880_;
}
else
{
lean_object* v_reuseFailAlloc_4882_; 
v_reuseFailAlloc_4882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4882_, 0, v_a_4876_);
v___x_4881_ = v_reuseFailAlloc_4882_;
goto v_reusejp_4880_;
}
v_reusejp_4880_:
{
return v___x_4881_;
}
}
}
}
}
}
else
{
lean_object* v_a_4885_; lean_object* v___x_4886_; uint8_t v___x_4887_; 
lean_del_object(v___x_4830_);
lean_dec_ref(v_depIdxs_4828_);
lean_dec_ref(v_leanOpts_4818_);
lean_dec_ref(v___y_4817_);
lean_dec_ref(v_pkg_4815_);
v_a_4885_ = lean_ctor_get(v___x_4862_, 1);
lean_inc(v_a_4885_);
lean_dec_ref_known(v___x_4862_, 2);
v___x_4886_ = lean_array_get_size(v_a_4885_);
v___x_4887_ = lean_nat_dec_lt(v___x_4838_, v___x_4886_);
if (v___x_4887_ == 0)
{
lean_object* v___x_4888_; lean_object* v___x_4890_; 
lean_dec(v_a_4885_);
v___x_4888_ = lean_box(0);
if (v_isShared_4859_ == 0)
{
lean_ctor_set_tag(v___x_4858_, 1);
lean_ctor_set(v___x_4858_, 0, v___x_4888_);
v___x_4890_ = v___x_4858_;
goto v_reusejp_4889_;
}
else
{
lean_object* v_reuseFailAlloc_4891_; 
v_reuseFailAlloc_4891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4891_, 0, v___x_4888_);
v___x_4890_ = v_reuseFailAlloc_4891_;
goto v_reusejp_4889_;
}
v_reusejp_4889_:
{
return v___x_4890_;
}
}
else
{
lean_object* v___x_4892_; size_t v___x_4893_; size_t v___x_4894_; lean_object* v___x_4895_; 
lean_del_object(v___x_4858_);
v___x_4892_ = lean_box(0);
v___x_4893_ = ((size_t)0ULL);
v___x_4894_ = lean_usize_of_nat(v___x_4886_);
v___x_4895_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4885_, v___x_4893_, v___x_4894_, v___x_4892_, v___y_4824_);
lean_dec(v_a_4885_);
if (lean_obj_tag(v___x_4895_) == 0)
{
lean_object* v___x_4897_; uint8_t v_isShared_4898_; uint8_t v_isSharedCheck_4902_; 
v_isSharedCheck_4902_ = !lean_is_exclusive(v___x_4895_);
if (v_isSharedCheck_4902_ == 0)
{
lean_object* v_unused_4903_; 
v_unused_4903_ = lean_ctor_get(v___x_4895_, 0);
lean_dec(v_unused_4903_);
v___x_4897_ = v___x_4895_;
v_isShared_4898_ = v_isSharedCheck_4902_;
goto v_resetjp_4896_;
}
else
{
lean_dec(v___x_4895_);
v___x_4897_ = lean_box(0);
v_isShared_4898_ = v_isSharedCheck_4902_;
goto v_resetjp_4896_;
}
v_resetjp_4896_:
{
lean_object* v___x_4900_; 
if (v_isShared_4898_ == 0)
{
lean_ctor_set_tag(v___x_4897_, 1);
lean_ctor_set(v___x_4897_, 0, v___x_4892_);
v___x_4900_ = v___x_4897_;
goto v_reusejp_4899_;
}
else
{
lean_object* v_reuseFailAlloc_4901_; 
v_reuseFailAlloc_4901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4901_, 0, v___x_4892_);
v___x_4900_ = v_reuseFailAlloc_4901_;
goto v_reusejp_4899_;
}
v_reusejp_4899_:
{
return v___x_4900_;
}
}
}
else
{
lean_object* v_a_4904_; lean_object* v___x_4906_; uint8_t v_isShared_4907_; uint8_t v_isSharedCheck_4911_; 
v_a_4904_ = lean_ctor_get(v___x_4895_, 0);
v_isSharedCheck_4911_ = !lean_is_exclusive(v___x_4895_);
if (v_isSharedCheck_4911_ == 0)
{
v___x_4906_ = v___x_4895_;
v_isShared_4907_ = v_isSharedCheck_4911_;
goto v_resetjp_4905_;
}
else
{
lean_inc(v_a_4904_);
lean_dec(v___x_4895_);
v___x_4906_ = lean_box(0);
v_isShared_4907_ = v_isSharedCheck_4911_;
goto v_resetjp_4905_;
}
v_resetjp_4905_:
{
lean_object* v___x_4909_; 
if (v_isShared_4907_ == 0)
{
v___x_4909_ = v___x_4906_;
goto v_reusejp_4908_;
}
else
{
lean_object* v_reuseFailAlloc_4910_; 
v_reuseFailAlloc_4910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4910_, 0, v_a_4904_);
v___x_4909_ = v_reuseFailAlloc_4910_;
goto v_reusejp_4908_;
}
v_reusejp_4908_:
{
return v___x_4909_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4913_; lean_object* v___x_4915_; uint8_t v_isShared_4916_; uint8_t v_isSharedCheck_4920_; 
lean_del_object(v___x_4830_);
lean_dec_ref(v_depIdxs_4828_);
lean_dec_ref(v_ws_4827_);
lean_dec_ref(v_leanOpts_4818_);
lean_dec_ref(v___y_4817_);
lean_dec_ref(v_pkg_4815_);
v_a_4913_ = lean_ctor_get(v___x_4855_, 0);
v_isSharedCheck_4920_ = !lean_is_exclusive(v___x_4855_);
if (v_isSharedCheck_4920_ == 0)
{
v___x_4915_ = v___x_4855_;
v_isShared_4916_ = v_isSharedCheck_4920_;
goto v_resetjp_4914_;
}
else
{
lean_inc(v_a_4913_);
lean_dec(v___x_4855_);
v___x_4915_ = lean_box(0);
v_isShared_4916_ = v_isSharedCheck_4920_;
goto v_resetjp_4914_;
}
v_resetjp_4914_:
{
lean_object* v___x_4918_; 
if (v_isShared_4916_ == 0)
{
v___x_4918_ = v___x_4915_;
goto v_reusejp_4917_;
}
else
{
lean_object* v_reuseFailAlloc_4919_; 
v_reuseFailAlloc_4919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4919_, 0, v_a_4913_);
v___x_4918_ = v_reuseFailAlloc_4919_;
goto v_reusejp_4917_;
}
v_reusejp_4917_:
{
return v___x_4918_;
}
}
}
}
else
{
uint8_t v___x_4921_; 
lean_inc(v_baseName_4847_);
lean_inc(v_wsIdx_4846_);
lean_dec(v___x_4851_);
lean_del_object(v___x_4830_);
lean_dec_ref(v_depIdxs_4828_);
lean_dec_ref(v_ws_4827_);
lean_dec_ref(v_leanOpts_4818_);
lean_dec_ref(v___y_4817_);
lean_dec_ref(v_pkg_4815_);
v___x_4921_ = lean_nat_dec_eq(v_wsIdx_4846_, v___x_4838_);
lean_dec(v_wsIdx_4846_);
if (v___x_4921_ == 0)
{
lean_object* v___x_4922_; uint8_t v___x_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___x_4928_; lean_object* v___x_4929_; lean_object* v___x_4930_; lean_object* v___x_4931_; uint8_t v___x_4932_; lean_object* v___x_4933_; lean_object* v___x_4934_; lean_object* v___x_4935_; lean_object* v___x_4936_; 
v___x_4922_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
v___x_4923_ = 1;
lean_inc(v_name_4848_);
v___x_4924_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4848_, v___x_4923_);
v___x_4925_ = lean_string_append(v___x_4922_, v___x_4924_);
lean_dec_ref(v___x_4924_);
v___x_4926_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__1));
v___x_4927_ = lean_string_append(v___x_4925_, v___x_4926_);
v___x_4928_ = l_Lean_Name_toString(v_baseName_4847_, v___x_4921_);
v___x_4929_ = lean_string_append(v___x_4927_, v___x_4928_);
lean_dec_ref(v___x_4928_);
v___x_4930_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__2));
v___x_4931_ = lean_string_append(v___x_4929_, v___x_4930_);
v___x_4932_ = 3;
v___x_4933_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4933_, 0, v___x_4931_);
lean_ctor_set_uint8(v___x_4933_, sizeof(void*)*1, v___x_4932_);
lean_inc_ref(v___y_4824_);
v___x_4934_ = lean_apply_2(v___y_4824_, v___x_4933_, lean_box(0));
v___x_4935_ = lean_box(0);
v___x_4936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4936_, 0, v___x_4935_);
return v___x_4936_;
}
else
{
lean_object* v___x_4937_; lean_object* v___x_4938_; lean_object* v___x_4939_; lean_object* v___x_4940_; lean_object* v___x_4941_; lean_object* v___x_4942_; lean_object* v___x_4943_; lean_object* v___x_4944_; uint8_t v___x_4945_; lean_object* v___x_4946_; lean_object* v___x_4947_; lean_object* v___x_4948_; lean_object* v___x_4949_; 
lean_dec(v_baseName_4847_);
v___x_4937_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
lean_inc(v_name_4848_);
v___x_4938_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4848_, v___x_4921_);
v___x_4939_ = lean_string_append(v___x_4937_, v___x_4938_);
v___x_4940_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__3));
v___x_4941_ = lean_string_append(v___x_4939_, v___x_4940_);
v___x_4942_ = lean_string_append(v___x_4941_, v___x_4938_);
lean_dec_ref(v___x_4938_);
v___x_4943_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__4));
v___x_4944_ = lean_string_append(v___x_4942_, v___x_4943_);
v___x_4945_ = 3;
v___x_4946_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4946_, 0, v___x_4944_);
lean_ctor_set_uint8(v___x_4946_, sizeof(void*)*1, v___x_4945_);
lean_inc_ref(v___y_4824_);
v___x_4947_ = lean_apply_2(v___y_4824_, v___x_4946_, lean_box(0));
v___x_4948_ = lean_box(0);
v___x_4949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4949_, 0, v___x_4948_);
return v___x_4949_;
}
}
}
else
{
lean_object* v___x_4950_; lean_object* v___x_4951_; lean_object* v___x_4952_; uint8_t v___x_4953_; lean_object* v___x_4954_; lean_object* v___x_4955_; lean_object* v___x_4956_; lean_object* v___x_4957_; 
lean_inc(v_baseName_4847_);
lean_del_object(v___x_4830_);
lean_dec_ref(v_depIdxs_4828_);
lean_dec_ref(v_ws_4827_);
lean_dec_ref(v_leanOpts_4818_);
lean_dec_ref(v___y_4817_);
lean_dec_ref(v_pkg_4815_);
v___x_4950_ = l_Lean_Name_toString(v_baseName_4847_, v___x_4826_);
v___x_4951_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_4952_ = lean_string_append(v___x_4950_, v___x_4951_);
v___x_4953_ = 3;
v___x_4954_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4954_, 0, v___x_4952_);
lean_ctor_set_uint8(v___x_4954_, sizeof(void*)*1, v___x_4953_);
lean_inc_ref(v___y_4824_);
v___x_4955_ = lean_apply_2(v___y_4824_, v___x_4954_, lean_box(0));
v___x_4956_ = lean_box(0);
v___x_4957_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4957_, 0, v___x_4956_);
return v___x_4957_;
}
}
}
}
else
{
lean_object* v___x_4959_; 
lean_dec_ref(v_leanOpts_4818_);
lean_dec_ref(v___y_4817_);
lean_dec_ref(v_pkg_4815_);
v___x_4959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4959_, 0, v_b_4823_);
return v___x_4959_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_pkg_4960_, lean_object* v___y_4961_, lean_object* v___y_4962_, lean_object* v_leanOpts_4963_, lean_object* v_reconfigure_4964_, lean_object* v_as_4965_, lean_object* v_i_4966_, lean_object* v_stop_4967_, lean_object* v_b_4968_, lean_object* v___y_4969_, lean_object* v___y_4970_){
_start:
{
uint8_t v_reconfigure_boxed_4971_; size_t v_i_boxed_4972_; size_t v_stop_boxed_4973_; lean_object* v_res_4974_; 
v_reconfigure_boxed_4971_ = lean_unbox(v_reconfigure_4964_);
v_i_boxed_4972_ = lean_unbox_usize(v_i_4966_);
lean_dec(v_i_4966_);
v_stop_boxed_4973_ = lean_unbox_usize(v_stop_4967_);
lean_dec(v_stop_4967_);
v_res_4974_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_4960_, v___y_4961_, v___y_4962_, v_leanOpts_4963_, v_reconfigure_boxed_4971_, v_as_4965_, v_i_boxed_4972_, v_stop_boxed_4973_, v_b_4968_, v___y_4969_);
lean_dec_ref(v___y_4969_);
lean_dec_ref(v_as_4965_);
lean_dec(v___y_4961_);
return v_res_4974_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(lean_object* v_start_4975_, lean_object* v_pkg_4976_, lean_object* v___y_4977_, lean_object* v___y_4978_, lean_object* v_leanOpts_4979_, uint8_t v_reconfigure_4980_, lean_object* v_as_4981_, size_t v_i_4982_, size_t v_stop_4983_, lean_object* v_b_4984_, lean_object* v___y_4985_){
_start:
{
uint8_t v___x_4987_; 
v___x_4987_ = lean_usize_dec_eq(v_i_4982_, v_stop_4983_);
if (v___x_4987_ == 0)
{
lean_object* v_ws_4988_; lean_object* v_depIdxs_4989_; lean_object* v___x_4991_; uint8_t v_isShared_4992_; uint8_t v_isSharedCheck_5119_; 
v_ws_4988_ = lean_ctor_get(v_b_4984_, 0);
v_depIdxs_4989_ = lean_ctor_get(v_b_4984_, 1);
v_isSharedCheck_5119_ = !lean_is_exclusive(v_b_4984_);
if (v_isSharedCheck_5119_ == 0)
{
v___x_4991_ = v_b_4984_;
v_isShared_4992_ = v_isSharedCheck_5119_;
goto v_resetjp_4990_;
}
else
{
lean_inc(v_depIdxs_4989_);
lean_inc(v_ws_4988_);
lean_dec(v_b_4984_);
v___x_4991_ = lean_box(0);
v_isShared_4992_ = v_isSharedCheck_5119_;
goto v_resetjp_4990_;
}
v_resetjp_4990_:
{
lean_object* v_lakeEnv_4993_; lean_object* v_packages_4994_; size_t v___x_4995_; size_t v___x_4996_; lean_object* v___x_4997_; lean_object* v___f_4998_; lean_object* v___x_4999_; lean_object* v___x_5000_; 
v_lakeEnv_4993_ = lean_ctor_get(v_ws_4988_, 0);
v_packages_4994_ = lean_ctor_get(v_ws_4988_, 4);
v___x_4995_ = ((size_t)1ULL);
v___x_4996_ = lean_usize_sub(v_i_4982_, v___x_4995_);
v___x_4997_ = lean_array_uget_borrowed(v_as_4981_, v___x_4996_);
lean_inc(v___x_4997_);
v___f_4998_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4998_, 0, v___x_4997_);
v___x_4999_ = lean_unsigned_to_nat(0u);
v___x_5000_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_4998_, v_packages_4994_, v___x_4999_);
if (lean_obj_tag(v___x_5000_) == 1)
{
lean_object* v_val_5001_; lean_object* v___x_5002_; lean_object* v___x_5004_; 
v_val_5001_ = lean_ctor_get(v___x_5000_, 0);
lean_inc(v_val_5001_);
lean_dec_ref_known(v___x_5000_, 1);
v___x_5002_ = lean_array_push(v_depIdxs_4989_, v_val_5001_);
if (v_isShared_4992_ == 0)
{
lean_ctor_set(v___x_4991_, 1, v___x_5002_);
v___x_5004_ = v___x_4991_;
goto v_reusejp_5003_;
}
else
{
lean_object* v_reuseFailAlloc_5006_; 
v_reuseFailAlloc_5006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5006_, 0, v_ws_4988_);
lean_ctor_set(v_reuseFailAlloc_5006_, 1, v___x_5002_);
v___x_5004_ = v_reuseFailAlloc_5006_;
goto v_reusejp_5003_;
}
v_reusejp_5003_:
{
lean_object* v___x_5005_; 
v___x_5005_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_4976_, v___y_4977_, v___y_4978_, v_leanOpts_4979_, v_reconfigure_4980_, v_as_4981_, v___x_4996_, v_stop_4983_, v___x_5004_, v___y_4985_);
return v___x_5005_;
}
}
else
{
lean_object* v_wsIdx_5007_; lean_object* v_baseName_5008_; lean_object* v_name_5009_; lean_object* v_opts_5010_; uint8_t v___x_5011_; 
lean_dec(v___x_5000_);
v_wsIdx_5007_ = lean_ctor_get(v_pkg_4976_, 0);
v_baseName_5008_ = lean_ctor_get(v_pkg_4976_, 1);
v_name_5009_ = lean_ctor_get(v___x_4997_, 0);
v_opts_5010_ = lean_ctor_get(v___x_4997_, 4);
v___x_5011_ = lean_name_eq(v_baseName_5008_, v_name_5009_);
if (v___x_5011_ == 0)
{
lean_object* v___x_5012_; 
v___x_5012_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___y_4977_, v_name_5009_);
if (lean_obj_tag(v___x_5012_) == 1)
{
lean_object* v_val_5013_; lean_object* v___x_5014_; lean_object* v_dir_5015_; lean_object* v___x_5016_; 
v_val_5013_ = lean_ctor_get(v___x_5012_, 0);
lean_inc(v_val_5013_);
lean_dec_ref_known(v___x_5012_, 1);
v___x_5014_ = lean_array_fget_borrowed(v_packages_4994_, v___x_4999_);
v_dir_5015_ = lean_ctor_get(v___x_5014_, 4);
lean_inc_ref(v___y_4978_);
lean_inc_ref(v_dir_5015_);
v___x_5016_ = l_Lake_PackageEntry_materialize(v_val_5013_, v_lakeEnv_4993_, v_dir_5015_, v___y_4978_, v___y_4985_);
if (lean_obj_tag(v___x_5016_) == 0)
{
lean_object* v_a_5017_; lean_object* v___x_5019_; uint8_t v_isShared_5020_; uint8_t v_isSharedCheck_5073_; 
v_a_5017_ = lean_ctor_get(v___x_5016_, 0);
v_isSharedCheck_5073_ = !lean_is_exclusive(v___x_5016_);
if (v_isSharedCheck_5073_ == 0)
{
v___x_5019_ = v___x_5016_;
v_isShared_5020_ = v_isSharedCheck_5073_;
goto v_resetjp_5018_;
}
else
{
lean_inc(v_a_5017_);
lean_dec(v___x_5016_);
v___x_5019_ = lean_box(0);
v_isShared_5020_ = v_isSharedCheck_5073_;
goto v_resetjp_5018_;
}
v_resetjp_5018_:
{
lean_object* v___x_5021_; lean_object* v_wsIdx_5022_; lean_object* v___x_5023_; 
v___x_5021_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_5022_ = lean_array_get_size(v_packages_4994_);
lean_inc_ref(v_leanOpts_4979_);
lean_inc(v_opts_5010_);
v___x_5023_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_4988_, v_a_5017_, v_opts_5010_, v_leanOpts_4979_, v_reconfigure_4980_, v___x_5021_);
if (lean_obj_tag(v___x_5023_) == 0)
{
lean_object* v_a_5024_; lean_object* v_a_5025_; lean_object* v___x_5026_; lean_object* v___x_5028_; 
lean_del_object(v___x_5019_);
v_a_5024_ = lean_ctor_get(v___x_5023_, 0);
lean_inc(v_a_5024_);
v_a_5025_ = lean_ctor_get(v___x_5023_, 1);
lean_inc(v_a_5025_);
lean_dec_ref_known(v___x_5023_, 2);
v___x_5026_ = lean_array_push(v_depIdxs_4989_, v_wsIdx_5022_);
if (v_isShared_4992_ == 0)
{
lean_ctor_set(v___x_4991_, 1, v___x_5026_);
lean_ctor_set(v___x_4991_, 0, v_a_5024_);
v___x_5028_ = v___x_4991_;
goto v_reusejp_5027_;
}
else
{
lean_object* v_reuseFailAlloc_5045_; 
v_reuseFailAlloc_5045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5045_, 0, v_a_5024_);
lean_ctor_set(v_reuseFailAlloc_5045_, 1, v___x_5026_);
v___x_5028_ = v_reuseFailAlloc_5045_;
goto v_reusejp_5027_;
}
v_reusejp_5027_:
{
lean_object* v___x_5029_; uint8_t v___x_5030_; 
v___x_5029_ = lean_array_get_size(v_a_5025_);
v___x_5030_ = lean_nat_dec_lt(v___x_4999_, v___x_5029_);
if (v___x_5030_ == 0)
{
lean_object* v___x_5031_; 
lean_dec(v_a_5025_);
v___x_5031_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_4976_, v___y_4977_, v___y_4978_, v_leanOpts_4979_, v_reconfigure_4980_, v_as_4981_, v___x_4996_, v_stop_4983_, v___x_5028_, v___y_4985_);
return v___x_5031_;
}
else
{
lean_object* v___x_5032_; size_t v___x_5033_; size_t v___x_5034_; lean_object* v___x_5035_; 
v___x_5032_ = lean_box(0);
v___x_5033_ = ((size_t)0ULL);
v___x_5034_ = lean_usize_of_nat(v___x_5029_);
v___x_5035_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_5025_, v___x_5033_, v___x_5034_, v___x_5032_, v___y_4985_);
lean_dec(v_a_5025_);
if (lean_obj_tag(v___x_5035_) == 0)
{
lean_object* v___x_5036_; 
lean_dec_ref_known(v___x_5035_, 1);
v___x_5036_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_4976_, v___y_4977_, v___y_4978_, v_leanOpts_4979_, v_reconfigure_4980_, v_as_4981_, v___x_4996_, v_stop_4983_, v___x_5028_, v___y_4985_);
return v___x_5036_;
}
else
{
lean_object* v_a_5037_; lean_object* v___x_5039_; uint8_t v_isShared_5040_; uint8_t v_isSharedCheck_5044_; 
lean_dec_ref(v___x_5028_);
lean_dec_ref(v_leanOpts_4979_);
lean_dec_ref(v___y_4978_);
lean_dec_ref(v_pkg_4976_);
v_a_5037_ = lean_ctor_get(v___x_5035_, 0);
v_isSharedCheck_5044_ = !lean_is_exclusive(v___x_5035_);
if (v_isSharedCheck_5044_ == 0)
{
v___x_5039_ = v___x_5035_;
v_isShared_5040_ = v_isSharedCheck_5044_;
goto v_resetjp_5038_;
}
else
{
lean_inc(v_a_5037_);
lean_dec(v___x_5035_);
v___x_5039_ = lean_box(0);
v_isShared_5040_ = v_isSharedCheck_5044_;
goto v_resetjp_5038_;
}
v_resetjp_5038_:
{
lean_object* v___x_5042_; 
if (v_isShared_5040_ == 0)
{
v___x_5042_ = v___x_5039_;
goto v_reusejp_5041_;
}
else
{
lean_object* v_reuseFailAlloc_5043_; 
v_reuseFailAlloc_5043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5043_, 0, v_a_5037_);
v___x_5042_ = v_reuseFailAlloc_5043_;
goto v_reusejp_5041_;
}
v_reusejp_5041_:
{
return v___x_5042_;
}
}
}
}
}
}
else
{
lean_object* v_a_5046_; lean_object* v___x_5047_; uint8_t v___x_5048_; 
lean_del_object(v___x_4991_);
lean_dec_ref(v_depIdxs_4989_);
lean_dec_ref(v_leanOpts_4979_);
lean_dec_ref(v___y_4978_);
lean_dec_ref(v_pkg_4976_);
v_a_5046_ = lean_ctor_get(v___x_5023_, 1);
lean_inc(v_a_5046_);
lean_dec_ref_known(v___x_5023_, 2);
v___x_5047_ = lean_array_get_size(v_a_5046_);
v___x_5048_ = lean_nat_dec_lt(v___x_4999_, v___x_5047_);
if (v___x_5048_ == 0)
{
lean_object* v___x_5049_; lean_object* v___x_5051_; 
lean_dec(v_a_5046_);
v___x_5049_ = lean_box(0);
if (v_isShared_5020_ == 0)
{
lean_ctor_set_tag(v___x_5019_, 1);
lean_ctor_set(v___x_5019_, 0, v___x_5049_);
v___x_5051_ = v___x_5019_;
goto v_reusejp_5050_;
}
else
{
lean_object* v_reuseFailAlloc_5052_; 
v_reuseFailAlloc_5052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5052_, 0, v___x_5049_);
v___x_5051_ = v_reuseFailAlloc_5052_;
goto v_reusejp_5050_;
}
v_reusejp_5050_:
{
return v___x_5051_;
}
}
else
{
lean_object* v___x_5053_; size_t v___x_5054_; size_t v___x_5055_; lean_object* v___x_5056_; 
lean_del_object(v___x_5019_);
v___x_5053_ = lean_box(0);
v___x_5054_ = ((size_t)0ULL);
v___x_5055_ = lean_usize_of_nat(v___x_5047_);
v___x_5056_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_5046_, v___x_5054_, v___x_5055_, v___x_5053_, v___y_4985_);
lean_dec(v_a_5046_);
if (lean_obj_tag(v___x_5056_) == 0)
{
lean_object* v___x_5058_; uint8_t v_isShared_5059_; uint8_t v_isSharedCheck_5063_; 
v_isSharedCheck_5063_ = !lean_is_exclusive(v___x_5056_);
if (v_isSharedCheck_5063_ == 0)
{
lean_object* v_unused_5064_; 
v_unused_5064_ = lean_ctor_get(v___x_5056_, 0);
lean_dec(v_unused_5064_);
v___x_5058_ = v___x_5056_;
v_isShared_5059_ = v_isSharedCheck_5063_;
goto v_resetjp_5057_;
}
else
{
lean_dec(v___x_5056_);
v___x_5058_ = lean_box(0);
v_isShared_5059_ = v_isSharedCheck_5063_;
goto v_resetjp_5057_;
}
v_resetjp_5057_:
{
lean_object* v___x_5061_; 
if (v_isShared_5059_ == 0)
{
lean_ctor_set_tag(v___x_5058_, 1);
lean_ctor_set(v___x_5058_, 0, v___x_5053_);
v___x_5061_ = v___x_5058_;
goto v_reusejp_5060_;
}
else
{
lean_object* v_reuseFailAlloc_5062_; 
v_reuseFailAlloc_5062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5062_, 0, v___x_5053_);
v___x_5061_ = v_reuseFailAlloc_5062_;
goto v_reusejp_5060_;
}
v_reusejp_5060_:
{
return v___x_5061_;
}
}
}
else
{
lean_object* v_a_5065_; lean_object* v___x_5067_; uint8_t v_isShared_5068_; uint8_t v_isSharedCheck_5072_; 
v_a_5065_ = lean_ctor_get(v___x_5056_, 0);
v_isSharedCheck_5072_ = !lean_is_exclusive(v___x_5056_);
if (v_isSharedCheck_5072_ == 0)
{
v___x_5067_ = v___x_5056_;
v_isShared_5068_ = v_isSharedCheck_5072_;
goto v_resetjp_5066_;
}
else
{
lean_inc(v_a_5065_);
lean_dec(v___x_5056_);
v___x_5067_ = lean_box(0);
v_isShared_5068_ = v_isSharedCheck_5072_;
goto v_resetjp_5066_;
}
v_resetjp_5066_:
{
lean_object* v___x_5070_; 
if (v_isShared_5068_ == 0)
{
v___x_5070_ = v___x_5067_;
goto v_reusejp_5069_;
}
else
{
lean_object* v_reuseFailAlloc_5071_; 
v_reuseFailAlloc_5071_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5071_, 0, v_a_5065_);
v___x_5070_ = v_reuseFailAlloc_5071_;
goto v_reusejp_5069_;
}
v_reusejp_5069_:
{
return v___x_5070_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5074_; lean_object* v___x_5076_; uint8_t v_isShared_5077_; uint8_t v_isSharedCheck_5081_; 
lean_del_object(v___x_4991_);
lean_dec_ref(v_depIdxs_4989_);
lean_dec_ref(v_ws_4988_);
lean_dec_ref(v_leanOpts_4979_);
lean_dec_ref(v___y_4978_);
lean_dec_ref(v_pkg_4976_);
v_a_5074_ = lean_ctor_get(v___x_5016_, 0);
v_isSharedCheck_5081_ = !lean_is_exclusive(v___x_5016_);
if (v_isSharedCheck_5081_ == 0)
{
v___x_5076_ = v___x_5016_;
v_isShared_5077_ = v_isSharedCheck_5081_;
goto v_resetjp_5075_;
}
else
{
lean_inc(v_a_5074_);
lean_dec(v___x_5016_);
v___x_5076_ = lean_box(0);
v_isShared_5077_ = v_isSharedCheck_5081_;
goto v_resetjp_5075_;
}
v_resetjp_5075_:
{
lean_object* v___x_5079_; 
if (v_isShared_5077_ == 0)
{
v___x_5079_ = v___x_5076_;
goto v_reusejp_5078_;
}
else
{
lean_object* v_reuseFailAlloc_5080_; 
v_reuseFailAlloc_5080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5080_, 0, v_a_5074_);
v___x_5079_ = v_reuseFailAlloc_5080_;
goto v_reusejp_5078_;
}
v_reusejp_5078_:
{
return v___x_5079_;
}
}
}
}
else
{
uint8_t v___x_5082_; 
lean_inc(v_baseName_5008_);
lean_inc(v_wsIdx_5007_);
lean_dec(v___x_5012_);
lean_del_object(v___x_4991_);
lean_dec_ref(v_depIdxs_4989_);
lean_dec_ref(v_ws_4988_);
lean_dec_ref(v_leanOpts_4979_);
lean_dec_ref(v___y_4978_);
lean_dec_ref(v_pkg_4976_);
v___x_5082_ = lean_nat_dec_eq(v_wsIdx_5007_, v___x_4999_);
lean_dec(v_wsIdx_5007_);
if (v___x_5082_ == 0)
{
lean_object* v___x_5083_; uint8_t v___x_5084_; lean_object* v___x_5085_; lean_object* v___x_5086_; lean_object* v___x_5087_; lean_object* v___x_5088_; lean_object* v___x_5089_; lean_object* v___x_5090_; lean_object* v___x_5091_; lean_object* v___x_5092_; uint8_t v___x_5093_; lean_object* v___x_5094_; lean_object* v___x_5095_; lean_object* v___x_5096_; lean_object* v___x_5097_; 
v___x_5083_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
v___x_5084_ = 1;
lean_inc(v_name_5009_);
v___x_5085_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_5009_, v___x_5084_);
v___x_5086_ = lean_string_append(v___x_5083_, v___x_5085_);
lean_dec_ref(v___x_5085_);
v___x_5087_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__1));
v___x_5088_ = lean_string_append(v___x_5086_, v___x_5087_);
v___x_5089_ = l_Lean_Name_toString(v_baseName_5008_, v___x_5082_);
v___x_5090_ = lean_string_append(v___x_5088_, v___x_5089_);
lean_dec_ref(v___x_5089_);
v___x_5091_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__2));
v___x_5092_ = lean_string_append(v___x_5090_, v___x_5091_);
v___x_5093_ = 3;
v___x_5094_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5094_, 0, v___x_5092_);
lean_ctor_set_uint8(v___x_5094_, sizeof(void*)*1, v___x_5093_);
lean_inc_ref(v___y_4985_);
v___x_5095_ = lean_apply_2(v___y_4985_, v___x_5094_, lean_box(0));
v___x_5096_ = lean_box(0);
v___x_5097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5097_, 0, v___x_5096_);
return v___x_5097_;
}
else
{
lean_object* v___x_5098_; lean_object* v___x_5099_; lean_object* v___x_5100_; lean_object* v___x_5101_; lean_object* v___x_5102_; lean_object* v___x_5103_; lean_object* v___x_5104_; lean_object* v___x_5105_; uint8_t v___x_5106_; lean_object* v___x_5107_; lean_object* v___x_5108_; lean_object* v___x_5109_; lean_object* v___x_5110_; 
lean_dec(v_baseName_5008_);
v___x_5098_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
lean_inc(v_name_5009_);
v___x_5099_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_5009_, v___x_5082_);
v___x_5100_ = lean_string_append(v___x_5098_, v___x_5099_);
v___x_5101_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__3));
v___x_5102_ = lean_string_append(v___x_5100_, v___x_5101_);
v___x_5103_ = lean_string_append(v___x_5102_, v___x_5099_);
lean_dec_ref(v___x_5099_);
v___x_5104_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__4));
v___x_5105_ = lean_string_append(v___x_5103_, v___x_5104_);
v___x_5106_ = 3;
v___x_5107_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5107_, 0, v___x_5105_);
lean_ctor_set_uint8(v___x_5107_, sizeof(void*)*1, v___x_5106_);
lean_inc_ref(v___y_4985_);
v___x_5108_ = lean_apply_2(v___y_4985_, v___x_5107_, lean_box(0));
v___x_5109_ = lean_box(0);
v___x_5110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5110_, 0, v___x_5109_);
return v___x_5110_;
}
}
}
else
{
lean_object* v___x_5111_; lean_object* v___x_5112_; lean_object* v___x_5113_; uint8_t v___x_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; lean_object* v___x_5117_; lean_object* v___x_5118_; 
lean_inc(v_baseName_5008_);
lean_del_object(v___x_4991_);
lean_dec_ref(v_depIdxs_4989_);
lean_dec_ref(v_ws_4988_);
lean_dec_ref(v_leanOpts_4979_);
lean_dec_ref(v___y_4978_);
lean_dec_ref(v_pkg_4976_);
v___x_5111_ = l_Lean_Name_toString(v_baseName_5008_, v___x_4987_);
v___x_5112_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_5113_ = lean_string_append(v___x_5111_, v___x_5112_);
v___x_5114_ = 3;
v___x_5115_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5115_, 0, v___x_5113_);
lean_ctor_set_uint8(v___x_5115_, sizeof(void*)*1, v___x_5114_);
lean_inc_ref(v___y_4985_);
v___x_5116_ = lean_apply_2(v___y_4985_, v___x_5115_, lean_box(0));
v___x_5117_ = lean_box(0);
v___x_5118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5118_, 0, v___x_5117_);
return v___x_5118_;
}
}
}
}
else
{
lean_object* v___x_5120_; 
lean_dec_ref(v_leanOpts_4979_);
lean_dec_ref(v___y_4978_);
lean_dec_ref(v_pkg_4976_);
v___x_5120_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5120_, 0, v_b_4984_);
return v___x_5120_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0___boxed(lean_object* v_start_5121_, lean_object* v_pkg_5122_, lean_object* v___y_5123_, lean_object* v___y_5124_, lean_object* v_leanOpts_5125_, lean_object* v_reconfigure_5126_, lean_object* v_as_5127_, lean_object* v_i_5128_, lean_object* v_stop_5129_, lean_object* v_b_5130_, lean_object* v___y_5131_, lean_object* v___y_5132_){
_start:
{
uint8_t v_reconfigure_boxed_5133_; size_t v_i_boxed_5134_; size_t v_stop_boxed_5135_; lean_object* v_res_5136_; 
v_reconfigure_boxed_5133_ = lean_unbox(v_reconfigure_5126_);
v_i_boxed_5134_ = lean_unbox_usize(v_i_5128_);
lean_dec(v_i_5128_);
v_stop_boxed_5135_ = lean_unbox_usize(v_stop_5129_);
lean_dec(v_stop_5129_);
v_res_5136_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_start_5121_, v_pkg_5122_, v___y_5123_, v___y_5124_, v_leanOpts_5125_, v_reconfigure_boxed_5133_, v_as_5127_, v_i_boxed_5134_, v_stop_boxed_5135_, v_b_5130_, v___y_5131_);
lean_dec_ref(v___y_5131_);
lean_dec_ref(v_as_5127_);
lean_dec(v___y_5123_);
lean_dec(v_start_5121_);
return v_res_5136_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(lean_object* v___y_5137_, lean_object* v___y_5138_, lean_object* v_leanOpts_5139_, uint8_t v_reconfigure_5140_, lean_object* v_ws_5141_, lean_object* v_i_5142_, lean_object* v_next_5143_, lean_object* v___y_5144_){
_start:
{
lean_object* v_packages_5146_; lean_object* v_pkg_5147_; lean_object* v_ws_5149_; lean_object* v_depIdxs_5150_; lean_object* v___y_5151_; lean_object* v_____x_5161_; lean_object* v___y_5162_; lean_object* v_depConfigs_5165_; lean_object* v_start_5166_; lean_object* v___x_5167_; lean_object* v___x_5168_; lean_object* v_s_5169_; lean_object* v___x_5170_; uint8_t v___x_5171_; 
v_packages_5146_ = lean_ctor_get(v_ws_5141_, 4);
v_pkg_5147_ = lean_array_fget(v_packages_5146_, v_i_5142_);
lean_dec(v_i_5142_);
v_depConfigs_5165_ = lean_ctor_get(v_pkg_5147_, 12);
v_start_5166_ = lean_array_get_size(v_packages_5146_);
v___x_5167_ = lean_array_get_size(v_depConfigs_5165_);
v___x_5168_ = lean_mk_empty_array_with_capacity(v___x_5167_);
lean_inc_ref(v___x_5168_);
lean_inc_ref(v_ws_5141_);
v_s_5169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_5169_, 0, v_ws_5141_);
lean_ctor_set(v_s_5169_, 1, v___x_5168_);
v___x_5170_ = lean_unsigned_to_nat(0u);
v___x_5171_ = lean_nat_dec_le(v___x_5167_, v___x_5167_);
if (v___x_5171_ == 0)
{
uint8_t v___x_5172_; 
v___x_5172_ = lean_nat_dec_lt(v___x_5170_, v___x_5167_);
if (v___x_5172_ == 0)
{
lean_object* v_ws_5173_; lean_object* v_packages_5174_; lean_object* v___x_5175_; uint8_t v___x_5176_; 
lean_dec_ref_known(v_s_5169_, 2);
v_ws_5173_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_5141_, v_pkg_5147_, v___x_5168_);
v_packages_5174_ = lean_ctor_get(v_ws_5173_, 4);
v___x_5175_ = lean_array_get_size(v_packages_5174_);
v___x_5176_ = lean_nat_dec_lt(v_next_5143_, v___x_5175_);
if (v___x_5176_ == 0)
{
lean_object* v___x_5177_; 
lean_dec(v_next_5143_);
lean_dec_ref(v_leanOpts_5139_);
lean_dec_ref(v___y_5138_);
v___x_5177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5177_, 0, v_ws_5173_);
return v___x_5177_;
}
else
{
lean_object* v___x_5178_; lean_object* v___x_5179_; 
v___x_5178_ = lean_unsigned_to_nat(1u);
v___x_5179_ = lean_nat_add(v_next_5143_, v___x_5178_);
v_ws_5141_ = v_ws_5173_;
v_i_5142_ = v_next_5143_;
v_next_5143_ = v___x_5179_;
goto _start;
}
}
else
{
size_t v___x_5181_; size_t v___x_5182_; lean_object* v___x_5183_; 
lean_dec_ref(v___x_5168_);
lean_dec_ref(v_ws_5141_);
v___x_5181_ = lean_usize_of_nat(v___x_5167_);
v___x_5182_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_5139_);
lean_inc_ref(v___y_5138_);
lean_inc(v_pkg_5147_);
v___x_5183_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_start_5166_, v_pkg_5147_, v___y_5137_, v___y_5138_, v_leanOpts_5139_, v_reconfigure_5140_, v_depConfigs_5165_, v___x_5181_, v___x_5182_, v_s_5169_, v___y_5144_);
if (lean_obj_tag(v___x_5183_) == 0)
{
lean_object* v_a_5184_; 
v_a_5184_ = lean_ctor_get(v___x_5183_, 0);
lean_inc(v_a_5184_);
lean_dec_ref_known(v___x_5183_, 1);
v_____x_5161_ = v_a_5184_;
v___y_5162_ = v___y_5144_;
goto v___jp_5160_;
}
else
{
lean_object* v_a_5185_; lean_object* v___x_5187_; uint8_t v_isShared_5188_; uint8_t v_isSharedCheck_5192_; 
lean_dec(v_pkg_5147_);
lean_dec(v_next_5143_);
lean_dec_ref(v_leanOpts_5139_);
lean_dec_ref(v___y_5138_);
v_a_5185_ = lean_ctor_get(v___x_5183_, 0);
v_isSharedCheck_5192_ = !lean_is_exclusive(v___x_5183_);
if (v_isSharedCheck_5192_ == 0)
{
v___x_5187_ = v___x_5183_;
v_isShared_5188_ = v_isSharedCheck_5192_;
goto v_resetjp_5186_;
}
else
{
lean_inc(v_a_5185_);
lean_dec(v___x_5183_);
v___x_5187_ = lean_box(0);
v_isShared_5188_ = v_isSharedCheck_5192_;
goto v_resetjp_5186_;
}
v_resetjp_5186_:
{
lean_object* v___x_5190_; 
if (v_isShared_5188_ == 0)
{
v___x_5190_ = v___x_5187_;
goto v_reusejp_5189_;
}
else
{
lean_object* v_reuseFailAlloc_5191_; 
v_reuseFailAlloc_5191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5191_, 0, v_a_5185_);
v___x_5190_ = v_reuseFailAlloc_5191_;
goto v_reusejp_5189_;
}
v_reusejp_5189_:
{
return v___x_5190_;
}
}
}
}
}
else
{
uint8_t v___x_5193_; 
v___x_5193_ = lean_nat_dec_lt(v___x_5170_, v___x_5167_);
if (v___x_5193_ == 0)
{
lean_dec_ref_known(v_s_5169_, 2);
v_ws_5149_ = v_ws_5141_;
v_depIdxs_5150_ = v___x_5168_;
v___y_5151_ = v___y_5144_;
goto v___jp_5148_;
}
else
{
size_t v___x_5194_; size_t v___x_5195_; lean_object* v___x_5196_; 
lean_dec_ref(v___x_5168_);
lean_dec_ref(v_ws_5141_);
v___x_5194_ = lean_usize_of_nat(v___x_5167_);
v___x_5195_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_5139_);
lean_inc_ref(v___y_5138_);
lean_inc(v_pkg_5147_);
v___x_5196_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_start_5166_, v_pkg_5147_, v___y_5137_, v___y_5138_, v_leanOpts_5139_, v_reconfigure_5140_, v_depConfigs_5165_, v___x_5194_, v___x_5195_, v_s_5169_, v___y_5144_);
if (lean_obj_tag(v___x_5196_) == 0)
{
lean_object* v_a_5197_; 
v_a_5197_ = lean_ctor_get(v___x_5196_, 0);
lean_inc(v_a_5197_);
lean_dec_ref_known(v___x_5196_, 1);
v_____x_5161_ = v_a_5197_;
v___y_5162_ = v___y_5144_;
goto v___jp_5160_;
}
else
{
lean_object* v_a_5198_; lean_object* v___x_5200_; uint8_t v_isShared_5201_; uint8_t v_isSharedCheck_5205_; 
lean_dec(v_pkg_5147_);
lean_dec(v_next_5143_);
lean_dec_ref(v_leanOpts_5139_);
lean_dec_ref(v___y_5138_);
v_a_5198_ = lean_ctor_get(v___x_5196_, 0);
v_isSharedCheck_5205_ = !lean_is_exclusive(v___x_5196_);
if (v_isSharedCheck_5205_ == 0)
{
v___x_5200_ = v___x_5196_;
v_isShared_5201_ = v_isSharedCheck_5205_;
goto v_resetjp_5199_;
}
else
{
lean_inc(v_a_5198_);
lean_dec(v___x_5196_);
v___x_5200_ = lean_box(0);
v_isShared_5201_ = v_isSharedCheck_5205_;
goto v_resetjp_5199_;
}
v_resetjp_5199_:
{
lean_object* v___x_5203_; 
if (v_isShared_5201_ == 0)
{
v___x_5203_ = v___x_5200_;
goto v_reusejp_5202_;
}
else
{
lean_object* v_reuseFailAlloc_5204_; 
v_reuseFailAlloc_5204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5204_, 0, v_a_5198_);
v___x_5203_ = v_reuseFailAlloc_5204_;
goto v_reusejp_5202_;
}
v_reusejp_5202_:
{
return v___x_5203_;
}
}
}
}
}
v___jp_5148_:
{
lean_object* v_ws_5152_; lean_object* v_packages_5153_; lean_object* v___x_5154_; uint8_t v___x_5155_; 
v_ws_5152_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_5149_, v_pkg_5147_, v_depIdxs_5150_);
v_packages_5153_ = lean_ctor_get(v_ws_5152_, 4);
v___x_5154_ = lean_array_get_size(v_packages_5153_);
v___x_5155_ = lean_nat_dec_lt(v_next_5143_, v___x_5154_);
if (v___x_5155_ == 0)
{
lean_object* v___x_5156_; 
lean_dec(v_next_5143_);
lean_dec_ref(v_leanOpts_5139_);
lean_dec_ref(v___y_5138_);
v___x_5156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5156_, 0, v_ws_5152_);
return v___x_5156_;
}
else
{
lean_object* v___x_5157_; lean_object* v___x_5158_; 
v___x_5157_ = lean_unsigned_to_nat(1u);
v___x_5158_ = lean_nat_add(v_next_5143_, v___x_5157_);
v_ws_5141_ = v_ws_5152_;
v_i_5142_ = v_next_5143_;
v_next_5143_ = v___x_5158_;
v___y_5144_ = v___y_5151_;
goto _start;
}
}
v___jp_5160_:
{
lean_object* v_ws_5163_; lean_object* v_depIdxs_5164_; 
v_ws_5163_ = lean_ctor_get(v_____x_5161_, 0);
lean_inc_ref(v_ws_5163_);
v_depIdxs_5164_ = lean_ctor_get(v_____x_5161_, 1);
lean_inc_ref(v_depIdxs_5164_);
lean_dec_ref(v_____x_5161_);
v_ws_5149_ = v_ws_5163_;
v_depIdxs_5150_ = v_depIdxs_5164_;
v___y_5151_ = v___y_5162_;
goto v___jp_5148_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg___boxed(lean_object* v___y_5206_, lean_object* v___y_5207_, lean_object* v_leanOpts_5208_, lean_object* v_reconfigure_5209_, lean_object* v_ws_5210_, lean_object* v_i_5211_, lean_object* v_next_5212_, lean_object* v___y_5213_, lean_object* v___y_5214_){
_start:
{
uint8_t v_reconfigure_boxed_5215_; lean_object* v_res_5216_; 
v_reconfigure_boxed_5215_ = lean_unbox(v_reconfigure_5209_);
v_res_5216_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_5206_, v___y_5207_, v_leanOpts_5208_, v_reconfigure_boxed_5215_, v_ws_5210_, v_i_5211_, v_next_5212_, v___y_5213_);
lean_dec_ref(v___y_5213_);
lean_dec(v___y_5206_);
return v_res_5216_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(lean_object* v_as_5217_, size_t v_i_5218_, size_t v_stop_5219_, lean_object* v_b_5220_){
_start:
{
uint8_t v___x_5221_; 
v___x_5221_ = lean_usize_dec_eq(v_i_5218_, v_stop_5219_);
if (v___x_5221_ == 0)
{
lean_object* v___x_5222_; lean_object* v_name_5223_; lean_object* v___x_5224_; size_t v___x_5225_; size_t v___x_5226_; 
v___x_5222_ = lean_array_uget_borrowed(v_as_5217_, v_i_5218_);
v_name_5223_ = lean_ctor_get(v___x_5222_, 0);
lean_inc(v___x_5222_);
lean_inc(v_name_5223_);
v___x_5224_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_5223_, v___x_5222_, v_b_5220_);
v___x_5225_ = ((size_t)1ULL);
v___x_5226_ = lean_usize_add(v_i_5218_, v___x_5225_);
v_i_5218_ = v___x_5226_;
v_b_5220_ = v___x_5224_;
goto _start;
}
else
{
return v_b_5220_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2___boxed(lean_object* v_as_5228_, lean_object* v_i_5229_, lean_object* v_stop_5230_, lean_object* v_b_5231_){
_start:
{
size_t v_i_boxed_5232_; size_t v_stop_boxed_5233_; lean_object* v_res_5234_; 
v_i_boxed_5232_ = lean_unbox_usize(v_i_5229_);
lean_dec(v_i_5229_);
v_stop_boxed_5233_ = lean_unbox_usize(v_stop_5230_);
lean_dec(v_stop_5230_);
v_res_5234_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(v_as_5228_, v_i_boxed_5232_, v_stop_boxed_5233_, v_b_5231_);
lean_dec_ref(v_as_5228_);
return v_res_5234_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(lean_object* v_as_5235_, size_t v_i_5236_, size_t v_stop_5237_, lean_object* v_b_5238_){
_start:
{
uint8_t v___x_5239_; 
v___x_5239_ = lean_usize_dec_eq(v_i_5236_, v_stop_5237_);
if (v___x_5239_ == 0)
{
lean_object* v___x_5240_; lean_object* v_name_5241_; lean_object* v___x_5242_; size_t v___x_5243_; size_t v___x_5244_; lean_object* v___x_5245_; 
v___x_5240_ = lean_array_uget_borrowed(v_as_5235_, v_i_5236_);
v_name_5241_ = lean_ctor_get(v___x_5240_, 0);
lean_inc(v___x_5240_);
lean_inc(v_name_5241_);
v___x_5242_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_5241_, v___x_5240_, v_b_5238_);
v___x_5243_ = ((size_t)1ULL);
v___x_5244_ = lean_usize_add(v_i_5236_, v___x_5243_);
v___x_5245_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(v_as_5235_, v___x_5244_, v_stop_5237_, v___x_5242_);
return v___x_5245_;
}
else
{
return v_b_5238_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1___boxed(lean_object* v_as_5246_, lean_object* v_i_5247_, lean_object* v_stop_5248_, lean_object* v_b_5249_){
_start:
{
size_t v_i_boxed_5250_; size_t v_stop_boxed_5251_; lean_object* v_res_5252_; 
v_i_boxed_5250_ = lean_unbox_usize(v_i_5247_);
lean_dec(v_i_5247_);
v_stop_boxed_5251_ = lean_unbox_usize(v_stop_5248_);
lean_dec(v_stop_5248_);
v_res_5252_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_as_5246_, v_i_boxed_5250_, v_stop_boxed_5251_, v_b_5249_);
lean_dec_ref(v_as_5246_);
return v_res_5252_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_materializeDeps(lean_object* v_ws_5262_, lean_object* v_manifest_5263_, lean_object* v_leanOpts_5264_, uint8_t v_reconfigure_5265_, lean_object* v_overrides_5266_, lean_object* v_a_5267_){
_start:
{
lean_object* v___y_5270_; lean_object* v___y_5271_; lean_object* v___y_5272_; lean_object* v___y_5273_; lean_object* v___y_5274_; lean_object* v___y_5287_; lean_object* v___y_5288_; lean_object* v___y_5289_; lean_object* v___y_5290_; lean_object* v___y_5291_; lean_object* v___y_5292_; lean_object* v___y_5293_; lean_object* v___y_5301_; lean_object* v___y_5302_; lean_object* v___y_5303_; lean_object* v___y_5304_; lean_object* v___y_5305_; lean_object* v___y_5306_; lean_object* v___y_5307_; lean_object* v___y_5314_; lean_object* v___y_5315_; lean_object* v___y_5316_; lean_object* v___y_5317_; lean_object* v_packagesDir_x3f_5356_; lean_object* v_packages_5357_; lean_object* v___y_5359_; lean_object* v___y_5360_; lean_object* v___y_5369_; lean_object* v___x_5377_; lean_object* v___x_5378_; uint8_t v___x_5379_; 
v_packagesDir_x3f_5356_ = lean_ctor_get(v_manifest_5263_, 2);
lean_inc(v_packagesDir_x3f_5356_);
v_packages_5357_ = lean_ctor_get(v_manifest_5263_, 3);
lean_inc_ref(v_packages_5357_);
lean_dec_ref(v_manifest_5263_);
v___x_5377_ = lean_array_get_size(v_packages_5357_);
v___x_5378_ = lean_unsigned_to_nat(0u);
v___x_5379_ = lean_nat_dec_eq(v___x_5377_, v___x_5378_);
if (v___x_5379_ == 0)
{
lean_object* v_packages_5380_; lean_object* v___x_5381_; lean_object* v_config_5382_; lean_object* v_toWorkspaceConfig_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; uint8_t v___x_5387_; 
v_packages_5380_ = lean_ctor_get(v_ws_5262_, 4);
v___x_5381_ = lean_array_fget_borrowed(v_packages_5380_, v___x_5378_);
v_config_5382_ = lean_ctor_get(v___x_5381_, 6);
v_toWorkspaceConfig_5383_ = lean_ctor_get(v_config_5382_, 0);
lean_inc_ref(v_toWorkspaceConfig_5383_);
v___x_5384_ = l_System_FilePath_normalize(v_toWorkspaceConfig_5383_);
v___x_5385_ = l_Lake_mkRelPathString(v___x_5384_);
v___x_5386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5386_, 0, v___x_5385_);
v___x_5387_ = l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(v_packagesDir_x3f_5356_, v___x_5386_);
lean_dec_ref_known(v___x_5386_, 1);
if (v___x_5387_ == 0)
{
lean_object* v___x_5388_; lean_object* v___x_5389_; 
v___x_5388_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__4));
lean_inc_ref(v_a_5267_);
v___x_5389_ = lean_apply_2(v_a_5267_, v___x_5388_, lean_box(0));
v___y_5369_ = v_a_5267_;
goto v___jp_5368_;
}
else
{
v___y_5369_ = v_a_5267_;
goto v___jp_5368_;
}
}
else
{
v___y_5369_ = v_a_5267_;
goto v___jp_5368_;
}
v___jp_5269_:
{
lean_object* v___x_5275_; lean_object* v___x_5276_; 
v___x_5275_ = lean_array_get_size(v___y_5274_);
lean_dec_ref(v___y_5274_);
v___x_5276_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_5273_, v___y_5271_, v_leanOpts_5264_, v_reconfigure_5265_, v_ws_5262_, v___y_5272_, v___x_5275_, v___y_5270_);
lean_dec(v___y_5273_);
if (lean_obj_tag(v___x_5276_) == 0)
{
lean_object* v_a_5277_; lean_object* v___x_5279_; uint8_t v_isShared_5280_; uint8_t v_isSharedCheck_5285_; 
v_a_5277_ = lean_ctor_get(v___x_5276_, 0);
v_isSharedCheck_5285_ = !lean_is_exclusive(v___x_5276_);
if (v_isSharedCheck_5285_ == 0)
{
v___x_5279_ = v___x_5276_;
v_isShared_5280_ = v_isSharedCheck_5285_;
goto v_resetjp_5278_;
}
else
{
lean_inc(v_a_5277_);
lean_dec(v___x_5276_);
v___x_5279_ = lean_box(0);
v_isShared_5280_ = v_isSharedCheck_5285_;
goto v_resetjp_5278_;
}
v_resetjp_5278_:
{
lean_object* v___x_5281_; lean_object* v___x_5283_; 
v___x_5281_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v_a_5277_);
if (v_isShared_5280_ == 0)
{
lean_ctor_set(v___x_5279_, 0, v___x_5281_);
v___x_5283_ = v___x_5279_;
goto v_reusejp_5282_;
}
else
{
lean_object* v_reuseFailAlloc_5284_; 
v_reuseFailAlloc_5284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5284_, 0, v___x_5281_);
v___x_5283_ = v_reuseFailAlloc_5284_;
goto v_reusejp_5282_;
}
v_reusejp_5282_:
{
return v___x_5283_;
}
}
}
else
{
return v___x_5276_;
}
}
v___jp_5286_:
{
if (lean_obj_tag(v___y_5293_) == 0)
{
lean_dec_ref(v___y_5289_);
v___y_5270_ = v___y_5288_;
v___y_5271_ = v___y_5287_;
v___y_5272_ = v___y_5290_;
v___y_5273_ = v___y_5293_;
v___y_5274_ = v___y_5292_;
goto v___jp_5269_;
}
else
{
lean_object* v___x_5294_; uint8_t v___x_5295_; 
v___x_5294_ = lean_array_get_size(v___y_5289_);
lean_dec_ref(v___y_5289_);
v___x_5295_ = lean_nat_dec_eq(v___x_5294_, v___y_5291_);
if (v___x_5295_ == 0)
{
lean_object* v___x_5296_; lean_object* v___x_5297_; lean_object* v___x_5298_; lean_object* v___x_5299_; 
lean_dec_ref(v___y_5292_);
lean_dec(v___y_5290_);
lean_dec_ref(v___y_5287_);
lean_dec_ref(v_leanOpts_5264_);
lean_dec_ref(v_ws_5262_);
v___x_5296_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__1));
lean_inc_ref(v___y_5288_);
v___x_5297_ = lean_apply_2(v___y_5288_, v___x_5296_, lean_box(0));
v___x_5298_ = lean_box(0);
v___x_5299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5299_, 0, v___x_5298_);
return v___x_5299_;
}
else
{
v___y_5270_ = v___y_5288_;
v___y_5271_ = v___y_5287_;
v___y_5272_ = v___y_5290_;
v___y_5273_ = v___y_5293_;
v___y_5274_ = v___y_5292_;
goto v___jp_5269_;
}
}
}
v___jp_5300_:
{
lean_object* v___x_5308_; uint8_t v___x_5309_; 
v___x_5308_ = lean_array_get_size(v_overrides_5266_);
v___x_5309_ = lean_nat_dec_lt(v___y_5305_, v___x_5308_);
if (v___x_5309_ == 0)
{
v___y_5287_ = v___y_5302_;
v___y_5288_ = v___y_5301_;
v___y_5289_ = v___y_5303_;
v___y_5290_ = v___y_5304_;
v___y_5291_ = v___y_5305_;
v___y_5292_ = v___y_5306_;
v___y_5293_ = v___y_5307_;
goto v___jp_5286_;
}
else
{
size_t v___x_5310_; size_t v___x_5311_; lean_object* v___x_5312_; 
v___x_5310_ = ((size_t)0ULL);
v___x_5311_ = lean_usize_of_nat(v___x_5308_);
v___x_5312_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_overrides_5266_, v___x_5310_, v___x_5311_, v___y_5307_);
v___y_5287_ = v___y_5302_;
v___y_5288_ = v___y_5301_;
v___y_5289_ = v___y_5303_;
v___y_5290_ = v___y_5304_;
v___y_5291_ = v___y_5305_;
v___y_5292_ = v___y_5306_;
v___y_5293_ = v___x_5312_;
goto v___jp_5286_;
}
}
v___jp_5313_:
{
lean_object* v_packages_5318_; lean_object* v___x_5319_; lean_object* v_wsIdx_5320_; lean_object* v_dir_5321_; lean_object* v_depConfigs_5322_; lean_object* v___x_5323_; 
v_packages_5318_ = lean_ctor_get(v_ws_5262_, 4);
v___x_5319_ = lean_array_fget_borrowed(v_packages_5318_, v___y_5316_);
v_wsIdx_5320_ = lean_ctor_get(v___x_5319_, 0);
v_dir_5321_ = lean_ctor_get(v___x_5319_, 4);
v_depConfigs_5322_ = lean_ctor_get(v___x_5319_, 12);
v___x_5323_ = l___private_Lake_Load_Resolve_0__Lake_validateManifest(v___y_5317_, v_depConfigs_5322_, v___y_5315_);
if (lean_obj_tag(v___x_5323_) == 0)
{
lean_object* v___x_5324_; lean_object* v___x_5325_; lean_object* v___x_5326_; lean_object* v___x_5327_; lean_object* v___x_5328_; 
lean_dec_ref_known(v___x_5323_, 1);
v___x_5324_ = l_Lake_defaultLakeDir;
lean_inc_ref(v_dir_5321_);
v___x_5325_ = l_Lake_joinRelative(v_dir_5321_, v___x_5324_);
v___x_5326_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__2));
v___x_5327_ = l_Lake_joinRelative(v___x_5325_, v___x_5326_);
v___x_5328_ = l_Lake_Manifest_tryLoadEntries(v___x_5327_);
if (lean_obj_tag(v___x_5328_) == 0)
{
lean_object* v_a_5329_; lean_object* v___x_5330_; uint8_t v___x_5331_; 
v_a_5329_ = lean_ctor_get(v___x_5328_, 0);
lean_inc(v_a_5329_);
lean_dec_ref_known(v___x_5328_, 1);
v___x_5330_ = lean_array_get_size(v_a_5329_);
v___x_5331_ = lean_nat_dec_lt(v___y_5316_, v___x_5330_);
if (v___x_5331_ == 0)
{
lean_dec(v_a_5329_);
lean_inc_ref(v_packages_5318_);
lean_inc(v_wsIdx_5320_);
lean_inc_ref(v_depConfigs_5322_);
v___y_5301_ = v___y_5315_;
v___y_5302_ = v___y_5314_;
v___y_5303_ = v_depConfigs_5322_;
v___y_5304_ = v_wsIdx_5320_;
v___y_5305_ = v___y_5316_;
v___y_5306_ = v_packages_5318_;
v___y_5307_ = v___y_5317_;
goto v___jp_5300_;
}
else
{
size_t v___x_5332_; size_t v___x_5333_; lean_object* v___x_5334_; 
v___x_5332_ = ((size_t)0ULL);
v___x_5333_ = lean_usize_of_nat(v___x_5330_);
v___x_5334_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_a_5329_, v___x_5332_, v___x_5333_, v___y_5317_);
lean_dec(v_a_5329_);
lean_inc_ref(v_packages_5318_);
lean_inc(v_wsIdx_5320_);
lean_inc_ref(v_depConfigs_5322_);
v___y_5301_ = v___y_5315_;
v___y_5302_ = v___y_5314_;
v___y_5303_ = v_depConfigs_5322_;
v___y_5304_ = v_wsIdx_5320_;
v___y_5305_ = v___y_5316_;
v___y_5306_ = v_packages_5318_;
v___y_5307_ = v___x_5334_;
goto v___jp_5300_;
}
}
else
{
lean_object* v_a_5335_; lean_object* v___x_5337_; uint8_t v_isShared_5338_; uint8_t v_isSharedCheck_5347_; 
lean_dec(v___y_5317_);
lean_dec_ref(v___y_5314_);
lean_dec_ref(v_leanOpts_5264_);
lean_dec_ref(v_ws_5262_);
v_a_5335_ = lean_ctor_get(v___x_5328_, 0);
v_isSharedCheck_5347_ = !lean_is_exclusive(v___x_5328_);
if (v_isSharedCheck_5347_ == 0)
{
v___x_5337_ = v___x_5328_;
v_isShared_5338_ = v_isSharedCheck_5347_;
goto v_resetjp_5336_;
}
else
{
lean_inc(v_a_5335_);
lean_dec(v___x_5328_);
v___x_5337_ = lean_box(0);
v_isShared_5338_ = v_isSharedCheck_5347_;
goto v_resetjp_5336_;
}
v_resetjp_5336_:
{
lean_object* v___x_5339_; uint8_t v___x_5340_; lean_object* v___x_5341_; lean_object* v___x_5342_; lean_object* v___x_5343_; lean_object* v___x_5345_; 
v___x_5339_ = lean_io_error_to_string(v_a_5335_);
v___x_5340_ = 3;
v___x_5341_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5341_, 0, v___x_5339_);
lean_ctor_set_uint8(v___x_5341_, sizeof(void*)*1, v___x_5340_);
lean_inc_ref(v___y_5315_);
v___x_5342_ = lean_apply_2(v___y_5315_, v___x_5341_, lean_box(0));
v___x_5343_ = lean_box(0);
if (v_isShared_5338_ == 0)
{
lean_ctor_set(v___x_5337_, 0, v___x_5343_);
v___x_5345_ = v___x_5337_;
goto v_reusejp_5344_;
}
else
{
lean_object* v_reuseFailAlloc_5346_; 
v_reuseFailAlloc_5346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5346_, 0, v___x_5343_);
v___x_5345_ = v_reuseFailAlloc_5346_;
goto v_reusejp_5344_;
}
v_reusejp_5344_:
{
return v___x_5345_;
}
}
}
}
else
{
lean_object* v_a_5348_; lean_object* v___x_5350_; uint8_t v_isShared_5351_; uint8_t v_isSharedCheck_5355_; 
lean_dec(v___y_5317_);
lean_dec_ref(v___y_5314_);
lean_dec_ref(v_leanOpts_5264_);
lean_dec_ref(v_ws_5262_);
v_a_5348_ = lean_ctor_get(v___x_5323_, 0);
v_isSharedCheck_5355_ = !lean_is_exclusive(v___x_5323_);
if (v_isSharedCheck_5355_ == 0)
{
v___x_5350_ = v___x_5323_;
v_isShared_5351_ = v_isSharedCheck_5355_;
goto v_resetjp_5349_;
}
else
{
lean_inc(v_a_5348_);
lean_dec(v___x_5323_);
v___x_5350_ = lean_box(0);
v_isShared_5351_ = v_isSharedCheck_5355_;
goto v_resetjp_5349_;
}
v_resetjp_5349_:
{
lean_object* v___x_5353_; 
if (v_isShared_5351_ == 0)
{
v___x_5353_ = v___x_5350_;
goto v_reusejp_5352_;
}
else
{
lean_object* v_reuseFailAlloc_5354_; 
v_reuseFailAlloc_5354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5354_, 0, v_a_5348_);
v___x_5353_ = v_reuseFailAlloc_5354_;
goto v_reusejp_5352_;
}
v_reusejp_5352_:
{
return v___x_5353_;
}
}
}
}
v___jp_5358_:
{
lean_object* v_pkgEntries_5361_; lean_object* v___x_5362_; lean_object* v___x_5363_; uint8_t v___x_5364_; 
v_pkgEntries_5361_ = lean_box(1);
v___x_5362_ = lean_unsigned_to_nat(0u);
v___x_5363_ = lean_array_get_size(v_packages_5357_);
v___x_5364_ = lean_nat_dec_lt(v___x_5362_, v___x_5363_);
if (v___x_5364_ == 0)
{
lean_dec_ref(v_packages_5357_);
v___y_5314_ = v___y_5360_;
v___y_5315_ = v___y_5359_;
v___y_5316_ = v___x_5362_;
v___y_5317_ = v_pkgEntries_5361_;
goto v___jp_5313_;
}
else
{
size_t v___x_5365_; size_t v___x_5366_; lean_object* v___x_5367_; 
v___x_5365_ = ((size_t)0ULL);
v___x_5366_ = lean_usize_of_nat(v___x_5363_);
v___x_5367_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_packages_5357_, v___x_5365_, v___x_5366_, v_pkgEntries_5361_);
lean_dec_ref(v_packages_5357_);
v___y_5314_ = v___y_5360_;
v___y_5315_ = v___y_5359_;
v___y_5316_ = v___x_5362_;
v___y_5317_ = v___x_5367_;
goto v___jp_5313_;
}
}
v___jp_5368_:
{
if (lean_obj_tag(v_packagesDir_x3f_5356_) == 0)
{
lean_object* v_packages_5370_; lean_object* v___x_5371_; lean_object* v___x_5372_; lean_object* v_config_5373_; lean_object* v_toWorkspaceConfig_5374_; lean_object* v___x_5375_; 
v_packages_5370_ = lean_ctor_get(v_ws_5262_, 4);
v___x_5371_ = lean_unsigned_to_nat(0u);
v___x_5372_ = lean_array_fget_borrowed(v_packages_5370_, v___x_5371_);
v_config_5373_ = lean_ctor_get(v___x_5372_, 6);
v_toWorkspaceConfig_5374_ = lean_ctor_get(v_config_5373_, 0);
lean_inc_ref(v_toWorkspaceConfig_5374_);
v___x_5375_ = l_System_FilePath_normalize(v_toWorkspaceConfig_5374_);
v___y_5359_ = v___y_5369_;
v___y_5360_ = v___x_5375_;
goto v___jp_5358_;
}
else
{
lean_object* v_val_5376_; 
v_val_5376_ = lean_ctor_get(v_packagesDir_x3f_5356_, 0);
lean_inc(v_val_5376_);
lean_dec_ref_known(v_packagesDir_x3f_5356_, 1);
v___y_5359_ = v___y_5369_;
v___y_5360_ = v_val_5376_;
goto v___jp_5358_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_materializeDeps___boxed(lean_object* v_ws_5390_, lean_object* v_manifest_5391_, lean_object* v_leanOpts_5392_, lean_object* v_reconfigure_5393_, lean_object* v_overrides_5394_, lean_object* v_a_5395_, lean_object* v_a_5396_){
_start:
{
uint8_t v_reconfigure_boxed_5397_; lean_object* v_res_5398_; 
v_reconfigure_boxed_5397_ = lean_unbox(v_reconfigure_5393_);
v_res_5398_ = l_Lake_Workspace_materializeDeps(v_ws_5390_, v_manifest_5391_, v_leanOpts_5392_, v_reconfigure_boxed_5397_, v_overrides_5394_, v_a_5395_);
lean_dec_ref(v_a_5395_);
lean_dec_ref(v_overrides_5394_);
return v_res_5398_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0(lean_object* v___y_5399_, lean_object* v___y_5400_, lean_object* v_leanOpts_5401_, uint8_t v_reconfigure_5402_, lean_object* v_ws_5403_, lean_object* v_i_5404_, lean_object* v_i__lt_5405_, lean_object* v_next_5406_, lean_object* v_lt__next_5407_, lean_object* v___y_5408_){
_start:
{
lean_object* v___x_5410_; 
v___x_5410_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_5399_, v___y_5400_, v_leanOpts_5401_, v_reconfigure_5402_, v_ws_5403_, v_i_5404_, v_next_5406_, v___y_5408_);
return v___x_5410_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___boxed(lean_object* v___y_5411_, lean_object* v___y_5412_, lean_object* v_leanOpts_5413_, lean_object* v_reconfigure_5414_, lean_object* v_ws_5415_, lean_object* v_i_5416_, lean_object* v_i__lt_5417_, lean_object* v_next_5418_, lean_object* v_lt__next_5419_, lean_object* v___y_5420_, lean_object* v___y_5421_){
_start:
{
uint8_t v_reconfigure_boxed_5422_; lean_object* v_res_5423_; 
v_reconfigure_boxed_5422_ = lean_unbox(v_reconfigure_5414_);
v_res_5423_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0(v___y_5411_, v___y_5412_, v_leanOpts_5413_, v_reconfigure_boxed_5422_, v_ws_5415_, v_i_5416_, v_i__lt_5417_, v_next_5418_, v_lt__next_5419_, v___y_5420_);
lean_dec_ref(v___y_5420_);
lean_dec(v___y_5411_);
return v_res_5423_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2(lean_object* v_start_5424_, lean_object* v_pkg_5425_, lean_object* v___y_5426_, lean_object* v___y_5427_, lean_object* v_leanOpts_5428_, uint8_t v_reconfigure_5429_, lean_object* v_as_5430_, size_t v_i_5431_, size_t v_stop_5432_, lean_object* v_b_5433_, lean_object* v___y_5434_){
_start:
{
lean_object* v___x_5436_; 
v___x_5436_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_5425_, v___y_5426_, v___y_5427_, v_leanOpts_5428_, v_reconfigure_5429_, v_as_5430_, v_i_5431_, v_stop_5432_, v_b_5433_, v___y_5434_);
return v___x_5436_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___boxed(lean_object* v_start_5437_, lean_object* v_pkg_5438_, lean_object* v___y_5439_, lean_object* v___y_5440_, lean_object* v_leanOpts_5441_, lean_object* v_reconfigure_5442_, lean_object* v_as_5443_, lean_object* v_i_5444_, lean_object* v_stop_5445_, lean_object* v_b_5446_, lean_object* v___y_5447_, lean_object* v___y_5448_){
_start:
{
uint8_t v_reconfigure_boxed_5449_; size_t v_i_boxed_5450_; size_t v_stop_boxed_5451_; lean_object* v_res_5452_; 
v_reconfigure_boxed_5449_ = lean_unbox(v_reconfigure_5442_);
v_i_boxed_5450_ = lean_unbox_usize(v_i_5444_);
lean_dec(v_i_5444_);
v_stop_boxed_5451_ = lean_unbox_usize(v_stop_5445_);
lean_dec(v_stop_5445_);
v_res_5452_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2(v_start_5437_, v_pkg_5438_, v___y_5439_, v___y_5440_, v_leanOpts_5441_, v_reconfigure_boxed_5449_, v_as_5443_, v_i_boxed_5450_, v_stop_boxed_5451_, v_b_5446_, v___y_5447_);
lean_dec_ref(v___y_5447_);
lean_dec_ref(v_as_5443_);
lean_dec(v___y_5439_);
lean_dec(v_start_5437_);
return v_res_5452_;
}
}
lean_object* runtime_initialize_Lake_Config_Workspace(uint8_t builtin);
lean_object* runtime_initialize_Lake_Load_Manifest(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_IO(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_StoreInsts(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Monad(uint8_t builtin);
lean_object* runtime_initialize_Lake_Load_Materialize(uint8_t builtin);
lean_object* runtime_initialize_Lake_Load_Lean_Eval(uint8_t builtin);
lean_object* runtime_initialize_Lake_Load_Package(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Vector_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_TacticsExtra(uint8_t builtin);
lean_object* runtime_initialize_Lean_Runtime(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Load_Resolve(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Manifest(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_StoreInsts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Materialize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Lean_Eval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Vector_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Runtime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_restartCode = _init_l_Lake_restartCode();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Load_Resolve(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_Workspace(uint8_t builtin);
lean_object* initialize_Lake_Load_Manifest(uint8_t builtin);
lean_object* initialize_Lake_Util_IO(uint8_t builtin);
lean_object* initialize_Lake_Util_StoreInsts(uint8_t builtin);
lean_object* initialize_Lake_Config_Monad(uint8_t builtin);
lean_object* initialize_Lake_Load_Materialize(uint8_t builtin);
lean_object* initialize_Lake_Load_Lean_Eval(uint8_t builtin);
lean_object* initialize_Lake_Load_Package(uint8_t builtin);
lean_object* initialize_Init_Data_Vector_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Lemmas(uint8_t builtin);
lean_object* initialize_Init_TacticsExtra(uint8_t builtin);
lean_object* initialize_Lean_Runtime(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Load_Resolve(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Load_Manifest(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_StoreInsts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Load_Materialize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Load_Lean_Eval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Load_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Vector_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Runtime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Resolve(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Load_Resolve(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Load_Resolve(builtin);
}
#ifdef __cplusplus
}
#endif
