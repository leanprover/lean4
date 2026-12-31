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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lake_Dependency_materialize(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lake_PackageEntry_materialize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lake_Manifest_load(lean_object*);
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
struct lean_results_1 l_Lake_Manifest_tryLoadEntries(lean_object*);
lean_object* l_Lake_mkRelPathString(lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
extern lean_object* l_Lake_toolchainFileName;
struct lean_results_1 l_IO_FS_writeFile(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lake_Env_noToolchainVars(lean_object*);
lean_object* lean_io_process_spawn(lean_object*);
struct lean_results_1 l_IO_Process_Child_wait(lean_object*, lean_object*);
uint8_t lean_uint32_to_uint8(uint32_t);
lean_object* lean_io_exit(uint8_t, uint32_t);
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
struct lean_results_1 l_Lake_ToolchainVer_ofFile_x3f(lean_object*);
uint8_t l_Lake_instDecidableEqToolchainVer_decEq(lean_object*, lean_object*);
uint8_t l_Lake_MaterializedDep_fixedToolchain(lean_object*);
uint8_t l_Lake_ToolchainVer_ble(lean_object*, lean_object*);
uint8_t l_Lake_ToolchainVer_blt(lean_object*, lean_object*);
struct lean_results_1 l_Lake_createParentDirs(lean_object*);
lean_object* lean_io_rename(lean_object*, lean_object*);
uint8_t l_System_FilePath_pathExists(lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
struct lean_results_1 l_Lake_Manifest_save(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "unknown package `"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_reuseManifest(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = ": ignoring missing manifest:\n  "};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = ": ignoring manifest because it failed to load: "};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(lean_object*, lean_object*);
static const lean_array_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = ": running post-update hooks"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___closed__0 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Workspace_updateAndMaterialize(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_updateAndMaterialize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "manifest out of date: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = " of dependency '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "' changed; use `lake update "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "` to update it"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "source kind (git/path)"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "git revision"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "git url"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_validateManifest(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lake_Workspace_materializeDeps(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_materializeDeps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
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
if (!lean_is_scalar(v_manifestFile_x3f_20_))
{
lean_object* v_val_31_; 
v_val_31_ = lean_ctor_get(v_manifestFile_x3f_20_, 0);
lean_inc(v_val_31_);
lean_dec_ref_known(v_manifestFile_x3f_20_, 1);
v___y_25_ = v_val_31_;
goto v___jp_24_;
}
else
{
lean_object* v___x_30_; 
v___x_30_ = l_Lake_defaultManifestFile;
v___y_25_ = v___x_30_;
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
if (!lean_is_scalar(v_t_85_))
{
lean_object* v_size_86_; lean_object* v_k_87_; lean_object* v_v_88_; lean_object* v_l_89_; lean_object* v_r_90_; lean_object* v___x_92_; uint8_t v_isShared_93_; uint8_t v_isSharedCheck_352_; 
v_size_86_ = lean_ctor_get(v_t_85_, 0);
v_k_87_ = lean_ctor_get(v_t_85_, 1);
v_v_88_ = lean_ctor_get(v_t_85_, 2);
v_l_89_ = lean_ctor_get(v_t_85_, 3);
v_r_90_ = lean_ctor_get(v_t_85_, 4);
v_isSharedCheck_352_ = !lean_is_exclusive(v_t_85_);
if (v_isSharedCheck_352_ == 0)
{
v___x_92_ = v_t_85_;
v_isShared_93_ = v_isSharedCheck_352_;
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
v_isShared_93_ = v_isSharedCheck_352_;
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
if (!lean_is_scalar(v_r_90_))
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
lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_167_; 
lean_inc(v_l_101_);
lean_inc(v_v_100_);
lean_inc(v_k_99_);
lean_inc(v_size_98_);
v_isSharedCheck_167_ = !lean_is_exclusive(v_impl_95_);
if (v_isSharedCheck_167_ == 0)
{
lean_object* v_unused_168_; lean_object* v_unused_169_; lean_object* v_unused_170_; lean_object* v_unused_171_; lean_object* v_unused_172_; 
v_unused_168_ = lean_ctor_get(v_impl_95_, 4);
lean_dec(v_unused_168_);
v_unused_169_ = lean_ctor_get(v_impl_95_, 3);
lean_dec(v_unused_169_);
v_unused_170_ = lean_ctor_get(v_impl_95_, 2);
lean_dec(v_unused_170_);
v_unused_171_ = lean_ctor_get(v_impl_95_, 1);
lean_dec(v_unused_171_);
v_unused_172_ = lean_ctor_get(v_impl_95_, 0);
lean_dec(v_unused_172_);
v___x_112_ = v_impl_95_;
v_isShared_113_ = v_isSharedCheck_167_;
goto v_resetjp_111_;
}
else
{
lean_dec(v_impl_95_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_167_;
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
if (!lean_is_scalar(v_l_118_))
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
if (!lean_is_scalar(v_r_119_))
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
v___x_157_ = lean_nat_add(v___x_96_, v_size_98_);
lean_dec(v_size_98_);
v___x_158_ = lean_nat_add(v___x_157_, v_size_97_);
lean_dec(v___x_157_);
v___x_159_ = lean_nat_add(v___x_96_, v_size_97_);
v___x_160_ = lean_nat_add(v___x_159_, v_size_115_);
lean_dec(v___x_159_);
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
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v___x_160_);
lean_ctor_set(v_reuseFailAlloc_166_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_166_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_166_, 3, v_r_102_);
lean_ctor_set(v_reuseFailAlloc_166_, 4, v_r_90_);
v___x_162_ = v_reuseFailAlloc_166_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
lean_object* v___x_164_; 
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v___x_162_);
lean_ctor_set(v___x_92_, 3, v_l_101_);
lean_ctor_set(v___x_92_, 2, v_v_100_);
lean_ctor_set(v___x_92_, 1, v_k_99_);
lean_ctor_set(v___x_92_, 0, v___x_158_);
v___x_164_ = v___x_92_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v___x_158_);
lean_ctor_set(v_reuseFailAlloc_165_, 1, v_k_99_);
lean_ctor_set(v_reuseFailAlloc_165_, 2, v_v_100_);
lean_ctor_set(v_reuseFailAlloc_165_, 3, v_l_101_);
lean_ctor_set(v_reuseFailAlloc_165_, 4, v___x_162_);
v___x_164_ = v_reuseFailAlloc_165_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
return v___x_164_;
}
}
}
}
}
}
else
{
lean_object* v_l_173_; 
v_l_173_ = lean_ctor_get(v_impl_95_, 3);
if (!lean_is_scalar(v_l_173_))
{
lean_object* v_r_174_; lean_object* v_k_175_; lean_object* v_v_176_; lean_object* v___x_178_; uint8_t v_isShared_179_; uint8_t v_isSharedCheck_187_; 
lean_inc_ref(v_l_173_);
v_r_174_ = lean_ctor_get(v_impl_95_, 4);
v_k_175_ = lean_ctor_get(v_impl_95_, 1);
v_v_176_ = lean_ctor_get(v_impl_95_, 2);
v_isSharedCheck_187_ = !lean_is_exclusive(v_impl_95_);
if (v_isSharedCheck_187_ == 0)
{
lean_object* v_unused_188_; lean_object* v_unused_189_; 
v_unused_188_ = lean_ctor_get(v_impl_95_, 3);
lean_dec(v_unused_188_);
v_unused_189_ = lean_ctor_get(v_impl_95_, 0);
lean_dec(v_unused_189_);
v___x_178_ = v_impl_95_;
v_isShared_179_ = v_isSharedCheck_187_;
goto v_resetjp_177_;
}
else
{
lean_inc(v_r_174_);
lean_inc(v_v_176_);
lean_inc(v_k_175_);
lean_dec(v_impl_95_);
v___x_178_ = lean_box(0);
v_isShared_179_ = v_isSharedCheck_187_;
goto v_resetjp_177_;
}
v_resetjp_177_:
{
lean_object* v___x_180_; lean_object* v___x_182_; 
v___x_180_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_174_);
if (v_isShared_179_ == 0)
{
lean_ctor_set(v___x_178_, 3, v_r_174_);
lean_ctor_set(v___x_178_, 2, v_v_88_);
lean_ctor_set(v___x_178_, 1, v_k_87_);
lean_ctor_set(v___x_178_, 0, v___x_96_);
v___x_182_ = v___x_178_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v___x_96_);
lean_ctor_set(v_reuseFailAlloc_186_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_186_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_186_, 3, v_r_174_);
lean_ctor_set(v_reuseFailAlloc_186_, 4, v_r_174_);
v___x_182_ = v_reuseFailAlloc_186_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
lean_object* v___x_184_; 
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v___x_182_);
lean_ctor_set(v___x_92_, 3, v_l_173_);
lean_ctor_set(v___x_92_, 2, v_v_176_);
lean_ctor_set(v___x_92_, 1, v_k_175_);
lean_ctor_set(v___x_92_, 0, v___x_180_);
v___x_184_ = v___x_92_;
goto v_reusejp_183_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v___x_180_);
lean_ctor_set(v_reuseFailAlloc_185_, 1, v_k_175_);
lean_ctor_set(v_reuseFailAlloc_185_, 2, v_v_176_);
lean_ctor_set(v_reuseFailAlloc_185_, 3, v_l_173_);
lean_ctor_set(v_reuseFailAlloc_185_, 4, v___x_182_);
v___x_184_ = v_reuseFailAlloc_185_;
goto v_reusejp_183_;
}
v_reusejp_183_:
{
return v___x_184_;
}
}
}
}
else
{
lean_object* v_r_190_; 
v_r_190_ = lean_ctor_get(v_impl_95_, 4);
lean_inc(v_r_190_);
if (!lean_is_scalar(v_r_190_))
{
lean_object* v_k_191_; lean_object* v_v_192_; lean_object* v___x_194_; uint8_t v_isShared_195_; uint8_t v_isSharedCheck_215_; 
lean_inc(v_l_173_);
v_k_191_ = lean_ctor_get(v_impl_95_, 1);
v_v_192_ = lean_ctor_get(v_impl_95_, 2);
v_isSharedCheck_215_ = !lean_is_exclusive(v_impl_95_);
if (v_isSharedCheck_215_ == 0)
{
lean_object* v_unused_216_; lean_object* v_unused_217_; lean_object* v_unused_218_; 
v_unused_216_ = lean_ctor_get(v_impl_95_, 4);
lean_dec(v_unused_216_);
v_unused_217_ = lean_ctor_get(v_impl_95_, 3);
lean_dec(v_unused_217_);
v_unused_218_ = lean_ctor_get(v_impl_95_, 0);
lean_dec(v_unused_218_);
v___x_194_ = v_impl_95_;
v_isShared_195_ = v_isSharedCheck_215_;
goto v_resetjp_193_;
}
else
{
lean_inc(v_v_192_);
lean_inc(v_k_191_);
lean_dec(v_impl_95_);
v___x_194_ = lean_box(0);
v_isShared_195_ = v_isSharedCheck_215_;
goto v_resetjp_193_;
}
v_resetjp_193_:
{
lean_object* v_k_196_; lean_object* v_v_197_; lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_211_; 
v_k_196_ = lean_ctor_get(v_r_190_, 1);
v_v_197_ = lean_ctor_get(v_r_190_, 2);
v_isSharedCheck_211_ = !lean_is_exclusive(v_r_190_);
if (v_isSharedCheck_211_ == 0)
{
lean_object* v_unused_212_; lean_object* v_unused_213_; lean_object* v_unused_214_; 
v_unused_212_ = lean_ctor_get(v_r_190_, 4);
lean_dec(v_unused_212_);
v_unused_213_ = lean_ctor_get(v_r_190_, 3);
lean_dec(v_unused_213_);
v_unused_214_ = lean_ctor_get(v_r_190_, 0);
lean_dec(v_unused_214_);
v___x_199_ = v_r_190_;
v_isShared_200_ = v_isSharedCheck_211_;
goto v_resetjp_198_;
}
else
{
lean_inc(v_v_197_);
lean_inc(v_k_196_);
lean_dec(v_r_190_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_211_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
lean_object* v___x_201_; lean_object* v___x_203_; 
v___x_201_ = lean_unsigned_to_nat(3u);
if (v_isShared_200_ == 0)
{
lean_ctor_set(v___x_199_, 4, v_l_173_);
lean_ctor_set(v___x_199_, 3, v_l_173_);
lean_ctor_set(v___x_199_, 2, v_v_192_);
lean_ctor_set(v___x_199_, 1, v_k_191_);
lean_ctor_set(v___x_199_, 0, v___x_96_);
v___x_203_ = v___x_199_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_210_; 
v_reuseFailAlloc_210_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_210_, 0, v___x_96_);
lean_ctor_set(v_reuseFailAlloc_210_, 1, v_k_191_);
lean_ctor_set(v_reuseFailAlloc_210_, 2, v_v_192_);
lean_ctor_set(v_reuseFailAlloc_210_, 3, v_l_173_);
lean_ctor_set(v_reuseFailAlloc_210_, 4, v_l_173_);
v___x_203_ = v_reuseFailAlloc_210_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
lean_object* v___x_205_; 
if (v_isShared_195_ == 0)
{
lean_ctor_set(v___x_194_, 4, v_l_173_);
lean_ctor_set(v___x_194_, 2, v_v_88_);
lean_ctor_set(v___x_194_, 1, v_k_87_);
lean_ctor_set(v___x_194_, 0, v___x_96_);
v___x_205_ = v___x_194_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v___x_96_);
lean_ctor_set(v_reuseFailAlloc_209_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_209_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_209_, 3, v_l_173_);
lean_ctor_set(v_reuseFailAlloc_209_, 4, v_l_173_);
v___x_205_ = v_reuseFailAlloc_209_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
lean_object* v___x_207_; 
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v___x_205_);
lean_ctor_set(v___x_92_, 3, v___x_203_);
lean_ctor_set(v___x_92_, 2, v_v_197_);
lean_ctor_set(v___x_92_, 1, v_k_196_);
lean_ctor_set(v___x_92_, 0, v___x_201_);
v___x_207_ = v___x_92_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_201_);
lean_ctor_set(v_reuseFailAlloc_208_, 1, v_k_196_);
lean_ctor_set(v_reuseFailAlloc_208_, 2, v_v_197_);
lean_ctor_set(v_reuseFailAlloc_208_, 3, v___x_203_);
lean_ctor_set(v_reuseFailAlloc_208_, 4, v___x_205_);
v___x_207_ = v_reuseFailAlloc_208_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
return v___x_207_;
}
}
}
}
}
}
else
{
lean_object* v___x_219_; lean_object* v___x_221_; 
v___x_219_ = lean_unsigned_to_nat(2u);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v_r_190_);
lean_ctor_set(v___x_92_, 3, v_impl_95_);
lean_ctor_set(v___x_92_, 0, v___x_219_);
v___x_221_ = v___x_92_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_219_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_222_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_222_, 3, v_impl_95_);
lean_ctor_set(v_reuseFailAlloc_222_, 4, v_r_190_);
v___x_221_ = v_reuseFailAlloc_222_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
return v___x_221_;
}
}
}
}
}
case 1:
{
lean_object* v___x_224_; 
lean_dec(v_v_88_);
lean_dec(v_k_87_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 2, v_v_84_);
lean_ctor_set(v___x_92_, 1, v_k_83_);
v___x_224_ = v___x_92_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v_size_86_);
lean_ctor_set(v_reuseFailAlloc_225_, 1, v_k_83_);
lean_ctor_set(v_reuseFailAlloc_225_, 2, v_v_84_);
lean_ctor_set(v_reuseFailAlloc_225_, 3, v_l_89_);
lean_ctor_set(v_reuseFailAlloc_225_, 4, v_r_90_);
v___x_224_ = v_reuseFailAlloc_225_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
return v___x_224_;
}
}
case 2:
{
lean_object* v_impl_226_; lean_object* v___x_227_; 
lean_dec(v_size_86_);
v_impl_226_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0___redArg(v_k_83_, v_v_84_, v_r_90_);
v___x_227_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_89_))
{
lean_object* v_size_228_; lean_object* v_size_229_; lean_object* v_k_230_; lean_object* v_v_231_; lean_object* v_l_232_; lean_object* v_r_233_; lean_object* v___x_234_; lean_object* v___x_235_; uint8_t v___x_236_; 
v_size_228_ = lean_ctor_get(v_l_89_, 0);
v_size_229_ = lean_ctor_get(v_impl_226_, 0);
v_k_230_ = lean_ctor_get(v_impl_226_, 1);
v_v_231_ = lean_ctor_get(v_impl_226_, 2);
v_l_232_ = lean_ctor_get(v_impl_226_, 3);
lean_inc(v_l_232_);
v_r_233_ = lean_ctor_get(v_impl_226_, 4);
v___x_234_ = lean_unsigned_to_nat(3u);
v___x_235_ = lean_nat_mul(v___x_234_, v_size_228_);
v___x_236_ = lean_nat_dec_lt(v___x_235_, v_size_229_);
lean_dec(v___x_235_);
if (v___x_236_ == 0)
{
lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_240_; 
lean_dec(v_l_232_);
v___x_237_ = lean_nat_add(v___x_227_, v_size_228_);
v___x_238_ = lean_nat_add(v___x_237_, v_size_229_);
lean_dec(v___x_237_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v_impl_226_);
lean_ctor_set(v___x_92_, 0, v___x_238_);
v___x_240_ = v___x_92_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v___x_238_);
lean_ctor_set(v_reuseFailAlloc_241_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_241_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_241_, 3, v_l_89_);
lean_ctor_set(v_reuseFailAlloc_241_, 4, v_impl_226_);
v___x_240_ = v_reuseFailAlloc_241_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
return v___x_240_;
}
}
else
{
lean_object* v___x_243_; uint8_t v_isShared_244_; uint8_t v_isSharedCheck_296_; 
lean_inc(v_r_233_);
lean_inc(v_v_231_);
lean_inc(v_k_230_);
lean_inc(v_size_229_);
v_isSharedCheck_296_ = !lean_is_exclusive(v_impl_226_);
if (v_isSharedCheck_296_ == 0)
{
lean_object* v_unused_297_; lean_object* v_unused_298_; lean_object* v_unused_299_; lean_object* v_unused_300_; lean_object* v_unused_301_; 
v_unused_297_ = lean_ctor_get(v_impl_226_, 4);
lean_dec(v_unused_297_);
v_unused_298_ = lean_ctor_get(v_impl_226_, 3);
lean_dec(v_unused_298_);
v_unused_299_ = lean_ctor_get(v_impl_226_, 2);
lean_dec(v_unused_299_);
v_unused_300_ = lean_ctor_get(v_impl_226_, 1);
lean_dec(v_unused_300_);
v_unused_301_ = lean_ctor_get(v_impl_226_, 0);
lean_dec(v_unused_301_);
v___x_243_ = v_impl_226_;
v_isShared_244_ = v_isSharedCheck_296_;
goto v_resetjp_242_;
}
else
{
lean_dec(v_impl_226_);
v___x_243_ = lean_box(0);
v_isShared_244_ = v_isSharedCheck_296_;
goto v_resetjp_242_;
}
v_resetjp_242_:
{
lean_object* v_size_245_; lean_object* v_k_246_; lean_object* v_v_247_; lean_object* v_l_248_; lean_object* v_r_249_; lean_object* v_size_250_; lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; 
v_size_245_ = lean_ctor_get(v_l_232_, 0);
v_k_246_ = lean_ctor_get(v_l_232_, 1);
v_v_247_ = lean_ctor_get(v_l_232_, 2);
v_l_248_ = lean_ctor_get(v_l_232_, 3);
v_r_249_ = lean_ctor_get(v_l_232_, 4);
v_size_250_ = lean_ctor_get(v_r_233_, 0);
v___x_251_ = lean_unsigned_to_nat(2u);
v___x_252_ = lean_nat_mul(v___x_251_, v_size_250_);
v___x_253_ = lean_nat_dec_lt(v_size_245_, v___x_252_);
lean_dec(v___x_252_);
if (v___x_253_ == 0)
{
lean_object* v___x_255_; uint8_t v_isShared_256_; uint8_t v_isSharedCheck_281_; 
lean_inc(v_r_249_);
lean_inc(v_l_248_);
lean_inc(v_v_247_);
lean_inc(v_k_246_);
v_isSharedCheck_281_ = !lean_is_exclusive(v_l_232_);
if (v_isSharedCheck_281_ == 0)
{
lean_object* v_unused_282_; lean_object* v_unused_283_; lean_object* v_unused_284_; lean_object* v_unused_285_; lean_object* v_unused_286_; 
v_unused_282_ = lean_ctor_get(v_l_232_, 4);
lean_dec(v_unused_282_);
v_unused_283_ = lean_ctor_get(v_l_232_, 3);
lean_dec(v_unused_283_);
v_unused_284_ = lean_ctor_get(v_l_232_, 2);
lean_dec(v_unused_284_);
v_unused_285_ = lean_ctor_get(v_l_232_, 1);
lean_dec(v_unused_285_);
v_unused_286_ = lean_ctor_get(v_l_232_, 0);
lean_dec(v_unused_286_);
v___x_255_ = v_l_232_;
v_isShared_256_ = v_isSharedCheck_281_;
goto v_resetjp_254_;
}
else
{
lean_dec(v_l_232_);
v___x_255_ = lean_box(0);
v_isShared_256_ = v_isSharedCheck_281_;
goto v_resetjp_254_;
}
v_resetjp_254_:
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___y_260_; lean_object* v___y_261_; lean_object* v___y_262_; lean_object* v___y_271_; 
v___x_257_ = lean_nat_add(v___x_227_, v_size_228_);
v___x_258_ = lean_nat_add(v___x_257_, v_size_229_);
lean_dec(v_size_229_);
if (!lean_is_scalar(v_l_248_))
{
lean_object* v_size_279_; 
v_size_279_ = lean_ctor_get(v_l_248_, 0);
lean_inc(v_size_279_);
v___y_271_ = v_size_279_;
goto v___jp_270_;
}
else
{
lean_object* v___x_280_; 
v___x_280_ = lean_unsigned_to_nat(0u);
v___y_271_ = v___x_280_;
goto v___jp_270_;
}
v___jp_259_:
{
lean_object* v___x_263_; lean_object* v___x_265_; 
v___x_263_ = lean_nat_add(v___y_261_, v___y_262_);
lean_dec(v___y_262_);
lean_dec(v___y_261_);
if (v_isShared_256_ == 0)
{
lean_ctor_set(v___x_255_, 4, v_r_233_);
lean_ctor_set(v___x_255_, 3, v_r_249_);
lean_ctor_set(v___x_255_, 2, v_v_231_);
lean_ctor_set(v___x_255_, 1, v_k_230_);
lean_ctor_set(v___x_255_, 0, v___x_263_);
v___x_265_ = v___x_255_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v___x_263_);
lean_ctor_set(v_reuseFailAlloc_269_, 1, v_k_230_);
lean_ctor_set(v_reuseFailAlloc_269_, 2, v_v_231_);
lean_ctor_set(v_reuseFailAlloc_269_, 3, v_r_249_);
lean_ctor_set(v_reuseFailAlloc_269_, 4, v_r_233_);
v___x_265_ = v_reuseFailAlloc_269_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
lean_object* v___x_267_; 
if (v_isShared_244_ == 0)
{
lean_ctor_set(v___x_243_, 4, v___x_265_);
lean_ctor_set(v___x_243_, 3, v___y_260_);
lean_ctor_set(v___x_243_, 2, v_v_247_);
lean_ctor_set(v___x_243_, 1, v_k_246_);
lean_ctor_set(v___x_243_, 0, v___x_258_);
v___x_267_ = v___x_243_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v___x_258_);
lean_ctor_set(v_reuseFailAlloc_268_, 1, v_k_246_);
lean_ctor_set(v_reuseFailAlloc_268_, 2, v_v_247_);
lean_ctor_set(v_reuseFailAlloc_268_, 3, v___y_260_);
lean_ctor_set(v_reuseFailAlloc_268_, 4, v___x_265_);
v___x_267_ = v_reuseFailAlloc_268_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
return v___x_267_;
}
}
}
v___jp_270_:
{
lean_object* v___x_272_; lean_object* v___x_274_; 
v___x_272_ = lean_nat_add(v___x_257_, v___y_271_);
lean_dec(v___y_271_);
lean_dec(v___x_257_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v_l_248_);
lean_ctor_set(v___x_92_, 0, v___x_272_);
v___x_274_ = v___x_92_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v___x_272_);
lean_ctor_set(v_reuseFailAlloc_278_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_278_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_278_, 3, v_l_89_);
lean_ctor_set(v_reuseFailAlloc_278_, 4, v_l_248_);
v___x_274_ = v_reuseFailAlloc_278_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
lean_object* v___x_275_; 
v___x_275_ = lean_nat_add(v___x_227_, v_size_250_);
if (!lean_is_scalar(v_r_249_))
{
lean_object* v_size_276_; 
v_size_276_ = lean_ctor_get(v_r_249_, 0);
lean_inc(v_size_276_);
v___y_260_ = v___x_274_;
v___y_261_ = v___x_275_;
v___y_262_ = v_size_276_;
goto v___jp_259_;
}
else
{
lean_object* v___x_277_; 
v___x_277_ = lean_unsigned_to_nat(0u);
v___y_260_ = v___x_274_;
v___y_261_ = v___x_275_;
v___y_262_ = v___x_277_;
goto v___jp_259_;
}
}
}
}
}
else
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_291_; 
v___x_287_ = lean_nat_add(v___x_227_, v_size_228_);
v___x_288_ = lean_nat_add(v___x_287_, v_size_229_);
lean_dec(v_size_229_);
v___x_289_ = lean_nat_add(v___x_287_, v_size_245_);
lean_dec(v___x_287_);
if (v_isShared_244_ == 0)
{
lean_ctor_set(v___x_243_, 4, v_l_232_);
lean_ctor_set(v___x_243_, 3, v_l_89_);
lean_ctor_set(v___x_243_, 2, v_v_88_);
lean_ctor_set(v___x_243_, 1, v_k_87_);
lean_ctor_set(v___x_243_, 0, v___x_289_);
v___x_291_ = v___x_243_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_295_; 
v_reuseFailAlloc_295_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_295_, 0, v___x_289_);
lean_ctor_set(v_reuseFailAlloc_295_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_295_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_295_, 3, v_l_89_);
lean_ctor_set(v_reuseFailAlloc_295_, 4, v_l_232_);
v___x_291_ = v_reuseFailAlloc_295_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
lean_object* v___x_293_; 
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v_r_233_);
lean_ctor_set(v___x_92_, 3, v___x_291_);
lean_ctor_set(v___x_92_, 2, v_v_231_);
lean_ctor_set(v___x_92_, 1, v_k_230_);
lean_ctor_set(v___x_92_, 0, v___x_288_);
v___x_293_ = v___x_92_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_294_; 
v_reuseFailAlloc_294_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_294_, 0, v___x_288_);
lean_ctor_set(v_reuseFailAlloc_294_, 1, v_k_230_);
lean_ctor_set(v_reuseFailAlloc_294_, 2, v_v_231_);
lean_ctor_set(v_reuseFailAlloc_294_, 3, v___x_291_);
lean_ctor_set(v_reuseFailAlloc_294_, 4, v_r_233_);
v___x_293_ = v_reuseFailAlloc_294_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
return v___x_293_;
}
}
}
}
}
}
else
{
lean_object* v_l_302_; 
v_l_302_ = lean_ctor_get(v_impl_226_, 3);
lean_inc(v_l_302_);
if (!lean_is_scalar(v_l_302_))
{
lean_object* v_r_303_; lean_object* v_k_304_; lean_object* v_v_305_; lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_328_; 
v_r_303_ = lean_ctor_get(v_impl_226_, 4);
v_k_304_ = lean_ctor_get(v_impl_226_, 1);
v_v_305_ = lean_ctor_get(v_impl_226_, 2);
v_isSharedCheck_328_ = !lean_is_exclusive(v_impl_226_);
if (v_isSharedCheck_328_ == 0)
{
lean_object* v_unused_329_; lean_object* v_unused_330_; 
v_unused_329_ = lean_ctor_get(v_impl_226_, 3);
lean_dec(v_unused_329_);
v_unused_330_ = lean_ctor_get(v_impl_226_, 0);
lean_dec(v_unused_330_);
v___x_307_ = v_impl_226_;
v_isShared_308_ = v_isSharedCheck_328_;
goto v_resetjp_306_;
}
else
{
lean_inc(v_r_303_);
lean_inc(v_v_305_);
lean_inc(v_k_304_);
lean_dec(v_impl_226_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_328_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
lean_object* v_k_309_; lean_object* v_v_310_; lean_object* v___x_312_; uint8_t v_isShared_313_; uint8_t v_isSharedCheck_324_; 
v_k_309_ = lean_ctor_get(v_l_302_, 1);
v_v_310_ = lean_ctor_get(v_l_302_, 2);
v_isSharedCheck_324_ = !lean_is_exclusive(v_l_302_);
if (v_isSharedCheck_324_ == 0)
{
lean_object* v_unused_325_; lean_object* v_unused_326_; lean_object* v_unused_327_; 
v_unused_325_ = lean_ctor_get(v_l_302_, 4);
lean_dec(v_unused_325_);
v_unused_326_ = lean_ctor_get(v_l_302_, 3);
lean_dec(v_unused_326_);
v_unused_327_ = lean_ctor_get(v_l_302_, 0);
lean_dec(v_unused_327_);
v___x_312_ = v_l_302_;
v_isShared_313_ = v_isSharedCheck_324_;
goto v_resetjp_311_;
}
else
{
lean_inc(v_v_310_);
lean_inc(v_k_309_);
lean_dec(v_l_302_);
v___x_312_ = lean_box(0);
v_isShared_313_ = v_isSharedCheck_324_;
goto v_resetjp_311_;
}
v_resetjp_311_:
{
lean_object* v___x_314_; lean_object* v___x_316_; 
v___x_314_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_303_, 2);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 4, v_r_303_);
lean_ctor_set(v___x_312_, 3, v_r_303_);
lean_ctor_set(v___x_312_, 2, v_v_88_);
lean_ctor_set(v___x_312_, 1, v_k_87_);
lean_ctor_set(v___x_312_, 0, v___x_227_);
v___x_316_ = v___x_312_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v___x_227_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_323_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_323_, 3, v_r_303_);
lean_ctor_set(v_reuseFailAlloc_323_, 4, v_r_303_);
v___x_316_ = v_reuseFailAlloc_323_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
lean_object* v___x_318_; 
lean_inc(v_r_303_);
if (v_isShared_308_ == 0)
{
lean_ctor_set(v___x_307_, 3, v_r_303_);
lean_ctor_set(v___x_307_, 0, v___x_227_);
v___x_318_ = v___x_307_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v___x_227_);
lean_ctor_set(v_reuseFailAlloc_322_, 1, v_k_304_);
lean_ctor_set(v_reuseFailAlloc_322_, 2, v_v_305_);
lean_ctor_set(v_reuseFailAlloc_322_, 3, v_r_303_);
lean_ctor_set(v_reuseFailAlloc_322_, 4, v_r_303_);
v___x_318_ = v_reuseFailAlloc_322_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
lean_object* v___x_320_; 
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v___x_318_);
lean_ctor_set(v___x_92_, 3, v___x_316_);
lean_ctor_set(v___x_92_, 2, v_v_310_);
lean_ctor_set(v___x_92_, 1, v_k_309_);
lean_ctor_set(v___x_92_, 0, v___x_314_);
v___x_320_ = v___x_92_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v___x_314_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_k_309_);
lean_ctor_set(v_reuseFailAlloc_321_, 2, v_v_310_);
lean_ctor_set(v_reuseFailAlloc_321_, 3, v___x_316_);
lean_ctor_set(v_reuseFailAlloc_321_, 4, v___x_318_);
v___x_320_ = v_reuseFailAlloc_321_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
return v___x_320_;
}
}
}
}
}
}
else
{
lean_object* v_r_331_; 
v_r_331_ = lean_ctor_get(v_impl_226_, 4);
lean_inc(v_r_331_);
if (!lean_is_scalar(v_r_331_))
{
lean_object* v_k_332_; lean_object* v_v_333_; lean_object* v___x_335_; uint8_t v_isShared_336_; uint8_t v_isSharedCheck_344_; 
v_k_332_ = lean_ctor_get(v_impl_226_, 1);
v_v_333_ = lean_ctor_get(v_impl_226_, 2);
v_isSharedCheck_344_ = !lean_is_exclusive(v_impl_226_);
if (v_isSharedCheck_344_ == 0)
{
lean_object* v_unused_345_; lean_object* v_unused_346_; lean_object* v_unused_347_; 
v_unused_345_ = lean_ctor_get(v_impl_226_, 4);
lean_dec(v_unused_345_);
v_unused_346_ = lean_ctor_get(v_impl_226_, 3);
lean_dec(v_unused_346_);
v_unused_347_ = lean_ctor_get(v_impl_226_, 0);
lean_dec(v_unused_347_);
v___x_335_ = v_impl_226_;
v_isShared_336_ = v_isSharedCheck_344_;
goto v_resetjp_334_;
}
else
{
lean_inc(v_v_333_);
lean_inc(v_k_332_);
lean_dec(v_impl_226_);
v___x_335_ = lean_box(0);
v_isShared_336_ = v_isSharedCheck_344_;
goto v_resetjp_334_;
}
v_resetjp_334_:
{
lean_object* v___x_337_; lean_object* v___x_339_; 
v___x_337_ = lean_unsigned_to_nat(3u);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 4, v_l_302_);
lean_ctor_set(v___x_335_, 2, v_v_88_);
lean_ctor_set(v___x_335_, 1, v_k_87_);
lean_ctor_set(v___x_335_, 0, v___x_227_);
v___x_339_ = v___x_335_;
goto v_reusejp_338_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v___x_227_);
lean_ctor_set(v_reuseFailAlloc_343_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_343_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_343_, 3, v_l_302_);
lean_ctor_set(v_reuseFailAlloc_343_, 4, v_l_302_);
v___x_339_ = v_reuseFailAlloc_343_;
goto v_reusejp_338_;
}
v_reusejp_338_:
{
lean_object* v___x_341_; 
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v_r_331_);
lean_ctor_set(v___x_92_, 3, v___x_339_);
lean_ctor_set(v___x_92_, 2, v_v_333_);
lean_ctor_set(v___x_92_, 1, v_k_332_);
lean_ctor_set(v___x_92_, 0, v___x_337_);
v___x_341_ = v___x_92_;
goto v_reusejp_340_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v___x_337_);
lean_ctor_set(v_reuseFailAlloc_342_, 1, v_k_332_);
lean_ctor_set(v_reuseFailAlloc_342_, 2, v_v_333_);
lean_ctor_set(v_reuseFailAlloc_342_, 3, v___x_339_);
lean_ctor_set(v_reuseFailAlloc_342_, 4, v_r_331_);
v___x_341_ = v_reuseFailAlloc_342_;
goto v_reusejp_340_;
}
v_reusejp_340_:
{
return v___x_341_;
}
}
}
}
else
{
lean_object* v___x_348_; lean_object* v___x_350_; 
v___x_348_ = lean_unsigned_to_nat(2u);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 4, v_impl_226_);
lean_ctor_set(v___x_92_, 3, v_r_331_);
lean_ctor_set(v___x_92_, 0, v___x_348_);
v___x_350_ = v___x_92_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_351_; 
v_reuseFailAlloc_351_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_351_, 0, v___x_348_);
lean_ctor_set(v_reuseFailAlloc_351_, 1, v_k_87_);
lean_ctor_set(v_reuseFailAlloc_351_, 2, v_v_88_);
lean_ctor_set(v_reuseFailAlloc_351_, 3, v_r_331_);
lean_ctor_set(v_reuseFailAlloc_351_, 4, v_impl_226_);
v___x_350_ = v_reuseFailAlloc_351_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
return v___x_350_;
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
lean_object* v___x_353_; lean_object* v___x_354_; 
v___x_353_ = lean_unsigned_to_nat(1u);
v___x_354_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_354_, 0, v___x_353_);
lean_ctor_set(v___x_354_, 1, v_k_83_);
lean_ctor_set(v___x_354_, 2, v_v_84_);
lean_ctor_set(v___x_354_, 3, v_t_85_);
lean_ctor_set(v___x_354_, 4, v_t_85_);
return v___x_354_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(lean_object* v_ws_355_, lean_object* v_dep_356_, lean_object* v_lakeOpts_357_, lean_object* v_leanOpts_358_, uint8_t v_reconfigure_359_, lean_object* v_a_360_){
_start:
{
lean_object* v_lakeEnv_362_; lean_object* v_lakeConfig_363_; lean_object* v_lakeCache_364_; lean_object* v_lakeArgs_x3f_365_; lean_object* v_packages_366_; lean_object* v_packageMap_367_; lean_object* v_facetConfigs_368_; lean_object* v___x_370_; uint8_t v_isShared_371_; uint8_t v_isSharedCheck_435_; 
v_lakeEnv_362_ = lean_ctor_get(v_ws_355_, 0);
v_lakeConfig_363_ = lean_ctor_get(v_ws_355_, 1);
v_lakeCache_364_ = lean_ctor_get(v_ws_355_, 2);
v_lakeArgs_x3f_365_ = lean_ctor_get(v_ws_355_, 3);
v_packages_366_ = lean_ctor_get(v_ws_355_, 4);
v_packageMap_367_ = lean_ctor_get(v_ws_355_, 5);
v_facetConfigs_368_ = lean_ctor_get(v_ws_355_, 6);
v_isSharedCheck_435_ = !lean_is_exclusive(v_ws_355_);
if (v_isSharedCheck_435_ == 0)
{
v___x_370_ = v_ws_355_;
v_isShared_371_ = v_isSharedCheck_435_;
goto v_resetjp_369_;
}
else
{
lean_inc(v_facetConfigs_368_);
lean_inc(v_packageMap_367_);
lean_inc(v_packages_366_);
lean_inc(v_lakeArgs_x3f_365_);
lean_inc(v_lakeCache_364_);
lean_inc(v_lakeConfig_363_);
lean_inc(v_lakeEnv_362_);
lean_dec(v_ws_355_);
v___x_370_ = lean_box(0);
v_isShared_371_ = v_isSharedCheck_435_;
goto v_resetjp_369_;
}
v_resetjp_369_:
{
lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v_manifestEntry_374_; lean_object* v_dir_375_; lean_object* v_pkgDir_376_; lean_object* v_relPkgDir_377_; lean_object* v_remoteUrl_378_; lean_object* v_name_379_; lean_object* v_scope_380_; lean_object* v_configFile_381_; lean_object* v_manifestFile_x3f_382_; lean_object* v_wsIdx_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___y_387_; 
v___x_372_ = lean_unsigned_to_nat(0u);
v___x_373_ = lean_array_fget_borrowed(v_packages_366_, v___x_372_);
v_manifestEntry_374_ = lean_ctor_get(v_dep_356_, 4);
lean_inc_ref(v_manifestEntry_374_);
v_dir_375_ = lean_ctor_get(v___x_373_, 4);
v_pkgDir_376_ = lean_ctor_get(v_dep_356_, 0);
lean_inc_ref_n(v_pkgDir_376_, 2);
v_relPkgDir_377_ = lean_ctor_get(v_dep_356_, 1);
lean_inc_ref(v_relPkgDir_377_);
v_remoteUrl_378_ = lean_ctor_get(v_dep_356_, 2);
lean_inc_ref(v_remoteUrl_378_);
lean_dec_ref(v_dep_356_);
v_name_379_ = lean_ctor_get(v_manifestEntry_374_, 0);
lean_inc(v_name_379_);
v_scope_380_ = lean_ctor_get(v_manifestEntry_374_, 1);
lean_inc_ref(v_scope_380_);
v_configFile_381_ = lean_ctor_get(v_manifestEntry_374_, 2);
lean_inc_ref_n(v_configFile_381_, 2);
v_manifestFile_x3f_382_ = lean_ctor_get(v_manifestEntry_374_, 3);
lean_inc(v_manifestFile_x3f_382_);
lean_dec_ref(v_manifestEntry_374_);
v_wsIdx_383_ = lean_array_get_size(v_packages_366_);
v___x_384_ = lean_box(0);
v___x_385_ = l_Lake_joinRelative(v_pkgDir_376_, v_configFile_381_);
if (!lean_is_scalar(v_manifestFile_x3f_382_))
{
lean_object* v_val_434_; 
v_val_434_ = lean_ctor_get(v_manifestFile_x3f_382_, 0);
lean_inc(v_val_434_);
lean_dec_ref_known(v_manifestFile_x3f_382_, 1);
v___y_387_ = v_val_434_;
goto v___jp_386_;
}
else
{
lean_object* v___x_433_; 
v___x_433_ = l_Lake_defaultManifestFile;
v___y_387_ = v___x_433_;
goto v___jp_386_;
}
v___jp_386_:
{
lean_object* v___x_388_; uint8_t v___x_389_; uint8_t v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_388_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_389_ = 0;
v___x_390_ = 1;
lean_inc(v_name_379_);
lean_inc_ref(v_dir_375_);
lean_inc_ref(v_lakeEnv_362_);
v___x_391_ = lean_alloc_ctor(0, 16, 3);
lean_ctor_set(v___x_391_, 0, v_lakeEnv_362_);
lean_ctor_set(v___x_391_, 1, v___x_384_);
lean_ctor_set(v___x_391_, 2, v_dir_375_);
lean_ctor_set(v___x_391_, 3, v_wsIdx_383_);
lean_ctor_set(v___x_391_, 4, v_name_379_);
lean_ctor_set(v___x_391_, 5, v_relPkgDir_377_);
lean_ctor_set(v___x_391_, 6, v_pkgDir_376_);
lean_ctor_set(v___x_391_, 7, v_configFile_381_);
lean_ctor_set(v___x_391_, 8, v___x_385_);
lean_ctor_set(v___x_391_, 9, v___x_384_);
lean_ctor_set(v___x_391_, 10, v___y_387_);
lean_ctor_set(v___x_391_, 11, v___x_388_);
lean_ctor_set(v___x_391_, 12, v_lakeOpts_357_);
lean_ctor_set(v___x_391_, 13, v_leanOpts_358_);
lean_ctor_set(v___x_391_, 14, v_scope_380_);
lean_ctor_set(v___x_391_, 15, v_remoteUrl_378_);
lean_ctor_set_uint8(v___x_391_, sizeof(void*)*16, v_reconfigure_359_);
lean_ctor_set_uint8(v___x_391_, sizeof(void*)*16 + 1, v___x_389_);
lean_ctor_set_uint8(v___x_391_, sizeof(void*)*16 + 2, v___x_390_);
v___x_392_ = l_Lean_Name_toString(v_name_379_, v___x_389_);
v___x_393_ = l_Lake_resolveConfigFile(v___x_392_, v___x_391_, v_a_360_);
if (lean_ptr_tag(v___x_393_) == 0)
{
lean_object* v_a_394_; lean_object* v_a_395_; lean_object* v___x_396_; 
v_a_394_ = lean_ctor_get(v___x_393_, 0);
lean_inc_n(v_a_394_, 2);
v_a_395_ = lean_ctor_get(v___x_393_, 1);
lean_inc(v_a_395_);
lean_dec_ref_known(v___x_393_, 2);
v___x_396_ = l_Lake_loadConfigFile___redArg(v_a_394_, v_a_395_);
if (lean_ptr_tag(v___x_396_) == 0)
{
lean_object* v_a_397_; lean_object* v_a_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_414_; 
v_a_397_ = lean_ctor_get(v___x_396_, 0);
v_a_398_ = lean_ctor_get(v___x_396_, 1);
v_isSharedCheck_414_ = !lean_is_exclusive(v___x_396_);
if (v_isSharedCheck_414_ == 0)
{
v___x_400_ = v___x_396_;
v_isShared_401_ = v_isSharedCheck_414_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_a_398_);
lean_inc(v_a_397_);
lean_dec(v___x_396_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_414_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v_facetDecls_402_; lean_object* v___x_403_; lean_object* v_keyName_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_408_; 
v_facetDecls_402_ = lean_ctor_get(v_a_397_, 2);
lean_inc_ref(v_facetDecls_402_);
v___x_403_ = l_Lake_mkPackage(v_a_394_, v_a_397_, v_wsIdx_383_);
lean_dec(v_a_394_);
v_keyName_404_ = lean_ctor_get(v___x_403_, 2);
lean_inc(v_keyName_404_);
lean_inc_ref(v___x_403_);
v___x_405_ = lean_array_push(v_packages_366_, v___x_403_);
v___x_406_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0___redArg(v_keyName_404_, v___x_403_, v_packageMap_367_);
if (v_isShared_371_ == 0)
{
lean_ctor_set(v___x_370_, 5, v___x_406_);
lean_ctor_set(v___x_370_, 4, v___x_405_);
v___x_408_ = v___x_370_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v_lakeEnv_362_);
lean_ctor_set(v_reuseFailAlloc_413_, 1, v_lakeConfig_363_);
lean_ctor_set(v_reuseFailAlloc_413_, 2, v_lakeCache_364_);
lean_ctor_set(v_reuseFailAlloc_413_, 3, v_lakeArgs_x3f_365_);
lean_ctor_set(v_reuseFailAlloc_413_, 4, v___x_405_);
lean_ctor_set(v_reuseFailAlloc_413_, 5, v___x_406_);
lean_ctor_set(v_reuseFailAlloc_413_, 6, v_facetConfigs_368_);
v___x_408_ = v_reuseFailAlloc_413_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
lean_object* v___x_409_; lean_object* v___x_411_; 
v___x_409_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addFacetDecls(v_facetDecls_402_, v___x_408_);
lean_dec_ref(v_facetDecls_402_);
if (v_isShared_401_ == 0)
{
lean_ctor_set(v___x_400_, 0, v___x_409_);
v___x_411_ = v___x_400_;
goto v_reusejp_410_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v___x_409_);
lean_ctor_set(v_reuseFailAlloc_412_, 1, v_a_398_);
v___x_411_ = v_reuseFailAlloc_412_;
goto v_reusejp_410_;
}
v_reusejp_410_:
{
return v___x_411_;
}
}
}
}
else
{
lean_object* v_a_415_; lean_object* v_a_416_; lean_object* v___x_418_; uint8_t v_isShared_419_; uint8_t v_isSharedCheck_423_; 
lean_dec(v_a_394_);
lean_del_object(v___x_370_);
lean_dec(v_facetConfigs_368_);
lean_dec(v_packageMap_367_);
lean_dec_ref(v_packages_366_);
lean_dec(v_lakeArgs_x3f_365_);
lean_dec_ref(v_lakeCache_364_);
lean_dec_ref(v_lakeConfig_363_);
lean_dec_ref(v_lakeEnv_362_);
v_a_415_ = lean_ctor_get(v___x_396_, 0);
v_a_416_ = lean_ctor_get(v___x_396_, 1);
v_isSharedCheck_423_ = !lean_is_exclusive(v___x_396_);
if (v_isSharedCheck_423_ == 0)
{
v___x_418_ = v___x_396_;
v_isShared_419_ = v_isSharedCheck_423_;
goto v_resetjp_417_;
}
else
{
lean_inc(v_a_416_);
lean_inc(v_a_415_);
lean_dec(v___x_396_);
v___x_418_ = lean_box(0);
v_isShared_419_ = v_isSharedCheck_423_;
goto v_resetjp_417_;
}
v_resetjp_417_:
{
lean_object* v___x_421_; 
if (v_isShared_419_ == 0)
{
v___x_421_ = v___x_418_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v_a_415_);
lean_ctor_set(v_reuseFailAlloc_422_, 1, v_a_416_);
v___x_421_ = v_reuseFailAlloc_422_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
return v___x_421_;
}
}
}
}
else
{
lean_object* v_a_424_; lean_object* v_a_425_; lean_object* v___x_427_; uint8_t v_isShared_428_; uint8_t v_isSharedCheck_432_; 
lean_del_object(v___x_370_);
lean_dec(v_facetConfigs_368_);
lean_dec(v_packageMap_367_);
lean_dec_ref(v_packages_366_);
lean_dec(v_lakeArgs_x3f_365_);
lean_dec_ref(v_lakeCache_364_);
lean_dec_ref(v_lakeConfig_363_);
lean_dec_ref(v_lakeEnv_362_);
v_a_424_ = lean_ctor_get(v___x_393_, 0);
v_a_425_ = lean_ctor_get(v___x_393_, 1);
v_isSharedCheck_432_ = !lean_is_exclusive(v___x_393_);
if (v_isSharedCheck_432_ == 0)
{
v___x_427_ = v___x_393_;
v_isShared_428_ = v_isSharedCheck_432_;
goto v_resetjp_426_;
}
else
{
lean_inc(v_a_425_);
lean_inc(v_a_424_);
lean_dec(v___x_393_);
v___x_427_ = lean_box(0);
v_isShared_428_ = v_isSharedCheck_432_;
goto v_resetjp_426_;
}
v_resetjp_426_:
{
lean_object* v___x_430_; 
if (v_isShared_428_ == 0)
{
v___x_430_ = v___x_427_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v_a_424_);
lean_ctor_set(v_reuseFailAlloc_431_, 1, v_a_425_);
v___x_430_ = v_reuseFailAlloc_431_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
return v___x_430_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27___boxed(lean_object* v_ws_436_, lean_object* v_dep_437_, lean_object* v_lakeOpts_438_, lean_object* v_leanOpts_439_, lean_object* v_reconfigure_440_, lean_object* v_a_441_, lean_object* v_a_442_){
_start:
{
uint8_t v_reconfigure_boxed_443_; lean_object* v_res_444_; 
v_reconfigure_boxed_443_ = lean_unbox(v_reconfigure_440_);
v_res_444_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_436_, v_dep_437_, v_lakeOpts_438_, v_leanOpts_439_, v_reconfigure_boxed_443_, v_a_441_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0(lean_object* v_00_u03b2_445_, lean_object* v_k_446_, lean_object* v_v_447_, lean_object* v_t_448_, lean_object* v_hl_449_){
_start:
{
lean_object* v___x_450_; 
v___x_450_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0___redArg(v_k_446_, v_v_447_, v_t_448_);
return v___x_450_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(lean_object* v_self_451_, lean_object* v_pkg_452_, lean_object* v_depIdxs_453_){
_start:
{
lean_object* v_wsIdx_454_; lean_object* v_baseName_455_; lean_object* v_keyName_456_; lean_object* v_origName_457_; lean_object* v_dir_458_; lean_object* v_relDir_459_; lean_object* v_config_460_; lean_object* v_configFile_461_; lean_object* v_relConfigFile_462_; lean_object* v_relManifestFile_463_; lean_object* v_scope_464_; lean_object* v_remoteUrl_465_; lean_object* v_depConfigs_466_; lean_object* v_depPkgs_467_; lean_object* v_targetDecls_468_; lean_object* v_targetDeclMap_469_; lean_object* v_defaultTargets_470_; lean_object* v_cacheServices_471_; lean_object* v_scripts_472_; lean_object* v_defaultScripts_473_; lean_object* v_postUpdateHooks_474_; lean_object* v_buildArchive_475_; lean_object* v_testDriver_476_; lean_object* v_lintDriver_477_; lean_object* v___x_479_; uint8_t v_isShared_480_; uint8_t v_isSharedCheck_500_; 
v_wsIdx_454_ = lean_ctor_get(v_pkg_452_, 0);
v_baseName_455_ = lean_ctor_get(v_pkg_452_, 1);
v_keyName_456_ = lean_ctor_get(v_pkg_452_, 2);
v_origName_457_ = lean_ctor_get(v_pkg_452_, 3);
v_dir_458_ = lean_ctor_get(v_pkg_452_, 4);
v_relDir_459_ = lean_ctor_get(v_pkg_452_, 5);
v_config_460_ = lean_ctor_get(v_pkg_452_, 6);
v_configFile_461_ = lean_ctor_get(v_pkg_452_, 7);
v_relConfigFile_462_ = lean_ctor_get(v_pkg_452_, 8);
v_relManifestFile_463_ = lean_ctor_get(v_pkg_452_, 9);
v_scope_464_ = lean_ctor_get(v_pkg_452_, 10);
v_remoteUrl_465_ = lean_ctor_get(v_pkg_452_, 11);
v_depConfigs_466_ = lean_ctor_get(v_pkg_452_, 12);
v_depPkgs_467_ = lean_ctor_get(v_pkg_452_, 14);
v_targetDecls_468_ = lean_ctor_get(v_pkg_452_, 15);
v_targetDeclMap_469_ = lean_ctor_get(v_pkg_452_, 16);
v_defaultTargets_470_ = lean_ctor_get(v_pkg_452_, 17);
v_cacheServices_471_ = lean_ctor_get(v_pkg_452_, 18);
v_scripts_472_ = lean_ctor_get(v_pkg_452_, 19);
v_defaultScripts_473_ = lean_ctor_get(v_pkg_452_, 20);
v_postUpdateHooks_474_ = lean_ctor_get(v_pkg_452_, 21);
v_buildArchive_475_ = lean_ctor_get(v_pkg_452_, 22);
v_testDriver_476_ = lean_ctor_get(v_pkg_452_, 23);
v_lintDriver_477_ = lean_ctor_get(v_pkg_452_, 24);
v_isSharedCheck_500_ = !lean_is_exclusive(v_pkg_452_);
if (v_isSharedCheck_500_ == 0)
{
lean_object* v_unused_501_; 
v_unused_501_ = lean_ctor_get(v_pkg_452_, 13);
lean_dec(v_unused_501_);
v___x_479_ = v_pkg_452_;
v_isShared_480_ = v_isSharedCheck_500_;
goto v_resetjp_478_;
}
else
{
lean_inc(v_lintDriver_477_);
lean_inc(v_testDriver_476_);
lean_inc(v_buildArchive_475_);
lean_inc(v_postUpdateHooks_474_);
lean_inc(v_defaultScripts_473_);
lean_inc(v_scripts_472_);
lean_inc(v_cacheServices_471_);
lean_inc(v_defaultTargets_470_);
lean_inc(v_targetDeclMap_469_);
lean_inc(v_targetDecls_468_);
lean_inc(v_depPkgs_467_);
lean_inc(v_depConfigs_466_);
lean_inc(v_remoteUrl_465_);
lean_inc(v_scope_464_);
lean_inc(v_relManifestFile_463_);
lean_inc(v_relConfigFile_462_);
lean_inc(v_configFile_461_);
lean_inc(v_config_460_);
lean_inc(v_relDir_459_);
lean_inc(v_dir_458_);
lean_inc(v_origName_457_);
lean_inc(v_keyName_456_);
lean_inc(v_baseName_455_);
lean_inc(v_wsIdx_454_);
lean_dec(v_pkg_452_);
v___x_479_ = lean_box(0);
v_isShared_480_ = v_isSharedCheck_500_;
goto v_resetjp_478_;
}
v_resetjp_478_:
{
lean_object* v_lakeEnv_481_; lean_object* v_lakeConfig_482_; lean_object* v_lakeCache_483_; lean_object* v_lakeArgs_x3f_484_; lean_object* v_packages_485_; lean_object* v_packageMap_486_; lean_object* v_facetConfigs_487_; lean_object* v___x_489_; uint8_t v_isShared_490_; uint8_t v_isSharedCheck_499_; 
v_lakeEnv_481_ = lean_ctor_get(v_self_451_, 0);
v_lakeConfig_482_ = lean_ctor_get(v_self_451_, 1);
v_lakeCache_483_ = lean_ctor_get(v_self_451_, 2);
v_lakeArgs_x3f_484_ = lean_ctor_get(v_self_451_, 3);
v_packages_485_ = lean_ctor_get(v_self_451_, 4);
v_packageMap_486_ = lean_ctor_get(v_self_451_, 5);
v_facetConfigs_487_ = lean_ctor_get(v_self_451_, 6);
v_isSharedCheck_499_ = !lean_is_exclusive(v_self_451_);
if (v_isSharedCheck_499_ == 0)
{
v___x_489_ = v_self_451_;
v_isShared_490_ = v_isSharedCheck_499_;
goto v_resetjp_488_;
}
else
{
lean_inc(v_facetConfigs_487_);
lean_inc(v_packageMap_486_);
lean_inc(v_packages_485_);
lean_inc(v_lakeArgs_x3f_484_);
lean_inc(v_lakeCache_483_);
lean_inc(v_lakeConfig_482_);
lean_inc(v_lakeEnv_481_);
lean_dec(v_self_451_);
v___x_489_ = lean_box(0);
v_isShared_490_ = v_isSharedCheck_499_;
goto v_resetjp_488_;
}
v_resetjp_488_:
{
lean_object* v_pkg_492_; 
lean_inc(v_keyName_456_);
lean_inc(v_wsIdx_454_);
if (v_isShared_480_ == 0)
{
lean_ctor_set(v___x_479_, 13, v_depIdxs_453_);
v_pkg_492_ = v___x_479_;
goto v_reusejp_491_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 25, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v_wsIdx_454_);
lean_ctor_set(v_reuseFailAlloc_498_, 1, v_baseName_455_);
lean_ctor_set(v_reuseFailAlloc_498_, 2, v_keyName_456_);
lean_ctor_set(v_reuseFailAlloc_498_, 3, v_origName_457_);
lean_ctor_set(v_reuseFailAlloc_498_, 4, v_dir_458_);
lean_ctor_set(v_reuseFailAlloc_498_, 5, v_relDir_459_);
lean_ctor_set(v_reuseFailAlloc_498_, 6, v_config_460_);
lean_ctor_set(v_reuseFailAlloc_498_, 7, v_configFile_461_);
lean_ctor_set(v_reuseFailAlloc_498_, 8, v_relConfigFile_462_);
lean_ctor_set(v_reuseFailAlloc_498_, 9, v_relManifestFile_463_);
lean_ctor_set(v_reuseFailAlloc_498_, 10, v_scope_464_);
lean_ctor_set(v_reuseFailAlloc_498_, 11, v_remoteUrl_465_);
lean_ctor_set(v_reuseFailAlloc_498_, 12, v_depConfigs_466_);
lean_ctor_set(v_reuseFailAlloc_498_, 13, v_depIdxs_453_);
lean_ctor_set(v_reuseFailAlloc_498_, 14, v_depPkgs_467_);
lean_ctor_set(v_reuseFailAlloc_498_, 15, v_targetDecls_468_);
lean_ctor_set(v_reuseFailAlloc_498_, 16, v_targetDeclMap_469_);
lean_ctor_set(v_reuseFailAlloc_498_, 17, v_defaultTargets_470_);
lean_ctor_set(v_reuseFailAlloc_498_, 18, v_cacheServices_471_);
lean_ctor_set(v_reuseFailAlloc_498_, 19, v_scripts_472_);
lean_ctor_set(v_reuseFailAlloc_498_, 20, v_defaultScripts_473_);
lean_ctor_set(v_reuseFailAlloc_498_, 21, v_postUpdateHooks_474_);
lean_ctor_set(v_reuseFailAlloc_498_, 22, v_buildArchive_475_);
lean_ctor_set(v_reuseFailAlloc_498_, 23, v_testDriver_476_);
lean_ctor_set(v_reuseFailAlloc_498_, 24, v_lintDriver_477_);
v_pkg_492_ = v_reuseFailAlloc_498_;
goto v_reusejp_491_;
}
v_reusejp_491_:
{
lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_496_; 
lean_inc_ref(v_pkg_492_);
v___x_493_ = lean_array_fset(v_packages_485_, v_wsIdx_454_, v_pkg_492_);
lean_dec(v_wsIdx_454_);
v___x_494_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0___redArg(v_keyName_456_, v_pkg_492_, v_packageMap_486_);
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 5, v___x_494_);
lean_ctor_set(v___x_489_, 4, v___x_493_);
v___x_496_ = v___x_489_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v_lakeEnv_481_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v_lakeConfig_482_);
lean_ctor_set(v_reuseFailAlloc_497_, 2, v_lakeCache_483_);
lean_ctor_set(v_reuseFailAlloc_497_, 3, v_lakeArgs_x3f_484_);
lean_ctor_set(v_reuseFailAlloc_497_, 4, v___x_493_);
lean_ctor_set(v_reuseFailAlloc_497_, 5, v___x_494_);
lean_ctor_set(v_reuseFailAlloc_497_, 6, v_facetConfigs_487_);
v___x_496_ = v_reuseFailAlloc_497_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
return v___x_496_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs(lean_object* v_self_502_, lean_object* v_pkg_503_, lean_object* v_depIdxs_504_, lean_object* v_h__wsIdx_505_, lean_object* v_h__depIdxs_506_){
_start:
{
lean_object* v___x_507_; 
v___x_507_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_self_502_, v_pkg_503_, v_depIdxs_504_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__0(lean_object* v_val_508_, size_t v_sz_509_, size_t v_i_510_, lean_object* v_bs_511_){
_start:
{
uint8_t v___x_512_; 
v___x_512_ = lean_usize_dec_lt(v_i_510_, v_sz_509_);
if (v___x_512_ == 0)
{
return v_bs_511_;
}
else
{
lean_object* v_v_513_; lean_object* v___x_514_; lean_object* v_bs_x27_515_; lean_object* v___x_516_; size_t v___x_517_; size_t v___x_518_; lean_object* v___x_519_; 
v_v_513_ = lean_array_uget(v_bs_511_, v_i_510_);
v___x_514_ = lean_unsigned_to_nat(0u);
v_bs_x27_515_ = lean_array_uset(v_bs_511_, v_i_510_, v___x_514_);
v___x_516_ = lean_array_fget_borrowed(v_val_508_, v_v_513_);
lean_dec(v_v_513_);
v___x_517_ = ((size_t)1ULL);
v___x_518_ = lean_usize_add(v_i_510_, v___x_517_);
lean_inc(v___x_516_);
v___x_519_ = lean_array_uset(v_bs_x27_515_, v_i_510_, v___x_516_);
v_i_510_ = v___x_518_;
v_bs_511_ = v___x_519_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__0___boxed(lean_object* v_val_521_, lean_object* v_sz_522_, lean_object* v_i_523_, lean_object* v_bs_524_){
_start:
{
size_t v_sz_boxed_525_; size_t v_i_boxed_526_; lean_object* v_res_527_; 
v_sz_boxed_525_ = lean_unbox_usize(v_sz_522_);
lean_dec(v_sz_522_);
v_i_boxed_526_ = lean_unbox_usize(v_i_523_);
lean_dec(v_i_523_);
v_res_527_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__0(v_val_521_, v_sz_boxed_525_, v_i_boxed_526_, v_bs_524_);
lean_dec_ref(v_val_521_);
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1___redArg(lean_object* v_x_528_, lean_object* v_x_529_){
_start:
{
lean_object* v_zero_530_; uint8_t v_isZero_531_; 
v_zero_530_ = lean_unsigned_to_nat(0u);
v_isZero_531_ = lean_nat_dec_eq(v_x_528_, v_zero_530_);
if (v_isZero_531_ == 1)
{
lean_dec(v_x_528_);
return v_x_529_;
}
else
{
lean_object* v_one_532_; lean_object* v_n_533_; lean_object* v_pkg_534_; lean_object* v_wsIdx_535_; lean_object* v_baseName_536_; lean_object* v_keyName_537_; lean_object* v_origName_538_; lean_object* v_dir_539_; lean_object* v_relDir_540_; lean_object* v_config_541_; lean_object* v_configFile_542_; lean_object* v_relConfigFile_543_; lean_object* v_relManifestFile_544_; lean_object* v_scope_545_; lean_object* v_remoteUrl_546_; lean_object* v_depConfigs_547_; lean_object* v_depIdxs_548_; lean_object* v_targetDecls_549_; lean_object* v_targetDeclMap_550_; lean_object* v_defaultTargets_551_; lean_object* v_cacheServices_552_; lean_object* v_scripts_553_; lean_object* v_defaultScripts_554_; lean_object* v_postUpdateHooks_555_; lean_object* v_buildArchive_556_; lean_object* v_testDriver_557_; lean_object* v_lintDriver_558_; lean_object* v___x_560_; uint8_t v_isShared_561_; uint8_t v_isSharedCheck_570_; 
v_one_532_ = lean_unsigned_to_nat(1u);
v_n_533_ = lean_nat_sub(v_x_528_, v_one_532_);
lean_dec(v_x_528_);
v_pkg_534_ = lean_array_fget(v_x_529_, v_n_533_);
v_wsIdx_535_ = lean_ctor_get(v_pkg_534_, 0);
v_baseName_536_ = lean_ctor_get(v_pkg_534_, 1);
v_keyName_537_ = lean_ctor_get(v_pkg_534_, 2);
v_origName_538_ = lean_ctor_get(v_pkg_534_, 3);
v_dir_539_ = lean_ctor_get(v_pkg_534_, 4);
v_relDir_540_ = lean_ctor_get(v_pkg_534_, 5);
v_config_541_ = lean_ctor_get(v_pkg_534_, 6);
v_configFile_542_ = lean_ctor_get(v_pkg_534_, 7);
v_relConfigFile_543_ = lean_ctor_get(v_pkg_534_, 8);
v_relManifestFile_544_ = lean_ctor_get(v_pkg_534_, 9);
v_scope_545_ = lean_ctor_get(v_pkg_534_, 10);
v_remoteUrl_546_ = lean_ctor_get(v_pkg_534_, 11);
v_depConfigs_547_ = lean_ctor_get(v_pkg_534_, 12);
v_depIdxs_548_ = lean_ctor_get(v_pkg_534_, 13);
v_targetDecls_549_ = lean_ctor_get(v_pkg_534_, 15);
v_targetDeclMap_550_ = lean_ctor_get(v_pkg_534_, 16);
v_defaultTargets_551_ = lean_ctor_get(v_pkg_534_, 17);
v_cacheServices_552_ = lean_ctor_get(v_pkg_534_, 18);
v_scripts_553_ = lean_ctor_get(v_pkg_534_, 19);
v_defaultScripts_554_ = lean_ctor_get(v_pkg_534_, 20);
v_postUpdateHooks_555_ = lean_ctor_get(v_pkg_534_, 21);
v_buildArchive_556_ = lean_ctor_get(v_pkg_534_, 22);
v_testDriver_557_ = lean_ctor_get(v_pkg_534_, 23);
v_lintDriver_558_ = lean_ctor_get(v_pkg_534_, 24);
v_isSharedCheck_570_ = !lean_is_exclusive(v_pkg_534_);
if (v_isSharedCheck_570_ == 0)
{
lean_object* v_unused_571_; 
v_unused_571_ = lean_ctor_get(v_pkg_534_, 14);
lean_dec(v_unused_571_);
v___x_560_ = v_pkg_534_;
v_isShared_561_ = v_isSharedCheck_570_;
goto v_resetjp_559_;
}
else
{
lean_inc(v_lintDriver_558_);
lean_inc(v_testDriver_557_);
lean_inc(v_buildArchive_556_);
lean_inc(v_postUpdateHooks_555_);
lean_inc(v_defaultScripts_554_);
lean_inc(v_scripts_553_);
lean_inc(v_cacheServices_552_);
lean_inc(v_defaultTargets_551_);
lean_inc(v_targetDeclMap_550_);
lean_inc(v_targetDecls_549_);
lean_inc(v_depIdxs_548_);
lean_inc(v_depConfigs_547_);
lean_inc(v_remoteUrl_546_);
lean_inc(v_scope_545_);
lean_inc(v_relManifestFile_544_);
lean_inc(v_relConfigFile_543_);
lean_inc(v_configFile_542_);
lean_inc(v_config_541_);
lean_inc(v_relDir_540_);
lean_inc(v_dir_539_);
lean_inc(v_origName_538_);
lean_inc(v_keyName_537_);
lean_inc(v_baseName_536_);
lean_inc(v_wsIdx_535_);
lean_dec(v_pkg_534_);
v___x_560_ = lean_box(0);
v_isShared_561_ = v_isSharedCheck_570_;
goto v_resetjp_559_;
}
v_resetjp_559_:
{
size_t v_sz_562_; size_t v___x_563_; lean_object* v_depPkgs_564_; lean_object* v___x_566_; 
v_sz_562_ = lean_array_size(v_depIdxs_548_);
v___x_563_ = ((size_t)0ULL);
lean_inc_ref(v_depIdxs_548_);
v_depPkgs_564_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__0(v_x_529_, v_sz_562_, v___x_563_, v_depIdxs_548_);
if (v_isShared_561_ == 0)
{
lean_ctor_set(v___x_560_, 14, v_depPkgs_564_);
v___x_566_ = v___x_560_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(0, 25, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v_wsIdx_535_);
lean_ctor_set(v_reuseFailAlloc_569_, 1, v_baseName_536_);
lean_ctor_set(v_reuseFailAlloc_569_, 2, v_keyName_537_);
lean_ctor_set(v_reuseFailAlloc_569_, 3, v_origName_538_);
lean_ctor_set(v_reuseFailAlloc_569_, 4, v_dir_539_);
lean_ctor_set(v_reuseFailAlloc_569_, 5, v_relDir_540_);
lean_ctor_set(v_reuseFailAlloc_569_, 6, v_config_541_);
lean_ctor_set(v_reuseFailAlloc_569_, 7, v_configFile_542_);
lean_ctor_set(v_reuseFailAlloc_569_, 8, v_relConfigFile_543_);
lean_ctor_set(v_reuseFailAlloc_569_, 9, v_relManifestFile_544_);
lean_ctor_set(v_reuseFailAlloc_569_, 10, v_scope_545_);
lean_ctor_set(v_reuseFailAlloc_569_, 11, v_remoteUrl_546_);
lean_ctor_set(v_reuseFailAlloc_569_, 12, v_depConfigs_547_);
lean_ctor_set(v_reuseFailAlloc_569_, 13, v_depIdxs_548_);
lean_ctor_set(v_reuseFailAlloc_569_, 14, v_depPkgs_564_);
lean_ctor_set(v_reuseFailAlloc_569_, 15, v_targetDecls_549_);
lean_ctor_set(v_reuseFailAlloc_569_, 16, v_targetDeclMap_550_);
lean_ctor_set(v_reuseFailAlloc_569_, 17, v_defaultTargets_551_);
lean_ctor_set(v_reuseFailAlloc_569_, 18, v_cacheServices_552_);
lean_ctor_set(v_reuseFailAlloc_569_, 19, v_scripts_553_);
lean_ctor_set(v_reuseFailAlloc_569_, 20, v_defaultScripts_554_);
lean_ctor_set(v_reuseFailAlloc_569_, 21, v_postUpdateHooks_555_);
lean_ctor_set(v_reuseFailAlloc_569_, 22, v_buildArchive_556_);
lean_ctor_set(v_reuseFailAlloc_569_, 23, v_testDriver_557_);
lean_ctor_set(v_reuseFailAlloc_569_, 24, v_lintDriver_558_);
v___x_566_ = v_reuseFailAlloc_569_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
lean_object* v_pkgs_x27_567_; 
v_pkgs_x27_567_ = lean_array_fset(v_x_529_, v_n_533_, v___x_566_);
v_x_528_ = v_n_533_;
v_x_529_ = v_pkgs_x27_567_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1(lean_object* v___x_572_, lean_object* v_x_573_, lean_object* v_x_574_){
_start:
{
lean_object* v_zero_575_; uint8_t v_isZero_576_; 
v_zero_575_ = lean_unsigned_to_nat(0u);
v_isZero_576_ = lean_nat_dec_eq(v_x_573_, v_zero_575_);
if (v_isZero_576_ == 1)
{
return v_x_574_;
}
else
{
lean_object* v_one_577_; lean_object* v_n_578_; lean_object* v_pkg_579_; lean_object* v_wsIdx_580_; lean_object* v_baseName_581_; lean_object* v_keyName_582_; lean_object* v_origName_583_; lean_object* v_dir_584_; lean_object* v_relDir_585_; lean_object* v_config_586_; lean_object* v_configFile_587_; lean_object* v_relConfigFile_588_; lean_object* v_relManifestFile_589_; lean_object* v_scope_590_; lean_object* v_remoteUrl_591_; lean_object* v_depConfigs_592_; lean_object* v_depIdxs_593_; lean_object* v_targetDecls_594_; lean_object* v_targetDeclMap_595_; lean_object* v_defaultTargets_596_; lean_object* v_cacheServices_597_; lean_object* v_scripts_598_; lean_object* v_defaultScripts_599_; lean_object* v_postUpdateHooks_600_; lean_object* v_buildArchive_601_; lean_object* v_testDriver_602_; lean_object* v_lintDriver_603_; lean_object* v___x_605_; uint8_t v_isShared_606_; uint8_t v_isSharedCheck_615_; 
v_one_577_ = lean_unsigned_to_nat(1u);
v_n_578_ = lean_nat_sub(v_x_573_, v_one_577_);
v_pkg_579_ = lean_array_fget(v_x_574_, v_n_578_);
v_wsIdx_580_ = lean_ctor_get(v_pkg_579_, 0);
v_baseName_581_ = lean_ctor_get(v_pkg_579_, 1);
v_keyName_582_ = lean_ctor_get(v_pkg_579_, 2);
v_origName_583_ = lean_ctor_get(v_pkg_579_, 3);
v_dir_584_ = lean_ctor_get(v_pkg_579_, 4);
v_relDir_585_ = lean_ctor_get(v_pkg_579_, 5);
v_config_586_ = lean_ctor_get(v_pkg_579_, 6);
v_configFile_587_ = lean_ctor_get(v_pkg_579_, 7);
v_relConfigFile_588_ = lean_ctor_get(v_pkg_579_, 8);
v_relManifestFile_589_ = lean_ctor_get(v_pkg_579_, 9);
v_scope_590_ = lean_ctor_get(v_pkg_579_, 10);
v_remoteUrl_591_ = lean_ctor_get(v_pkg_579_, 11);
v_depConfigs_592_ = lean_ctor_get(v_pkg_579_, 12);
v_depIdxs_593_ = lean_ctor_get(v_pkg_579_, 13);
v_targetDecls_594_ = lean_ctor_get(v_pkg_579_, 15);
v_targetDeclMap_595_ = lean_ctor_get(v_pkg_579_, 16);
v_defaultTargets_596_ = lean_ctor_get(v_pkg_579_, 17);
v_cacheServices_597_ = lean_ctor_get(v_pkg_579_, 18);
v_scripts_598_ = lean_ctor_get(v_pkg_579_, 19);
v_defaultScripts_599_ = lean_ctor_get(v_pkg_579_, 20);
v_postUpdateHooks_600_ = lean_ctor_get(v_pkg_579_, 21);
v_buildArchive_601_ = lean_ctor_get(v_pkg_579_, 22);
v_testDriver_602_ = lean_ctor_get(v_pkg_579_, 23);
v_lintDriver_603_ = lean_ctor_get(v_pkg_579_, 24);
v_isSharedCheck_615_ = !lean_is_exclusive(v_pkg_579_);
if (v_isSharedCheck_615_ == 0)
{
lean_object* v_unused_616_; 
v_unused_616_ = lean_ctor_get(v_pkg_579_, 14);
lean_dec(v_unused_616_);
v___x_605_ = v_pkg_579_;
v_isShared_606_ = v_isSharedCheck_615_;
goto v_resetjp_604_;
}
else
{
lean_inc(v_lintDriver_603_);
lean_inc(v_testDriver_602_);
lean_inc(v_buildArchive_601_);
lean_inc(v_postUpdateHooks_600_);
lean_inc(v_defaultScripts_599_);
lean_inc(v_scripts_598_);
lean_inc(v_cacheServices_597_);
lean_inc(v_defaultTargets_596_);
lean_inc(v_targetDeclMap_595_);
lean_inc(v_targetDecls_594_);
lean_inc(v_depIdxs_593_);
lean_inc(v_depConfigs_592_);
lean_inc(v_remoteUrl_591_);
lean_inc(v_scope_590_);
lean_inc(v_relManifestFile_589_);
lean_inc(v_relConfigFile_588_);
lean_inc(v_configFile_587_);
lean_inc(v_config_586_);
lean_inc(v_relDir_585_);
lean_inc(v_dir_584_);
lean_inc(v_origName_583_);
lean_inc(v_keyName_582_);
lean_inc(v_baseName_581_);
lean_inc(v_wsIdx_580_);
lean_dec(v_pkg_579_);
v___x_605_ = lean_box(0);
v_isShared_606_ = v_isSharedCheck_615_;
goto v_resetjp_604_;
}
v_resetjp_604_:
{
size_t v_sz_607_; size_t v___x_608_; lean_object* v_depPkgs_609_; lean_object* v___x_611_; 
v_sz_607_ = lean_array_size(v_depIdxs_593_);
v___x_608_ = ((size_t)0ULL);
lean_inc_ref(v_depIdxs_593_);
v_depPkgs_609_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__0(v_x_574_, v_sz_607_, v___x_608_, v_depIdxs_593_);
if (v_isShared_606_ == 0)
{
lean_ctor_set(v___x_605_, 14, v_depPkgs_609_);
v___x_611_ = v___x_605_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(0, 25, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v_wsIdx_580_);
lean_ctor_set(v_reuseFailAlloc_614_, 1, v_baseName_581_);
lean_ctor_set(v_reuseFailAlloc_614_, 2, v_keyName_582_);
lean_ctor_set(v_reuseFailAlloc_614_, 3, v_origName_583_);
lean_ctor_set(v_reuseFailAlloc_614_, 4, v_dir_584_);
lean_ctor_set(v_reuseFailAlloc_614_, 5, v_relDir_585_);
lean_ctor_set(v_reuseFailAlloc_614_, 6, v_config_586_);
lean_ctor_set(v_reuseFailAlloc_614_, 7, v_configFile_587_);
lean_ctor_set(v_reuseFailAlloc_614_, 8, v_relConfigFile_588_);
lean_ctor_set(v_reuseFailAlloc_614_, 9, v_relManifestFile_589_);
lean_ctor_set(v_reuseFailAlloc_614_, 10, v_scope_590_);
lean_ctor_set(v_reuseFailAlloc_614_, 11, v_remoteUrl_591_);
lean_ctor_set(v_reuseFailAlloc_614_, 12, v_depConfigs_592_);
lean_ctor_set(v_reuseFailAlloc_614_, 13, v_depIdxs_593_);
lean_ctor_set(v_reuseFailAlloc_614_, 14, v_depPkgs_609_);
lean_ctor_set(v_reuseFailAlloc_614_, 15, v_targetDecls_594_);
lean_ctor_set(v_reuseFailAlloc_614_, 16, v_targetDeclMap_595_);
lean_ctor_set(v_reuseFailAlloc_614_, 17, v_defaultTargets_596_);
lean_ctor_set(v_reuseFailAlloc_614_, 18, v_cacheServices_597_);
lean_ctor_set(v_reuseFailAlloc_614_, 19, v_scripts_598_);
lean_ctor_set(v_reuseFailAlloc_614_, 20, v_defaultScripts_599_);
lean_ctor_set(v_reuseFailAlloc_614_, 21, v_postUpdateHooks_600_);
lean_ctor_set(v_reuseFailAlloc_614_, 22, v_buildArchive_601_);
lean_ctor_set(v_reuseFailAlloc_614_, 23, v_testDriver_602_);
lean_ctor_set(v_reuseFailAlloc_614_, 24, v_lintDriver_603_);
v___x_611_ = v_reuseFailAlloc_614_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
lean_object* v_pkgs_x27_612_; lean_object* v___x_613_; 
v_pkgs_x27_612_ = lean_array_fset(v_x_574_, v_n_578_, v___x_611_);
v___x_613_ = l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1___redArg(v_n_578_, v_pkgs_x27_612_);
return v___x_613_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1___boxed(lean_object* v___x_617_, lean_object* v_x_618_, lean_object* v_x_619_){
_start:
{
lean_object* v_res_620_; 
v_res_620_ = l_Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1(v___x_617_, v_x_618_, v_x_619_);
lean_dec(v_x_618_);
lean_dec(v___x_617_);
return v_res_620_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__2(lean_object* v_as_621_, size_t v_i_622_, size_t v_stop_623_, lean_object* v_b_624_){
_start:
{
uint8_t v___x_625_; 
v___x_625_ = lean_usize_dec_eq(v_i_622_, v_stop_623_);
if (v___x_625_ == 0)
{
lean_object* v___x_626_; lean_object* v_keyName_627_; lean_object* v___x_628_; size_t v___x_629_; size_t v___x_630_; 
v___x_626_ = lean_array_uget_borrowed(v_as_621_, v_i_622_);
v_keyName_627_ = lean_ctor_get(v___x_626_, 2);
lean_inc(v___x_626_);
lean_inc(v_keyName_627_);
v___x_628_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27_spec__0___redArg(v_keyName_627_, v___x_626_, v_b_624_);
v___x_629_ = ((size_t)1ULL);
v___x_630_ = lean_usize_add(v_i_622_, v___x_629_);
v_i_622_ = v___x_630_;
v_b_624_ = v___x_628_;
goto _start;
}
else
{
return v_b_624_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__2___boxed(lean_object* v_as_632_, lean_object* v_i_633_, lean_object* v_stop_634_, lean_object* v_b_635_){
_start:
{
size_t v_i_boxed_636_; size_t v_stop_boxed_637_; lean_object* v_res_638_; 
v_i_boxed_636_ = lean_unbox_usize(v_i_633_);
lean_dec(v_i_633_);
v_stop_boxed_637_ = lean_unbox_usize(v_stop_634_);
lean_dec(v_stop_634_);
v_res_638_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__2(v_as_632_, v_i_boxed_636_, v_stop_boxed_637_, v_b_635_);
lean_dec_ref(v_as_632_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(lean_object* v_self_639_){
_start:
{
lean_object* v_lakeEnv_640_; lean_object* v_lakeConfig_641_; lean_object* v_lakeCache_642_; lean_object* v_lakeArgs_x3f_643_; lean_object* v_packages_644_; lean_object* v_facetConfigs_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_664_; 
v_lakeEnv_640_ = lean_ctor_get(v_self_639_, 0);
v_lakeConfig_641_ = lean_ctor_get(v_self_639_, 1);
v_lakeCache_642_ = lean_ctor_get(v_self_639_, 2);
v_lakeArgs_x3f_643_ = lean_ctor_get(v_self_639_, 3);
v_packages_644_ = lean_ctor_get(v_self_639_, 4);
v_facetConfigs_645_ = lean_ctor_get(v_self_639_, 6);
v_isSharedCheck_664_ = !lean_is_exclusive(v_self_639_);
if (v_isSharedCheck_664_ == 0)
{
lean_object* v_unused_665_; 
v_unused_665_ = lean_ctor_get(v_self_639_, 5);
lean_dec(v_unused_665_);
v___x_647_ = v_self_639_;
v_isShared_648_ = v_isSharedCheck_664_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_facetConfigs_645_);
lean_inc(v_packages_644_);
lean_inc(v_lakeArgs_x3f_643_);
lean_inc(v_lakeCache_642_);
lean_inc(v_lakeConfig_641_);
lean_inc(v_lakeEnv_640_);
lean_dec(v_self_639_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_664_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
lean_object* v___x_649_; lean_object* v_val_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; uint8_t v___x_654_; 
v___x_649_ = lean_array_get_size(v_packages_644_);
v_val_650_ = l_Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1(v___x_649_, v___x_649_, v_packages_644_);
v___x_651_ = lean_box(1);
v___x_652_ = lean_unsigned_to_nat(0u);
v___x_653_ = lean_array_get_size(v_val_650_);
v___x_654_ = lean_nat_dec_lt(v___x_652_, v___x_653_);
if (v___x_654_ == 0)
{
lean_object* v___x_656_; 
if (v_isShared_648_ == 0)
{
lean_ctor_set(v___x_647_, 5, v___x_651_);
lean_ctor_set(v___x_647_, 4, v_val_650_);
v___x_656_ = v___x_647_;
goto v_reusejp_655_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v_lakeEnv_640_);
lean_ctor_set(v_reuseFailAlloc_657_, 1, v_lakeConfig_641_);
lean_ctor_set(v_reuseFailAlloc_657_, 2, v_lakeCache_642_);
lean_ctor_set(v_reuseFailAlloc_657_, 3, v_lakeArgs_x3f_643_);
lean_ctor_set(v_reuseFailAlloc_657_, 4, v_val_650_);
lean_ctor_set(v_reuseFailAlloc_657_, 5, v___x_651_);
lean_ctor_set(v_reuseFailAlloc_657_, 6, v_facetConfigs_645_);
v___x_656_ = v_reuseFailAlloc_657_;
goto v_reusejp_655_;
}
v_reusejp_655_:
{
return v___x_656_;
}
}
else
{
size_t v___x_658_; size_t v___x_659_; lean_object* v___x_660_; lean_object* v___x_662_; 
v___x_658_ = ((size_t)0ULL);
v___x_659_ = lean_usize_of_nat(v___x_653_);
v___x_660_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__2(v_val_650_, v___x_658_, v___x_659_, v___x_651_);
if (v_isShared_648_ == 0)
{
lean_ctor_set(v___x_647_, 5, v___x_660_);
lean_ctor_set(v___x_647_, 4, v_val_650_);
v___x_662_ = v___x_647_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v_lakeEnv_640_);
lean_ctor_set(v_reuseFailAlloc_663_, 1, v_lakeConfig_641_);
lean_ctor_set(v_reuseFailAlloc_663_, 2, v_lakeCache_642_);
lean_ctor_set(v_reuseFailAlloc_663_, 3, v_lakeArgs_x3f_643_);
lean_ctor_set(v_reuseFailAlloc_663_, 4, v_val_650_);
lean_ctor_set(v_reuseFailAlloc_663_, 5, v___x_660_);
lean_ctor_set(v_reuseFailAlloc_663_, 6, v_facetConfigs_645_);
v___x_662_ = v_reuseFailAlloc_663_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
return v___x_662_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1(lean_object* v___x_666_, lean_object* v_x_667_, lean_object* v_x_668_){
_start:
{
lean_object* v___x_669_; 
v___x_669_ = l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1___redArg(v_x_667_, v_x_668_);
return v___x_669_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1___boxed(lean_object* v___x_670_, lean_object* v_x_671_, lean_object* v_x_672_){
_start:
{
lean_object* v_res_673_; 
v_res_673_ = l_Nat_foldRev___at___00Nat_foldRev___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs_spec__1_spec__1(v___x_670_, v_x_671_, v_x_672_);
lean_dec(v___x_670_);
return v_res_673_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_init(lean_object* v_ws_674_, lean_object* v_size_675_){
_start:
{
lean_object* v___x_676_; lean_object* v___x_677_; 
v___x_676_ = lean_mk_empty_array_with_capacity(v_size_675_);
v___x_677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_677_, 0, v_ws_674_);
lean_ctor_set(v___x_677_, 1, v___x_676_);
return v___x_677_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_init___boxed(lean_object* v_ws_678_, lean_object* v_size_679_){
_start:
{
lean_object* v_res_680_; 
v_res_680_ = l___private_Lake_Load_Resolve_0__Lake_ResolveState_init(v_ws_678_, v_size_679_);
lean_dec(v_size_679_);
return v_res_680_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_reuseDep___redArg(lean_object* v_s_681_, lean_object* v_wsIdx_682_){
_start:
{
lean_object* v_ws_683_; lean_object* v_depIdxs_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_692_; 
v_ws_683_ = lean_ctor_get(v_s_681_, 0);
v_depIdxs_684_ = lean_ctor_get(v_s_681_, 1);
v_isSharedCheck_692_ = !lean_is_exclusive(v_s_681_);
if (v_isSharedCheck_692_ == 0)
{
v___x_686_ = v_s_681_;
v_isShared_687_ = v_isSharedCheck_692_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_depIdxs_684_);
lean_inc(v_ws_683_);
lean_dec(v_s_681_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_692_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v___x_688_; lean_object* v___x_690_; 
v___x_688_ = lean_array_push(v_depIdxs_684_, v_wsIdx_682_);
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 1, v___x_688_);
v___x_690_ = v___x_686_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v_ws_683_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v___x_688_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_reuseDep(lean_object* v_n_693_, lean_object* v_s_694_, lean_object* v_wsIdx_695_){
_start:
{
lean_object* v_ws_696_; lean_object* v_depIdxs_697_; lean_object* v___x_699_; uint8_t v_isShared_700_; uint8_t v_isSharedCheck_705_; 
v_ws_696_ = lean_ctor_get(v_s_694_, 0);
v_depIdxs_697_ = lean_ctor_get(v_s_694_, 1);
v_isSharedCheck_705_ = !lean_is_exclusive(v_s_694_);
if (v_isSharedCheck_705_ == 0)
{
v___x_699_ = v_s_694_;
v_isShared_700_ = v_isSharedCheck_705_;
goto v_resetjp_698_;
}
else
{
lean_inc(v_depIdxs_697_);
lean_inc(v_ws_696_);
lean_dec(v_s_694_);
v___x_699_ = lean_box(0);
v_isShared_700_ = v_isSharedCheck_705_;
goto v_resetjp_698_;
}
v_resetjp_698_:
{
lean_object* v___x_701_; lean_object* v___x_703_; 
v___x_701_ = lean_array_push(v_depIdxs_697_, v_wsIdx_695_);
if (v_isShared_700_ == 0)
{
lean_ctor_set(v___x_699_, 1, v___x_701_);
v___x_703_ = v___x_699_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v_ws_696_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v___x_701_);
v___x_703_ = v_reuseFailAlloc_704_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
return v___x_703_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_reuseDep___boxed(lean_object* v_n_706_, lean_object* v_s_707_, lean_object* v_wsIdx_708_){
_start:
{
lean_object* v_res_709_; 
v_res_709_ = l___private_Lake_Load_Resolve_0__Lake_ResolveState_reuseDep(v_n_706_, v_s_707_, v_wsIdx_708_);
lean_dec(v_n_706_);
return v_res_709_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep___redArg(lean_object* v_s_710_, lean_object* v_dep_711_, lean_object* v_lakeOpts_712_, lean_object* v_leanOpts_713_, uint8_t v_reconfigure_714_, lean_object* v_a_715_){
_start:
{
lean_object* v_ws_717_; lean_object* v_depIdxs_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_747_; 
v_ws_717_ = lean_ctor_get(v_s_710_, 0);
v_depIdxs_718_ = lean_ctor_get(v_s_710_, 1);
v_isSharedCheck_747_ = !lean_is_exclusive(v_s_710_);
if (v_isSharedCheck_747_ == 0)
{
v___x_720_ = v_s_710_;
v_isShared_721_ = v_isSharedCheck_747_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_depIdxs_718_);
lean_inc(v_ws_717_);
lean_dec(v_s_710_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_747_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
lean_object* v_packages_722_; lean_object* v_wsIdx_723_; lean_object* v___x_724_; 
v_packages_722_ = lean_ctor_get(v_ws_717_, 4);
v_wsIdx_723_ = lean_array_get_size(v_packages_722_);
v___x_724_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_717_, v_dep_711_, v_lakeOpts_712_, v_leanOpts_713_, v_reconfigure_714_, v_a_715_);
if (lean_ptr_tag(v___x_724_) == 0)
{
lean_object* v_a_725_; lean_object* v_a_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_737_; 
v_a_725_ = lean_ctor_get(v___x_724_, 0);
v_a_726_ = lean_ctor_get(v___x_724_, 1);
v_isSharedCheck_737_ = !lean_is_exclusive(v___x_724_);
if (v_isSharedCheck_737_ == 0)
{
v___x_728_ = v___x_724_;
v_isShared_729_ = v_isSharedCheck_737_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_a_726_);
lean_inc(v_a_725_);
lean_dec(v___x_724_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_737_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_730_; lean_object* v___x_732_; 
v___x_730_ = lean_array_push(v_depIdxs_718_, v_wsIdx_723_);
if (v_isShared_721_ == 0)
{
lean_ctor_set(v___x_720_, 1, v___x_730_);
lean_ctor_set(v___x_720_, 0, v_a_725_);
v___x_732_ = v___x_720_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v_a_725_);
lean_ctor_set(v_reuseFailAlloc_736_, 1, v___x_730_);
v___x_732_ = v_reuseFailAlloc_736_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
lean_object* v___x_734_; 
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 0, v___x_732_);
v___x_734_ = v___x_728_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v___x_732_);
lean_ctor_set(v_reuseFailAlloc_735_, 1, v_a_726_);
v___x_734_ = v_reuseFailAlloc_735_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
return v___x_734_;
}
}
}
}
else
{
lean_object* v_a_738_; lean_object* v_a_739_; lean_object* v___x_741_; uint8_t v_isShared_742_; uint8_t v_isSharedCheck_746_; 
lean_del_object(v___x_720_);
lean_dec_ref(v_depIdxs_718_);
v_a_738_ = lean_ctor_get(v___x_724_, 0);
v_a_739_ = lean_ctor_get(v___x_724_, 1);
v_isSharedCheck_746_ = !lean_is_exclusive(v___x_724_);
if (v_isSharedCheck_746_ == 0)
{
v___x_741_ = v___x_724_;
v_isShared_742_ = v_isSharedCheck_746_;
goto v_resetjp_740_;
}
else
{
lean_inc(v_a_739_);
lean_inc(v_a_738_);
lean_dec(v___x_724_);
v___x_741_ = lean_box(0);
v_isShared_742_ = v_isSharedCheck_746_;
goto v_resetjp_740_;
}
v_resetjp_740_:
{
lean_object* v___x_744_; 
if (v_isShared_742_ == 0)
{
v___x_744_ = v___x_741_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v_a_738_);
lean_ctor_set(v_reuseFailAlloc_745_, 1, v_a_739_);
v___x_744_ = v_reuseFailAlloc_745_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
return v___x_744_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep___redArg___boxed(lean_object* v_s_748_, lean_object* v_dep_749_, lean_object* v_lakeOpts_750_, lean_object* v_leanOpts_751_, lean_object* v_reconfigure_752_, lean_object* v_a_753_, lean_object* v_a_754_){
_start:
{
uint8_t v_reconfigure_boxed_755_; lean_object* v_res_756_; 
v_reconfigure_boxed_755_ = lean_unbox(v_reconfigure_752_);
v_res_756_ = l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep___redArg(v_s_748_, v_dep_749_, v_lakeOpts_750_, v_leanOpts_751_, v_reconfigure_boxed_755_, v_a_753_);
return v_res_756_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep(lean_object* v_n_757_, lean_object* v_s_758_, lean_object* v_dep_759_, lean_object* v_lakeOpts_760_, lean_object* v_leanOpts_761_, uint8_t v_reconfigure_762_, lean_object* v_a_763_){
_start:
{
lean_object* v_ws_765_; lean_object* v_depIdxs_766_; lean_object* v___x_768_; uint8_t v_isShared_769_; uint8_t v_isSharedCheck_795_; 
v_ws_765_ = lean_ctor_get(v_s_758_, 0);
v_depIdxs_766_ = lean_ctor_get(v_s_758_, 1);
v_isSharedCheck_795_ = !lean_is_exclusive(v_s_758_);
if (v_isSharedCheck_795_ == 0)
{
v___x_768_ = v_s_758_;
v_isShared_769_ = v_isSharedCheck_795_;
goto v_resetjp_767_;
}
else
{
lean_inc(v_depIdxs_766_);
lean_inc(v_ws_765_);
lean_dec(v_s_758_);
v___x_768_ = lean_box(0);
v_isShared_769_ = v_isSharedCheck_795_;
goto v_resetjp_767_;
}
v_resetjp_767_:
{
lean_object* v_packages_770_; lean_object* v_wsIdx_771_; lean_object* v___x_772_; 
v_packages_770_ = lean_ctor_get(v_ws_765_, 4);
v_wsIdx_771_ = lean_array_get_size(v_packages_770_);
v___x_772_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_765_, v_dep_759_, v_lakeOpts_760_, v_leanOpts_761_, v_reconfigure_762_, v_a_763_);
if (lean_ptr_tag(v___x_772_) == 0)
{
lean_object* v_a_773_; lean_object* v_a_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_785_; 
v_a_773_ = lean_ctor_get(v___x_772_, 0);
v_a_774_ = lean_ctor_get(v___x_772_, 1);
v_isSharedCheck_785_ = !lean_is_exclusive(v___x_772_);
if (v_isSharedCheck_785_ == 0)
{
v___x_776_ = v___x_772_;
v_isShared_777_ = v_isSharedCheck_785_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_a_774_);
lean_inc(v_a_773_);
lean_dec(v___x_772_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_785_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___x_778_; lean_object* v___x_780_; 
v___x_778_ = lean_array_push(v_depIdxs_766_, v_wsIdx_771_);
if (v_isShared_769_ == 0)
{
lean_ctor_set(v___x_768_, 1, v___x_778_);
lean_ctor_set(v___x_768_, 0, v_a_773_);
v___x_780_ = v___x_768_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v_a_773_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v___x_778_);
v___x_780_ = v_reuseFailAlloc_784_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
lean_object* v___x_782_; 
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 0, v___x_780_);
v___x_782_ = v___x_776_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v___x_780_);
lean_ctor_set(v_reuseFailAlloc_783_, 1, v_a_774_);
v___x_782_ = v_reuseFailAlloc_783_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
return v___x_782_;
}
}
}
}
else
{
lean_object* v_a_786_; lean_object* v_a_787_; lean_object* v___x_789_; uint8_t v_isShared_790_; uint8_t v_isSharedCheck_794_; 
lean_del_object(v___x_768_);
lean_dec_ref(v_depIdxs_766_);
v_a_786_ = lean_ctor_get(v___x_772_, 0);
v_a_787_ = lean_ctor_get(v___x_772_, 1);
v_isSharedCheck_794_ = !lean_is_exclusive(v___x_772_);
if (v_isSharedCheck_794_ == 0)
{
v___x_789_ = v___x_772_;
v_isShared_790_ = v_isSharedCheck_794_;
goto v_resetjp_788_;
}
else
{
lean_inc(v_a_787_);
lean_inc(v_a_786_);
lean_dec(v___x_772_);
v___x_789_ = lean_box(0);
v_isShared_790_ = v_isSharedCheck_794_;
goto v_resetjp_788_;
}
v_resetjp_788_:
{
lean_object* v___x_792_; 
if (v_isShared_790_ == 0)
{
v___x_792_ = v___x_789_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_a_786_);
lean_ctor_set(v_reuseFailAlloc_793_, 1, v_a_787_);
v___x_792_ = v_reuseFailAlloc_793_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
return v___x_792_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep___boxed(lean_object* v_n_796_, lean_object* v_s_797_, lean_object* v_dep_798_, lean_object* v_lakeOpts_799_, lean_object* v_leanOpts_800_, lean_object* v_reconfigure_801_, lean_object* v_a_802_, lean_object* v_a_803_){
_start:
{
uint8_t v_reconfigure_boxed_804_; lean_object* v_res_805_; 
v_reconfigure_boxed_804_ = lean_unbox(v_reconfigure_801_);
v_res_805_ = l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep(v_n_796_, v_s_797_, v_dep_798_, v_lakeOpts_799_, v_leanOpts_800_, v_reconfigure_boxed_804_, v_a_802_);
lean_dec(v_n_796_);
return v_res_805_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_guardBySizeImpl___redArg(lean_object* v_inst_806_){
_start:
{
lean_object* v___x_807_; 
v___x_807_ = lean_apply_2(v_inst_806_, lean_box(0), lean_box(0));
return v___x_807_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_guardBySizeImpl(lean_object* v_m_808_, lean_object* v_00_u03b1_809_, lean_object* v_inst_810_, lean_object* v_inst_811_, lean_object* v_as_812_){
_start:
{
lean_object* v___x_813_; 
v___x_813_ = lean_apply_2(v_inst_810_, lean_box(0), lean_box(0));
return v___x_813_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_guardBySizeImpl___boxed(lean_object* v_m_814_, lean_object* v_00_u03b1_815_, lean_object* v_inst_816_, lean_object* v_inst_817_, lean_object* v_as_818_){
_start:
{
lean_object* v_res_819_; 
v_res_819_ = l___private_Lake_Load_Resolve_0__Lake_guardBySizeImpl(v_m_814_, v_00_u03b1_815_, v_inst_816_, v_inst_817_, v_as_818_);
lean_dec_ref(v_as_818_);
lean_dec(v_inst_817_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__4(lean_object* v_resolve_820_, lean_object* v_pkg_821_, lean_object* v_dep_822_, lean_object* v_ws_823_, lean_object* v_toBind_824_, lean_object* v___f_825_, lean_object* v_____r_826_){
_start:
{
lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_827_ = lean_apply_3(v_resolve_820_, v_pkg_821_, v_dep_822_, v_ws_823_);
v___x_828_ = lean_apply_4(v_toBind_824_, lean_box(0), lean_box(0), v___x_827_, v___f_825_);
return v___x_828_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__3(lean_object* v_start_829_, lean_object* v_s_830_, lean_object* v_opts_831_, lean_object* v_leanOpts_832_, uint8_t v_reconfigure_833_, lean_object* v_inst_834_, lean_object* v_matDep_835_){
_start:
{
lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; 
v___x_836_ = lean_box(v_reconfigure_833_);
v___x_837_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_ResolveState_newDep___boxed), 8, 6);
lean_closure_set(v___x_837_, 0, v_start_829_);
lean_closure_set(v___x_837_, 1, v_s_830_);
lean_closure_set(v___x_837_, 2, v_matDep_835_);
lean_closure_set(v___x_837_, 3, v_opts_831_);
lean_closure_set(v___x_837_, 4, v_leanOpts_832_);
lean_closure_set(v___x_837_, 5, v___x_836_);
v___x_838_ = lean_apply_2(v_inst_834_, lean_box(0), v___x_837_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__3___boxed(lean_object* v_start_839_, lean_object* v_s_840_, lean_object* v_opts_841_, lean_object* v_leanOpts_842_, lean_object* v_reconfigure_843_, lean_object* v_inst_844_, lean_object* v_matDep_845_){
_start:
{
uint8_t v_reconfigure_boxed_846_; lean_object* v_res_847_; 
v_reconfigure_boxed_846_ = lean_unbox(v_reconfigure_843_);
v_res_847_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__3(v_start_839_, v_s_840_, v_opts_841_, v_leanOpts_842_, v_reconfigure_boxed_846_, v_inst_844_, v_matDep_845_);
return v_res_847_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__2(lean_object* v_dep_848_, lean_object* v_x_849_){
_start:
{
lean_object* v_baseName_850_; lean_object* v_name_851_; uint8_t v___x_852_; 
v_baseName_850_ = lean_ctor_get(v_x_849_, 1);
v_name_851_ = lean_ctor_get(v_dep_848_, 0);
v___x_852_ = lean_name_eq(v_baseName_850_, v_name_851_);
return v___x_852_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__2___boxed(lean_object* v_dep_853_, lean_object* v_x_854_){
_start:
{
uint8_t v_res_855_; lean_object* v_r_856_; 
v_res_855_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__2(v_dep_853_, v_x_854_);
lean_dec_ref(v_x_854_);
lean_dec_ref(v_dep_853_);
v_r_856_ = lean_box(v_res_855_);
return v_r_856_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__5(lean_object* v___f_857_, lean_object* v_____r_858_){
_start:
{
lean_object* v___x_859_; 
v___x_859_ = lean_apply_1(v___f_857_, v_____r_858_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6(lean_object* v_toPure_861_, lean_object* v_start_862_, lean_object* v_leanOpts_863_, uint8_t v_reconfigure_864_, lean_object* v_inst_865_, lean_object* v_resolve_866_, lean_object* v_pkg_867_, lean_object* v_toBind_868_, lean_object* v_baseName_869_, lean_object* v_inst_870_, lean_object* v_dep_871_, lean_object* v_s_872_){
_start:
{
lean_object* v_ws_873_; lean_object* v_depIdxs_874_; lean_object* v_packages_875_; lean_object* v___f_876_; lean_object* v___x_877_; lean_object* v___x_878_; 
v_ws_873_ = lean_ctor_get(v_s_872_, 0);
lean_inc_ref(v_ws_873_);
v_depIdxs_874_ = lean_ctor_get(v_s_872_, 1);
v_packages_875_ = lean_ctor_get(v_ws_873_, 4);
lean_inc_ref(v_dep_871_);
v___f_876_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__2___boxed), 2, 1);
lean_closure_set(v___f_876_, 0, v_dep_871_);
v___x_877_ = lean_unsigned_to_nat(0u);
v___x_878_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_876_, v_packages_875_, v___x_877_);
if (lean_obj_tag(v___x_878_) == 1)
{
lean_object* v___x_880_; uint8_t v_isShared_881_; uint8_t v_isSharedCheck_888_; 
lean_inc_ref(v_depIdxs_874_);
lean_dec_ref(v_dep_871_);
lean_dec(v_inst_870_);
lean_dec(v_baseName_869_);
lean_dec(v_toBind_868_);
lean_dec_ref(v_pkg_867_);
lean_dec(v_resolve_866_);
lean_dec(v_inst_865_);
lean_dec_ref(v_leanOpts_863_);
lean_dec(v_start_862_);
v_isSharedCheck_888_ = !lean_is_exclusive(v_s_872_);
if (v_isSharedCheck_888_ == 0)
{
lean_object* v_unused_889_; lean_object* v_unused_890_; 
v_unused_889_ = lean_ctor_get(v_s_872_, 1);
lean_dec(v_unused_889_);
v_unused_890_ = lean_ctor_get(v_s_872_, 0);
lean_dec(v_unused_890_);
v___x_880_ = v_s_872_;
v_isShared_881_ = v_isSharedCheck_888_;
goto v_resetjp_879_;
}
else
{
lean_dec(v_s_872_);
v___x_880_ = lean_box(0);
v_isShared_881_ = v_isSharedCheck_888_;
goto v_resetjp_879_;
}
v_resetjp_879_:
{
lean_object* v_val_882_; lean_object* v___x_883_; lean_object* v___x_885_; 
v_val_882_ = lean_ctor_get(v___x_878_, 0);
lean_inc(v_val_882_);
lean_dec_ref_known(v___x_878_, 1);
v___x_883_ = lean_array_push(v_depIdxs_874_, v_val_882_);
if (v_isShared_881_ == 0)
{
lean_ctor_set(v___x_880_, 1, v___x_883_);
v___x_885_ = v___x_880_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_ws_873_);
lean_ctor_set(v_reuseFailAlloc_887_, 1, v___x_883_);
v___x_885_ = v_reuseFailAlloc_887_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
lean_object* v___x_886_; 
v___x_886_ = lean_apply_2(v_toPure_861_, lean_box(0), v___x_885_);
return v___x_886_;
}
}
}
else
{
lean_object* v_name_891_; lean_object* v_opts_892_; lean_object* v___x_893_; lean_object* v___f_894_; lean_object* v___f_895_; uint8_t v___x_896_; 
lean_dec(v___x_878_);
lean_dec(v_toPure_861_);
v_name_891_ = lean_ctor_get(v_dep_871_, 0);
v_opts_892_ = lean_ctor_get(v_dep_871_, 4);
v___x_893_ = lean_box(v_reconfigure_864_);
lean_inc(v_opts_892_);
v___f_894_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__3___boxed), 7, 6);
lean_closure_set(v___f_894_, 0, v_start_862_);
lean_closure_set(v___f_894_, 1, v_s_872_);
lean_closure_set(v___f_894_, 2, v_opts_892_);
lean_closure_set(v___f_894_, 3, v_leanOpts_863_);
lean_closure_set(v___f_894_, 4, v___x_893_);
lean_closure_set(v___f_894_, 5, v_inst_865_);
lean_inc_ref(v___f_894_);
lean_inc(v_toBind_868_);
lean_inc_ref(v_ws_873_);
lean_inc_ref(v_dep_871_);
lean_inc_ref(v_pkg_867_);
lean_inc(v_resolve_866_);
v___f_895_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__4), 7, 6);
lean_closure_set(v___f_895_, 0, v_resolve_866_);
lean_closure_set(v___f_895_, 1, v_pkg_867_);
lean_closure_set(v___f_895_, 2, v_dep_871_);
lean_closure_set(v___f_895_, 3, v_ws_873_);
lean_closure_set(v___f_895_, 4, v_toBind_868_);
lean_closure_set(v___f_895_, 5, v___f_894_);
v___x_896_ = lean_name_eq(v_baseName_869_, v_name_891_);
if (v___x_896_ == 0)
{
lean_object* v___x_897_; lean_object* v___x_898_; 
lean_dec_ref(v___f_895_);
lean_dec(v_inst_870_);
lean_dec(v_baseName_869_);
v___x_897_ = lean_box(0);
v___x_898_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__4(v_resolve_866_, v_pkg_867_, v_dep_871_, v_ws_873_, v_toBind_868_, v___f_894_, v___x_897_);
return v___x_898_;
}
else
{
lean_object* v___f_899_; uint8_t v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; 
lean_dec_ref(v___f_894_);
lean_dec_ref(v_ws_873_);
lean_dec_ref(v_dep_871_);
lean_dec_ref(v_pkg_867_);
lean_dec(v_resolve_866_);
v___f_899_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__5), 2, 1);
lean_closure_set(v___f_899_, 0, v___f_895_);
v___x_900_ = 0;
v___x_901_ = l_Lean_Name_toString(v_baseName_869_, v___x_900_);
v___x_902_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_903_ = lean_string_append(v___x_901_, v___x_902_);
v___x_904_ = lean_apply_2(v_inst_870_, lean_box(0), v___x_903_);
v___x_905_ = lean_apply_4(v_toBind_868_, lean_box(0), lean_box(0), v___x_904_, v___f_899_);
return v___x_905_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___boxed(lean_object* v_toPure_906_, lean_object* v_start_907_, lean_object* v_leanOpts_908_, lean_object* v_reconfigure_909_, lean_object* v_inst_910_, lean_object* v_resolve_911_, lean_object* v_pkg_912_, lean_object* v_toBind_913_, lean_object* v_baseName_914_, lean_object* v_inst_915_, lean_object* v_dep_916_, lean_object* v_s_917_){
_start:
{
uint8_t v_reconfigure_boxed_918_; lean_object* v_res_919_; 
v_reconfigure_boxed_918_ = lean_unbox(v_reconfigure_909_);
v_res_919_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6(v_toPure_906_, v_start_907_, v_leanOpts_908_, v_reconfigure_boxed_918_, v_inst_910_, v_resolve_911_, v_pkg_912_, v_toBind_913_, v_baseName_914_, v_inst_915_, v_dep_916_, v_s_917_);
return v_res_919_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__0___boxed(lean_object* v_next_920_, lean_object* v_inst_921_, lean_object* v_inst_922_, lean_object* v_inst_923_, lean_object* v_resolve_924_, lean_object* v_leanOpts_925_, lean_object* v_reconfigure_926_, lean_object* v_ws_927_, lean_object* v_____x_928_){
_start:
{
uint8_t v_reconfigure_boxed_929_; lean_object* v_res_930_; 
v_reconfigure_boxed_929_ = lean_unbox(v_reconfigure_926_);
v_res_930_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__0(v_next_920_, v_inst_921_, v_inst_922_, v_inst_923_, v_resolve_924_, v_leanOpts_925_, v_reconfigure_boxed_929_, v_ws_927_, v_____x_928_);
lean_dec(v_next_920_);
return v_res_930_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__1(lean_object* v_pkg_931_, lean_object* v_next_932_, lean_object* v_toPure_933_, lean_object* v_inst_934_, lean_object* v_inst_935_, lean_object* v_inst_936_, lean_object* v_resolve_937_, lean_object* v_leanOpts_938_, uint8_t v_reconfigure_939_, lean_object* v_toBind_940_, lean_object* v_____x_941_){
_start:
{
lean_object* v_ws_942_; lean_object* v_depIdxs_943_; lean_object* v_ws_944_; lean_object* v_packages_945_; lean_object* v___x_946_; uint8_t v___x_947_; 
v_ws_942_ = lean_ctor_get(v_____x_941_, 0);
lean_inc_ref(v_ws_942_);
v_depIdxs_943_ = lean_ctor_get(v_____x_941_, 1);
lean_inc_ref(v_depIdxs_943_);
lean_dec_ref(v_____x_941_);
v_ws_944_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_942_, v_pkg_931_, v_depIdxs_943_);
v_packages_945_ = lean_ctor_get(v_ws_944_, 4);
v___x_946_ = lean_array_get_size(v_packages_945_);
v___x_947_ = lean_nat_dec_lt(v_next_932_, v___x_946_);
if (v___x_947_ == 0)
{
lean_object* v___x_948_; 
lean_dec(v_toBind_940_);
lean_dec_ref(v_leanOpts_938_);
lean_dec(v_resolve_937_);
lean_dec(v_inst_936_);
lean_dec(v_inst_935_);
lean_dec_ref(v_inst_934_);
lean_dec(v_next_932_);
v___x_948_ = lean_apply_2(v_toPure_933_, lean_box(0), v_ws_944_);
return v___x_948_;
}
else
{
lean_object* v___x_949_; lean_object* v___f_950_; lean_object* v___x_951_; lean_object* v___x_952_; 
v___x_949_ = lean_box(v_reconfigure_939_);
v___f_950_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__0___boxed), 9, 8);
lean_closure_set(v___f_950_, 0, v_next_932_);
lean_closure_set(v___f_950_, 1, v_inst_934_);
lean_closure_set(v___f_950_, 2, v_inst_935_);
lean_closure_set(v___f_950_, 3, v_inst_936_);
lean_closure_set(v___f_950_, 4, v_resolve_937_);
lean_closure_set(v___f_950_, 5, v_leanOpts_938_);
lean_closure_set(v___f_950_, 6, v___x_949_);
lean_closure_set(v___f_950_, 7, v_ws_944_);
v___x_951_ = lean_apply_2(v_toPure_933_, lean_box(0), lean_box(0));
v___x_952_ = lean_apply_4(v_toBind_940_, lean_box(0), lean_box(0), v___x_951_, v___f_950_);
return v___x_952_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__1___boxed(lean_object* v_pkg_953_, lean_object* v_next_954_, lean_object* v_toPure_955_, lean_object* v_inst_956_, lean_object* v_inst_957_, lean_object* v_inst_958_, lean_object* v_resolve_959_, lean_object* v_leanOpts_960_, lean_object* v_reconfigure_961_, lean_object* v_toBind_962_, lean_object* v_____x_963_){
_start:
{
uint8_t v_reconfigure_boxed_964_; lean_object* v_res_965_; 
v_reconfigure_boxed_964_ = lean_unbox(v_reconfigure_961_);
v_res_965_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__1(v_pkg_953_, v_next_954_, v_toPure_955_, v_inst_956_, v_inst_957_, v_inst_958_, v_resolve_959_, v_leanOpts_960_, v_reconfigure_boxed_964_, v_toBind_962_, v_____x_963_);
return v_res_965_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(lean_object* v_inst_966_, lean_object* v_inst_967_, lean_object* v_inst_968_, lean_object* v_resolve_969_, lean_object* v_leanOpts_970_, uint8_t v_reconfigure_971_, lean_object* v_ws_972_, lean_object* v_i_973_, lean_object* v_next_974_){
_start:
{
lean_object* v_packages_975_; lean_object* v_pkg_976_; lean_object* v_toApplicative_977_; lean_object* v_baseName_978_; lean_object* v_depConfigs_979_; lean_object* v_toBind_980_; lean_object* v_toPure_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v_s_984_; lean_object* v___x_985_; lean_object* v___f_986_; lean_object* v___x_987_; uint8_t v___x_988_; 
v_packages_975_ = lean_ctor_get(v_ws_972_, 4);
lean_inc_ref(v_packages_975_);
v_pkg_976_ = lean_array_fget(v_packages_975_, v_i_973_);
v_toApplicative_977_ = lean_ctor_get(v_inst_966_, 0);
v_baseName_978_ = lean_ctor_get(v_pkg_976_, 1);
lean_inc(v_baseName_978_);
v_depConfigs_979_ = lean_ctor_get(v_pkg_976_, 12);
lean_inc_ref(v_depConfigs_979_);
v_toBind_980_ = lean_ctor_get(v_inst_966_, 1);
lean_inc_n(v_toBind_980_, 2);
v_toPure_981_ = lean_ctor_get(v_toApplicative_977_, 1);
v___x_982_ = lean_array_get_size(v_depConfigs_979_);
v___x_983_ = lean_mk_empty_array_with_capacity(v___x_982_);
v_s_984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_984_, 0, v_ws_972_);
lean_ctor_set(v_s_984_, 1, v___x_983_);
v___x_985_ = lean_box(v_reconfigure_971_);
lean_inc_ref(v_leanOpts_970_);
lean_inc(v_resolve_969_);
lean_inc(v_inst_968_);
lean_inc(v_inst_967_);
lean_inc_ref(v_inst_966_);
lean_inc(v_toPure_981_);
lean_inc(v_pkg_976_);
v___f_986_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__1___boxed), 11, 10);
lean_closure_set(v___f_986_, 0, v_pkg_976_);
lean_closure_set(v___f_986_, 1, v_next_974_);
lean_closure_set(v___f_986_, 2, v_toPure_981_);
lean_closure_set(v___f_986_, 3, v_inst_966_);
lean_closure_set(v___f_986_, 4, v_inst_967_);
lean_closure_set(v___f_986_, 5, v_inst_968_);
lean_closure_set(v___f_986_, 6, v_resolve_969_);
lean_closure_set(v___f_986_, 7, v_leanOpts_970_);
lean_closure_set(v___f_986_, 8, v___x_985_);
lean_closure_set(v___f_986_, 9, v_toBind_980_);
v___x_987_ = lean_unsigned_to_nat(0u);
v___x_988_ = lean_nat_dec_lt(v___x_987_, v___x_982_);
if (v___x_988_ == 0)
{
lean_object* v___x_989_; lean_object* v___x_990_; 
lean_inc(v_toPure_981_);
lean_dec_ref(v_depConfigs_979_);
lean_dec(v_baseName_978_);
lean_dec(v_pkg_976_);
lean_dec_ref(v_packages_975_);
lean_dec_ref(v_leanOpts_970_);
lean_dec(v_resolve_969_);
lean_dec(v_inst_968_);
lean_dec(v_inst_967_);
lean_dec_ref(v_inst_966_);
v___x_989_ = lean_apply_2(v_toPure_981_, lean_box(0), v_s_984_);
v___x_990_ = lean_apply_4(v_toBind_980_, lean_box(0), lean_box(0), v___x_989_, v___f_986_);
return v___x_990_;
}
else
{
lean_object* v_start_991_; lean_object* v___x_992_; lean_object* v___f_993_; size_t v___x_994_; size_t v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
v_start_991_ = lean_array_get_size(v_packages_975_);
lean_dec_ref(v_packages_975_);
v___x_992_ = lean_box(v_reconfigure_971_);
lean_inc(v_toBind_980_);
lean_inc(v_toPure_981_);
v___f_993_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___boxed), 12, 10);
lean_closure_set(v___f_993_, 0, v_toPure_981_);
lean_closure_set(v___f_993_, 1, v_start_991_);
lean_closure_set(v___f_993_, 2, v_leanOpts_970_);
lean_closure_set(v___f_993_, 3, v___x_992_);
lean_closure_set(v___f_993_, 4, v_inst_968_);
lean_closure_set(v___f_993_, 5, v_resolve_969_);
lean_closure_set(v___f_993_, 6, v_pkg_976_);
lean_closure_set(v___f_993_, 7, v_toBind_980_);
lean_closure_set(v___f_993_, 8, v_baseName_978_);
lean_closure_set(v___f_993_, 9, v_inst_967_);
v___x_994_ = lean_usize_of_nat(v___x_982_);
v___x_995_ = ((size_t)0ULL);
v___x_996_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_966_, v___f_993_, v_depConfigs_979_, v___x_994_, v___x_995_, v_s_984_);
v___x_997_ = lean_apply_4(v_toBind_980_, lean_box(0), lean_box(0), v___x_996_, v___f_986_);
return v___x_997_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__0(lean_object* v_next_998_, lean_object* v_inst_999_, lean_object* v_inst_1000_, lean_object* v_inst_1001_, lean_object* v_resolve_1002_, lean_object* v_leanOpts_1003_, uint8_t v_reconfigure_1004_, lean_object* v_ws_1005_, lean_object* v_____x_1006_){
_start:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; 
v___x_1007_ = lean_unsigned_to_nat(1u);
v___x_1008_ = lean_nat_add(v_next_998_, v___x_1007_);
v___x_1009_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(v_inst_999_, v_inst_1000_, v_inst_1001_, v_resolve_1002_, v_leanOpts_1003_, v_reconfigure_1004_, v_ws_1005_, v_next_998_, v___x_1008_);
return v___x_1009_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___boxed(lean_object* v_inst_1010_, lean_object* v_inst_1011_, lean_object* v_inst_1012_, lean_object* v_resolve_1013_, lean_object* v_leanOpts_1014_, lean_object* v_reconfigure_1015_, lean_object* v_ws_1016_, lean_object* v_i_1017_, lean_object* v_next_1018_){
_start:
{
uint8_t v_reconfigure_boxed_1019_; lean_object* v_res_1020_; 
v_reconfigure_boxed_1019_ = lean_unbox(v_reconfigure_1015_);
v_res_1020_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(v_inst_1010_, v_inst_1011_, v_inst_1012_, v_resolve_1013_, v_leanOpts_1014_, v_reconfigure_boxed_1019_, v_ws_1016_, v_i_1017_, v_next_1018_);
lean_dec(v_i_1017_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go(lean_object* v_m_1021_, lean_object* v_inst_1022_, lean_object* v_inst_1023_, lean_object* v_inst_1024_, lean_object* v_resolve_1025_, lean_object* v_leanOpts_1026_, uint8_t v_reconfigure_1027_, lean_object* v_ws_1028_, lean_object* v_i_1029_, lean_object* v_i__lt_1030_, lean_object* v_next_1031_, lean_object* v_lt__next_1032_){
_start:
{
lean_object* v___x_1033_; 
v___x_1033_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(v_inst_1022_, v_inst_1023_, v_inst_1024_, v_resolve_1025_, v_leanOpts_1026_, v_reconfigure_1027_, v_ws_1028_, v_i_1029_, v_next_1031_);
return v___x_1033_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___boxed(lean_object* v_m_1034_, lean_object* v_inst_1035_, lean_object* v_inst_1036_, lean_object* v_inst_1037_, lean_object* v_resolve_1038_, lean_object* v_leanOpts_1039_, lean_object* v_reconfigure_1040_, lean_object* v_ws_1041_, lean_object* v_i_1042_, lean_object* v_i__lt_1043_, lean_object* v_next_1044_, lean_object* v_lt__next_1045_){
_start:
{
uint8_t v_reconfigure_boxed_1046_; lean_object* v_res_1047_; 
v_reconfigure_boxed_1046_ = lean_unbox(v_reconfigure_1040_);
v_res_1047_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go(v_m_1034_, v_inst_1035_, v_inst_1036_, v_inst_1037_, v_resolve_1038_, v_leanOpts_1039_, v_reconfigure_boxed_1046_, v_ws_1041_, v_i_1042_, v_i__lt_1043_, v_next_1044_, v_lt__next_1045_);
lean_dec(v_i_1042_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg(lean_object* v_inst_1049_, lean_object* v_inst_1050_, lean_object* v_inst_1051_, lean_object* v_ws_1052_, lean_object* v_resolve_1053_, lean_object* v_root_1054_, lean_object* v_next_1055_, lean_object* v_leanOpts_1056_, uint8_t v_reconfigure_1057_){
_start:
{
lean_object* v_toApplicative_1058_; lean_object* v_toFunctor_1059_; lean_object* v_map_1060_; lean_object* v___f_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
v_toApplicative_1058_ = lean_ctor_get(v_inst_1049_, 0);
v_toFunctor_1059_ = lean_ctor_get(v_toApplicative_1058_, 0);
v_map_1060_ = lean_ctor_get(v_toFunctor_1059_, 0);
lean_inc(v_map_1060_);
v___f_1061_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___closed__0));
v___x_1062_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(v_inst_1049_, v_inst_1050_, v_inst_1051_, v_resolve_1053_, v_leanOpts_1056_, v_reconfigure_1057_, v_ws_1052_, v_root_1054_, v_next_1055_);
v___x_1063_ = lean_apply_4(v_map_1060_, lean_box(0), lean_box(0), v___f_1061_, v___x_1062_);
return v___x_1063_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___boxed(lean_object* v_inst_1064_, lean_object* v_inst_1065_, lean_object* v_inst_1066_, lean_object* v_ws_1067_, lean_object* v_resolve_1068_, lean_object* v_root_1069_, lean_object* v_next_1070_, lean_object* v_leanOpts_1071_, lean_object* v_reconfigure_1072_){
_start:
{
uint8_t v_reconfigure_boxed_1073_; lean_object* v_res_1074_; 
v_reconfigure_boxed_1073_ = lean_unbox(v_reconfigure_1072_);
v_res_1074_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg(v_inst_1064_, v_inst_1065_, v_inst_1066_, v_ws_1067_, v_resolve_1068_, v_root_1069_, v_next_1070_, v_leanOpts_1071_, v_reconfigure_boxed_1073_);
lean_dec(v_root_1069_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore(lean_object* v_m_1075_, lean_object* v_inst_1076_, lean_object* v_inst_1077_, lean_object* v_inst_1078_, lean_object* v_ws_1079_, lean_object* v_resolve_1080_, lean_object* v_root_1081_, lean_object* v_root__lt_1082_, lean_object* v_next_1083_, lean_object* v_next__lt_1084_, lean_object* v_leanOpts_1085_, uint8_t v_reconfigure_1086_){
_start:
{
lean_object* v_toApplicative_1087_; lean_object* v_toFunctor_1088_; lean_object* v_map_1089_; lean_object* v___f_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; 
v_toApplicative_1087_ = lean_ctor_get(v_inst_1076_, 0);
v_toFunctor_1088_ = lean_ctor_get(v_toApplicative_1087_, 0);
v_map_1089_ = lean_ctor_get(v_toFunctor_1088_, 0);
lean_inc(v_map_1089_);
v___f_1090_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___closed__0));
v___x_1091_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(v_inst_1076_, v_inst_1077_, v_inst_1078_, v_resolve_1080_, v_leanOpts_1085_, v_reconfigure_1086_, v_ws_1079_, v_root_1081_, v_next_1083_);
v___x_1092_ = lean_apply_4(v_map_1089_, lean_box(0), lean_box(0), v___f_1090_, v___x_1091_);
return v___x_1092_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___boxed(lean_object* v_m_1093_, lean_object* v_inst_1094_, lean_object* v_inst_1095_, lean_object* v_inst_1096_, lean_object* v_ws_1097_, lean_object* v_resolve_1098_, lean_object* v_root_1099_, lean_object* v_root__lt_1100_, lean_object* v_next_1101_, lean_object* v_next__lt_1102_, lean_object* v_leanOpts_1103_, lean_object* v_reconfigure_1104_){
_start:
{
uint8_t v_reconfigure_boxed_1105_; lean_object* v_res_1106_; 
v_reconfigure_boxed_1105_ = lean_unbox(v_reconfigure_1104_);
v_res_1106_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore(v_m_1093_, v_inst_1094_, v_inst_1095_, v_inst_1096_, v_ws_1097_, v_resolve_1098_, v_root_1099_, v_root__lt_1100_, v_next_1101_, v_next__lt_1102_, v_leanOpts_1103_, v_reconfigure_boxed_1105_);
lean_dec(v_root_1099_);
return v_res_1106_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_UpdateT_run___redArg(lean_object* v_x_1107_, lean_object* v_init_1108_){
_start:
{
lean_object* v___x_1109_; 
v___x_1109_ = lean_apply_1(v_x_1107_, v_init_1108_);
return v___x_1109_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_UpdateT_run(lean_object* v_m_1110_, lean_object* v_00_u03b1_1111_, lean_object* v_x_1112_, lean_object* v_init_1113_){
_start:
{
lean_object* v___x_1114_; 
v___x_1114_ = lean_apply_1(v_x_1112_, v_init_1113_);
return v___x_1114_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2(lean_object* v_as_1115_, size_t v_i_1116_, size_t v_stop_1117_, lean_object* v_b_1118_){
_start:
{
uint8_t v___x_1119_; 
v___x_1119_ = lean_usize_dec_eq(v_i_1116_, v_stop_1117_);
if (v___x_1119_ == 0)
{
lean_object* v___x_1120_; lean_object* v_name_1121_; lean_object* v___x_1122_; size_t v___x_1123_; size_t v___x_1124_; 
v___x_1120_ = lean_array_uget_borrowed(v_as_1115_, v_i_1116_);
v_name_1121_ = lean_ctor_get(v___x_1120_, 0);
lean_inc(v_name_1121_);
v___x_1122_ = l_Lean_NameSet_insert(v_b_1118_, v_name_1121_);
v___x_1123_ = ((size_t)1ULL);
v___x_1124_ = lean_usize_add(v_i_1116_, v___x_1123_);
v_i_1116_ = v___x_1124_;
v_b_1118_ = v___x_1122_;
goto _start;
}
else
{
return v_b_1118_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2___boxed(lean_object* v_as_1126_, lean_object* v_i_1127_, lean_object* v_stop_1128_, lean_object* v_b_1129_){
_start:
{
size_t v_i_boxed_1130_; size_t v_stop_boxed_1131_; lean_object* v_res_1132_; 
v_i_boxed_1130_ = lean_unbox_usize(v_i_1127_);
lean_dec(v_i_1127_);
v_stop_boxed_1131_ = lean_unbox_usize(v_stop_1128_);
lean_dec(v_stop_1128_);
v_res_1132_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2(v_as_1126_, v_i_boxed_1130_, v_stop_boxed_1131_, v_b_1129_);
lean_dec_ref(v_as_1126_);
return v_res_1132_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(lean_object* v_as_1133_, size_t v_sz_1134_, size_t v_i_1135_, lean_object* v_b_1136_, lean_object* v___y_1137_){
_start:
{
uint8_t v___x_1139_; 
v___x_1139_ = lean_usize_dec_lt(v_i_1135_, v_sz_1134_);
if (v___x_1139_ == 0)
{
lean_object* v___x_1140_; uint8_t v_tag_1141_; 
v___x_1140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1140_, 0, v_b_1136_);
lean_ctor_set(v___x_1140_, 1, v___y_1137_);
v_tag_1141_ = 0;
struct lean_results_1 _res = {v___x_1140_, v_tag_1141_};
return _res;
}
else
{
lean_object* v_a_1142_; lean_object* v_name_1143_; lean_object* v___x_1144_; size_t v___x_1145_; size_t v___x_1146_; 
v_a_1142_ = lean_array_uget_borrowed(v_as_1133_, v_i_1135_);
v_name_1143_ = lean_ctor_get(v_a_1142_, 0);
lean_inc(v_name_1143_);
v___x_1144_ = l_Lean_NameSet_insert(v_b_1136_, v_name_1143_);
v___x_1145_ = ((size_t)1ULL);
v___x_1146_ = lean_usize_add(v_i_1135_, v___x_1145_);
v_i_1135_ = v___x_1146_;
v_b_1136_ = v___x_1144_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg___boxed(lean_object* v_as_1149_, lean_object* v_sz_1150_, lean_object* v_i_1151_, lean_object* v_b_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_){
_start:
{
size_t v_sz_boxed_1155_; size_t v_i_boxed_1156_; lean_object* v_res_1157_; 
v_sz_boxed_1155_ = lean_unbox_usize(v_sz_1150_);
lean_dec(v_sz_1150_);
v_i_boxed_1156_ = lean_unbox_usize(v_i_1151_);
lean_dec(v_i_1151_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(v_as_1149_, v_sz_boxed_1155_, v_i_boxed_1156_, v_b_1152_, v___y_1153_);
v_res_1157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1157_, 0, _res.v0);
}
lean_dec_ref(v_as_1149_);
return v_res_1157_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(lean_object* v_fst_1160_, lean_object* v_init_1161_, lean_object* v_x_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_){
_start:
{
if (!lean_is_scalar(v_x_1162_))
{
lean_object* v_k_1166_; lean_object* v_l_1167_; lean_object* v_r_1168_; lean_object* v___x_1169_; lean_object* v___y_1170_; uint8_t v___y_1171_; 
v_k_1166_ = lean_ctor_get(v_x_1162_, 1);
lean_inc(v_k_1166_);
v_l_1167_ = lean_ctor_get(v_x_1162_, 3);
lean_inc(v_l_1167_);
v_r_1168_ = lean_ctor_get(v_x_1162_, 4);
lean_inc(v_r_1168_);
lean_dec_ref_known(v_x_1162_, 5);
v___x_1169_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(v_fst_1160_, v_init_1161_, v_l_1167_, v___y_1163_, v___y_1164_);
v___y_1170_ = _res.v0;
v___y_1171_ = _res.v1;
}
if (v___y_1171_ == 0)
{
lean_object* v_snd_1172_; uint8_t v___x_1173_; 
v_snd_1172_ = lean_ctor_get(v___y_1170_, 1);
lean_inc(v_snd_1172_);
lean_dec(v___y_1170_);
v___x_1173_ = l_Lean_NameSet_contains(v_fst_1160_, v_k_1166_);
if (v___x_1173_ == 0)
{
lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; uint8_t v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; uint8_t v_tag_1182_; 
lean_dec(v_snd_1172_);
lean_dec(v_r_1168_);
v___x_1174_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__0));
v___x_1175_ = l_Lean_Name_toString(v_k_1166_, v___x_1173_);
v___x_1176_ = lean_string_append(v___x_1174_, v___x_1175_);
lean_dec_ref(v___x_1175_);
v___x_1177_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__1));
v___x_1178_ = lean_string_append(v___x_1176_, v___x_1177_);
v___x_1179_ = 3;
v___x_1180_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1180_, 0, v___x_1178_);
lean_ctor_set_uint8(v___x_1180_, sizeof(void*)*1, v___x_1179_);
lean_inc_ref(v___y_1164_);
v___x_1181_ = lean_apply_2(v___y_1164_, v___x_1180_, lean_box(0));
v_tag_1182_ = 1;
struct lean_results_1 _res = {v___x_1169_, v_tag_1182_};
return _res;
}
else
{
lean_dec(v_k_1166_);
v_init_1161_ = v___x_1169_;
v_x_1162_ = v_r_1168_;
v___y_1163_ = v_snd_1172_;
goto _start;
}
}
else
{
lean_dec(v_r_1168_);
lean_dec(v_k_1166_);
struct lean_results_1 _res = {v___y_1170_, v___y_1171_};
return _res;
}
}
else
{
lean_object* v___x_1185_; lean_object* v___x_1186_; uint8_t v_tag_1187_; 
v___x_1185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1185_, 0, v_init_1161_);
v___x_1186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1186_, 0, v___x_1185_);
lean_ctor_set(v___x_1186_, 1, v___y_1163_);
v_tag_1187_ = 0;
struct lean_results_1 _res = {v___x_1186_, v_tag_1187_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___boxed(lean_object* v_fst_1188_, lean_object* v_init_1189_, lean_object* v_x_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
lean_object* v_res_1194_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(v_fst_1188_, v_init_1189_, v_x_1190_, v___y_1191_, v___y_1192_);
v_res_1194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1194_, 0, _res.v0);
}
lean_dec_ref(v___y_1192_);
lean_dec(v_fst_1188_);
return v_res_1194_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(lean_object* v_toUpdate_1195_, lean_object* v_depConfigs_1196_, lean_object* v___x_1197_, lean_object* v_entries_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_){
_start:
{
lean_object* v___y_1203_; 
if (!lean_is_scalar(v_toUpdate_1195_))
{
lean_object* v___x_1225_; lean_object* v___x_1226_; uint8_t v___x_1227_; 
v___x_1225_ = l_Lean_NameSet_empty;
v___x_1226_ = lean_array_get_size(v_depConfigs_1196_);
v___x_1227_ = lean_nat_dec_lt(v___x_1197_, v___x_1226_);
if (v___x_1227_ == 0)
{
v___y_1203_ = v___x_1225_;
goto v___jp_1202_;
}
else
{
size_t v___x_1228_; size_t v___x_1229_; lean_object* v___x_1230_; 
v___x_1228_ = ((size_t)0ULL);
v___x_1229_ = lean_usize_of_nat(v___x_1226_);
v___x_1230_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2(v_depConfigs_1196_, v___x_1228_, v___x_1229_, v___x_1225_);
v___y_1203_ = v___x_1230_;
goto v___jp_1202_;
}
}
else
{
lean_object* v___x_1231_; lean_object* v___x_1232_; uint8_t v_tag_1233_; 
v___x_1231_ = lean_box(0);
v___x_1232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1232_, 0, v___x_1231_);
lean_ctor_set(v___x_1232_, 1, v___y_1199_);
v_tag_1233_ = 0;
struct lean_results_1 _res = {v___x_1232_, v_tag_1233_};
return _res;
}
v___jp_1202_:
{
size_t v_sz_1204_; size_t v___x_1205_; lean_object* v___y_1206_; uint8_t v___y_1207_; 
v_sz_1204_ = lean_array_size(v_entries_1198_);
v___x_1205_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(v_entries_1198_, v_sz_1204_, v___x_1205_, v___y_1203_, v___y_1199_);
v___y_1206_ = _res.v0;
v___y_1207_ = _res.v1;
}
if (v___y_1207_ == 0)
{
lean_object* v_fst_1208_; lean_object* v_snd_1209_; lean_object* v___x_1210_; lean_object* v___y_1211_; uint8_t v___y_1212_; 
v_fst_1208_ = lean_ctor_get(v___y_1206_, 0);
lean_inc(v_fst_1208_);
v_snd_1209_ = lean_ctor_get(v___y_1206_, 1);
lean_inc(v_snd_1209_);
lean_dec(v___y_1206_);
v___x_1210_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(v_fst_1208_, v___x_1210_, v_toUpdate_1195_, v_snd_1209_, v___y_1200_);
v___y_1211_ = _res.v0;
v___y_1212_ = _res.v1;
}
lean_dec(v_fst_1208_);
if (v___y_1212_ == 0)
{
lean_object* v_snd_1213_; lean_object* v___x_1215_; uint8_t v_isShared_1216_; uint8_t v_isSharedCheck_1221_; 
v_snd_1213_ = lean_ctor_get(v___y_1211_, 1);
v_isSharedCheck_1221_ = !lean_is_exclusive(v___y_1211_);
if (v_isSharedCheck_1221_ == 0)
{
lean_object* v_unused_1222_; 
v_unused_1222_ = lean_ctor_get(v___y_1211_, 0);
lean_dec(v_unused_1222_);
v___x_1215_ = v___y_1211_;
v_isShared_1216_ = v_isSharedCheck_1221_;
goto v_resetjp_1214_;
}
else
{
lean_inc(v_snd_1213_);
lean_dec(v___y_1211_);
v___x_1215_ = lean_box(0);
v_isShared_1216_ = v_isSharedCheck_1221_;
goto v_resetjp_1214_;
}
v_resetjp_1214_:
{
lean_object* v___x_1218_; 
if (v_isShared_1216_ == 0)
{
lean_ctor_set(v___x_1215_, 0, v___x_1210_);
v___x_1218_ = v___x_1215_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1220_; 
v_reuseFailAlloc_1220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1220_, 0, v___x_1210_);
lean_ctor_set(v_reuseFailAlloc_1220_, 1, v_snd_1213_);
v___x_1218_ = v_reuseFailAlloc_1220_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
uint8_t v_tag_1219_; 
v_tag_1219_ = 0;
struct lean_results_1 _res = {v___x_1218_, v_tag_1219_};
return _res;
}
}
}
else
{
uint8_t v_tag_1223_; 
v_tag_1223_ = 1;
struct lean_results_1 _res = {v___y_1211_, v_tag_1223_};
return _res;
}
}
else
{
uint8_t v_tag_1224_; 
lean_dec(v_toUpdate_1195_);
v_tag_1224_ = 1;
struct lean_results_1 _res = {v___y_1206_, v_tag_1224_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0___boxed(lean_object* v_toUpdate_1234_, lean_object* v_depConfigs_1235_, lean_object* v___x_1236_, lean_object* v_entries_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_){
_start:
{
lean_object* v_res_1241_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_1234_, v_depConfigs_1235_, v___x_1236_, v_entries_1237_, v___y_1238_, v___y_1239_);
v_res_1241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1241_, 0, _res.v0);
}
lean_dec_ref(v___y_1239_);
lean_dec_ref(v_entries_1237_);
lean_dec(v___x_1236_);
lean_dec_ref(v_depConfigs_1235_);
return v_res_1241_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(lean_object* v_as_1242_, size_t v_i_1243_, size_t v_stop_1244_, lean_object* v_b_1245_, lean_object* v___y_1246_){
_start:
{
uint8_t v___x_1248_; 
v___x_1248_ = lean_usize_dec_eq(v_i_1243_, v_stop_1244_);
if (v___x_1248_ == 0)
{
lean_object* v___x_1249_; lean_object* v___x_1250_; size_t v___x_1251_; size_t v___x_1252_; 
v___x_1249_ = lean_array_uget_borrowed(v_as_1242_, v_i_1243_);
lean_inc_ref(v___y_1246_);
lean_inc(v___x_1249_);
v___x_1250_ = lean_apply_2(v___y_1246_, v___x_1249_, lean_box(0));
v___x_1251_ = ((size_t)1ULL);
v___x_1252_ = lean_usize_add(v_i_1243_, v___x_1251_);
v_i_1243_ = v___x_1252_;
v_b_1245_ = v___x_1250_;
goto _start;
}
else
{
uint8_t v_tag_1255_; 
v_tag_1255_ = 0;
struct lean_results_1 _res = {v_b_1245_, v_tag_1255_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3___boxed(lean_object* v_as_1256_, lean_object* v_i_1257_, lean_object* v_stop_1258_, lean_object* v_b_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_){
_start:
{
size_t v_i_boxed_1262_; size_t v_stop_boxed_1263_; lean_object* v_res_1264_; 
v_i_boxed_1262_ = lean_unbox_usize(v_i_1257_);
lean_dec(v_i_1257_);
v_stop_boxed_1263_ = lean_unbox_usize(v_stop_1258_);
lean_dec(v_stop_1258_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_as_1256_, v_i_boxed_1262_, v_stop_boxed_1263_, v_b_1259_, v___y_1260_);
v_res_1264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1264_, 0, _res.v0);
}
lean_dec_ref(v___y_1260_);
lean_dec_ref(v_as_1256_);
return v_res_1264_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(lean_object* v_toUpdate_1265_, lean_object* v_as_1266_, size_t v_i_1267_, size_t v_stop_1268_, lean_object* v_b_1269_, lean_object* v___y_1270_){
_start:
{
lean_object* v_fst_1273_; lean_object* v_snd_1274_; uint8_t v___x_1281_; 
v___x_1281_ = lean_usize_dec_eq(v_i_1267_, v_stop_1268_);
if (v___x_1281_ == 0)
{
lean_object* v___x_1282_; uint8_t v_inherited_1283_; 
v___x_1282_ = lean_array_uget_borrowed(v_as_1266_, v_i_1267_);
v_inherited_1283_ = lean_ctor_get_uint8(v___x_1282_, sizeof(void*)*5);
if (v_inherited_1283_ == 0)
{
lean_object* v_name_1284_; uint8_t v___x_1285_; 
v_name_1284_ = lean_ctor_get(v___x_1282_, 0);
v___x_1285_ = l_Lean_NameSet_contains(v_toUpdate_1265_, v_name_1284_);
if (v___x_1285_ == 0)
{
lean_object* v___x_1286_; lean_object* v___x_1287_; 
v___x_1286_ = lean_box(0);
lean_inc(v___x_1282_);
lean_inc(v_name_1284_);
v___x_1287_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1284_, v___x_1282_, v___y_1270_);
v_fst_1273_ = v___x_1286_;
v_snd_1274_ = v___x_1287_;
goto v___jp_1272_;
}
else
{
goto v___jp_1279_;
}
}
else
{
goto v___jp_1279_;
}
}
else
{
lean_object* v___x_1288_; uint8_t v_tag_1289_; 
v___x_1288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1288_, 0, v_b_1269_);
lean_ctor_set(v___x_1288_, 1, v___y_1270_);
v_tag_1289_ = 0;
struct lean_results_1 _res = {v___x_1288_, v_tag_1289_};
return _res;
}
v___jp_1272_:
{
size_t v___x_1275_; size_t v___x_1276_; 
v___x_1275_ = ((size_t)1ULL);
v___x_1276_ = lean_usize_add(v_i_1267_, v___x_1275_);
v_i_1267_ = v___x_1276_;
v_b_1269_ = v_fst_1273_;
v___y_1270_ = v_snd_1274_;
goto _start;
}
v___jp_1279_:
{
lean_object* v___x_1280_; 
v___x_1280_ = lean_box(0);
v_fst_1273_ = v___x_1280_;
v_snd_1274_ = v___y_1270_;
goto v___jp_1272_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg___boxed(lean_object* v_toUpdate_1290_, lean_object* v_as_1291_, lean_object* v_i_1292_, lean_object* v_stop_1293_, lean_object* v_b_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_){
_start:
{
size_t v_i_boxed_1297_; size_t v_stop_boxed_1298_; lean_object* v_res_1299_; 
v_i_boxed_1297_ = lean_unbox_usize(v_i_1292_);
lean_dec(v_i_1292_);
v_stop_boxed_1298_ = lean_unbox_usize(v_stop_1293_);
lean_dec(v_stop_1293_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_1290_, v_as_1291_, v_i_boxed_1297_, v_stop_boxed_1298_, v_b_1294_, v___y_1295_);
v_res_1299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1299_, 0, _res.v0);
}
lean_dec_ref(v_as_1291_);
lean_dec(v_toUpdate_1290_);
return v_res_1299_;
}
}
static lean_object* _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5(void){
_start:
{
lean_object* v___x_1306_; lean_object* v___x_1307_; 
v___x_1306_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_1307_ = lean_array_get_size(v___x_1306_);
return v___x_1307_;
}
}
static uint8_t _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6(void){
_start:
{
lean_object* v___x_1308_; lean_object* v___x_1309_; uint8_t v___x_1310_; 
v___x_1308_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5);
v___x_1309_ = lean_unsigned_to_nat(0u);
v___x_1310_ = lean_nat_dec_lt(v___x_1309_, v___x_1308_);
return v___x_1310_;
}
}
static size_t _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7(void){
_start:
{
lean_object* v___x_1311_; size_t v___x_1312_; 
v___x_1311_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5);
v___x_1312_ = lean_usize_of_nat(v___x_1311_);
return v___x_1312_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_reuseManifest(lean_object* v_ws_1315_, lean_object* v_toUpdate_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_){
_start:
{
lean_object* v___y_1321_; lean_object* v___y_1326_; lean_object* v_fst_1327_; lean_object* v_snd_1328_; lean_object* v_packages_1341_; lean_object* v___x_1342_; lean_object* v___y_1344_; lean_object* v___y_1345_; lean_object* v___y_1346_; lean_object* v_val_1347_; lean_object* v___y_1357_; lean_object* v___y_1358_; lean_object* v___y_1359_; lean_object* v_a_1360_; lean_object* v___x_1362_; lean_object* v_baseName_1363_; lean_object* v_dir_1364_; lean_object* v_config_1365_; lean_object* v_relManifestFile_1366_; lean_object* v_depConfigs_1367_; lean_object* v___y_1369_; lean_object* v___y_1370_; lean_object* v___y_1371_; uint8_t v_fst_1372_; lean_object* v_snd_1373_; lean_object* v_packagesDir_x3f_1404_; lean_object* v___y_1405_; lean_object* v___y_1406_; uint8_t v___x_1421_; lean_object* v_rootName_1422_; lean_object* v_fst_1424_; lean_object* v_snd_1425_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v_val_1478_; lean_object* v___y_1486_; uint8_t v___y_1487_; 
v_packages_1341_ = lean_ctor_get(v_ws_1315_, 4);
v___x_1342_ = lean_unsigned_to_nat(0u);
v___x_1362_ = lean_array_fget_borrowed(v_packages_1341_, v___x_1342_);
v_baseName_1363_ = lean_ctor_get(v___x_1362_, 1);
v_dir_1364_ = lean_ctor_get(v___x_1362_, 4);
v_config_1365_ = lean_ctor_get(v___x_1362_, 6);
v_relManifestFile_1366_ = lean_ctor_get(v___x_1362_, 9);
v_depConfigs_1367_ = lean_ctor_get(v___x_1362_, 12);
v___x_1421_ = 0;
lean_inc(v_baseName_1363_);
v_rootName_1422_ = l_Lean_Name_toString(v_baseName_1363_, v___x_1421_);
lean_inc_ref(v_relManifestFile_1366_);
lean_inc_ref(v_dir_1364_);
v___x_1475_ = l_Lake_joinRelative(v_dir_1364_, v_relManifestFile_1366_);
v___x_1476_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
{
struct lean_results_1 _res = l_Lake_Manifest_load(v___x_1475_);
v___y_1486_ = _res.v0;
v___y_1487_ = _res.v1;
}
if (v___y_1487_ == 0)
{
lean_object* v___x_1488_; 
v___x_1488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1488_, 0, v___y_1486_);
v_val_1478_ = v___x_1488_;
goto v___jp_1477_;
}
else
{
lean_object* v___x_1489_; 
v___x_1489_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1489_, 0, v___y_1486_);
v_val_1478_ = v___x_1489_;
goto v___jp_1477_;
}
v___jp_1320_:
{
lean_object* v___x_1322_; lean_object* v___x_1323_; uint8_t v_tag_1324_; 
v___x_1322_ = lean_box(0);
v___x_1323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1323_, 0, v___x_1322_);
lean_ctor_set(v___x_1323_, 1, v___y_1321_);
v_tag_1324_ = 0;
struct lean_results_1 _res = {v___x_1323_, v_tag_1324_};
return _res;
}
v___jp_1325_:
{
if (lean_ptr_tag(v_fst_1327_) == 0)
{
lean_object* v_a_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; uint8_t v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; uint8_t v_tag_1337_; 
lean_dec(v_snd_1328_);
v_a_1329_ = lean_ctor_get(v_fst_1327_, 0);
lean_inc(v_a_1329_);
lean_dec_ref_known(v_fst_1327_, 1);
v___x_1330_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__0));
v___x_1331_ = lean_io_error_to_string(v_a_1329_);
v___x_1332_ = lean_string_append(v___x_1330_, v___x_1331_);
lean_dec_ref(v___x_1331_);
v___x_1333_ = 3;
v___x_1334_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1334_, 0, v___x_1332_);
lean_ctor_set_uint8(v___x_1334_, sizeof(void*)*1, v___x_1333_);
lean_inc_ref(v___y_1326_);
v___x_1335_ = lean_apply_2(v___y_1326_, v___x_1334_, lean_box(0));
v___x_1336_ = lean_box(0);
v_tag_1337_ = 1;
struct lean_results_1 _res = {v___x_1336_, v_tag_1337_};
return _res;
}
else
{
lean_object* v___x_1338_; lean_object* v___x_1339_; uint8_t v_tag_1340_; 
lean_dec_ref(v_fst_1327_);
v___x_1338_ = lean_box(0);
v___x_1339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1338_);
lean_ctor_set(v___x_1339_, 1, v_snd_1328_);
v_tag_1340_ = 0;
struct lean_results_1 _res = {v___x_1339_, v_tag_1340_};
return _res;
}
}
v___jp_1343_:
{
lean_object* v___x_1348_; uint8_t v___x_1349_; 
v___x_1348_ = lean_array_get_size(v___y_1346_);
v___x_1349_ = lean_nat_dec_lt(v___x_1342_, v___x_1348_);
if (v___x_1349_ == 0)
{
v___y_1326_ = v___y_1344_;
v_fst_1327_ = v_val_1347_;
v_snd_1328_ = v___y_1345_;
goto v___jp_1325_;
}
else
{
lean_object* v___x_1350_; size_t v___x_1351_; size_t v___x_1352_; lean_object* v___y_1353_; uint8_t v___y_1354_; 
v___x_1350_ = lean_box(0);
v___x_1351_ = ((size_t)0ULL);
v___x_1352_ = lean_usize_of_nat(v___x_1348_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_1346_, v___x_1351_, v___x_1352_, v___x_1350_, v___y_1344_);
v___y_1353_ = _res.v0;
v___y_1354_ = _res.v1;
}
if (v___y_1354_ == 0)
{
lean_dec(v___y_1353_);
v___y_1326_ = v___y_1344_;
v_fst_1327_ = v_val_1347_;
v_snd_1328_ = v___y_1345_;
goto v___jp_1325_;
}
else
{
uint8_t v_tag_1355_; 
lean_dec_ref(v_val_1347_);
lean_dec(v___y_1345_);
v_tag_1355_ = 1;
struct lean_results_1 _res = {v___y_1353_, v_tag_1355_};
return _res;
}
}
}
v___jp_1356_:
{
lean_object* v___x_1361_; 
v___x_1361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1361_, 0, v_a_1360_);
v___y_1344_ = v___y_1357_;
v___y_1345_ = v___y_1358_;
v___y_1346_ = v___y_1359_;
v_val_1347_ = v___x_1361_;
goto v___jp_1343_;
}
v___jp_1368_:
{
lean_object* v_toWorkspaceConfig_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; uint8_t v___x_1378_; 
v_toWorkspaceConfig_1374_ = lean_ctor_get(v_config_1365_, 0);
v___x_1375_ = l_System_FilePath_normalize(v___y_1370_);
lean_inc_ref(v_toWorkspaceConfig_1374_);
v___x_1376_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1374_);
lean_inc_ref(v___x_1376_);
v___x_1377_ = l_System_FilePath_normalize(v___x_1376_);
v___x_1378_ = lean_string_dec_eq(v___x_1375_, v___x_1377_);
lean_dec_ref(v___x_1377_);
lean_dec_ref(v___x_1375_);
if (v___x_1378_ == 0)
{
if (v_fst_1372_ == 0)
{
lean_dec_ref(v___x_1376_);
lean_dec_ref(v___y_1371_);
v___y_1321_ = v_snd_1373_;
goto v___jp_1320_;
}
else
{
lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; uint8_t v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___y_1391_; uint8_t v___y_1392_; 
v___x_1379_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__1));
v___x_1380_ = lean_string_append(v___x_1379_, v___y_1371_);
v___x_1381_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__2));
v___x_1382_ = lean_string_append(v___x_1380_, v___x_1381_);
lean_inc_ref(v_dir_1364_);
v___x_1383_ = l_Lake_joinRelative(v_dir_1364_, v___x_1376_);
v___x_1384_ = lean_string_append(v___x_1382_, v___x_1383_);
v___x_1385_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_1386_ = lean_string_append(v___x_1384_, v___x_1385_);
v___x_1387_ = 1;
v___x_1388_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1388_, 0, v___x_1386_);
lean_ctor_set_uint8(v___x_1388_, sizeof(void*)*1, v___x_1387_);
lean_inc_ref(v___y_1369_);
v___x_1389_ = lean_apply_2(v___y_1369_, v___x_1388_, lean_box(0));
v___x_1390_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___x_1383_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v___x_1383_);
v___y_1391_ = _res.v0;
v___y_1392_ = _res.v1;
}
if (v___y_1392_ == 0)
{
lean_object* v___x_1393_; 
lean_dec(v___y_1391_);
v___x_1393_ = lean_io_rename(v___y_1371_, v___x_1383_);
lean_dec_ref(v___x_1383_);
lean_dec_ref(v___y_1371_);
if (lean_ptr_tag(v___x_1393_) == 0)
{
lean_object* v_a_1394_; lean_object* v___x_1396_; uint8_t v_isShared_1397_; uint8_t v_isSharedCheck_1401_; 
v_a_1394_ = lean_ctor_get(v___x_1393_, 0);
v_isSharedCheck_1401_ = !lean_is_exclusive(v___x_1393_);
if (v_isSharedCheck_1401_ == 0)
{
v___x_1396_ = v___x_1393_;
v_isShared_1397_ = v_isSharedCheck_1401_;
goto v_resetjp_1395_;
}
else
{
lean_inc(v_a_1394_);
lean_dec(v___x_1393_);
v___x_1396_ = lean_box(0);
v_isShared_1397_ = v_isSharedCheck_1401_;
goto v_resetjp_1395_;
}
v_resetjp_1395_:
{
lean_object* v___x_1399_; 
if (v_isShared_1397_ == 0)
{
lean_ctor_set_tag(v___x_1396_, 1);
v___x_1399_ = v___x_1396_;
goto v_reusejp_1398_;
}
else
{
lean_object* v_reuseFailAlloc_1400_; 
v_reuseFailAlloc_1400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1400_, 0, v_a_1394_);
v___x_1399_ = v_reuseFailAlloc_1400_;
goto v_reusejp_1398_;
}
v_reusejp_1398_:
{
v___y_1344_ = v___y_1369_;
v___y_1345_ = v_snd_1373_;
v___y_1346_ = v___x_1390_;
v_val_1347_ = v___x_1399_;
goto v___jp_1343_;
}
}
}
else
{
lean_object* v_a_1402_; 
v_a_1402_ = lean_ctor_get(v___x_1393_, 0);
lean_inc(v_a_1402_);
lean_dec_ref_known(v___x_1393_, 1);
v___y_1357_ = v___y_1369_;
v___y_1358_ = v_snd_1373_;
v___y_1359_ = v___x_1390_;
v_a_1360_ = v_a_1402_;
goto v___jp_1356_;
}
}
else
{
lean_dec_ref(v___x_1383_);
lean_dec_ref(v___y_1371_);
v___y_1357_ = v___y_1369_;
v___y_1358_ = v_snd_1373_;
v___y_1359_ = v___x_1390_;
v_a_1360_ = v___y_1391_;
goto v___jp_1356_;
}
}
}
else
{
lean_dec_ref(v___x_1376_);
lean_dec_ref(v___y_1371_);
v___y_1321_ = v_snd_1373_;
goto v___jp_1320_;
}
}
v___jp_1403_:
{
if (lean_obj_tag(v_packagesDir_x3f_1404_) == 1)
{
lean_object* v_val_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; uint8_t v___x_1410_; uint8_t v___x_1411_; 
v_val_1407_ = lean_ctor_get(v_packagesDir_x3f_1404_, 0);
lean_inc_n(v_val_1407_, 2);
lean_dec_ref_known(v_packagesDir_x3f_1404_, 1);
lean_inc_ref(v_dir_1364_);
v___x_1408_ = l_Lake_joinRelative(v_dir_1364_, v_val_1407_);
v___x_1409_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_1410_ = l_System_FilePath_pathExists(v___x_1408_);
v___x_1411_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_1411_ == 0)
{
v___y_1369_ = v___y_1406_;
v___y_1370_ = v_val_1407_;
v___y_1371_ = v___x_1408_;
v_fst_1372_ = v___x_1410_;
v_snd_1373_ = v___y_1405_;
goto v___jp_1368_;
}
else
{
lean_object* v___x_1412_; size_t v___x_1413_; size_t v___x_1414_; lean_object* v___y_1415_; uint8_t v___y_1416_; 
v___x_1412_ = lean_box(0);
v___x_1413_ = ((size_t)0ULL);
v___x_1414_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_1409_, v___x_1413_, v___x_1414_, v___x_1412_, v___y_1406_);
v___y_1415_ = _res.v0;
v___y_1416_ = _res.v1;
}
if (v___y_1416_ == 0)
{
lean_dec(v___y_1415_);
v___y_1369_ = v___y_1406_;
v___y_1370_ = v_val_1407_;
v___y_1371_ = v___x_1408_;
v_fst_1372_ = v___x_1410_;
v_snd_1373_ = v___y_1405_;
goto v___jp_1368_;
}
else
{
uint8_t v_tag_1417_; 
lean_dec_ref(v___x_1408_);
lean_dec(v_val_1407_);
lean_dec(v___y_1405_);
v_tag_1417_ = 1;
struct lean_results_1 _res = {v___y_1415_, v_tag_1417_};
return _res;
}
}
}
else
{
lean_object* v___x_1418_; lean_object* v___x_1419_; uint8_t v_tag_1420_; 
lean_dec(v_packagesDir_x3f_1404_);
v___x_1418_ = lean_box(0);
v___x_1419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1419_, 0, v___x_1418_);
lean_ctor_set(v___x_1419_, 1, v___y_1405_);
v_tag_1420_ = 0;
struct lean_results_1 _res = {v___x_1419_, v_tag_1420_};
return _res;
}
}
v___jp_1423_:
{
if (lean_ptr_tag(v_fst_1424_) == 0)
{
lean_object* v_a_1426_; 
v_a_1426_ = lean_ctor_get(v_fst_1424_, 0);
lean_inc(v_a_1426_);
lean_dec_ref_known(v_fst_1424_, 1);
if (lean_obj_tag(v_a_1426_) == 11)
{
lean_object* v___x_1427_; lean_object* v___y_1428_; uint8_t v___y_1429_; 
lean_dec_ref_known(v_a_1426_, 2);
v___x_1427_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_1316_, v_depConfigs_1367_, v___x_1342_, v___x_1427_, v_snd_1425_, v_a_1318_);
v___y_1428_ = _res.v0;
v___y_1429_ = _res.v1;
}
if (v___y_1429_ == 0)
{
lean_object* v_snd_1430_; lean_object* v___x_1432_; uint8_t v_isShared_1433_; uint8_t v_isSharedCheck_1443_; 
v_snd_1430_ = lean_ctor_get(v___y_1428_, 1);
v_isSharedCheck_1443_ = !lean_is_exclusive(v___y_1428_);
if (v_isSharedCheck_1443_ == 0)
{
lean_object* v_unused_1444_; 
v_unused_1444_ = lean_ctor_get(v___y_1428_, 0);
lean_dec(v_unused_1444_);
v___x_1432_ = v___y_1428_;
v_isShared_1433_ = v_isSharedCheck_1443_;
goto v_resetjp_1431_;
}
else
{
lean_inc(v_snd_1430_);
lean_dec(v___y_1428_);
v___x_1432_ = lean_box(0);
v_isShared_1433_ = v_isSharedCheck_1443_;
goto v_resetjp_1431_;
}
v_resetjp_1431_:
{
lean_object* v___x_1434_; lean_object* v___x_1435_; uint8_t v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1440_; 
v___x_1434_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__8));
v___x_1435_ = lean_string_append(v_rootName_1422_, v___x_1434_);
v___x_1436_ = 1;
v___x_1437_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1437_, 0, v___x_1435_);
lean_ctor_set_uint8(v___x_1437_, sizeof(void*)*1, v___x_1436_);
lean_inc_ref(v_a_1318_);
v___x_1438_ = lean_apply_2(v_a_1318_, v___x_1437_, lean_box(0));
if (v_isShared_1433_ == 0)
{
lean_ctor_set(v___x_1432_, 0, v___x_1438_);
v___x_1440_ = v___x_1432_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v___x_1438_);
lean_ctor_set(v_reuseFailAlloc_1442_, 1, v_snd_1430_);
v___x_1440_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
uint8_t v_tag_1441_; 
v_tag_1441_ = 0;
struct lean_results_1 _res = {v___x_1440_, v_tag_1441_};
return _res;
}
}
}
else
{
lean_dec_ref(v_rootName_1422_);
struct lean_results_1 _res = {v___y_1428_, v___y_1429_};
return _res;
}
}
else
{
if (!lean_is_scalar(v_toUpdate_1316_))
{
lean_object* v___x_1445_; uint8_t v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; uint8_t v_tag_1450_; 
lean_dec_ref_known(v_toUpdate_1316_, 5);
lean_dec(v_snd_1425_);
lean_dec_ref(v_rootName_1422_);
v___x_1445_ = lean_io_error_to_string(v_a_1426_);
v___x_1446_ = 3;
v___x_1447_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1447_, 0, v___x_1445_);
lean_ctor_set_uint8(v___x_1447_, sizeof(void*)*1, v___x_1446_);
lean_inc_ref(v_a_1318_);
v___x_1448_ = lean_apply_2(v_a_1318_, v___x_1447_, lean_box(0));
v___x_1449_ = lean_box(0);
v_tag_1450_ = 1;
struct lean_results_1 _res = {v___x_1449_, v_tag_1450_};
return _res;
}
else
{
lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; uint8_t v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; uint8_t v_tag_1459_; 
v___x_1451_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__9));
v___x_1452_ = lean_string_append(v_rootName_1422_, v___x_1451_);
v___x_1453_ = lean_io_error_to_string(v_a_1426_);
v___x_1454_ = lean_string_append(v___x_1452_, v___x_1453_);
lean_dec_ref(v___x_1453_);
v___x_1455_ = 2;
v___x_1456_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1456_, 0, v___x_1454_);
lean_ctor_set_uint8(v___x_1456_, sizeof(void*)*1, v___x_1455_);
lean_inc_ref(v_a_1318_);
v___x_1457_ = lean_apply_2(v_a_1318_, v___x_1456_, lean_box(0));
v___x_1458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1458_, 0, v___x_1457_);
lean_ctor_set(v___x_1458_, 1, v_snd_1425_);
v_tag_1459_ = 0;
struct lean_results_1 _res = {v___x_1458_, v_tag_1459_};
return _res;
}
}
}
else
{
lean_object* v_a_1460_; lean_object* v_packagesDir_x3f_1461_; lean_object* v_packages_1462_; lean_object* v___y_1463_; uint8_t v___y_1464_; 
lean_dec_ref(v_rootName_1422_);
v_a_1460_ = lean_ctor_get(v_fst_1424_, 0);
lean_inc(v_a_1460_);
lean_dec_ref_known(v_fst_1424_, 1);
v_packagesDir_x3f_1461_ = lean_ctor_get(v_a_1460_, 2);
lean_inc(v_packagesDir_x3f_1461_);
v_packages_1462_ = lean_ctor_get(v_a_1460_, 3);
lean_inc_ref(v_packages_1462_);
lean_dec(v_a_1460_);
lean_inc(v_toUpdate_1316_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_1316_, v_depConfigs_1367_, v___x_1342_, v_packages_1462_, v_snd_1425_, v_a_1318_);
v___y_1463_ = _res.v0;
v___y_1464_ = _res.v1;
}
if (v___y_1464_ == 0)
{
if (!lean_is_scalar(v_toUpdate_1316_))
{
lean_object* v_snd_1465_; lean_object* v___x_1466_; uint8_t v___x_1467_; 
v_snd_1465_ = lean_ctor_get(v___y_1463_, 1);
lean_inc(v_snd_1465_);
lean_dec(v___y_1463_);
v___x_1466_ = lean_array_get_size(v_packages_1462_);
v___x_1467_ = lean_nat_dec_lt(v___x_1342_, v___x_1466_);
if (v___x_1467_ == 0)
{
lean_dec_ref_known(v_toUpdate_1316_, 5);
lean_dec_ref(v_packages_1462_);
v_packagesDir_x3f_1404_ = v_packagesDir_x3f_1461_;
v___y_1405_ = v_snd_1465_;
v___y_1406_ = v_a_1318_;
goto v___jp_1403_;
}
else
{
lean_object* v___x_1468_; size_t v___x_1469_; size_t v___x_1470_; lean_object* v___y_1471_; uint8_t v___y_1472_; 
v___x_1468_ = lean_box(0);
v___x_1469_ = ((size_t)0ULL);
v___x_1470_ = lean_usize_of_nat(v___x_1466_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_1316_, v_packages_1462_, v___x_1469_, v___x_1470_, v___x_1468_, v_snd_1465_);
v___y_1471_ = _res.v0;
v___y_1472_ = _res.v1;
}
lean_dec_ref(v_packages_1462_);
lean_dec_ref_known(v_toUpdate_1316_, 5);
if (v___y_1472_ == 0)
{
lean_object* v_snd_1473_; 
v_snd_1473_ = lean_ctor_get(v___y_1471_, 1);
lean_inc(v_snd_1473_);
lean_dec(v___y_1471_);
v_packagesDir_x3f_1404_ = v_packagesDir_x3f_1461_;
v___y_1405_ = v_snd_1473_;
v___y_1406_ = v_a_1318_;
goto v___jp_1403_;
}
else
{
lean_dec(v_packagesDir_x3f_1461_);
struct lean_results_1 _res = {v___y_1471_, v___y_1472_};
return _res;
}
}
}
else
{
lean_object* v_snd_1474_; 
lean_dec_ref(v_packages_1462_);
v_snd_1474_ = lean_ctor_get(v___y_1463_, 1);
lean_inc(v_snd_1474_);
lean_dec(v___y_1463_);
v_packagesDir_x3f_1404_ = v_packagesDir_x3f_1461_;
v___y_1405_ = v_snd_1474_;
v___y_1406_ = v_a_1318_;
goto v___jp_1403_;
}
}
else
{
lean_dec_ref(v_packages_1462_);
lean_dec(v_packagesDir_x3f_1461_);
lean_dec(v_toUpdate_1316_);
struct lean_results_1 _res = {v___y_1463_, v___y_1464_};
return _res;
}
}
}
v___jp_1477_:
{
uint8_t v___x_1479_; 
v___x_1479_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_1479_ == 0)
{
v_fst_1424_ = v_val_1478_;
v_snd_1425_ = v_a_1317_;
goto v___jp_1423_;
}
else
{
lean_object* v___x_1480_; size_t v___x_1481_; size_t v___x_1482_; lean_object* v___y_1483_; uint8_t v___y_1484_; 
v___x_1480_ = lean_box(0);
v___x_1481_ = ((size_t)0ULL);
v___x_1482_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_1476_, v___x_1481_, v___x_1482_, v___x_1480_, v_a_1318_);
v___y_1483_ = _res.v0;
v___y_1484_ = _res.v1;
}
if (v___y_1484_ == 0)
{
lean_dec(v___y_1483_);
v_fst_1424_ = v_val_1478_;
v_snd_1425_ = v_a_1317_;
goto v___jp_1423_;
}
else
{
uint8_t v_tag_1485_; 
lean_dec_ref(v_val_1478_);
lean_dec_ref(v_rootName_1422_);
lean_dec(v_a_1317_);
lean_dec(v_toUpdate_1316_);
v_tag_1485_ = 1;
struct lean_results_1 _res = {v___y_1483_, v_tag_1485_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___boxed(lean_object* v_ws_1490_, lean_object* v_toUpdate_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_){
_start:
{
lean_object* v_res_1495_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_reuseManifest(v_ws_1490_, v_toUpdate_1491_, v_a_1492_, v_a_1493_);
v_res_1495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1495_, 0, _res.v0);
}
lean_dec_ref(v_a_1493_);
lean_dec_ref(v_ws_1490_);
return v_res_1495_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0(lean_object* v_as_1496_, size_t v_sz_1497_, size_t v_i_1498_, lean_object* v_b_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(v_as_1496_, v_sz_1497_, v_i_1498_, v_b_1499_, v___y_1500_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___boxed(lean_object* v_as_1505_, lean_object* v_sz_1506_, lean_object* v_i_1507_, lean_object* v_b_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_){
_start:
{
size_t v_sz_boxed_1512_; size_t v_i_boxed_1513_; lean_object* v_res_1514_; 
v_sz_boxed_1512_ = lean_unbox_usize(v_sz_1506_);
lean_dec(v_sz_1506_);
v_i_boxed_1513_ = lean_unbox_usize(v_i_1507_);
lean_dec(v_i_1507_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0(v_as_1505_, v_sz_boxed_1512_, v_i_boxed_1513_, v_b_1508_, v___y_1509_, v___y_1510_);
v_res_1514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1514_, 0, _res.v0);
}
lean_dec_ref(v___y_1510_);
lean_dec_ref(v_as_1505_);
return v_res_1514_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4(lean_object* v_toUpdate_1515_, lean_object* v_as_1516_, size_t v_i_1517_, size_t v_stop_1518_, lean_object* v_b_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_1515_, v_as_1516_, v_i_1517_, v_stop_1518_, v_b_1519_, v___y_1520_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___boxed(lean_object* v_toUpdate_1525_, lean_object* v_as_1526_, lean_object* v_i_1527_, lean_object* v_stop_1528_, lean_object* v_b_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_){
_start:
{
size_t v_i_boxed_1533_; size_t v_stop_boxed_1534_; lean_object* v_res_1535_; 
v_i_boxed_1533_ = lean_unbox_usize(v_i_1527_);
lean_dec(v_i_1527_);
v_stop_boxed_1534_ = lean_unbox_usize(v_stop_1528_);
lean_dec(v_stop_1528_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4(v_toUpdate_1525_, v_as_1526_, v_i_boxed_1533_, v_stop_boxed_1534_, v_b_1529_, v___y_1530_, v___y_1531_);
v_res_1535_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1535_, 0, _res.v0);
}
lean_dec_ref(v___y_1531_);
lean_dec_ref(v_as_1526_);
lean_dec(v_toUpdate_1525_);
return v_res_1535_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(lean_object* v_dep_1536_, lean_object* v_as_1537_, size_t v_i_1538_, size_t v_stop_1539_, lean_object* v_b_1540_, lean_object* v___y_1541_){
_start:
{
lean_object* v_fst_1544_; lean_object* v_snd_1545_; lean_object* v___y_1551_; lean_object* v_name_1552_; uint8_t v___x_1555_; 
v___x_1555_ = lean_usize_dec_eq(v_i_1538_, v_stop_1539_);
if (v___x_1555_ == 0)
{
lean_object* v___x_1556_; lean_object* v_name_1557_; lean_object* v_scope_1558_; lean_object* v_configFile_1559_; lean_object* v_manifestFile_x3f_1560_; lean_object* v_src_1561_; lean_object* v___x_1563_; uint8_t v_isShared_1564_; uint8_t v_isSharedCheck_1588_; 
v___x_1556_ = lean_array_uget(v_as_1537_, v_i_1538_);
v_name_1557_ = lean_ctor_get(v___x_1556_, 0);
v_scope_1558_ = lean_ctor_get(v___x_1556_, 1);
v_configFile_1559_ = lean_ctor_get(v___x_1556_, 2);
v_manifestFile_x3f_1560_ = lean_ctor_get(v___x_1556_, 3);
v_src_1561_ = lean_ctor_get(v___x_1556_, 4);
v_isSharedCheck_1588_ = !lean_is_exclusive(v___x_1556_);
if (v_isSharedCheck_1588_ == 0)
{
v___x_1563_ = v___x_1556_;
v_isShared_1564_ = v_isSharedCheck_1588_;
goto v_resetjp_1562_;
}
else
{
lean_inc(v_src_1561_);
lean_inc(v_manifestFile_x3f_1560_);
lean_inc(v_configFile_1559_);
lean_inc(v_scope_1558_);
lean_inc(v_name_1557_);
lean_dec(v___x_1556_);
v___x_1563_ = lean_box(0);
v_isShared_1564_ = v_isSharedCheck_1588_;
goto v_resetjp_1562_;
}
v_resetjp_1562_:
{
uint8_t v___x_1565_; 
v___x_1565_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_name_1557_, v___y_1541_);
if (v___x_1565_ == 0)
{
uint8_t v___x_1566_; 
v___x_1566_ = 1;
if (lean_ptr_tag(v_src_1561_) == 0)
{
uint8_t v_copy_1567_; 
v_copy_1567_ = lean_ctor_get_uint8(v_src_1561_, sizeof(void*)*1);
if (v_copy_1567_ == 0)
{
lean_object* v_dir_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1580_; 
v_dir_1568_ = lean_ctor_get(v_src_1561_, 0);
v_isSharedCheck_1580_ = !lean_is_exclusive(v_src_1561_);
if (v_isSharedCheck_1580_ == 0)
{
v___x_1570_ = v_src_1561_;
v_isShared_1571_ = v_isSharedCheck_1580_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_dir_1568_);
lean_dec(v_src_1561_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1580_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v_relPkgDir_1572_; lean_object* v___x_1573_; lean_object* v___x_1575_; 
v_relPkgDir_1572_ = lean_ctor_get(v_dep_1536_, 1);
lean_inc_ref(v_relPkgDir_1572_);
v___x_1573_ = l_Lake_joinRelative(v_relPkgDir_1572_, v_dir_1568_);
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 0, v___x_1573_);
v___x_1575_ = v___x_1570_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1579_; 
v_reuseFailAlloc_1579_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1579_, 0, v___x_1573_);
lean_ctor_set_uint8(v_reuseFailAlloc_1579_, sizeof(void*)*1, v_copy_1567_);
v___x_1575_ = v_reuseFailAlloc_1579_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
lean_object* v___x_1577_; 
lean_inc(v_name_1557_);
if (v_isShared_1564_ == 0)
{
lean_ctor_set(v___x_1563_, 4, v___x_1575_);
v___x_1577_ = v___x_1563_;
goto v_reusejp_1576_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v_name_1557_);
lean_ctor_set(v_reuseFailAlloc_1578_, 1, v_scope_1558_);
lean_ctor_set(v_reuseFailAlloc_1578_, 2, v_configFile_1559_);
lean_ctor_set(v_reuseFailAlloc_1578_, 3, v_manifestFile_x3f_1560_);
lean_ctor_set(v_reuseFailAlloc_1578_, 4, v___x_1575_);
v___x_1577_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1576_;
}
v_reusejp_1576_:
{
lean_ctor_set_uint8(v___x_1577_, sizeof(void*)*5, v___x_1566_);
v___y_1551_ = v___x_1577_;
v_name_1552_ = v_name_1557_;
goto v___jp_1550_;
}
}
}
}
else
{
lean_object* v___x_1582_; 
lean_inc(v_name_1557_);
if (v_isShared_1564_ == 0)
{
v___x_1582_ = v___x_1563_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v_name_1557_);
lean_ctor_set(v_reuseFailAlloc_1583_, 1, v_scope_1558_);
lean_ctor_set(v_reuseFailAlloc_1583_, 2, v_configFile_1559_);
lean_ctor_set(v_reuseFailAlloc_1583_, 3, v_manifestFile_x3f_1560_);
lean_ctor_set(v_reuseFailAlloc_1583_, 4, v_src_1561_);
v___x_1582_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
lean_ctor_set_uint8(v___x_1582_, sizeof(void*)*5, v___x_1566_);
v___y_1551_ = v___x_1582_;
v_name_1552_ = v_name_1557_;
goto v___jp_1550_;
}
}
}
else
{
lean_object* v___x_1585_; 
lean_inc(v_name_1557_);
if (v_isShared_1564_ == 0)
{
v___x_1585_ = v___x_1563_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1586_; 
v_reuseFailAlloc_1586_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1586_, 0, v_name_1557_);
lean_ctor_set(v_reuseFailAlloc_1586_, 1, v_scope_1558_);
lean_ctor_set(v_reuseFailAlloc_1586_, 2, v_configFile_1559_);
lean_ctor_set(v_reuseFailAlloc_1586_, 3, v_manifestFile_x3f_1560_);
lean_ctor_set(v_reuseFailAlloc_1586_, 4, v_src_1561_);
v___x_1585_ = v_reuseFailAlloc_1586_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
lean_ctor_set_uint8(v___x_1585_, sizeof(void*)*5, v___x_1566_);
v___y_1551_ = v___x_1585_;
v_name_1552_ = v_name_1557_;
goto v___jp_1550_;
}
}
}
else
{
lean_object* v___x_1587_; 
lean_del_object(v___x_1563_);
lean_dec_ref(v_src_1561_);
lean_dec(v_manifestFile_x3f_1560_);
lean_dec_ref(v_configFile_1559_);
lean_dec_ref(v_scope_1558_);
lean_dec(v_name_1557_);
v___x_1587_ = lean_box(0);
v_fst_1544_ = v___x_1587_;
v_snd_1545_ = v___y_1541_;
goto v___jp_1543_;
}
}
}
else
{
lean_object* v___x_1589_; uint8_t v_tag_1590_; 
lean_dec_ref(v_dep_1536_);
v___x_1589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1589_, 0, v_b_1540_);
lean_ctor_set(v___x_1589_, 1, v___y_1541_);
v_tag_1590_ = 0;
struct lean_results_1 _res = {v___x_1589_, v_tag_1590_};
return _res;
}
v___jp_1543_:
{
size_t v___x_1546_; size_t v___x_1547_; 
v___x_1546_ = ((size_t)1ULL);
v___x_1547_ = lean_usize_add(v_i_1538_, v___x_1546_);
v_i_1538_ = v___x_1547_;
v_b_1540_ = v_fst_1544_;
v___y_1541_ = v_snd_1545_;
goto _start;
}
v___jp_1550_:
{
lean_object* v___x_1553_; lean_object* v___x_1554_; 
v___x_1553_ = lean_box(0);
v___x_1554_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1552_, v___y_1551_, v___y_1541_);
v_fst_1544_ = v___x_1553_;
v_snd_1545_ = v___x_1554_;
goto v___jp_1543_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg___boxed(lean_object* v_dep_1591_, lean_object* v_as_1592_, lean_object* v_i_1593_, lean_object* v_stop_1594_, lean_object* v_b_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_){
_start:
{
size_t v_i_boxed_1598_; size_t v_stop_boxed_1599_; lean_object* v_res_1600_; 
v_i_boxed_1598_ = lean_unbox_usize(v_i_1593_);
lean_dec(v_i_1593_);
v_stop_boxed_1599_ = lean_unbox_usize(v_stop_1594_);
lean_dec(v_stop_1594_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1591_, v_as_1592_, v_i_boxed_1598_, v_stop_boxed_1599_, v_b_1595_, v___y_1596_);
v_res_1600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1600_, 0, _res.v0);
}
lean_dec_ref(v_as_1592_);
return v_res_1600_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(lean_object* v_dep_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_){
_start:
{
lean_object* v_manifestEntry_1607_; lean_object* v_pkgDir_1608_; lean_object* v_name_1609_; lean_object* v_manifestFile_x3f_1610_; lean_object* v___y_1612_; lean_object* v_fst_1613_; lean_object* v_snd_1614_; lean_object* v___y_1650_; lean_object* v___y_1651_; lean_object* v___y_1652_; lean_object* v_val_1653_; lean_object* v___y_1663_; 
v_manifestEntry_1607_ = lean_ctor_get(v_dep_1603_, 4);
v_pkgDir_1608_ = lean_ctor_get(v_dep_1603_, 0);
v_name_1609_ = lean_ctor_get(v_manifestEntry_1607_, 0);
v_manifestFile_x3f_1610_ = lean_ctor_get(v_manifestEntry_1607_, 3);
if (!lean_is_scalar(v_manifestFile_x3f_1610_))
{
lean_object* v_val_1672_; lean_object* v___x_1673_; 
v_val_1672_ = lean_ctor_get(v_manifestFile_x3f_1610_, 0);
lean_inc(v_val_1672_);
lean_inc_ref(v_pkgDir_1608_);
v___x_1673_ = l_Lake_joinRelative(v_pkgDir_1608_, v_val_1672_);
v___y_1663_ = v___x_1673_;
goto v___jp_1662_;
}
else
{
lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1670_ = l_Lake_defaultManifestFile;
lean_inc_ref(v_pkgDir_1608_);
v___x_1671_ = l_Lake_joinRelative(v_pkgDir_1608_, v___x_1670_);
v___y_1663_ = v___x_1671_;
goto v___jp_1662_;
}
v___jp_1611_:
{
if (lean_ptr_tag(v_fst_1613_) == 0)
{
lean_object* v_a_1615_; 
lean_inc(v_name_1609_);
lean_dec_ref(v_dep_1603_);
v_a_1615_ = lean_ctor_get(v_fst_1613_, 0);
lean_inc(v_a_1615_);
lean_dec_ref_known(v_fst_1613_, 1);
if (lean_obj_tag(v_a_1615_) == 11)
{
uint8_t v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; uint8_t v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; uint8_t v_tag_1625_; 
lean_dec_ref_known(v_a_1615_, 2);
v___x_1616_ = 0;
v___x_1617_ = l_Lean_Name_toString(v_name_1609_, v___x_1616_);
v___x_1618_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0));
v___x_1619_ = lean_string_append(v___x_1617_, v___x_1618_);
v___x_1620_ = lean_string_append(v___x_1619_, v___y_1612_);
lean_dec_ref(v___y_1612_);
v___x_1621_ = 2;
v___x_1622_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1622_, 0, v___x_1620_);
lean_ctor_set_uint8(v___x_1622_, sizeof(void*)*1, v___x_1621_);
lean_inc_ref(v_a_1605_);
v___x_1623_ = lean_apply_2(v_a_1605_, v___x_1622_, lean_box(0));
v___x_1624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1624_, 0, v___x_1623_);
lean_ctor_set(v___x_1624_, 1, v_snd_1614_);
v_tag_1625_ = 0;
struct lean_results_1 _res = {v___x_1624_, v_tag_1625_};
return _res;
}
else
{
uint8_t v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; uint8_t v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; uint8_t v_tag_1636_; 
lean_dec_ref(v___y_1612_);
v___x_1626_ = 0;
v___x_1627_ = l_Lean_Name_toString(v_name_1609_, v___x_1626_);
v___x_1628_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1));
v___x_1629_ = lean_string_append(v___x_1627_, v___x_1628_);
v___x_1630_ = lean_io_error_to_string(v_a_1615_);
v___x_1631_ = lean_string_append(v___x_1629_, v___x_1630_);
lean_dec_ref(v___x_1630_);
v___x_1632_ = 2;
v___x_1633_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1633_, 0, v___x_1631_);
lean_ctor_set_uint8(v___x_1633_, sizeof(void*)*1, v___x_1632_);
lean_inc_ref(v_a_1605_);
v___x_1634_ = lean_apply_2(v_a_1605_, v___x_1633_, lean_box(0));
v___x_1635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1635_, 0, v___x_1634_);
lean_ctor_set(v___x_1635_, 1, v_snd_1614_);
v_tag_1636_ = 0;
struct lean_results_1 _res = {v___x_1635_, v_tag_1636_};
return _res;
}
}
else
{
lean_object* v_a_1637_; lean_object* v_packages_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; uint8_t v___x_1642_; 
lean_dec_ref(v___y_1612_);
v_a_1637_ = lean_ctor_get(v_fst_1613_, 0);
lean_inc(v_a_1637_);
lean_dec_ref_known(v_fst_1613_, 1);
v_packages_1638_ = lean_ctor_get(v_a_1637_, 3);
lean_inc_ref(v_packages_1638_);
lean_dec(v_a_1637_);
v___x_1639_ = lean_unsigned_to_nat(0u);
v___x_1640_ = lean_array_get_size(v_packages_1638_);
v___x_1641_ = lean_box(0);
v___x_1642_ = lean_nat_dec_lt(v___x_1639_, v___x_1640_);
if (v___x_1642_ == 0)
{
lean_object* v___x_1643_; uint8_t v_tag_1644_; 
lean_dec_ref(v_packages_1638_);
lean_dec_ref(v_dep_1603_);
v___x_1643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1643_, 0, v___x_1641_);
lean_ctor_set(v___x_1643_, 1, v_snd_1614_);
v_tag_1644_ = 0;
struct lean_results_1 _res = {v___x_1643_, v_tag_1644_};
return _res;
}
else
{
size_t v___x_1645_; size_t v___x_1646_; lean_object* v___y_1647_; uint8_t v___y_1648_; 
v___x_1645_ = ((size_t)0ULL);
v___x_1646_ = lean_usize_of_nat(v___x_1640_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1603_, v_packages_1638_, v___x_1645_, v___x_1646_, v___x_1641_, v_snd_1614_);
v___y_1647_ = _res.v0;
v___y_1648_ = _res.v1;
}
lean_dec_ref(v_packages_1638_);
struct lean_results_1 _res = {v___y_1647_, v___y_1648_};
return _res;
}
}
}
v___jp_1649_:
{
lean_object* v___x_1654_; uint8_t v___x_1655_; 
v___x_1654_ = lean_array_get_size(v___y_1651_);
v___x_1655_ = lean_nat_dec_lt(v___y_1650_, v___x_1654_);
if (v___x_1655_ == 0)
{
v___y_1612_ = v___y_1652_;
v_fst_1613_ = v_val_1653_;
v_snd_1614_ = v_a_1604_;
goto v___jp_1611_;
}
else
{
lean_object* v___x_1656_; size_t v___x_1657_; size_t v___x_1658_; lean_object* v___y_1659_; uint8_t v___y_1660_; 
v___x_1656_ = lean_box(0);
v___x_1657_ = ((size_t)0ULL);
v___x_1658_ = lean_usize_of_nat(v___x_1654_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_1651_, v___x_1657_, v___x_1658_, v___x_1656_, v_a_1605_);
v___y_1659_ = _res.v0;
v___y_1660_ = _res.v1;
}
if (v___y_1660_ == 0)
{
lean_dec(v___y_1659_);
v___y_1612_ = v___y_1652_;
v_fst_1613_ = v_val_1653_;
v_snd_1614_ = v_a_1604_;
goto v___jp_1611_;
}
else
{
uint8_t v_tag_1661_; 
lean_dec_ref(v_val_1653_);
lean_dec_ref(v___y_1652_);
lean_dec(v_a_1604_);
lean_dec_ref(v_dep_1603_);
v_tag_1661_ = 1;
struct lean_results_1 _res = {v___y_1659_, v_tag_1661_};
return _res;
}
}
}
v___jp_1662_:
{
lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___y_1666_; uint8_t v___y_1667_; 
v___x_1664_ = lean_unsigned_to_nat(0u);
v___x_1665_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___y_1663_);
{
struct lean_results_1 _res = l_Lake_Manifest_load(v___y_1663_);
v___y_1666_ = _res.v0;
v___y_1667_ = _res.v1;
}
if (v___y_1667_ == 0)
{
lean_object* v___x_1668_; 
v___x_1668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1668_, 0, v___y_1666_);
v___y_1650_ = v___x_1664_;
v___y_1651_ = v___x_1665_;
v___y_1652_ = v___y_1663_;
v_val_1653_ = v___x_1668_;
goto v___jp_1649_;
}
else
{
lean_object* v___x_1669_; 
v___x_1669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1669_, 0, v___y_1666_);
v___y_1650_ = v___x_1664_;
v___y_1651_ = v___x_1665_;
v___y_1652_ = v___y_1663_;
v_val_1653_ = v___x_1669_;
goto v___jp_1649_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___boxed(lean_object* v_dep_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_, lean_object* v_a_1677_){
_start:
{
lean_object* v_res_1678_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v_dep_1674_, v_a_1675_, v_a_1676_);
v_res_1678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1678_, 0, _res.v0);
}
lean_dec_ref(v_a_1676_);
return v_res_1678_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0(lean_object* v_dep_1679_, lean_object* v_as_1680_, size_t v_i_1681_, size_t v_stop_1682_, lean_object* v_b_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1679_, v_as_1680_, v_i_1681_, v_stop_1682_, v_b_1683_, v___y_1684_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___boxed(lean_object* v_dep_1689_, lean_object* v_as_1690_, lean_object* v_i_1691_, lean_object* v_stop_1692_, lean_object* v_b_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_){
_start:
{
size_t v_i_boxed_1697_; size_t v_stop_boxed_1698_; lean_object* v_res_1699_; 
v_i_boxed_1697_ = lean_unbox_usize(v_i_1691_);
lean_dec(v_i_1691_);
v_stop_boxed_1698_ = lean_unbox_usize(v_stop_1692_);
lean_dec(v_stop_1692_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0(v_dep_1689_, v_as_1690_, v_i_boxed_1697_, v_stop_boxed_1698_, v_b_1693_, v___y_1694_, v___y_1695_);
v_res_1699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1699_, 0, _res.v0);
}
lean_dec_ref(v___y_1695_);
lean_dec_ref(v_as_1690_);
return v_res_1699_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(lean_object* v_ws_1701_, lean_object* v_pkg_1702_, lean_object* v_dep_1703_, lean_object* v_a_1704_, lean_object* v_a_1705_){
_start:
{
uint8_t v___y_1708_; lean_object* v___y_1709_; lean_object* v_name_1726_; lean_object* v___x_1727_; 
v_name_1726_ = lean_ctor_get(v_dep_1703_, 0);
v___x_1727_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_1704_, v_name_1726_);
if (lean_obj_tag(v___x_1727_) == 1)
{
lean_object* v_val_1728_; lean_object* v_lakeEnv_1729_; lean_object* v_packages_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v_config_1733_; lean_object* v_dir_1734_; lean_object* v_toWorkspaceConfig_1735_; lean_object* v___x_1736_; lean_object* v___y_1737_; uint8_t v___y_1738_; 
lean_dec_ref(v_dep_1703_);
lean_dec_ref(v_pkg_1702_);
v_val_1728_ = lean_ctor_get(v___x_1727_, 0);
lean_inc(v_val_1728_);
lean_dec_ref_known(v___x_1727_, 1);
v_lakeEnv_1729_ = lean_ctor_get(v_ws_1701_, 0);
lean_inc_ref(v_lakeEnv_1729_);
v_packages_1730_ = lean_ctor_get(v_ws_1701_, 4);
lean_inc_ref(v_packages_1730_);
lean_dec_ref(v_ws_1701_);
v___x_1731_ = lean_unsigned_to_nat(0u);
v___x_1732_ = lean_array_fget(v_packages_1730_, v___x_1731_);
lean_dec_ref(v_packages_1730_);
v_config_1733_ = lean_ctor_get(v___x_1732_, 6);
lean_inc_ref(v_config_1733_);
v_dir_1734_ = lean_ctor_get(v___x_1732_, 4);
lean_inc_ref(v_dir_1734_);
lean_dec(v___x_1732_);
v_toWorkspaceConfig_1735_ = lean_ctor_get(v_config_1733_, 0);
lean_inc_ref(v_toWorkspaceConfig_1735_);
lean_dec_ref(v_config_1733_);
v___x_1736_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1735_);
{
struct lean_results_1 _res = l_Lake_PackageEntry_materialize(v_val_1728_, v_lakeEnv_1729_, v_dir_1734_, v___x_1736_, v_a_1705_);
v___y_1737_ = _res.v0;
v___y_1738_ = _res.v1;
}
lean_dec_ref(v_lakeEnv_1729_);
if (v___y_1738_ == 0)
{
lean_object* v___x_1739_; uint8_t v_tag_1740_; 
v___x_1739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1739_, 0, v___y_1737_);
lean_ctor_set(v___x_1739_, 1, v_a_1704_);
v_tag_1740_ = 0;
struct lean_results_1 _res = {v___x_1739_, v_tag_1740_};
return _res;
}
else
{
uint8_t v_tag_1741_; 
lean_dec(v_a_1704_);
v_tag_1741_ = 1;
struct lean_results_1 _res = {v___y_1737_, v_tag_1741_};
return _res;
}
}
else
{
lean_object* v_wsIdx_1742_; lean_object* v_relDir_1743_; uint8_t v___y_1745_; lean_object* v___x_1749_; uint8_t v___x_1750_; 
lean_dec(v___x_1727_);
v_wsIdx_1742_ = lean_ctor_get(v_pkg_1702_, 0);
lean_inc(v_wsIdx_1742_);
v_relDir_1743_ = lean_ctor_get(v_pkg_1702_, 5);
lean_inc_ref(v_relDir_1743_);
lean_dec_ref(v_pkg_1702_);
v___x_1749_ = lean_unsigned_to_nat(0u);
v___x_1750_ = lean_nat_dec_eq(v_wsIdx_1742_, v___x_1749_);
lean_dec(v_wsIdx_1742_);
if (v___x_1750_ == 0)
{
uint8_t v___x_1751_; 
v___x_1751_ = 1;
v___y_1745_ = v___x_1751_;
goto v___jp_1744_;
}
else
{
uint8_t v___x_1752_; 
v___x_1752_ = 0;
v___y_1745_ = v___x_1752_;
goto v___jp_1744_;
}
v___jp_1744_:
{
lean_object* v___x_1746_; uint8_t v___x_1747_; 
v___x_1746_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0));
v___x_1747_ = lean_string_dec_eq(v_relDir_1743_, v___x_1746_);
if (v___x_1747_ == 0)
{
lean_object* v___x_1748_; 
v___x_1748_ = l_Lake_joinRelative(v_relDir_1743_, v___x_1746_);
v___y_1708_ = v___y_1745_;
v___y_1709_ = v___x_1748_;
goto v___jp_1707_;
}
else
{
v___y_1708_ = v___y_1745_;
v___y_1709_ = v_relDir_1743_;
goto v___jp_1707_;
}
}
}
v___jp_1707_:
{
lean_object* v_lakeEnv_1710_; lean_object* v_packages_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v_config_1714_; lean_object* v_dir_1715_; lean_object* v_toWorkspaceConfig_1716_; lean_object* v___x_1717_; lean_object* v___y_1718_; uint8_t v___y_1719_; 
v_lakeEnv_1710_ = lean_ctor_get(v_ws_1701_, 0);
lean_inc_ref(v_lakeEnv_1710_);
v_packages_1711_ = lean_ctor_get(v_ws_1701_, 4);
lean_inc_ref(v_packages_1711_);
lean_dec_ref(v_ws_1701_);
v___x_1712_ = lean_unsigned_to_nat(0u);
v___x_1713_ = lean_array_fget(v_packages_1711_, v___x_1712_);
lean_dec_ref(v_packages_1711_);
v_config_1714_ = lean_ctor_get(v___x_1713_, 6);
lean_inc_ref(v_config_1714_);
v_dir_1715_ = lean_ctor_get(v___x_1713_, 4);
lean_inc_ref(v_dir_1715_);
lean_dec(v___x_1713_);
v_toWorkspaceConfig_1716_ = lean_ctor_get(v_config_1714_, 0);
lean_inc_ref(v_toWorkspaceConfig_1716_);
lean_dec_ref(v_config_1714_);
v___x_1717_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1716_);
{
struct lean_results_1 _res = l_Lake_Dependency_materialize(v_dep_1703_, v___y_1708_, v_lakeEnv_1710_, v_dir_1715_, v___x_1717_, v___y_1709_, v_a_1705_);
v___y_1718_ = _res.v0;
v___y_1719_ = _res.v1;
}
if (v___y_1719_ == 0)
{
lean_object* v_manifestEntry_1720_; lean_object* v_name_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; uint8_t v_tag_1724_; 
v_manifestEntry_1720_ = lean_ctor_get(v___y_1718_, 4);
v_name_1721_ = lean_ctor_get(v_manifestEntry_1720_, 0);
lean_inc_ref(v_manifestEntry_1720_);
lean_inc(v_name_1721_);
v___x_1722_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1721_, v_manifestEntry_1720_, v_a_1704_);
v___x_1723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1723_, 0, v___y_1718_);
lean_ctor_set(v___x_1723_, 1, v___x_1722_);
v_tag_1724_ = 0;
struct lean_results_1 _res = {v___x_1723_, v_tag_1724_};
return _res;
}
else
{
uint8_t v_tag_1725_; 
lean_dec(v_a_1704_);
v_tag_1725_ = 1;
struct lean_results_1 _res = {v___y_1718_, v_tag_1725_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___boxed(lean_object* v_ws_1753_, lean_object* v_pkg_1754_, lean_object* v_dep_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_){
_start:
{
lean_object* v_res_1759_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_1753_, v_pkg_1754_, v_dep_1755_, v_a_1756_, v_a_1757_);
v_res_1759_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1759_, 0, _res.v0);
}
lean_dec_ref(v_a_1757_);
return v_res_1759_;
}
}
static uint32_t _init_l_Lake_restartCode(void){
_start:
{
uint32_t v___x_1760_; 
v___x_1760_ = 4;
return v___x_1760_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace(lean_object* v_src_1761_, lean_object* v_tc_x3f_1762_, uint8_t v_fixed_1763_, lean_object* v_self_1764_){
_start:
{
lean_object* v_clashes_1765_; lean_object* v___x_1767_; uint8_t v_isShared_1768_; uint8_t v_isSharedCheck_1772_; 
v_clashes_1765_ = lean_ctor_get(v_self_1764_, 2);
v_isSharedCheck_1772_ = !lean_is_exclusive(v_self_1764_);
if (v_isSharedCheck_1772_ == 0)
{
lean_object* v_unused_1773_; lean_object* v_unused_1774_; 
v_unused_1773_ = lean_ctor_get(v_self_1764_, 1);
lean_dec(v_unused_1773_);
v_unused_1774_ = lean_ctor_get(v_self_1764_, 0);
lean_dec(v_unused_1774_);
v___x_1767_ = v_self_1764_;
v_isShared_1768_ = v_isSharedCheck_1772_;
goto v_resetjp_1766_;
}
else
{
lean_inc(v_clashes_1765_);
lean_dec(v_self_1764_);
v___x_1767_ = lean_box(0);
v_isShared_1768_ = v_isSharedCheck_1772_;
goto v_resetjp_1766_;
}
v_resetjp_1766_:
{
lean_object* v___x_1770_; 
if (v_isShared_1768_ == 0)
{
lean_ctor_set(v___x_1767_, 1, v_tc_x3f_1762_);
lean_ctor_set(v___x_1767_, 0, v_src_1761_);
v___x_1770_ = v___x_1767_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v_src_1761_);
lean_ctor_set(v_reuseFailAlloc_1771_, 1, v_tc_x3f_1762_);
lean_ctor_set(v_reuseFailAlloc_1771_, 2, v_clashes_1765_);
v___x_1770_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
lean_ctor_set_uint8(v___x_1770_, sizeof(void*)*3, v_fixed_1763_);
return v___x_1770_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace___boxed(lean_object* v_src_1775_, lean_object* v_tc_x3f_1776_, lean_object* v_fixed_1777_, lean_object* v_self_1778_){
_start:
{
uint8_t v_fixed_boxed_1779_; lean_object* v_res_1780_; 
v_fixed_boxed_1779_ = lean_unbox(v_fixed_1777_);
v_res_1780_ = l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace(v_src_1775_, v_tc_x3f_1776_, v_fixed_boxed_1779_, v_self_1778_);
return v_res_1780_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash(lean_object* v_src_1781_, lean_object* v_ver_1782_, uint8_t v_fixed_1783_, lean_object* v_self_1784_){
_start:
{
lean_object* v_src_1785_; lean_object* v_tc_x3f_1786_; lean_object* v_clashes_1787_; uint8_t v_fixed_1788_; lean_object* v___x_1790_; uint8_t v_isShared_1791_; uint8_t v_isSharedCheck_1797_; 
v_src_1785_ = lean_ctor_get(v_self_1784_, 0);
v_tc_x3f_1786_ = lean_ctor_get(v_self_1784_, 1);
v_clashes_1787_ = lean_ctor_get(v_self_1784_, 2);
v_fixed_1788_ = lean_ctor_get_uint8(v_self_1784_, sizeof(void*)*3);
v_isSharedCheck_1797_ = !lean_is_exclusive(v_self_1784_);
if (v_isSharedCheck_1797_ == 0)
{
v___x_1790_ = v_self_1784_;
v_isShared_1791_ = v_isSharedCheck_1797_;
goto v_resetjp_1789_;
}
else
{
lean_inc(v_clashes_1787_);
lean_inc(v_tc_x3f_1786_);
lean_inc(v_src_1785_);
lean_dec(v_self_1784_);
v___x_1790_ = lean_box(0);
v_isShared_1791_ = v_isSharedCheck_1797_;
goto v_resetjp_1789_;
}
v_resetjp_1789_:
{
lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1795_; 
v___x_1792_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1792_, 0, v_src_1781_);
lean_ctor_set(v___x_1792_, 1, v_ver_1782_);
lean_ctor_set_uint8(v___x_1792_, sizeof(void*)*2, v_fixed_1783_);
v___x_1793_ = lean_array_push(v_clashes_1787_, v___x_1792_);
if (v_isShared_1791_ == 0)
{
lean_ctor_set(v___x_1790_, 2, v___x_1793_);
v___x_1795_ = v___x_1790_;
goto v_reusejp_1794_;
}
else
{
lean_object* v_reuseFailAlloc_1796_; 
v_reuseFailAlloc_1796_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1796_, 0, v_src_1785_);
lean_ctor_set(v_reuseFailAlloc_1796_, 1, v_tc_x3f_1786_);
lean_ctor_set(v_reuseFailAlloc_1796_, 2, v___x_1793_);
lean_ctor_set_uint8(v_reuseFailAlloc_1796_, sizeof(void*)*3, v_fixed_1788_);
v___x_1795_ = v_reuseFailAlloc_1796_;
goto v_reusejp_1794_;
}
v_reusejp_1794_:
{
return v___x_1795_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash___boxed(lean_object* v_src_1798_, lean_object* v_ver_1799_, lean_object* v_fixed_1800_, lean_object* v_self_1801_){
_start:
{
uint8_t v_fixed_boxed_1802_; lean_object* v_res_1803_; 
v_fixed_boxed_1802_ = lean_unbox(v_fixed_1800_);
v_res_1803_ = l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash(v_src_1798_, v_ver_1799_, v_fixed_boxed_1802_, v_self_1801_);
return v_res_1803_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(lean_object* v___x_1808_, lean_object* v_as_1809_, size_t v_i_1810_, size_t v_stop_1811_, lean_object* v_b_1812_){
_start:
{
uint8_t v___x_1813_; 
v___x_1813_ = lean_usize_dec_eq(v_i_1810_, v_stop_1811_);
if (v___x_1813_ == 0)
{
lean_object* v___x_1814_; lean_object* v_src_1815_; lean_object* v_ver_1816_; uint8_t v_fixed_1817_; lean_object* v___x_1818_; uint8_t v___x_1819_; lean_object* v___y_1821_; lean_object* v___y_1822_; lean_object* v___y_1823_; lean_object* v___y_1834_; 
v___x_1814_ = lean_array_uget_borrowed(v_as_1809_, v_i_1810_);
v_src_1815_ = lean_ctor_get(v___x_1814_, 0);
v_ver_1816_ = lean_ctor_get(v___x_1814_, 1);
v_fixed_1817_ = lean_ctor_get_uint8(v___x_1814_, sizeof(void*)*2);
v___x_1818_ = lean_unsigned_to_nat(0u);
v___x_1819_ = lean_nat_dec_lt(v___x_1818_, v___x_1808_);
if (v_fixed_1817_ == 0)
{
lean_object* v___x_1838_; 
v___x_1838_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_1834_ = v___x_1838_;
goto v___jp_1833_;
}
else
{
lean_object* v___x_1839_; 
v___x_1839_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_1834_ = v___x_1839_;
goto v___jp_1833_;
}
v___jp_1820_:
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; size_t v___x_1830_; size_t v___x_1831_; 
v___x_1824_ = lean_string_append(v___y_1822_, v___y_1823_);
lean_dec_ref(v___y_1823_);
v___x_1825_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_1826_ = lean_string_append(v___x_1824_, v___x_1825_);
lean_inc(v_src_1815_);
v___x_1827_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_src_1815_, v___x_1819_);
v___x_1828_ = lean_string_append(v___x_1826_, v___x_1827_);
lean_dec_ref(v___x_1827_);
v___x_1829_ = lean_string_append(v___x_1828_, v___y_1821_);
v___x_1830_ = ((size_t)1ULL);
v___x_1831_ = lean_usize_add(v_i_1810_, v___x_1830_);
v_i_1810_ = v___x_1831_;
v_b_1812_ = v___x_1829_;
goto _start;
}
v___jp_1833_:
{
lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v_toString_1837_; 
v___x_1835_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__1));
v___x_1836_ = lean_string_append(v_b_1812_, v___x_1835_);
v_toString_1837_ = lean_ctor_get(v_ver_1816_, 0);
lean_inc_ref(v_toString_1837_);
v___y_1821_ = v___y_1834_;
v___y_1822_ = v___x_1836_;
v___y_1823_ = v_toString_1837_;
goto v___jp_1820_;
}
}
else
{
return v_b_1812_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___boxed(lean_object* v___x_1840_, lean_object* v_as_1841_, lean_object* v_i_1842_, lean_object* v_stop_1843_, lean_object* v_b_1844_){
_start:
{
size_t v_i_boxed_1845_; size_t v_stop_boxed_1846_; lean_object* v_res_1847_; 
v_i_boxed_1845_ = lean_unbox_usize(v_i_1842_);
lean_dec(v_i_1842_);
v_stop_boxed_1846_ = lean_unbox_usize(v_stop_1843_);
lean_dec(v_stop_1843_);
v_res_1847_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(v___x_1840_, v_as_1841_, v_i_boxed_1845_, v_stop_boxed_1846_, v_b_1844_);
lean_dec_ref(v_as_1841_);
lean_dec(v___x_1840_);
return v_res_1847_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(lean_object* v___x_1848_, lean_object* v_as_1849_, size_t v_i_1850_, size_t v_stop_1851_, lean_object* v_b_1852_){
_start:
{
uint8_t v___x_1853_; 
v___x_1853_ = lean_usize_dec_eq(v_i_1850_, v_stop_1851_);
if (v___x_1853_ == 0)
{
lean_object* v___x_1854_; lean_object* v_src_1855_; lean_object* v_ver_1856_; uint8_t v_fixed_1857_; lean_object* v___x_1858_; uint8_t v___x_1859_; lean_object* v___y_1861_; lean_object* v___y_1862_; lean_object* v___y_1863_; lean_object* v___y_1874_; 
v___x_1854_ = lean_array_uget_borrowed(v_as_1849_, v_i_1850_);
v_src_1855_ = lean_ctor_get(v___x_1854_, 0);
v_ver_1856_ = lean_ctor_get(v___x_1854_, 1);
v_fixed_1857_ = lean_ctor_get_uint8(v___x_1854_, sizeof(void*)*2);
v___x_1858_ = lean_unsigned_to_nat(0u);
v___x_1859_ = lean_nat_dec_lt(v___x_1858_, v___x_1848_);
if (v_fixed_1857_ == 0)
{
lean_object* v___x_1878_; 
v___x_1878_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_1874_ = v___x_1878_;
goto v___jp_1873_;
}
else
{
lean_object* v___x_1879_; 
v___x_1879_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_1874_ = v___x_1879_;
goto v___jp_1873_;
}
v___jp_1860_:
{
lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; size_t v___x_1870_; size_t v___x_1871_; lean_object* v___x_1872_; 
v___x_1864_ = lean_string_append(v___y_1862_, v___y_1863_);
lean_dec_ref(v___y_1863_);
v___x_1865_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_1866_ = lean_string_append(v___x_1864_, v___x_1865_);
lean_inc(v_src_1855_);
v___x_1867_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_src_1855_, v___x_1859_);
v___x_1868_ = lean_string_append(v___x_1866_, v___x_1867_);
lean_dec_ref(v___x_1867_);
v___x_1869_ = lean_string_append(v___x_1868_, v___y_1861_);
v___x_1870_ = ((size_t)1ULL);
v___x_1871_ = lean_usize_add(v_i_1850_, v___x_1870_);
v___x_1872_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(v___x_1848_, v_as_1849_, v___x_1871_, v_stop_1851_, v___x_1869_);
return v___x_1872_;
}
v___jp_1873_:
{
lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v_toString_1877_; 
v___x_1875_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__1));
v___x_1876_ = lean_string_append(v_b_1852_, v___x_1875_);
v_toString_1877_ = lean_ctor_get(v_ver_1856_, 0);
lean_inc_ref(v_toString_1877_);
v___y_1861_ = v___y_1874_;
v___y_1862_ = v___x_1876_;
v___y_1863_ = v_toString_1877_;
goto v___jp_1860_;
}
}
else
{
return v_b_1852_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0___boxed(lean_object* v___x_1880_, lean_object* v_as_1881_, lean_object* v_i_1882_, lean_object* v_stop_1883_, lean_object* v_b_1884_){
_start:
{
size_t v_i_boxed_1885_; size_t v_stop_boxed_1886_; lean_object* v_res_1887_; 
v_i_boxed_1885_ = lean_unbox_usize(v_i_1882_);
lean_dec(v_i_1882_);
v_stop_boxed_1886_ = lean_unbox_usize(v_stop_1883_);
lean_dec(v_stop_1883_);
v_res_1887_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___x_1880_, v_as_1881_, v_i_boxed_1885_, v_stop_boxed_1886_, v_b_1884_);
lean_dec_ref(v_as_1881_);
lean_dec(v___x_1880_);
return v_res_1887_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(lean_object* v___x_1888_, lean_object* v_as_1889_, size_t v_i_1890_, size_t v_stop_1891_, lean_object* v_b_1892_, lean_object* v___y_1893_){
_start:
{
lean_object* v_a_1896_; uint8_t v___x_1901_; 
v___x_1901_ = lean_usize_dec_eq(v_i_1890_, v_stop_1891_);
if (v___x_1901_ == 0)
{
lean_object* v___x_1902_; lean_object* v_relPkgDir_1903_; lean_object* v_manifestEntry_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___y_1908_; uint8_t v___y_1909_; 
v___x_1902_ = lean_array_uget_borrowed(v_as_1889_, v_i_1890_);
v_relPkgDir_1903_ = lean_ctor_get(v___x_1902_, 1);
v_manifestEntry_1904_ = lean_ctor_get(v___x_1902_, 4);
lean_inc_ref(v_relPkgDir_1903_);
lean_inc_ref(v___x_1888_);
v___x_1905_ = l_Lake_joinRelative(v___x_1888_, v_relPkgDir_1903_);
v___x_1906_ = l_Lake_toolchainFileName;
v___x_1907_ = l_System_FilePath_join(v___x_1905_, v___x_1906_);
{
struct lean_results_1 _res = l_Lake_ToolchainVer_ofFile_x3f(v___x_1907_);
v___y_1908_ = _res.v0;
v___y_1909_ = _res.v1;
}
lean_dec_ref(v___x_1907_);
if (v___y_1909_ == 0)
{
if (lean_obj_tag(v___y_1908_) == 1)
{
lean_object* v_tc_x3f_1910_; 
v_tc_x3f_1910_ = lean_ctor_get(v_b_1892_, 1);
if (lean_obj_tag(v_tc_x3f_1910_) == 1)
{
lean_object* v_val_1911_; lean_object* v_src_1912_; lean_object* v_clashes_1913_; uint8_t v_fixed_1914_; lean_object* v_val_1915_; uint8_t v___x_1916_; 
v_val_1911_ = lean_ctor_get(v___y_1908_, 0);
v_src_1912_ = lean_ctor_get(v_b_1892_, 0);
v_clashes_1913_ = lean_ctor_get(v_b_1892_, 2);
v_fixed_1914_ = lean_ctor_get_uint8(v_b_1892_, sizeof(void*)*3);
v_val_1915_ = lean_ctor_get(v_tc_x3f_1910_, 0);
v___x_1916_ = l_Lake_MaterializedDep_fixedToolchain(v___x_1902_);
if (v___x_1916_ == 0)
{
uint8_t v___x_1922_; 
v___x_1922_ = l_Lake_ToolchainVer_ble(v_val_1911_, v_val_1915_);
if (v___x_1922_ == 0)
{
lean_object* v___x_1924_; uint8_t v_isShared_1925_; uint8_t v_isSharedCheck_1931_; 
lean_inc_ref(v_clashes_1913_);
lean_inc(v_src_1912_);
lean_inc_ref(v_tc_x3f_1910_);
v_isSharedCheck_1931_ = !lean_is_exclusive(v_b_1892_);
if (v_isSharedCheck_1931_ == 0)
{
lean_object* v_unused_1932_; lean_object* v_unused_1933_; lean_object* v_unused_1934_; 
v_unused_1932_ = lean_ctor_get(v_b_1892_, 2);
lean_dec(v_unused_1932_);
v_unused_1933_ = lean_ctor_get(v_b_1892_, 1);
lean_dec(v_unused_1933_);
v_unused_1934_ = lean_ctor_get(v_b_1892_, 0);
lean_dec(v_unused_1934_);
v___x_1924_ = v_b_1892_;
v_isShared_1925_ = v_isSharedCheck_1931_;
goto v_resetjp_1923_;
}
else
{
lean_dec(v_b_1892_);
v___x_1924_ = lean_box(0);
v_isShared_1925_ = v_isSharedCheck_1931_;
goto v_resetjp_1923_;
}
v_resetjp_1923_:
{
if (v_fixed_1914_ == 0)
{
uint8_t v___x_1926_; 
v___x_1926_ = l_Lake_ToolchainVer_blt(v_val_1915_, v_val_1911_);
if (v___x_1926_ == 0)
{
lean_inc(v_val_1911_);
lean_del_object(v___x_1924_);
lean_dec_ref_known(v___y_1908_, 1);
goto v___jp_1917_;
}
else
{
lean_object* v_name_1927_; lean_object* v___x_1929_; 
lean_dec(v_src_1912_);
lean_dec_ref_known(v_tc_x3f_1910_, 1);
v_name_1927_ = lean_ctor_get(v_manifestEntry_1904_, 0);
lean_inc(v_name_1927_);
if (v_isShared_1925_ == 0)
{
lean_ctor_set(v___x_1924_, 1, v___y_1908_);
lean_ctor_set(v___x_1924_, 0, v_name_1927_);
v___x_1929_ = v___x_1924_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1930_; 
v_reuseFailAlloc_1930_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1930_, 0, v_name_1927_);
lean_ctor_set(v_reuseFailAlloc_1930_, 1, v___y_1908_);
lean_ctor_set(v_reuseFailAlloc_1930_, 2, v_clashes_1913_);
v___x_1929_ = v_reuseFailAlloc_1930_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
lean_ctor_set_uint8(v___x_1929_, sizeof(void*)*3, v___x_1916_);
v_a_1896_ = v___x_1929_;
goto v___jp_1895_;
}
}
}
else
{
lean_inc(v_val_1911_);
lean_del_object(v___x_1924_);
lean_dec_ref_known(v___y_1908_, 1);
goto v___jp_1917_;
}
}
}
else
{
lean_dec_ref_known(v___y_1908_, 1);
v_a_1896_ = v_b_1892_;
goto v___jp_1895_;
}
}
else
{
if (v_fixed_1914_ == 0)
{
lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1949_; 
lean_inc_ref(v_clashes_1913_);
lean_inc(v_src_1912_);
lean_inc_ref(v_tc_x3f_1910_);
v_isSharedCheck_1949_ = !lean_is_exclusive(v_b_1892_);
if (v_isSharedCheck_1949_ == 0)
{
lean_object* v_unused_1950_; lean_object* v_unused_1951_; lean_object* v_unused_1952_; 
v_unused_1950_ = lean_ctor_get(v_b_1892_, 2);
lean_dec(v_unused_1950_);
v_unused_1951_ = lean_ctor_get(v_b_1892_, 1);
lean_dec(v_unused_1951_);
v_unused_1952_ = lean_ctor_get(v_b_1892_, 0);
lean_dec(v_unused_1952_);
v___x_1936_ = v_b_1892_;
v_isShared_1937_ = v_isSharedCheck_1949_;
goto v_resetjp_1935_;
}
else
{
lean_dec(v_b_1892_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1949_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
uint8_t v___x_1938_; 
v___x_1938_ = l_Lake_ToolchainVer_ble(v_val_1915_, v_val_1911_);
if (v___x_1938_ == 0)
{
lean_object* v_name_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1943_; 
lean_inc(v_val_1911_);
lean_dec_ref_known(v___y_1908_, 1);
v_name_1939_ = lean_ctor_get(v_manifestEntry_1904_, 0);
lean_inc(v_name_1939_);
v___x_1940_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1940_, 0, v_name_1939_);
lean_ctor_set(v___x_1940_, 1, v_val_1911_);
lean_ctor_set_uint8(v___x_1940_, sizeof(void*)*2, v___x_1916_);
v___x_1941_ = lean_array_push(v_clashes_1913_, v___x_1940_);
if (v_isShared_1937_ == 0)
{
lean_ctor_set(v___x_1936_, 2, v___x_1941_);
v___x_1943_ = v___x_1936_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v_src_1912_);
lean_ctor_set(v_reuseFailAlloc_1944_, 1, v_tc_x3f_1910_);
lean_ctor_set(v_reuseFailAlloc_1944_, 2, v___x_1941_);
lean_ctor_set_uint8(v_reuseFailAlloc_1944_, sizeof(void*)*3, v_fixed_1914_);
v___x_1943_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
v_a_1896_ = v___x_1943_;
goto v___jp_1895_;
}
}
else
{
lean_object* v_name_1945_; lean_object* v___x_1947_; 
lean_dec(v_src_1912_);
lean_dec_ref_known(v_tc_x3f_1910_, 1);
v_name_1945_ = lean_ctor_get(v_manifestEntry_1904_, 0);
lean_inc(v_name_1945_);
if (v_isShared_1937_ == 0)
{
lean_ctor_set(v___x_1936_, 1, v___y_1908_);
lean_ctor_set(v___x_1936_, 0, v_name_1945_);
v___x_1947_ = v___x_1936_;
goto v_reusejp_1946_;
}
else
{
lean_object* v_reuseFailAlloc_1948_; 
v_reuseFailAlloc_1948_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1948_, 0, v_name_1945_);
lean_ctor_set(v_reuseFailAlloc_1948_, 1, v___y_1908_);
lean_ctor_set(v_reuseFailAlloc_1948_, 2, v_clashes_1913_);
v___x_1947_ = v_reuseFailAlloc_1948_;
goto v_reusejp_1946_;
}
v_reusejp_1946_:
{
lean_ctor_set_uint8(v___x_1947_, sizeof(void*)*3, v___x_1916_);
v_a_1896_ = v___x_1947_;
goto v___jp_1895_;
}
}
}
}
else
{
uint8_t v___x_1953_; 
lean_inc_n(v_val_1911_, 2);
lean_dec_ref_known(v___y_1908_, 1);
lean_inc(v_val_1915_);
v___x_1953_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_1915_, v_val_1911_);
if (v___x_1953_ == 0)
{
lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1963_; 
lean_inc_ref(v_clashes_1913_);
lean_inc(v_src_1912_);
lean_inc_ref(v_tc_x3f_1910_);
v_isSharedCheck_1963_ = !lean_is_exclusive(v_b_1892_);
if (v_isSharedCheck_1963_ == 0)
{
lean_object* v_unused_1964_; lean_object* v_unused_1965_; lean_object* v_unused_1966_; 
v_unused_1964_ = lean_ctor_get(v_b_1892_, 2);
lean_dec(v_unused_1964_);
v_unused_1965_ = lean_ctor_get(v_b_1892_, 1);
lean_dec(v_unused_1965_);
v_unused_1966_ = lean_ctor_get(v_b_1892_, 0);
lean_dec(v_unused_1966_);
v___x_1955_ = v_b_1892_;
v_isShared_1956_ = v_isSharedCheck_1963_;
goto v_resetjp_1954_;
}
else
{
lean_dec(v_b_1892_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1963_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
lean_object* v_name_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1961_; 
v_name_1957_ = lean_ctor_get(v_manifestEntry_1904_, 0);
lean_inc(v_name_1957_);
v___x_1958_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1958_, 0, v_name_1957_);
lean_ctor_set(v___x_1958_, 1, v_val_1911_);
lean_ctor_set_uint8(v___x_1958_, sizeof(void*)*2, v___x_1916_);
v___x_1959_ = lean_array_push(v_clashes_1913_, v___x_1958_);
if (v_isShared_1956_ == 0)
{
lean_ctor_set(v___x_1955_, 2, v___x_1959_);
v___x_1961_ = v___x_1955_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v_src_1912_);
lean_ctor_set(v_reuseFailAlloc_1962_, 1, v_tc_x3f_1910_);
lean_ctor_set(v_reuseFailAlloc_1962_, 2, v___x_1959_);
lean_ctor_set_uint8(v_reuseFailAlloc_1962_, sizeof(void*)*3, v_fixed_1914_);
v___x_1961_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
v_a_1896_ = v___x_1961_;
goto v___jp_1895_;
}
}
}
else
{
lean_dec(v_val_1911_);
v_a_1896_ = v_b_1892_;
goto v___jp_1895_;
}
}
}
v___jp_1917_:
{
lean_object* v_name_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; 
v_name_1918_ = lean_ctor_get(v_manifestEntry_1904_, 0);
lean_inc(v_name_1918_);
v___x_1919_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1919_, 0, v_name_1918_);
lean_ctor_set(v___x_1919_, 1, v_val_1911_);
lean_ctor_set_uint8(v___x_1919_, sizeof(void*)*2, v___x_1916_);
v___x_1920_ = lean_array_push(v_clashes_1913_, v___x_1919_);
v___x_1921_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1921_, 0, v_src_1912_);
lean_ctor_set(v___x_1921_, 1, v_tc_x3f_1910_);
lean_ctor_set(v___x_1921_, 2, v___x_1920_);
lean_ctor_set_uint8(v___x_1921_, sizeof(void*)*3, v_fixed_1914_);
v_a_1896_ = v___x_1921_;
goto v___jp_1895_;
}
}
else
{
lean_object* v_clashes_1967_; lean_object* v___x_1969_; uint8_t v_isShared_1970_; uint8_t v_isSharedCheck_1976_; 
v_clashes_1967_ = lean_ctor_get(v_b_1892_, 2);
v_isSharedCheck_1976_ = !lean_is_exclusive(v_b_1892_);
if (v_isSharedCheck_1976_ == 0)
{
lean_object* v_unused_1977_; lean_object* v_unused_1978_; 
v_unused_1977_ = lean_ctor_get(v_b_1892_, 1);
lean_dec(v_unused_1977_);
v_unused_1978_ = lean_ctor_get(v_b_1892_, 0);
lean_dec(v_unused_1978_);
v___x_1969_ = v_b_1892_;
v_isShared_1970_ = v_isSharedCheck_1976_;
goto v_resetjp_1968_;
}
else
{
lean_inc(v_clashes_1967_);
lean_dec(v_b_1892_);
v___x_1969_ = lean_box(0);
v_isShared_1970_ = v_isSharedCheck_1976_;
goto v_resetjp_1968_;
}
v_resetjp_1968_:
{
lean_object* v_name_1971_; uint8_t v___x_1972_; lean_object* v___x_1974_; 
v_name_1971_ = lean_ctor_get(v_manifestEntry_1904_, 0);
v___x_1972_ = l_Lake_MaterializedDep_fixedToolchain(v___x_1902_);
lean_inc(v_name_1971_);
if (v_isShared_1970_ == 0)
{
lean_ctor_set(v___x_1969_, 1, v___y_1908_);
lean_ctor_set(v___x_1969_, 0, v_name_1971_);
v___x_1974_ = v___x_1969_;
goto v_reusejp_1973_;
}
else
{
lean_object* v_reuseFailAlloc_1975_; 
v_reuseFailAlloc_1975_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1975_, 0, v_name_1971_);
lean_ctor_set(v_reuseFailAlloc_1975_, 1, v___y_1908_);
lean_ctor_set(v_reuseFailAlloc_1975_, 2, v_clashes_1967_);
v___x_1974_ = v_reuseFailAlloc_1975_;
goto v_reusejp_1973_;
}
v_reusejp_1973_:
{
lean_ctor_set_uint8(v___x_1974_, sizeof(void*)*3, v___x_1972_);
v_a_1896_ = v___x_1974_;
goto v___jp_1895_;
}
}
}
}
else
{
lean_dec(v___y_1908_);
v_a_1896_ = v_b_1892_;
goto v___jp_1895_;
}
}
else
{
lean_object* v___x_1979_; uint8_t v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; uint8_t v_tag_1984_; 
lean_dec_ref(v_b_1892_);
lean_dec_ref(v___x_1888_);
v___x_1979_ = lean_io_error_to_string(v___y_1908_);
v___x_1980_ = 3;
v___x_1981_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1981_, 0, v___x_1979_);
lean_ctor_set_uint8(v___x_1981_, sizeof(void*)*1, v___x_1980_);
lean_inc_ref(v___y_1893_);
v___x_1982_ = lean_apply_2(v___y_1893_, v___x_1981_, lean_box(0));
v___x_1983_ = lean_box(0);
v_tag_1984_ = 1;
struct lean_results_1 _res = {v___x_1983_, v_tag_1984_};
return _res;
}
}
else
{
uint8_t v_tag_1985_; 
lean_dec_ref(v___x_1888_);
v_tag_1985_ = 0;
struct lean_results_1 _res = {v_b_1892_, v_tag_1985_};
return _res;
}
v___jp_1895_:
{
size_t v___x_1897_; size_t v___x_1898_; 
v___x_1897_ = ((size_t)1ULL);
v___x_1898_ = lean_usize_add(v_i_1890_, v___x_1897_);
v_i_1890_ = v___x_1898_;
v_b_1892_ = v_a_1896_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1___boxed(lean_object* v___x_1986_, lean_object* v_as_1987_, lean_object* v_i_1988_, lean_object* v_stop_1989_, lean_object* v_b_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_){
_start:
{
size_t v_i_boxed_1993_; size_t v_stop_boxed_1994_; lean_object* v_res_1995_; 
v_i_boxed_1993_ = lean_unbox_usize(v_i_1988_);
lean_dec(v_i_1988_);
v_stop_boxed_1994_ = lean_unbox_usize(v_stop_1989_);
lean_dec(v_stop_1989_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v___x_1986_, v_as_1987_, v_i_boxed_1993_, v_stop_boxed_1994_, v_b_1990_, v___y_1991_);
v_res_1995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1995_, 0, _res.v0);
}
lean_dec_ref(v___y_1991_);
lean_dec_ref(v_as_1987_);
return v_res_1995_;
}
}
static lean_object* _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7(void){
_start:
{
lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; 
v___x_2006_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__4));
v___x_2007_ = lean_unsigned_to_nat(4u);
v___x_2008_ = lean_mk_empty_array_with_capacity(v___x_2007_);
v___x_2009_ = lean_array_push(v___x_2008_, v___x_2006_);
return v___x_2009_;
}
}
static lean_object* _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8(void){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; 
v___x_2010_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__5));
v___x_2011_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7);
v___x_2012_ = lean_array_push(v___x_2011_, v___x_2010_);
return v___x_2012_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain(lean_object* v_ws_2033_, lean_object* v_rootDeps_2034_, lean_object* v_a_2035_){
_start:
{
lean_object* v___y_2038_; lean_object* v___y_2044_; lean_object* v___y_2045_; lean_object* v___y_2046_; lean_object* v___y_2051_; lean_object* v___y_2052_; lean_object* v___y_2053_; uint8_t v___y_2054_; lean_object* v___y_2055_; lean_object* v___y_2056_; lean_object* v___y_2057_; lean_object* v___y_2065_; lean_object* v___y_2066_; uint8_t v___y_2067_; lean_object* v___y_2068_; lean_object* v___y_2069_; lean_object* v___y_2070_; lean_object* v_lakeEnv_2073_; lean_object* v_lakeArgs_x3f_2074_; lean_object* v_packages_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v_baseName_2078_; lean_object* v_dir_2079_; lean_object* v_config_2080_; lean_object* v___x_2081_; lean_object* v_rootToolchainFile_2082_; lean_object* v___y_2084_; uint8_t v___y_2085_; uint8_t v___y_2086_; lean_object* v___y_2087_; lean_object* v___y_2176_; uint8_t v___y_2177_; lean_object* v___x_2181_; lean_object* v___y_2182_; uint8_t v___y_2183_; 
v_lakeEnv_2073_ = lean_ctor_get(v_ws_2033_, 0);
lean_inc_ref(v_lakeEnv_2073_);
v_lakeArgs_x3f_2074_ = lean_ctor_get(v_ws_2033_, 3);
lean_inc(v_lakeArgs_x3f_2074_);
v_packages_2075_ = lean_ctor_get(v_ws_2033_, 4);
lean_inc_ref(v_packages_2075_);
lean_dec_ref(v_ws_2033_);
v___x_2076_ = lean_unsigned_to_nat(0u);
v___x_2077_ = lean_array_fget(v_packages_2075_, v___x_2076_);
lean_dec_ref(v_packages_2075_);
v_baseName_2078_ = lean_ctor_get(v___x_2077_, 1);
lean_inc(v_baseName_2078_);
v_dir_2079_ = lean_ctor_get(v___x_2077_, 4);
lean_inc_ref_n(v_dir_2079_, 3);
v_config_2080_ = lean_ctor_get(v___x_2077_, 6);
lean_inc_ref(v_config_2080_);
lean_dec(v___x_2077_);
v___x_2081_ = l_Lake_toolchainFileName;
v_rootToolchainFile_2082_ = l_Lake_joinRelative(v_dir_2079_, v___x_2081_);
v___x_2181_ = l_System_FilePath_join(v_dir_2079_, v___x_2081_);
{
struct lean_results_1 _res = l_Lake_ToolchainVer_ofFile_x3f(v___x_2181_);
v___y_2182_ = _res.v0;
v___y_2183_ = _res.v1;
}
lean_dec_ref(v___x_2181_);
if (v___y_2183_ == 0)
{
lean_object* v_src_2185_; lean_object* v_tc_x3f_2186_; lean_object* v_clashes_2187_; uint8_t v_fixed_2188_; uint8_t v_fixedToolchain_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; uint8_t v___x_2210_; 
v_fixedToolchain_2207_ = lean_ctor_get_uint8(v_config_2080_, sizeof(void*)*29 + 6);
lean_dec_ref(v_config_2080_);
v___x_2208_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__19));
v___x_2209_ = lean_array_get_size(v_rootDeps_2034_);
v___x_2210_ = lean_nat_dec_lt(v___x_2076_, v___x_2209_);
if (v___x_2210_ == 0)
{
lean_dec_ref(v_dir_2079_);
lean_inc(v___y_2182_);
v_src_2185_ = v_baseName_2078_;
v_tc_x3f_2186_ = v___y_2182_;
v_clashes_2187_ = v___x_2208_;
v_fixed_2188_ = v_fixedToolchain_2207_;
goto v___jp_2184_;
}
else
{
lean_object* v___x_2211_; size_t v___x_2212_; size_t v___x_2213_; lean_object* v___y_2214_; uint8_t v___y_2215_; 
lean_inc(v___y_2182_);
v___x_2211_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2211_, 0, v_baseName_2078_);
lean_ctor_set(v___x_2211_, 1, v___y_2182_);
lean_ctor_set(v___x_2211_, 2, v___x_2208_);
lean_ctor_set_uint8(v___x_2211_, sizeof(void*)*3, v_fixedToolchain_2207_);
v___x_2212_ = ((size_t)0ULL);
v___x_2213_ = lean_usize_of_nat(v___x_2209_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v_dir_2079_, v_rootDeps_2034_, v___x_2212_, v___x_2213_, v___x_2211_, v_a_2035_);
v___y_2214_ = _res.v0;
v___y_2215_ = _res.v1;
}
if (v___y_2215_ == 0)
{
lean_object* v_src_2216_; lean_object* v_tc_x3f_2217_; lean_object* v_clashes_2218_; uint8_t v_fixed_2219_; 
v_src_2216_ = lean_ctor_get(v___y_2214_, 0);
lean_inc(v_src_2216_);
v_tc_x3f_2217_ = lean_ctor_get(v___y_2214_, 1);
lean_inc(v_tc_x3f_2217_);
v_clashes_2218_ = lean_ctor_get(v___y_2214_, 2);
lean_inc_ref(v_clashes_2218_);
v_fixed_2219_ = lean_ctor_get_uint8(v___y_2214_, sizeof(void*)*3);
lean_dec(v___y_2214_);
v_src_2185_ = v_src_2216_;
v_tc_x3f_2186_ = v_tc_x3f_2217_;
v_clashes_2187_ = v_clashes_2218_;
v_fixed_2188_ = v_fixed_2219_;
goto v___jp_2184_;
}
else
{
uint8_t v_tag_2220_; 
lean_dec(v___y_2182_);
lean_dec_ref(v_rootToolchainFile_2082_);
lean_dec(v_lakeArgs_x3f_2074_);
lean_dec_ref(v_lakeEnv_2073_);
v_tag_2220_ = 1;
struct lean_results_1 _res = {v___y_2214_, v_tag_2220_};
return _res;
}
}
v___jp_2184_:
{
lean_object* v___x_2189_; uint8_t v___x_2190_; 
v___x_2189_ = lean_array_get_size(v_clashes_2187_);
v___x_2190_ = lean_nat_dec_lt(v___x_2076_, v___x_2189_);
if (v___x_2190_ == 0)
{
lean_dec_ref(v_clashes_2187_);
lean_dec(v_src_2185_);
if (lean_obj_tag(v_tc_x3f_2186_) == 1)
{
if (!lean_is_scalar(v___y_2182_))
{
lean_object* v_val_2192_; lean_object* v_val_2193_; uint8_t v___x_2194_; 
v_val_2192_ = lean_ctor_get(v_tc_x3f_2186_, 0);
lean_inc_n(v_val_2192_, 2);
lean_dec_ref_known(v_tc_x3f_2186_, 1);
v_val_2193_ = lean_ctor_get(v___y_2182_, 0);
lean_inc(v_val_2193_);
lean_dec_ref_known(v___y_2182_, 1);
v___x_2194_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_2193_, v_val_2192_);
if (v___x_2194_ == 0)
{
v___y_2176_ = v_val_2192_;
v___y_2177_ = v___x_2194_;
goto v___jp_2175_;
}
else
{
lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; uint8_t v_tag_2198_; 
lean_dec(v_val_2192_);
lean_dec_ref(v_rootToolchainFile_2082_);
lean_dec(v_lakeArgs_x3f_2074_);
lean_dec_ref(v_lakeEnv_2073_);
v___x_2195_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15));
lean_inc_ref(v_a_2035_);
v___x_2196_ = lean_apply_2(v_a_2035_, v___x_2195_, lean_box(0));
v___x_2197_ = lean_box(0);
v_tag_2198_ = 0;
struct lean_results_1 _res = {v___x_2197_, v_tag_2198_};
return _res;
}
}
else
{
lean_object* v_val_2191_; 
v_val_2191_ = lean_ctor_get(v_tc_x3f_2186_, 0);
lean_inc(v_val_2191_);
lean_dec_ref_known(v_tc_x3f_2186_, 1);
v___y_2176_ = v_val_2191_;
v___y_2177_ = v___x_2190_;
goto v___jp_2175_;
}
}
else
{
lean_object* v___x_2199_; lean_object* v___x_2200_; uint8_t v_tag_2201_; 
lean_dec(v_tc_x3f_2186_);
lean_dec(v___y_2182_);
lean_dec_ref(v_rootToolchainFile_2082_);
lean_dec(v_lakeArgs_x3f_2074_);
lean_dec_ref(v_lakeEnv_2073_);
v___x_2199_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__17));
lean_inc_ref(v_a_2035_);
v___x_2200_ = lean_apply_2(v_a_2035_, v___x_2199_, lean_box(0));
v_tag_2201_ = 0;
struct lean_results_1 _res = {v___x_2200_, v_tag_2201_};
return _res;
}
}
else
{
lean_dec(v___y_2182_);
lean_dec_ref(v_rootToolchainFile_2082_);
lean_dec(v_lakeArgs_x3f_2074_);
lean_dec_ref(v_lakeEnv_2073_);
if (lean_obj_tag(v_tc_x3f_2186_) == 1)
{
if (v_fixed_2188_ == 0)
{
lean_object* v_val_2202_; lean_object* v___x_2203_; 
v_val_2202_ = lean_ctor_get(v_tc_x3f_2186_, 0);
lean_inc(v_val_2202_);
lean_dec_ref_known(v_tc_x3f_2186_, 1);
v___x_2203_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_2065_ = v___x_2189_;
v___y_2066_ = v_src_2185_;
v___y_2067_ = v___x_2190_;
v___y_2068_ = v_val_2202_;
v___y_2069_ = v_clashes_2187_;
v___y_2070_ = v___x_2203_;
goto v___jp_2064_;
}
else
{
lean_object* v_val_2204_; lean_object* v___x_2205_; 
v_val_2204_ = lean_ctor_get(v_tc_x3f_2186_, 0);
lean_inc(v_val_2204_);
lean_dec_ref_known(v_tc_x3f_2186_, 1);
v___x_2205_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_2065_ = v___x_2189_;
v___y_2066_ = v_src_2185_;
v___y_2067_ = v___x_2190_;
v___y_2068_ = v_val_2204_;
v___y_2069_ = v_clashes_2187_;
v___y_2070_ = v___x_2205_;
goto v___jp_2064_;
}
}
else
{
lean_object* v___x_2206_; 
lean_dec(v_tc_x3f_2186_);
lean_dec(v_src_2185_);
v___x_2206_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__18));
v___y_2044_ = v___x_2189_;
v___y_2045_ = v_clashes_2187_;
v___y_2046_ = v___x_2206_;
goto v___jp_2043_;
}
}
}
}
else
{
lean_object* v___x_2221_; uint8_t v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; uint8_t v_tag_2226_; 
lean_dec_ref(v_rootToolchainFile_2082_);
lean_dec_ref(v_config_2080_);
lean_dec_ref(v_dir_2079_);
lean_dec(v_baseName_2078_);
lean_dec(v_lakeArgs_x3f_2074_);
lean_dec_ref(v_lakeEnv_2073_);
v___x_2221_ = lean_io_error_to_string(v___y_2182_);
v___x_2222_ = 3;
v___x_2223_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2223_, 0, v___x_2221_);
lean_ctor_set_uint8(v___x_2223_, sizeof(void*)*1, v___x_2222_);
lean_inc_ref(v_a_2035_);
v___x_2224_ = lean_apply_2(v_a_2035_, v___x_2223_, lean_box(0));
v___x_2225_ = lean_box(0);
v_tag_2226_ = 1;
struct lean_results_1 _res = {v___x_2225_, v_tag_2226_};
return _res;
}
v___jp_2037_:
{
uint8_t v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; uint8_t v_tag_2042_; 
v___x_2039_ = 2;
v___x_2040_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2040_, 0, v___y_2038_);
lean_ctor_set_uint8(v___x_2040_, sizeof(void*)*1, v___x_2039_);
lean_inc_ref(v_a_2035_);
v___x_2041_ = lean_apply_2(v_a_2035_, v___x_2040_, lean_box(0));
v_tag_2042_ = 0;
struct lean_results_1 _res = {v___x_2041_, v_tag_2042_};
return _res;
}
v___jp_2043_:
{
size_t v___x_2047_; size_t v___x_2048_; lean_object* v___x_2049_; 
v___x_2047_ = ((size_t)0ULL);
v___x_2048_ = lean_usize_of_nat(v___y_2044_);
v___x_2049_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___y_2044_, v___y_2045_, v___x_2047_, v___x_2048_, v___y_2046_);
lean_dec_ref(v___y_2045_);
lean_dec(v___y_2044_);
v___y_2038_ = v___x_2049_;
goto v___jp_2037_;
}
v___jp_2050_:
{
lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
lean_inc_ref(v___y_2053_);
v___x_2058_ = lean_string_append(v___y_2053_, v___y_2057_);
lean_dec_ref(v___y_2057_);
v___x_2059_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_2060_ = lean_string_append(v___x_2058_, v___x_2059_);
v___x_2061_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_2052_, v___y_2054_);
v___x_2062_ = lean_string_append(v___x_2060_, v___x_2061_);
lean_dec_ref(v___x_2061_);
v___x_2063_ = lean_string_append(v___x_2062_, v___y_2056_);
if (v___y_2054_ == 0)
{
lean_dec_ref(v___y_2055_);
lean_dec(v___y_2051_);
v___y_2038_ = v___x_2063_;
goto v___jp_2037_;
}
else
{
v___y_2044_ = v___y_2051_;
v___y_2045_ = v___y_2055_;
v___y_2046_ = v___x_2063_;
goto v___jp_2043_;
}
}
v___jp_2064_:
{
lean_object* v___x_2071_; lean_object* v_toString_2072_; 
v___x_2071_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__0));
v_toString_2072_ = lean_ctor_get(v___y_2068_, 0);
lean_inc_ref(v_toString_2072_);
lean_dec_ref(v___y_2068_);
v___y_2051_ = v___y_2065_;
v___y_2052_ = v___y_2066_;
v___y_2053_ = v___x_2071_;
v___y_2054_ = v___y_2067_;
v___y_2055_ = v___y_2069_;
v___y_2056_ = v___y_2070_;
v___y_2057_ = v_toString_2072_;
goto v___jp_2050_;
}
v___jp_2083_:
{
lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; uint8_t v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___y_2094_; uint8_t v___y_2095_; 
lean_inc_ref(v___y_2084_);
v___x_2088_ = lean_string_append(v___y_2084_, v___y_2087_);
v___x_2089_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_2090_ = lean_string_append(v___x_2088_, v___x_2089_);
v___x_2091_ = 1;
v___x_2092_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2092_, 0, v___x_2090_);
lean_ctor_set_uint8(v___x_2092_, sizeof(void*)*1, v___x_2091_);
lean_inc_ref(v_a_2035_);
v___x_2093_ = lean_apply_2(v_a_2035_, v___x_2092_, lean_box(0));
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_rootToolchainFile_2082_, v___y_2087_);
v___y_2094_ = _res.v0;
v___y_2095_ = _res.v1;
}
lean_dec_ref(v_rootToolchainFile_2082_);
if (v___y_2095_ == 0)
{
lean_dec(v___y_2094_);
if (lean_obj_tag(v_lakeArgs_x3f_2074_) == 1)
{
lean_object* v_elan_x3f_2096_; 
v_elan_x3f_2096_ = lean_ctor_get(v_lakeEnv_2073_, 2);
if (lean_obj_tag(v_elan_x3f_2096_) == 1)
{
lean_object* v_val_2097_; lean_object* v_val_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v_elan_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; 
v_val_2097_ = lean_ctor_get(v_lakeArgs_x3f_2074_, 0);
lean_inc(v_val_2097_);
lean_dec_ref_known(v_lakeArgs_x3f_2074_, 1);
v_val_2098_ = lean_ctor_get(v_elan_x3f_2096_, 0);
v___x_2099_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2));
lean_inc_ref(v_a_2035_);
v___x_2100_ = lean_apply_2(v_a_2035_, v___x_2099_, lean_box(0));
v___x_2101_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3));
v_elan_2102_ = lean_ctor_get(v_val_2098_, 1);
lean_inc_ref(v_elan_2102_);
v___x_2103_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6));
v___x_2104_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8);
v___x_2105_ = lean_array_push(v___x_2104_, v___y_2087_);
v___x_2106_ = lean_array_push(v___x_2105_, v___x_2103_);
v___x_2107_ = l_Array_append___redArg(v___x_2106_, v_val_2097_);
lean_dec(v_val_2097_);
v___x_2108_ = lean_box(0);
v___x_2109_ = l_Lake_Env_noToolchainVars(v_lakeEnv_2073_);
v___x_2110_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_2110_, 0, v___x_2101_);
lean_ctor_set(v___x_2110_, 1, v_elan_2102_);
lean_ctor_set(v___x_2110_, 2, v___x_2107_);
lean_ctor_set(v___x_2110_, 3, v___x_2108_);
lean_ctor_set(v___x_2110_, 4, v___x_2109_);
lean_ctor_set_uint8(v___x_2110_, sizeof(void*)*5, v___y_2086_);
lean_ctor_set_uint8(v___x_2110_, sizeof(void*)*5 + 1, v___y_2085_);
v___x_2111_ = lean_io_process_spawn(v___x_2110_);
if (lean_ptr_tag(v___x_2111_) == 0)
{
lean_object* v_a_2112_; lean_object* v___y_2113_; uint8_t v___y_2114_; 
v_a_2112_ = lean_ctor_get(v___x_2111_, 0);
lean_inc(v_a_2112_);
lean_dec_ref_known(v___x_2111_, 1);
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v___x_2101_, v_a_2112_);
v___y_2113_ = _res.v0;
v___y_2114_ = _res.v1;
}
lean_dec(v_a_2112_);
if (v___y_2114_ == 0)
{
uint32_t v___x_2115_; uint8_t v___x_2116_; uint32_t v___x_2117_; lean_object* v___x_2118_; 
v___x_2115_ = lean_unbox_uint32(v___y_2113_);
lean_dec(v___y_2113_);
v___x_2116_ = lean_uint32_to_uint8(v___x_2115_);
v___x_2117_ = 2000;
v___x_2118_ = lean_io_exit(v___x_2116_, v___x_2117_);
if (lean_ptr_tag(v___x_2118_) == 0)
{
lean_object* v_a_2119_; uint8_t v_tag_2120_; 
v_a_2119_ = lean_ctor_get(v___x_2118_, 0);
lean_inc(v_a_2119_);
lean_dec_ref_known(v___x_2118_, 1);
v_tag_2120_ = 0;
struct lean_results_1 _res = {v_a_2119_, v_tag_2120_};
return _res;
}
else
{
lean_object* v_a_2121_; lean_object* v___x_2122_; uint8_t v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; uint8_t v_tag_2127_; 
v_a_2121_ = lean_ctor_get(v___x_2118_, 0);
lean_inc(v_a_2121_);
lean_dec_ref_known(v___x_2118_, 1);
v___x_2122_ = lean_io_error_to_string(v_a_2121_);
v___x_2123_ = 3;
v___x_2124_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2124_, 0, v___x_2122_);
lean_ctor_set_uint8(v___x_2124_, sizeof(void*)*1, v___x_2123_);
lean_inc_ref(v_a_2035_);
v___x_2125_ = lean_apply_2(v_a_2035_, v___x_2124_, lean_box(0));
v___x_2126_ = lean_box(0);
v_tag_2127_ = 1;
struct lean_results_1 _res = {v___x_2126_, v_tag_2127_};
return _res;
}
}
else
{
lean_object* v___x_2128_; uint8_t v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; uint8_t v_tag_2133_; 
v___x_2128_ = lean_io_error_to_string(v___y_2113_);
v___x_2129_ = 3;
v___x_2130_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2130_, 0, v___x_2128_);
lean_ctor_set_uint8(v___x_2130_, sizeof(void*)*1, v___x_2129_);
lean_inc_ref(v_a_2035_);
v___x_2131_ = lean_apply_2(v_a_2035_, v___x_2130_, lean_box(0));
v___x_2132_ = lean_box(0);
v_tag_2133_ = 1;
struct lean_results_1 _res = {v___x_2132_, v_tag_2133_};
return _res;
}
}
else
{
lean_object* v_a_2134_; lean_object* v___x_2135_; uint8_t v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; uint8_t v_tag_2140_; 
v_a_2134_ = lean_ctor_get(v___x_2111_, 0);
lean_inc(v_a_2134_);
lean_dec_ref_known(v___x_2111_, 1);
v___x_2135_ = lean_io_error_to_string(v_a_2134_);
v___x_2136_ = 3;
v___x_2137_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2137_, 0, v___x_2135_);
lean_ctor_set_uint8(v___x_2137_, sizeof(void*)*1, v___x_2136_);
lean_inc_ref(v_a_2035_);
v___x_2138_ = lean_apply_2(v_a_2035_, v___x_2137_, lean_box(0));
v___x_2139_ = lean_box(0);
v_tag_2140_ = 1;
struct lean_results_1 _res = {v___x_2139_, v_tag_2140_};
return _res;
}
}
else
{
lean_object* v___x_2141_; lean_object* v___x_2142_; uint8_t v___x_2143_; uint32_t v___x_2144_; lean_object* v___x_2145_; 
lean_dec_ref_known(v_lakeArgs_x3f_2074_, 1);
lean_dec_ref(v___y_2087_);
lean_dec_ref(v_lakeEnv_2073_);
v___x_2141_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10));
lean_inc_ref(v_a_2035_);
v___x_2142_ = lean_apply_2(v_a_2035_, v___x_2141_, lean_box(0));
v___x_2143_ = 4;
v___x_2144_ = 2000;
v___x_2145_ = lean_io_exit(v___x_2143_, v___x_2144_);
if (lean_ptr_tag(v___x_2145_) == 0)
{
lean_object* v_a_2146_; uint8_t v_tag_2147_; 
v_a_2146_ = lean_ctor_get(v___x_2145_, 0);
lean_inc(v_a_2146_);
lean_dec_ref_known(v___x_2145_, 1);
v_tag_2147_ = 0;
struct lean_results_1 _res = {v_a_2146_, v_tag_2147_};
return _res;
}
else
{
lean_object* v_a_2148_; lean_object* v___x_2149_; uint8_t v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; uint8_t v_tag_2154_; 
v_a_2148_ = lean_ctor_get(v___x_2145_, 0);
lean_inc(v_a_2148_);
lean_dec_ref_known(v___x_2145_, 1);
v___x_2149_ = lean_io_error_to_string(v_a_2148_);
v___x_2150_ = 3;
v___x_2151_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2151_, 0, v___x_2149_);
lean_ctor_set_uint8(v___x_2151_, sizeof(void*)*1, v___x_2150_);
lean_inc_ref(v_a_2035_);
v___x_2152_ = lean_apply_2(v_a_2035_, v___x_2151_, lean_box(0));
v___x_2153_ = lean_box(0);
v_tag_2154_ = 1;
struct lean_results_1 _res = {v___x_2153_, v_tag_2154_};
return _res;
}
}
}
else
{
lean_object* v___x_2155_; lean_object* v___x_2156_; uint8_t v___x_2157_; uint32_t v___x_2158_; lean_object* v___x_2159_; 
lean_dec_ref(v___y_2087_);
lean_dec(v_lakeArgs_x3f_2074_);
lean_dec_ref(v_lakeEnv_2073_);
v___x_2155_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12));
lean_inc_ref(v_a_2035_);
v___x_2156_ = lean_apply_2(v_a_2035_, v___x_2155_, lean_box(0));
v___x_2157_ = 4;
v___x_2158_ = 2000;
v___x_2159_ = lean_io_exit(v___x_2157_, v___x_2158_);
if (lean_ptr_tag(v___x_2159_) == 0)
{
lean_object* v_a_2160_; uint8_t v_tag_2161_; 
v_a_2160_ = lean_ctor_get(v___x_2159_, 0);
lean_inc(v_a_2160_);
lean_dec_ref_known(v___x_2159_, 1);
v_tag_2161_ = 0;
struct lean_results_1 _res = {v_a_2160_, v_tag_2161_};
return _res;
}
else
{
lean_object* v_a_2162_; lean_object* v___x_2163_; uint8_t v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; uint8_t v_tag_2168_; 
v_a_2162_ = lean_ctor_get(v___x_2159_, 0);
lean_inc(v_a_2162_);
lean_dec_ref_known(v___x_2159_, 1);
v___x_2163_ = lean_io_error_to_string(v_a_2162_);
v___x_2164_ = 3;
v___x_2165_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2165_, 0, v___x_2163_);
lean_ctor_set_uint8(v___x_2165_, sizeof(void*)*1, v___x_2164_);
lean_inc_ref(v_a_2035_);
v___x_2166_ = lean_apply_2(v_a_2035_, v___x_2165_, lean_box(0));
v___x_2167_ = lean_box(0);
v_tag_2168_ = 1;
struct lean_results_1 _res = {v___x_2167_, v_tag_2168_};
return _res;
}
}
}
else
{
lean_object* v___x_2169_; uint8_t v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; uint8_t v_tag_2174_; 
lean_dec_ref(v___y_2087_);
lean_dec(v_lakeArgs_x3f_2074_);
lean_dec_ref(v_lakeEnv_2073_);
v___x_2169_ = lean_io_error_to_string(v___y_2094_);
v___x_2170_ = 3;
v___x_2171_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2171_, 0, v___x_2169_);
lean_ctor_set_uint8(v___x_2171_, sizeof(void*)*1, v___x_2170_);
lean_inc_ref(v_a_2035_);
v___x_2172_ = lean_apply_2(v_a_2035_, v___x_2171_, lean_box(0));
v___x_2173_ = lean_box(0);
v_tag_2174_ = 1;
struct lean_results_1 _res = {v___x_2173_, v_tag_2174_};
return _res;
}
}
v___jp_2175_:
{
uint8_t v___x_2178_; lean_object* v___x_2179_; lean_object* v_toString_2180_; 
v___x_2178_ = 1;
v___x_2179_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13));
v_toString_2180_ = lean_ctor_get(v___y_2176_, 0);
lean_inc_ref(v_toString_2180_);
lean_dec_ref(v___y_2176_);
v___y_2084_ = v___x_2179_;
v___y_2085_ = v___y_2177_;
v___y_2086_ = v___x_2178_;
v___y_2087_ = v_toString_2180_;
goto v___jp_2083_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___boxed(lean_object* v_ws_2227_, lean_object* v_rootDeps_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_){
_start:
{
lean_object* v_res_2231_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain(v_ws_2227_, v_rootDeps_2228_, v_a_2229_);
v_res_2231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2231_, 0, _res.v0);
}
lean_dec_ref(v_a_2229_);
lean_dec_ref(v_rootDeps_2228_);
return v_res_2231_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep(lean_object* v_pkg_2232_, lean_object* v_dep_2233_, lean_object* v_ws_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_){
_start:
{
lean_object* v___y_2238_; uint8_t v___y_2239_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_2234_, v_pkg_2232_, v_dep_2233_, v_a_2235_, v_a_2236_);
v___y_2238_ = _res.v0;
v___y_2239_ = _res.v1;
}
if (v___y_2239_ == 0)
{
lean_object* v_fst_2240_; lean_object* v_snd_2241_; lean_object* v___y_2242_; uint8_t v___y_2243_; 
v_fst_2240_ = lean_ctor_get(v___y_2238_, 0);
lean_inc_n(v_fst_2240_, 2);
v_snd_2241_ = lean_ctor_get(v___y_2238_, 1);
lean_inc(v_snd_2241_);
lean_dec(v___y_2238_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v_fst_2240_, v_snd_2241_, v_a_2236_);
v___y_2242_ = _res.v0;
v___y_2243_ = _res.v1;
}
if (v___y_2243_ == 0)
{
lean_object* v_snd_2244_; lean_object* v___x_2246_; uint8_t v_isShared_2247_; uint8_t v_isSharedCheck_2252_; 
v_snd_2244_ = lean_ctor_get(v___y_2242_, 1);
v_isSharedCheck_2252_ = !lean_is_exclusive(v___y_2242_);
if (v_isSharedCheck_2252_ == 0)
{
lean_object* v_unused_2253_; 
v_unused_2253_ = lean_ctor_get(v___y_2242_, 0);
lean_dec(v_unused_2253_);
v___x_2246_ = v___y_2242_;
v_isShared_2247_ = v_isSharedCheck_2252_;
goto v_resetjp_2245_;
}
else
{
lean_inc(v_snd_2244_);
lean_dec(v___y_2242_);
v___x_2246_ = lean_box(0);
v_isShared_2247_ = v_isSharedCheck_2252_;
goto v_resetjp_2245_;
}
v_resetjp_2245_:
{
lean_object* v___x_2249_; 
if (v_isShared_2247_ == 0)
{
lean_ctor_set(v___x_2246_, 0, v_fst_2240_);
v___x_2249_ = v___x_2246_;
goto v_reusejp_2248_;
}
else
{
lean_object* v_reuseFailAlloc_2251_; 
v_reuseFailAlloc_2251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2251_, 0, v_fst_2240_);
lean_ctor_set(v_reuseFailAlloc_2251_, 1, v_snd_2244_);
v___x_2249_ = v_reuseFailAlloc_2251_;
goto v_reusejp_2248_;
}
v_reusejp_2248_:
{
uint8_t v_tag_2250_; 
v_tag_2250_ = 0;
struct lean_results_1 _res = {v___x_2249_, v_tag_2250_};
return _res;
}
}
}
else
{
uint8_t v_tag_2254_; 
lean_dec(v_fst_2240_);
v_tag_2254_ = 1;
struct lean_results_1 _res = {v___y_2242_, v_tag_2254_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2238_, v___y_2239_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep___boxed(lean_object* v_pkg_2255_, lean_object* v_dep_2256_, lean_object* v_ws_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_){
_start:
{
lean_object* v_res_2261_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep(v_pkg_2255_, v_dep_2256_, v_ws_2257_, v_a_2258_, v_a_2259_);
v_res_2261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2261_, 0, _res.v0);
}
lean_dec_ref(v_a_2259_);
return v_res_2261_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(lean_object* v___y_2262_, lean_object* v_ws_2263_, lean_object* v_pkg_2264_, lean_object* v_dep_2265_, lean_object* v_a_2266_){
_start:
{
uint8_t v___y_2269_; lean_object* v___y_2270_; lean_object* v_name_2287_; lean_object* v___x_2288_; 
v_name_2287_ = lean_ctor_get(v_dep_2265_, 0);
v___x_2288_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_2266_, v_name_2287_);
if (lean_obj_tag(v___x_2288_) == 1)
{
lean_object* v_val_2289_; lean_object* v_lakeEnv_2290_; lean_object* v_packages_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v_config_2294_; lean_object* v_dir_2295_; lean_object* v_toWorkspaceConfig_2296_; lean_object* v___x_2297_; lean_object* v___y_2298_; uint8_t v___y_2299_; 
lean_dec_ref(v_dep_2265_);
lean_dec_ref(v_pkg_2264_);
v_val_2289_ = lean_ctor_get(v___x_2288_, 0);
lean_inc(v_val_2289_);
lean_dec_ref_known(v___x_2288_, 1);
v_lakeEnv_2290_ = lean_ctor_get(v_ws_2263_, 0);
lean_inc_ref(v_lakeEnv_2290_);
v_packages_2291_ = lean_ctor_get(v_ws_2263_, 4);
lean_inc_ref(v_packages_2291_);
lean_dec_ref(v_ws_2263_);
v___x_2292_ = lean_unsigned_to_nat(0u);
v___x_2293_ = lean_array_fget(v_packages_2291_, v___x_2292_);
lean_dec_ref(v_packages_2291_);
v_config_2294_ = lean_ctor_get(v___x_2293_, 6);
lean_inc_ref(v_config_2294_);
v_dir_2295_ = lean_ctor_get(v___x_2293_, 4);
lean_inc_ref(v_dir_2295_);
lean_dec(v___x_2293_);
v_toWorkspaceConfig_2296_ = lean_ctor_get(v_config_2294_, 0);
lean_inc_ref(v_toWorkspaceConfig_2296_);
lean_dec_ref(v_config_2294_);
v___x_2297_ = l_System_FilePath_normalize(v_toWorkspaceConfig_2296_);
{
struct lean_results_1 _res = l_Lake_PackageEntry_materialize(v_val_2289_, v_lakeEnv_2290_, v_dir_2295_, v___x_2297_, v___y_2262_);
v___y_2298_ = _res.v0;
v___y_2299_ = _res.v1;
}
lean_dec_ref(v_lakeEnv_2290_);
if (v___y_2299_ == 0)
{
lean_object* v___x_2300_; uint8_t v_tag_2301_; 
v___x_2300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2300_, 0, v___y_2298_);
lean_ctor_set(v___x_2300_, 1, v_a_2266_);
v_tag_2301_ = 0;
struct lean_results_1 _res = {v___x_2300_, v_tag_2301_};
return _res;
}
else
{
uint8_t v_tag_2302_; 
lean_dec(v_a_2266_);
v_tag_2302_ = 1;
struct lean_results_1 _res = {v___y_2298_, v_tag_2302_};
return _res;
}
}
else
{
lean_object* v_wsIdx_2303_; lean_object* v_relDir_2304_; uint8_t v___y_2306_; lean_object* v___x_2310_; uint8_t v___x_2311_; 
lean_dec(v___x_2288_);
v_wsIdx_2303_ = lean_ctor_get(v_pkg_2264_, 0);
lean_inc(v_wsIdx_2303_);
v_relDir_2304_ = lean_ctor_get(v_pkg_2264_, 5);
lean_inc_ref(v_relDir_2304_);
lean_dec_ref(v_pkg_2264_);
v___x_2310_ = lean_unsigned_to_nat(0u);
v___x_2311_ = lean_nat_dec_eq(v_wsIdx_2303_, v___x_2310_);
lean_dec(v_wsIdx_2303_);
if (v___x_2311_ == 0)
{
uint8_t v___x_2312_; 
v___x_2312_ = 1;
v___y_2306_ = v___x_2312_;
goto v___jp_2305_;
}
else
{
uint8_t v___x_2313_; 
v___x_2313_ = 0;
v___y_2306_ = v___x_2313_;
goto v___jp_2305_;
}
v___jp_2305_:
{
lean_object* v___x_2307_; uint8_t v___x_2308_; 
v___x_2307_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0));
v___x_2308_ = lean_string_dec_eq(v_relDir_2304_, v___x_2307_);
if (v___x_2308_ == 0)
{
lean_object* v___x_2309_; 
v___x_2309_ = l_Lake_joinRelative(v_relDir_2304_, v___x_2307_);
v___y_2269_ = v___y_2306_;
v___y_2270_ = v___x_2309_;
goto v___jp_2268_;
}
else
{
v___y_2269_ = v___y_2306_;
v___y_2270_ = v_relDir_2304_;
goto v___jp_2268_;
}
}
}
v___jp_2268_:
{
lean_object* v_lakeEnv_2271_; lean_object* v_packages_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v_config_2275_; lean_object* v_dir_2276_; lean_object* v_toWorkspaceConfig_2277_; lean_object* v___x_2278_; lean_object* v___y_2279_; uint8_t v___y_2280_; 
v_lakeEnv_2271_ = lean_ctor_get(v_ws_2263_, 0);
lean_inc_ref(v_lakeEnv_2271_);
v_packages_2272_ = lean_ctor_get(v_ws_2263_, 4);
lean_inc_ref(v_packages_2272_);
lean_dec_ref(v_ws_2263_);
v___x_2273_ = lean_unsigned_to_nat(0u);
v___x_2274_ = lean_array_fget(v_packages_2272_, v___x_2273_);
lean_dec_ref(v_packages_2272_);
v_config_2275_ = lean_ctor_get(v___x_2274_, 6);
lean_inc_ref(v_config_2275_);
v_dir_2276_ = lean_ctor_get(v___x_2274_, 4);
lean_inc_ref(v_dir_2276_);
lean_dec(v___x_2274_);
v_toWorkspaceConfig_2277_ = lean_ctor_get(v_config_2275_, 0);
lean_inc_ref(v_toWorkspaceConfig_2277_);
lean_dec_ref(v_config_2275_);
v___x_2278_ = l_System_FilePath_normalize(v_toWorkspaceConfig_2277_);
{
struct lean_results_1 _res = l_Lake_Dependency_materialize(v_dep_2265_, v___y_2269_, v_lakeEnv_2271_, v_dir_2276_, v___x_2278_, v___y_2270_, v___y_2262_);
v___y_2279_ = _res.v0;
v___y_2280_ = _res.v1;
}
if (v___y_2280_ == 0)
{
lean_object* v_manifestEntry_2281_; lean_object* v_name_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; uint8_t v_tag_2285_; 
v_manifestEntry_2281_ = lean_ctor_get(v___y_2279_, 4);
v_name_2282_ = lean_ctor_get(v_manifestEntry_2281_, 0);
lean_inc_ref(v_manifestEntry_2281_);
lean_inc(v_name_2282_);
v___x_2283_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_2282_, v_manifestEntry_2281_, v_a_2266_);
v___x_2284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2284_, 0, v___y_2279_);
lean_ctor_set(v___x_2284_, 1, v___x_2283_);
v_tag_2285_ = 0;
struct lean_results_1 _res = {v___x_2284_, v_tag_2285_};
return _res;
}
else
{
uint8_t v_tag_2286_; 
lean_dec(v_a_2266_);
v_tag_2286_ = 1;
struct lean_results_1 _res = {v___y_2279_, v_tag_2286_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0___boxed(lean_object* v___y_2314_, lean_object* v_ws_2315_, lean_object* v_pkg_2316_, lean_object* v_dep_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_){
_start:
{
lean_object* v_res_2320_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(v___y_2314_, v_ws_2315_, v_pkg_2316_, v_dep_2317_, v_a_2318_);
v_res_2320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2320_, 0, _res.v0);
}
lean_dec_ref(v___y_2314_);
return v_res_2320_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(lean_object* v___y_2321_, lean_object* v_dep_2322_, lean_object* v_a_2323_){
_start:
{
lean_object* v_manifestEntry_2325_; lean_object* v_pkgDir_2326_; lean_object* v_name_2327_; lean_object* v_manifestFile_x3f_2328_; lean_object* v___y_2330_; lean_object* v_fst_2331_; lean_object* v_snd_2332_; lean_object* v___y_2368_; lean_object* v___y_2369_; lean_object* v___y_2370_; lean_object* v_val_2371_; lean_object* v___y_2381_; 
v_manifestEntry_2325_ = lean_ctor_get(v_dep_2322_, 4);
v_pkgDir_2326_ = lean_ctor_get(v_dep_2322_, 0);
v_name_2327_ = lean_ctor_get(v_manifestEntry_2325_, 0);
v_manifestFile_x3f_2328_ = lean_ctor_get(v_manifestEntry_2325_, 3);
if (!lean_is_scalar(v_manifestFile_x3f_2328_))
{
lean_object* v_val_2390_; lean_object* v___x_2391_; 
v_val_2390_ = lean_ctor_get(v_manifestFile_x3f_2328_, 0);
lean_inc(v_val_2390_);
lean_inc_ref(v_pkgDir_2326_);
v___x_2391_ = l_Lake_joinRelative(v_pkgDir_2326_, v_val_2390_);
v___y_2381_ = v___x_2391_;
goto v___jp_2380_;
}
else
{
lean_object* v___x_2388_; lean_object* v___x_2389_; 
v___x_2388_ = l_Lake_defaultManifestFile;
lean_inc_ref(v_pkgDir_2326_);
v___x_2389_ = l_Lake_joinRelative(v_pkgDir_2326_, v___x_2388_);
v___y_2381_ = v___x_2389_;
goto v___jp_2380_;
}
v___jp_2329_:
{
if (lean_ptr_tag(v_fst_2331_) == 0)
{
lean_object* v_a_2333_; 
lean_inc(v_name_2327_);
lean_dec_ref(v_dep_2322_);
v_a_2333_ = lean_ctor_get(v_fst_2331_, 0);
lean_inc(v_a_2333_);
lean_dec_ref_known(v_fst_2331_, 1);
if (lean_obj_tag(v_a_2333_) == 11)
{
uint8_t v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; uint8_t v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; uint8_t v_tag_2343_; 
lean_dec_ref_known(v_a_2333_, 2);
v___x_2334_ = 0;
v___x_2335_ = l_Lean_Name_toString(v_name_2327_, v___x_2334_);
v___x_2336_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0));
v___x_2337_ = lean_string_append(v___x_2335_, v___x_2336_);
v___x_2338_ = lean_string_append(v___x_2337_, v___y_2330_);
lean_dec_ref(v___y_2330_);
v___x_2339_ = 2;
v___x_2340_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2340_, 0, v___x_2338_);
lean_ctor_set_uint8(v___x_2340_, sizeof(void*)*1, v___x_2339_);
v___x_2341_ = lean_apply_2(v___y_2321_, v___x_2340_, lean_box(0));
v___x_2342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2342_, 0, v___x_2341_);
lean_ctor_set(v___x_2342_, 1, v_snd_2332_);
v_tag_2343_ = 0;
struct lean_results_1 _res = {v___x_2342_, v_tag_2343_};
return _res;
}
else
{
uint8_t v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; uint8_t v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; uint8_t v_tag_2354_; 
lean_dec_ref(v___y_2330_);
v___x_2344_ = 0;
v___x_2345_ = l_Lean_Name_toString(v_name_2327_, v___x_2344_);
v___x_2346_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1));
v___x_2347_ = lean_string_append(v___x_2345_, v___x_2346_);
v___x_2348_ = lean_io_error_to_string(v_a_2333_);
v___x_2349_ = lean_string_append(v___x_2347_, v___x_2348_);
lean_dec_ref(v___x_2348_);
v___x_2350_ = 2;
v___x_2351_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2351_, 0, v___x_2349_);
lean_ctor_set_uint8(v___x_2351_, sizeof(void*)*1, v___x_2350_);
v___x_2352_ = lean_apply_2(v___y_2321_, v___x_2351_, lean_box(0));
v___x_2353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2353_, 0, v___x_2352_);
lean_ctor_set(v___x_2353_, 1, v_snd_2332_);
v_tag_2354_ = 0;
struct lean_results_1 _res = {v___x_2353_, v_tag_2354_};
return _res;
}
}
else
{
lean_object* v_a_2355_; lean_object* v_packages_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; uint8_t v___x_2360_; 
lean_dec_ref(v___y_2330_);
lean_dec_ref(v___y_2321_);
v_a_2355_ = lean_ctor_get(v_fst_2331_, 0);
lean_inc(v_a_2355_);
lean_dec_ref_known(v_fst_2331_, 1);
v_packages_2356_ = lean_ctor_get(v_a_2355_, 3);
lean_inc_ref(v_packages_2356_);
lean_dec(v_a_2355_);
v___x_2357_ = lean_unsigned_to_nat(0u);
v___x_2358_ = lean_array_get_size(v_packages_2356_);
v___x_2359_ = lean_box(0);
v___x_2360_ = lean_nat_dec_lt(v___x_2357_, v___x_2358_);
if (v___x_2360_ == 0)
{
lean_object* v___x_2361_; uint8_t v_tag_2362_; 
lean_dec_ref(v_packages_2356_);
lean_dec_ref(v_dep_2322_);
v___x_2361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2361_, 0, v___x_2359_);
lean_ctor_set(v___x_2361_, 1, v_snd_2332_);
v_tag_2362_ = 0;
struct lean_results_1 _res = {v___x_2361_, v_tag_2362_};
return _res;
}
else
{
size_t v___x_2363_; size_t v___x_2364_; lean_object* v___y_2365_; uint8_t v___y_2366_; 
v___x_2363_ = ((size_t)0ULL);
v___x_2364_ = lean_usize_of_nat(v___x_2358_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_2322_, v_packages_2356_, v___x_2363_, v___x_2364_, v___x_2359_, v_snd_2332_);
v___y_2365_ = _res.v0;
v___y_2366_ = _res.v1;
}
lean_dec_ref(v_packages_2356_);
struct lean_results_1 _res = {v___y_2365_, v___y_2366_};
return _res;
}
}
}
v___jp_2367_:
{
lean_object* v___x_2372_; uint8_t v___x_2373_; 
v___x_2372_ = lean_array_get_size(v___y_2369_);
v___x_2373_ = lean_nat_dec_lt(v___y_2368_, v___x_2372_);
if (v___x_2373_ == 0)
{
v___y_2330_ = v___y_2370_;
v_fst_2331_ = v_val_2371_;
v_snd_2332_ = v_a_2323_;
goto v___jp_2329_;
}
else
{
lean_object* v___x_2374_; size_t v___x_2375_; size_t v___x_2376_; lean_object* v___y_2377_; uint8_t v___y_2378_; 
v___x_2374_ = lean_box(0);
v___x_2375_ = ((size_t)0ULL);
v___x_2376_ = lean_usize_of_nat(v___x_2372_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_2369_, v___x_2375_, v___x_2376_, v___x_2374_, v___y_2321_);
v___y_2377_ = _res.v0;
v___y_2378_ = _res.v1;
}
if (v___y_2378_ == 0)
{
lean_dec(v___y_2377_);
v___y_2330_ = v___y_2370_;
v_fst_2331_ = v_val_2371_;
v_snd_2332_ = v_a_2323_;
goto v___jp_2329_;
}
else
{
uint8_t v_tag_2379_; 
lean_dec_ref(v_val_2371_);
lean_dec_ref(v___y_2370_);
lean_dec(v_a_2323_);
lean_dec_ref(v_dep_2322_);
lean_dec_ref(v___y_2321_);
v_tag_2379_ = 1;
struct lean_results_1 _res = {v___y_2377_, v_tag_2379_};
return _res;
}
}
}
v___jp_2380_:
{
lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___y_2384_; uint8_t v___y_2385_; 
v___x_2382_ = lean_unsigned_to_nat(0u);
v___x_2383_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___y_2381_);
{
struct lean_results_1 _res = l_Lake_Manifest_load(v___y_2381_);
v___y_2384_ = _res.v0;
v___y_2385_ = _res.v1;
}
if (v___y_2385_ == 0)
{
lean_object* v___x_2386_; 
v___x_2386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2386_, 0, v___y_2384_);
v___y_2368_ = v___x_2382_;
v___y_2369_ = v___x_2383_;
v___y_2370_ = v___y_2381_;
v_val_2371_ = v___x_2386_;
goto v___jp_2367_;
}
else
{
lean_object* v___x_2387_; 
v___x_2387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2387_, 0, v___y_2384_);
v___y_2368_ = v___x_2382_;
v___y_2369_ = v___x_2383_;
v___y_2370_ = v___y_2381_;
v_val_2371_ = v___x_2387_;
goto v___jp_2367_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1___boxed(lean_object* v___y_2392_, lean_object* v_dep_2393_, lean_object* v_a_2394_, lean_object* v_a_2395_){
_start:
{
lean_object* v_res_2396_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(v___y_2392_, v_dep_2393_, v_a_2394_);
v_res_2396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2396_, 0, _res.v0);
}
return v_res_2396_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(lean_object* v___y_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_, lean_object* v___y_2401_){
_start:
{
lean_object* v___y_2403_; uint8_t v___y_2404_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(v___y_2401_, v___y_2399_, v___y_2397_, v___y_2398_, v___y_2400_);
v___y_2403_ = _res.v0;
v___y_2404_ = _res.v1;
}
if (v___y_2404_ == 0)
{
lean_object* v_fst_2405_; lean_object* v_snd_2406_; lean_object* v___y_2407_; uint8_t v___y_2408_; 
v_fst_2405_ = lean_ctor_get(v___y_2403_, 0);
lean_inc_n(v_fst_2405_, 2);
v_snd_2406_ = lean_ctor_get(v___y_2403_, 1);
lean_inc(v_snd_2406_);
lean_dec(v___y_2403_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(v___y_2401_, v_fst_2405_, v_snd_2406_);
v___y_2407_ = _res.v0;
v___y_2408_ = _res.v1;
}
if (v___y_2408_ == 0)
{
lean_object* v_snd_2409_; lean_object* v___x_2411_; uint8_t v_isShared_2412_; uint8_t v_isSharedCheck_2417_; 
v_snd_2409_ = lean_ctor_get(v___y_2407_, 1);
v_isSharedCheck_2417_ = !lean_is_exclusive(v___y_2407_);
if (v_isSharedCheck_2417_ == 0)
{
lean_object* v_unused_2418_; 
v_unused_2418_ = lean_ctor_get(v___y_2407_, 0);
lean_dec(v_unused_2418_);
v___x_2411_ = v___y_2407_;
v_isShared_2412_ = v_isSharedCheck_2417_;
goto v_resetjp_2410_;
}
else
{
lean_inc(v_snd_2409_);
lean_dec(v___y_2407_);
v___x_2411_ = lean_box(0);
v_isShared_2412_ = v_isSharedCheck_2417_;
goto v_resetjp_2410_;
}
v_resetjp_2410_:
{
lean_object* v___x_2414_; 
if (v_isShared_2412_ == 0)
{
lean_ctor_set(v___x_2411_, 0, v_fst_2405_);
v___x_2414_ = v___x_2411_;
goto v_reusejp_2413_;
}
else
{
lean_object* v_reuseFailAlloc_2416_; 
v_reuseFailAlloc_2416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2416_, 0, v_fst_2405_);
lean_ctor_set(v_reuseFailAlloc_2416_, 1, v_snd_2409_);
v___x_2414_ = v_reuseFailAlloc_2416_;
goto v_reusejp_2413_;
}
v_reusejp_2413_:
{
uint8_t v_tag_2415_; 
v_tag_2415_ = 0;
struct lean_results_1 _res = {v___x_2414_, v_tag_2415_};
return _res;
}
}
}
else
{
uint8_t v_tag_2419_; 
lean_dec(v_fst_2405_);
v_tag_2419_ = 1;
struct lean_results_1 _res = {v___y_2407_, v_tag_2419_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2401_);
struct lean_results_1 _res = {v___y_2403_, v___y_2404_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0___boxed(lean_object* v___y_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_){
_start:
{
lean_object* v_res_2426_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(v___y_2420_, v___y_2421_, v___y_2422_, v___y_2423_, v___y_2424_);
v_res_2426_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2426_, 0, _res.v0);
}
return v_res_2426_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(lean_object* v_a_2427_, lean_object* v_ws_2428_, lean_object* v_toUpdate_2429_, lean_object* v_a_2430_){
_start:
{
lean_object* v___y_2433_; lean_object* v___y_2438_; lean_object* v_fst_2439_; lean_object* v_snd_2440_; lean_object* v_packages_2453_; lean_object* v___x_2454_; lean_object* v___y_2456_; lean_object* v___y_2457_; lean_object* v___y_2458_; lean_object* v_val_2459_; lean_object* v___y_2469_; lean_object* v___y_2470_; lean_object* v___y_2471_; lean_object* v_a_2472_; lean_object* v___x_2474_; lean_object* v_baseName_2475_; lean_object* v_dir_2476_; lean_object* v_config_2477_; lean_object* v_relManifestFile_2478_; lean_object* v_depConfigs_2479_; lean_object* v___y_2481_; lean_object* v___y_2482_; lean_object* v___y_2483_; uint8_t v_fst_2484_; lean_object* v_snd_2485_; lean_object* v_packagesDir_x3f_2516_; lean_object* v___y_2517_; lean_object* v___y_2518_; uint8_t v___x_2533_; lean_object* v_rootName_2534_; lean_object* v_fst_2536_; lean_object* v_snd_2537_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v_val_2590_; lean_object* v___y_2598_; uint8_t v___y_2599_; 
v_packages_2453_ = lean_ctor_get(v_ws_2428_, 4);
v___x_2454_ = lean_unsigned_to_nat(0u);
v___x_2474_ = lean_array_fget_borrowed(v_packages_2453_, v___x_2454_);
v_baseName_2475_ = lean_ctor_get(v___x_2474_, 1);
v_dir_2476_ = lean_ctor_get(v___x_2474_, 4);
v_config_2477_ = lean_ctor_get(v___x_2474_, 6);
v_relManifestFile_2478_ = lean_ctor_get(v___x_2474_, 9);
v_depConfigs_2479_ = lean_ctor_get(v___x_2474_, 12);
v___x_2533_ = 0;
lean_inc(v_baseName_2475_);
v_rootName_2534_ = l_Lean_Name_toString(v_baseName_2475_, v___x_2533_);
lean_inc_ref(v_relManifestFile_2478_);
lean_inc_ref(v_dir_2476_);
v___x_2587_ = l_Lake_joinRelative(v_dir_2476_, v_relManifestFile_2478_);
v___x_2588_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
{
struct lean_results_1 _res = l_Lake_Manifest_load(v___x_2587_);
v___y_2598_ = _res.v0;
v___y_2599_ = _res.v1;
}
if (v___y_2599_ == 0)
{
lean_object* v___x_2600_; 
v___x_2600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2600_, 0, v___y_2598_);
v_val_2590_ = v___x_2600_;
goto v___jp_2589_;
}
else
{
lean_object* v___x_2601_; 
v___x_2601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2601_, 0, v___y_2598_);
v_val_2590_ = v___x_2601_;
goto v___jp_2589_;
}
v___jp_2432_:
{
lean_object* v___x_2434_; lean_object* v___x_2435_; uint8_t v_tag_2436_; 
v___x_2434_ = lean_box(0);
v___x_2435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2435_, 0, v___x_2434_);
lean_ctor_set(v___x_2435_, 1, v___y_2433_);
v_tag_2436_ = 0;
struct lean_results_1 _res = {v___x_2435_, v_tag_2436_};
return _res;
}
v___jp_2437_:
{
if (lean_ptr_tag(v_fst_2439_) == 0)
{
lean_object* v_a_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; uint8_t v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; uint8_t v_tag_2449_; 
lean_dec(v_snd_2440_);
v_a_2441_ = lean_ctor_get(v_fst_2439_, 0);
lean_inc(v_a_2441_);
lean_dec_ref_known(v_fst_2439_, 1);
v___x_2442_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__0));
v___x_2443_ = lean_io_error_to_string(v_a_2441_);
v___x_2444_ = lean_string_append(v___x_2442_, v___x_2443_);
lean_dec_ref(v___x_2443_);
v___x_2445_ = 3;
v___x_2446_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2446_, 0, v___x_2444_);
lean_ctor_set_uint8(v___x_2446_, sizeof(void*)*1, v___x_2445_);
lean_inc_ref(v___y_2438_);
v___x_2447_ = lean_apply_2(v___y_2438_, v___x_2446_, lean_box(0));
v___x_2448_ = lean_box(0);
v_tag_2449_ = 1;
struct lean_results_1 _res = {v___x_2448_, v_tag_2449_};
return _res;
}
else
{
lean_object* v___x_2450_; lean_object* v___x_2451_; uint8_t v_tag_2452_; 
lean_dec_ref(v_fst_2439_);
v___x_2450_ = lean_box(0);
v___x_2451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2451_, 0, v___x_2450_);
lean_ctor_set(v___x_2451_, 1, v_snd_2440_);
v_tag_2452_ = 0;
struct lean_results_1 _res = {v___x_2451_, v_tag_2452_};
return _res;
}
}
v___jp_2455_:
{
lean_object* v___x_2460_; uint8_t v___x_2461_; 
v___x_2460_ = lean_array_get_size(v___y_2457_);
v___x_2461_ = lean_nat_dec_lt(v___x_2454_, v___x_2460_);
if (v___x_2461_ == 0)
{
v___y_2438_ = v___y_2458_;
v_fst_2439_ = v_val_2459_;
v_snd_2440_ = v___y_2456_;
goto v___jp_2437_;
}
else
{
lean_object* v___x_2462_; size_t v___x_2463_; size_t v___x_2464_; lean_object* v___y_2465_; uint8_t v___y_2466_; 
v___x_2462_ = lean_box(0);
v___x_2463_ = ((size_t)0ULL);
v___x_2464_ = lean_usize_of_nat(v___x_2460_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_2457_, v___x_2463_, v___x_2464_, v___x_2462_, v___y_2458_);
v___y_2465_ = _res.v0;
v___y_2466_ = _res.v1;
}
if (v___y_2466_ == 0)
{
lean_dec(v___y_2465_);
v___y_2438_ = v___y_2458_;
v_fst_2439_ = v_val_2459_;
v_snd_2440_ = v___y_2456_;
goto v___jp_2437_;
}
else
{
uint8_t v_tag_2467_; 
lean_dec_ref(v_val_2459_);
lean_dec(v___y_2456_);
v_tag_2467_ = 1;
struct lean_results_1 _res = {v___y_2465_, v_tag_2467_};
return _res;
}
}
}
v___jp_2468_:
{
lean_object* v___x_2473_; 
v___x_2473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2473_, 0, v_a_2472_);
v___y_2456_ = v___y_2469_;
v___y_2457_ = v___y_2470_;
v___y_2458_ = v___y_2471_;
v_val_2459_ = v___x_2473_;
goto v___jp_2455_;
}
v___jp_2480_:
{
lean_object* v_toWorkspaceConfig_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; uint8_t v___x_2490_; 
v_toWorkspaceConfig_2486_ = lean_ctor_get(v_config_2477_, 0);
v___x_2487_ = l_System_FilePath_normalize(v___y_2482_);
lean_inc_ref(v_toWorkspaceConfig_2486_);
v___x_2488_ = l_System_FilePath_normalize(v_toWorkspaceConfig_2486_);
lean_inc_ref(v___x_2488_);
v___x_2489_ = l_System_FilePath_normalize(v___x_2488_);
v___x_2490_ = lean_string_dec_eq(v___x_2487_, v___x_2489_);
lean_dec_ref(v___x_2489_);
lean_dec_ref(v___x_2487_);
if (v___x_2490_ == 0)
{
if (v_fst_2484_ == 0)
{
lean_dec_ref(v___x_2488_);
lean_dec_ref(v___y_2483_);
v___y_2433_ = v_snd_2485_;
goto v___jp_2432_;
}
else
{
lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; uint8_t v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___y_2503_; uint8_t v___y_2504_; 
v___x_2491_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__1));
v___x_2492_ = lean_string_append(v___x_2491_, v___y_2483_);
v___x_2493_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__2));
v___x_2494_ = lean_string_append(v___x_2492_, v___x_2493_);
lean_inc_ref(v_dir_2476_);
v___x_2495_ = l_Lake_joinRelative(v_dir_2476_, v___x_2488_);
v___x_2496_ = lean_string_append(v___x_2494_, v___x_2495_);
v___x_2497_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_2498_ = lean_string_append(v___x_2496_, v___x_2497_);
v___x_2499_ = 1;
v___x_2500_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2500_, 0, v___x_2498_);
lean_ctor_set_uint8(v___x_2500_, sizeof(void*)*1, v___x_2499_);
lean_inc_ref(v___y_2481_);
v___x_2501_ = lean_apply_2(v___y_2481_, v___x_2500_, lean_box(0));
v___x_2502_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___x_2495_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v___x_2495_);
v___y_2503_ = _res.v0;
v___y_2504_ = _res.v1;
}
if (v___y_2504_ == 0)
{
lean_object* v___x_2505_; 
lean_dec(v___y_2503_);
v___x_2505_ = lean_io_rename(v___y_2483_, v___x_2495_);
lean_dec_ref(v___x_2495_);
lean_dec_ref(v___y_2483_);
if (lean_ptr_tag(v___x_2505_) == 0)
{
lean_object* v_a_2506_; lean_object* v___x_2508_; uint8_t v_isShared_2509_; uint8_t v_isSharedCheck_2513_; 
v_a_2506_ = lean_ctor_get(v___x_2505_, 0);
v_isSharedCheck_2513_ = !lean_is_exclusive(v___x_2505_);
if (v_isSharedCheck_2513_ == 0)
{
v___x_2508_ = v___x_2505_;
v_isShared_2509_ = v_isSharedCheck_2513_;
goto v_resetjp_2507_;
}
else
{
lean_inc(v_a_2506_);
lean_dec(v___x_2505_);
v___x_2508_ = lean_box(0);
v_isShared_2509_ = v_isSharedCheck_2513_;
goto v_resetjp_2507_;
}
v_resetjp_2507_:
{
lean_object* v___x_2511_; 
if (v_isShared_2509_ == 0)
{
lean_ctor_set_tag(v___x_2508_, 1);
v___x_2511_ = v___x_2508_;
goto v_reusejp_2510_;
}
else
{
lean_object* v_reuseFailAlloc_2512_; 
v_reuseFailAlloc_2512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2512_, 0, v_a_2506_);
v___x_2511_ = v_reuseFailAlloc_2512_;
goto v_reusejp_2510_;
}
v_reusejp_2510_:
{
v___y_2456_ = v_snd_2485_;
v___y_2457_ = v___x_2502_;
v___y_2458_ = v___y_2481_;
v_val_2459_ = v___x_2511_;
goto v___jp_2455_;
}
}
}
else
{
lean_object* v_a_2514_; 
v_a_2514_ = lean_ctor_get(v___x_2505_, 0);
lean_inc(v_a_2514_);
lean_dec_ref_known(v___x_2505_, 1);
v___y_2469_ = v_snd_2485_;
v___y_2470_ = v___x_2502_;
v___y_2471_ = v___y_2481_;
v_a_2472_ = v_a_2514_;
goto v___jp_2468_;
}
}
else
{
lean_dec_ref(v___x_2495_);
lean_dec_ref(v___y_2483_);
v___y_2469_ = v_snd_2485_;
v___y_2470_ = v___x_2502_;
v___y_2471_ = v___y_2481_;
v_a_2472_ = v___y_2503_;
goto v___jp_2468_;
}
}
}
else
{
lean_dec_ref(v___x_2488_);
lean_dec_ref(v___y_2483_);
v___y_2433_ = v_snd_2485_;
goto v___jp_2432_;
}
}
v___jp_2515_:
{
if (lean_obj_tag(v_packagesDir_x3f_2516_) == 1)
{
lean_object* v_val_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; uint8_t v___x_2522_; uint8_t v___x_2523_; 
v_val_2519_ = lean_ctor_get(v_packagesDir_x3f_2516_, 0);
lean_inc_n(v_val_2519_, 2);
lean_dec_ref_known(v_packagesDir_x3f_2516_, 1);
lean_inc_ref(v_dir_2476_);
v___x_2520_ = l_Lake_joinRelative(v_dir_2476_, v_val_2519_);
v___x_2521_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_2522_ = l_System_FilePath_pathExists(v___x_2520_);
v___x_2523_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_2523_ == 0)
{
v___y_2481_ = v___y_2518_;
v___y_2482_ = v_val_2519_;
v___y_2483_ = v___x_2520_;
v_fst_2484_ = v___x_2522_;
v_snd_2485_ = v___y_2517_;
goto v___jp_2480_;
}
else
{
lean_object* v___x_2524_; size_t v___x_2525_; size_t v___x_2526_; lean_object* v___y_2527_; uint8_t v___y_2528_; 
v___x_2524_ = lean_box(0);
v___x_2525_ = ((size_t)0ULL);
v___x_2526_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_2521_, v___x_2525_, v___x_2526_, v___x_2524_, v___y_2518_);
v___y_2527_ = _res.v0;
v___y_2528_ = _res.v1;
}
if (v___y_2528_ == 0)
{
lean_dec(v___y_2527_);
v___y_2481_ = v___y_2518_;
v___y_2482_ = v_val_2519_;
v___y_2483_ = v___x_2520_;
v_fst_2484_ = v___x_2522_;
v_snd_2485_ = v___y_2517_;
goto v___jp_2480_;
}
else
{
uint8_t v_tag_2529_; 
lean_dec_ref(v___x_2520_);
lean_dec(v_val_2519_);
lean_dec(v___y_2517_);
v_tag_2529_ = 1;
struct lean_results_1 _res = {v___y_2527_, v_tag_2529_};
return _res;
}
}
}
else
{
lean_object* v___x_2530_; lean_object* v___x_2531_; uint8_t v_tag_2532_; 
lean_dec(v_packagesDir_x3f_2516_);
v___x_2530_ = lean_box(0);
v___x_2531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2531_, 0, v___x_2530_);
lean_ctor_set(v___x_2531_, 1, v___y_2517_);
v_tag_2532_ = 0;
struct lean_results_1 _res = {v___x_2531_, v_tag_2532_};
return _res;
}
}
v___jp_2535_:
{
if (lean_ptr_tag(v_fst_2536_) == 0)
{
lean_object* v_a_2538_; 
v_a_2538_ = lean_ctor_get(v_fst_2536_, 0);
lean_inc(v_a_2538_);
lean_dec_ref_known(v_fst_2536_, 1);
if (lean_obj_tag(v_a_2538_) == 11)
{
lean_object* v___x_2539_; lean_object* v___y_2540_; uint8_t v___y_2541_; 
lean_dec_ref_known(v_a_2538_, 2);
v___x_2539_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_2429_, v_depConfigs_2479_, v___x_2454_, v___x_2539_, v_snd_2537_, v_a_2427_);
v___y_2540_ = _res.v0;
v___y_2541_ = _res.v1;
}
if (v___y_2541_ == 0)
{
lean_object* v_snd_2542_; lean_object* v___x_2544_; uint8_t v_isShared_2545_; uint8_t v_isSharedCheck_2555_; 
v_snd_2542_ = lean_ctor_get(v___y_2540_, 1);
v_isSharedCheck_2555_ = !lean_is_exclusive(v___y_2540_);
if (v_isSharedCheck_2555_ == 0)
{
lean_object* v_unused_2556_; 
v_unused_2556_ = lean_ctor_get(v___y_2540_, 0);
lean_dec(v_unused_2556_);
v___x_2544_ = v___y_2540_;
v_isShared_2545_ = v_isSharedCheck_2555_;
goto v_resetjp_2543_;
}
else
{
lean_inc(v_snd_2542_);
lean_dec(v___y_2540_);
v___x_2544_ = lean_box(0);
v_isShared_2545_ = v_isSharedCheck_2555_;
goto v_resetjp_2543_;
}
v_resetjp_2543_:
{
lean_object* v___x_2546_; lean_object* v___x_2547_; uint8_t v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2552_; 
v___x_2546_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__8));
v___x_2547_ = lean_string_append(v_rootName_2534_, v___x_2546_);
v___x_2548_ = 1;
v___x_2549_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2549_, 0, v___x_2547_);
lean_ctor_set_uint8(v___x_2549_, sizeof(void*)*1, v___x_2548_);
lean_inc_ref(v_a_2427_);
v___x_2550_ = lean_apply_2(v_a_2427_, v___x_2549_, lean_box(0));
if (v_isShared_2545_ == 0)
{
lean_ctor_set(v___x_2544_, 0, v___x_2550_);
v___x_2552_ = v___x_2544_;
goto v_reusejp_2551_;
}
else
{
lean_object* v_reuseFailAlloc_2554_; 
v_reuseFailAlloc_2554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2554_, 0, v___x_2550_);
lean_ctor_set(v_reuseFailAlloc_2554_, 1, v_snd_2542_);
v___x_2552_ = v_reuseFailAlloc_2554_;
goto v_reusejp_2551_;
}
v_reusejp_2551_:
{
uint8_t v_tag_2553_; 
v_tag_2553_ = 0;
struct lean_results_1 _res = {v___x_2552_, v_tag_2553_};
return _res;
}
}
}
else
{
lean_dec_ref(v_rootName_2534_);
struct lean_results_1 _res = {v___y_2540_, v___y_2541_};
return _res;
}
}
else
{
if (!lean_is_scalar(v_toUpdate_2429_))
{
lean_object* v___x_2557_; uint8_t v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; uint8_t v_tag_2562_; 
lean_dec_ref_known(v_toUpdate_2429_, 5);
lean_dec(v_snd_2537_);
lean_dec_ref(v_rootName_2534_);
v___x_2557_ = lean_io_error_to_string(v_a_2538_);
v___x_2558_ = 3;
v___x_2559_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2559_, 0, v___x_2557_);
lean_ctor_set_uint8(v___x_2559_, sizeof(void*)*1, v___x_2558_);
lean_inc_ref(v_a_2427_);
v___x_2560_ = lean_apply_2(v_a_2427_, v___x_2559_, lean_box(0));
v___x_2561_ = lean_box(0);
v_tag_2562_ = 1;
struct lean_results_1 _res = {v___x_2561_, v_tag_2562_};
return _res;
}
else
{
lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; uint8_t v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; uint8_t v_tag_2571_; 
v___x_2563_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__9));
v___x_2564_ = lean_string_append(v_rootName_2534_, v___x_2563_);
v___x_2565_ = lean_io_error_to_string(v_a_2538_);
v___x_2566_ = lean_string_append(v___x_2564_, v___x_2565_);
lean_dec_ref(v___x_2565_);
v___x_2567_ = 2;
v___x_2568_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2568_, 0, v___x_2566_);
lean_ctor_set_uint8(v___x_2568_, sizeof(void*)*1, v___x_2567_);
lean_inc_ref(v_a_2427_);
v___x_2569_ = lean_apply_2(v_a_2427_, v___x_2568_, lean_box(0));
v___x_2570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2570_, 0, v___x_2569_);
lean_ctor_set(v___x_2570_, 1, v_snd_2537_);
v_tag_2571_ = 0;
struct lean_results_1 _res = {v___x_2570_, v_tag_2571_};
return _res;
}
}
}
else
{
lean_object* v_a_2572_; lean_object* v_packagesDir_x3f_2573_; lean_object* v_packages_2574_; lean_object* v___y_2575_; uint8_t v___y_2576_; 
lean_dec_ref(v_rootName_2534_);
v_a_2572_ = lean_ctor_get(v_fst_2536_, 0);
lean_inc(v_a_2572_);
lean_dec_ref_known(v_fst_2536_, 1);
v_packagesDir_x3f_2573_ = lean_ctor_get(v_a_2572_, 2);
lean_inc(v_packagesDir_x3f_2573_);
v_packages_2574_ = lean_ctor_get(v_a_2572_, 3);
lean_inc_ref(v_packages_2574_);
lean_dec(v_a_2572_);
lean_inc(v_toUpdate_2429_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_2429_, v_depConfigs_2479_, v___x_2454_, v_packages_2574_, v_snd_2537_, v_a_2427_);
v___y_2575_ = _res.v0;
v___y_2576_ = _res.v1;
}
if (v___y_2576_ == 0)
{
if (!lean_is_scalar(v_toUpdate_2429_))
{
lean_object* v_snd_2577_; lean_object* v___x_2578_; uint8_t v___x_2579_; 
v_snd_2577_ = lean_ctor_get(v___y_2575_, 1);
lean_inc(v_snd_2577_);
lean_dec(v___y_2575_);
v___x_2578_ = lean_array_get_size(v_packages_2574_);
v___x_2579_ = lean_nat_dec_lt(v___x_2454_, v___x_2578_);
if (v___x_2579_ == 0)
{
lean_dec_ref_known(v_toUpdate_2429_, 5);
lean_dec_ref(v_packages_2574_);
v_packagesDir_x3f_2516_ = v_packagesDir_x3f_2573_;
v___y_2517_ = v_snd_2577_;
v___y_2518_ = v_a_2427_;
goto v___jp_2515_;
}
else
{
lean_object* v___x_2580_; size_t v___x_2581_; size_t v___x_2582_; lean_object* v___y_2583_; uint8_t v___y_2584_; 
v___x_2580_ = lean_box(0);
v___x_2581_ = ((size_t)0ULL);
v___x_2582_ = lean_usize_of_nat(v___x_2578_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_2429_, v_packages_2574_, v___x_2581_, v___x_2582_, v___x_2580_, v_snd_2577_);
v___y_2583_ = _res.v0;
v___y_2584_ = _res.v1;
}
lean_dec_ref(v_packages_2574_);
lean_dec_ref_known(v_toUpdate_2429_, 5);
if (v___y_2584_ == 0)
{
lean_object* v_snd_2585_; 
v_snd_2585_ = lean_ctor_get(v___y_2583_, 1);
lean_inc(v_snd_2585_);
lean_dec(v___y_2583_);
v_packagesDir_x3f_2516_ = v_packagesDir_x3f_2573_;
v___y_2517_ = v_snd_2585_;
v___y_2518_ = v_a_2427_;
goto v___jp_2515_;
}
else
{
lean_dec(v_packagesDir_x3f_2573_);
struct lean_results_1 _res = {v___y_2583_, v___y_2584_};
return _res;
}
}
}
else
{
lean_object* v_snd_2586_; 
lean_dec_ref(v_packages_2574_);
v_snd_2586_ = lean_ctor_get(v___y_2575_, 1);
lean_inc(v_snd_2586_);
lean_dec(v___y_2575_);
v_packagesDir_x3f_2516_ = v_packagesDir_x3f_2573_;
v___y_2517_ = v_snd_2586_;
v___y_2518_ = v_a_2427_;
goto v___jp_2515_;
}
}
else
{
lean_dec_ref(v_packages_2574_);
lean_dec(v_packagesDir_x3f_2573_);
lean_dec(v_toUpdate_2429_);
struct lean_results_1 _res = {v___y_2575_, v___y_2576_};
return _res;
}
}
}
v___jp_2589_:
{
uint8_t v___x_2591_; 
v___x_2591_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_2591_ == 0)
{
v_fst_2536_ = v_val_2590_;
v_snd_2537_ = v_a_2430_;
goto v___jp_2535_;
}
else
{
lean_object* v___x_2592_; size_t v___x_2593_; size_t v___x_2594_; lean_object* v___y_2595_; uint8_t v___y_2596_; 
v___x_2592_ = lean_box(0);
v___x_2593_ = ((size_t)0ULL);
v___x_2594_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_2588_, v___x_2593_, v___x_2594_, v___x_2592_, v_a_2427_);
v___y_2595_ = _res.v0;
v___y_2596_ = _res.v1;
}
if (v___y_2596_ == 0)
{
lean_dec(v___y_2595_);
v_fst_2536_ = v_val_2590_;
v_snd_2537_ = v_a_2430_;
goto v___jp_2535_;
}
else
{
uint8_t v_tag_2597_; 
lean_dec_ref(v_val_2590_);
lean_dec_ref(v_rootName_2534_);
lean_dec(v_a_2430_);
lean_dec(v_toUpdate_2429_);
v_tag_2597_ = 1;
struct lean_results_1 _res = {v___y_2595_, v_tag_2597_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3___boxed(lean_object* v_a_2602_, lean_object* v_ws_2603_, lean_object* v_toUpdate_2604_, lean_object* v_a_2605_, lean_object* v_a_2606_){
_start:
{
lean_object* v_res_2607_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_2602_, v_ws_2603_, v_toUpdate_2604_, v_a_2605_);
v_res_2607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2607_, 0, _res.v0);
}
lean_dec_ref(v_ws_2603_);
lean_dec_ref(v_a_2602_);
return v_res_2607_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(lean_object* v_a_2608_, lean_object* v_ws_2609_, lean_object* v_rootDeps_2610_){
_start:
{
lean_object* v___y_2613_; lean_object* v___y_2619_; lean_object* v___y_2620_; lean_object* v___y_2621_; uint8_t v___y_2626_; lean_object* v___y_2627_; lean_object* v___y_2628_; lean_object* v___y_2629_; lean_object* v___y_2630_; lean_object* v___y_2631_; lean_object* v___y_2632_; uint8_t v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2643_; lean_object* v___y_2644_; lean_object* v___y_2645_; lean_object* v_lakeEnv_2648_; lean_object* v_lakeArgs_x3f_2649_; lean_object* v_packages_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v_baseName_2653_; lean_object* v_dir_2654_; lean_object* v_config_2655_; lean_object* v___x_2656_; lean_object* v_rootToolchainFile_2657_; uint8_t v___y_2659_; lean_object* v___y_2660_; uint8_t v___y_2661_; lean_object* v___y_2662_; lean_object* v___y_2753_; uint8_t v___y_2754_; lean_object* v___x_2758_; lean_object* v___y_2759_; uint8_t v___y_2760_; 
v_lakeEnv_2648_ = lean_ctor_get(v_ws_2609_, 0);
lean_inc_ref(v_lakeEnv_2648_);
v_lakeArgs_x3f_2649_ = lean_ctor_get(v_ws_2609_, 3);
lean_inc(v_lakeArgs_x3f_2649_);
v_packages_2650_ = lean_ctor_get(v_ws_2609_, 4);
lean_inc_ref(v_packages_2650_);
lean_dec_ref(v_ws_2609_);
v___x_2651_ = lean_unsigned_to_nat(0u);
v___x_2652_ = lean_array_fget(v_packages_2650_, v___x_2651_);
lean_dec_ref(v_packages_2650_);
v_baseName_2653_ = lean_ctor_get(v___x_2652_, 1);
lean_inc(v_baseName_2653_);
v_dir_2654_ = lean_ctor_get(v___x_2652_, 4);
lean_inc_ref_n(v_dir_2654_, 3);
v_config_2655_ = lean_ctor_get(v___x_2652_, 6);
lean_inc_ref(v_config_2655_);
lean_dec(v___x_2652_);
v___x_2656_ = l_Lake_toolchainFileName;
v_rootToolchainFile_2657_ = l_Lake_joinRelative(v_dir_2654_, v___x_2656_);
v___x_2758_ = l_System_FilePath_join(v_dir_2654_, v___x_2656_);
{
struct lean_results_1 _res = l_Lake_ToolchainVer_ofFile_x3f(v___x_2758_);
v___y_2759_ = _res.v0;
v___y_2760_ = _res.v1;
}
lean_dec_ref(v___x_2758_);
if (v___y_2760_ == 0)
{
lean_object* v_src_2762_; lean_object* v_tc_x3f_2763_; lean_object* v_clashes_2764_; uint8_t v_fixed_2765_; uint8_t v_fixedToolchain_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; uint8_t v___x_2787_; 
v_fixedToolchain_2784_ = lean_ctor_get_uint8(v_config_2655_, sizeof(void*)*29 + 6);
lean_dec_ref(v_config_2655_);
v___x_2785_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__19));
v___x_2786_ = lean_array_get_size(v_rootDeps_2610_);
v___x_2787_ = lean_nat_dec_lt(v___x_2651_, v___x_2786_);
if (v___x_2787_ == 0)
{
lean_dec_ref(v_dir_2654_);
lean_inc(v___y_2759_);
v_src_2762_ = v_baseName_2653_;
v_tc_x3f_2763_ = v___y_2759_;
v_clashes_2764_ = v___x_2785_;
v_fixed_2765_ = v_fixedToolchain_2784_;
goto v___jp_2761_;
}
else
{
lean_object* v___x_2788_; size_t v___x_2789_; size_t v___x_2790_; lean_object* v___y_2791_; uint8_t v___y_2792_; 
lean_inc(v___y_2759_);
v___x_2788_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2788_, 0, v_baseName_2653_);
lean_ctor_set(v___x_2788_, 1, v___y_2759_);
lean_ctor_set(v___x_2788_, 2, v___x_2785_);
lean_ctor_set_uint8(v___x_2788_, sizeof(void*)*3, v_fixedToolchain_2784_);
v___x_2789_ = ((size_t)0ULL);
v___x_2790_ = lean_usize_of_nat(v___x_2786_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v_dir_2654_, v_rootDeps_2610_, v___x_2789_, v___x_2790_, v___x_2788_, v_a_2608_);
v___y_2791_ = _res.v0;
v___y_2792_ = _res.v1;
}
if (v___y_2792_ == 0)
{
lean_object* v_src_2793_; lean_object* v_tc_x3f_2794_; lean_object* v_clashes_2795_; uint8_t v_fixed_2796_; 
v_src_2793_ = lean_ctor_get(v___y_2791_, 0);
lean_inc(v_src_2793_);
v_tc_x3f_2794_ = lean_ctor_get(v___y_2791_, 1);
lean_inc(v_tc_x3f_2794_);
v_clashes_2795_ = lean_ctor_get(v___y_2791_, 2);
lean_inc_ref(v_clashes_2795_);
v_fixed_2796_ = lean_ctor_get_uint8(v___y_2791_, sizeof(void*)*3);
lean_dec(v___y_2791_);
v_src_2762_ = v_src_2793_;
v_tc_x3f_2763_ = v_tc_x3f_2794_;
v_clashes_2764_ = v_clashes_2795_;
v_fixed_2765_ = v_fixed_2796_;
goto v___jp_2761_;
}
else
{
uint8_t v_tag_2797_; 
lean_dec(v___y_2759_);
lean_dec_ref(v_rootToolchainFile_2657_);
lean_dec(v_lakeArgs_x3f_2649_);
lean_dec_ref(v_lakeEnv_2648_);
v_tag_2797_ = 1;
struct lean_results_1 _res = {v___y_2791_, v_tag_2797_};
return _res;
}
}
v___jp_2761_:
{
lean_object* v___x_2766_; uint8_t v___x_2767_; 
v___x_2766_ = lean_array_get_size(v_clashes_2764_);
v___x_2767_ = lean_nat_dec_lt(v___x_2651_, v___x_2766_);
if (v___x_2767_ == 0)
{
lean_dec_ref(v_clashes_2764_);
lean_dec(v_src_2762_);
if (lean_obj_tag(v_tc_x3f_2763_) == 1)
{
if (!lean_is_scalar(v___y_2759_))
{
lean_object* v_val_2769_; lean_object* v_val_2770_; uint8_t v___x_2771_; 
v_val_2769_ = lean_ctor_get(v_tc_x3f_2763_, 0);
lean_inc_n(v_val_2769_, 2);
lean_dec_ref_known(v_tc_x3f_2763_, 1);
v_val_2770_ = lean_ctor_get(v___y_2759_, 0);
lean_inc(v_val_2770_);
lean_dec_ref_known(v___y_2759_, 1);
v___x_2771_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_2770_, v_val_2769_);
if (v___x_2771_ == 0)
{
v___y_2753_ = v_val_2769_;
v___y_2754_ = v___x_2771_;
goto v___jp_2752_;
}
else
{
lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; uint8_t v_tag_2775_; 
lean_dec(v_val_2769_);
lean_dec_ref(v_rootToolchainFile_2657_);
lean_dec(v_lakeArgs_x3f_2649_);
lean_dec_ref(v_lakeEnv_2648_);
v___x_2772_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15));
lean_inc_ref(v_a_2608_);
v___x_2773_ = lean_apply_2(v_a_2608_, v___x_2772_, lean_box(0));
v___x_2774_ = lean_box(0);
v_tag_2775_ = 0;
struct lean_results_1 _res = {v___x_2774_, v_tag_2775_};
return _res;
}
}
else
{
lean_object* v_val_2768_; 
v_val_2768_ = lean_ctor_get(v_tc_x3f_2763_, 0);
lean_inc(v_val_2768_);
lean_dec_ref_known(v_tc_x3f_2763_, 1);
v___y_2753_ = v_val_2768_;
v___y_2754_ = v___x_2767_;
goto v___jp_2752_;
}
}
else
{
lean_object* v___x_2776_; lean_object* v___x_2777_; uint8_t v_tag_2778_; 
lean_dec(v_tc_x3f_2763_);
lean_dec(v___y_2759_);
lean_dec_ref(v_rootToolchainFile_2657_);
lean_dec(v_lakeArgs_x3f_2649_);
lean_dec_ref(v_lakeEnv_2648_);
v___x_2776_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__17));
lean_inc_ref(v_a_2608_);
v___x_2777_ = lean_apply_2(v_a_2608_, v___x_2776_, lean_box(0));
v_tag_2778_ = 0;
struct lean_results_1 _res = {v___x_2777_, v_tag_2778_};
return _res;
}
}
else
{
lean_dec(v___y_2759_);
lean_dec_ref(v_rootToolchainFile_2657_);
lean_dec(v_lakeArgs_x3f_2649_);
lean_dec_ref(v_lakeEnv_2648_);
if (lean_obj_tag(v_tc_x3f_2763_) == 1)
{
if (v_fixed_2765_ == 0)
{
lean_object* v_val_2779_; lean_object* v___x_2780_; 
v_val_2779_ = lean_ctor_get(v_tc_x3f_2763_, 0);
lean_inc(v_val_2779_);
lean_dec_ref_known(v_tc_x3f_2763_, 1);
v___x_2780_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_2640_ = v___x_2767_;
v___y_2641_ = v_val_2779_;
v___y_2642_ = v___x_2766_;
v___y_2643_ = v_clashes_2764_;
v___y_2644_ = v_src_2762_;
v___y_2645_ = v___x_2780_;
goto v___jp_2639_;
}
else
{
lean_object* v_val_2781_; lean_object* v___x_2782_; 
v_val_2781_ = lean_ctor_get(v_tc_x3f_2763_, 0);
lean_inc(v_val_2781_);
lean_dec_ref_known(v_tc_x3f_2763_, 1);
v___x_2782_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_2640_ = v___x_2767_;
v___y_2641_ = v_val_2781_;
v___y_2642_ = v___x_2766_;
v___y_2643_ = v_clashes_2764_;
v___y_2644_ = v_src_2762_;
v___y_2645_ = v___x_2782_;
goto v___jp_2639_;
}
}
else
{
lean_object* v___x_2783_; 
lean_dec(v_tc_x3f_2763_);
lean_dec(v_src_2762_);
v___x_2783_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__18));
v___y_2619_ = v___x_2766_;
v___y_2620_ = v_clashes_2764_;
v___y_2621_ = v___x_2783_;
goto v___jp_2618_;
}
}
}
}
else
{
lean_object* v___x_2798_; uint8_t v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; uint8_t v_tag_2803_; 
lean_dec_ref(v_rootToolchainFile_2657_);
lean_dec_ref(v_config_2655_);
lean_dec_ref(v_dir_2654_);
lean_dec(v_baseName_2653_);
lean_dec(v_lakeArgs_x3f_2649_);
lean_dec_ref(v_lakeEnv_2648_);
v___x_2798_ = lean_io_error_to_string(v___y_2759_);
v___x_2799_ = 3;
v___x_2800_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2800_, 0, v___x_2798_);
lean_ctor_set_uint8(v___x_2800_, sizeof(void*)*1, v___x_2799_);
lean_inc_ref(v_a_2608_);
v___x_2801_ = lean_apply_2(v_a_2608_, v___x_2800_, lean_box(0));
v___x_2802_ = lean_box(0);
v_tag_2803_ = 1;
struct lean_results_1 _res = {v___x_2802_, v_tag_2803_};
return _res;
}
v___jp_2612_:
{
uint8_t v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; uint8_t v_tag_2617_; 
v___x_2614_ = 2;
v___x_2615_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2615_, 0, v___y_2613_);
lean_ctor_set_uint8(v___x_2615_, sizeof(void*)*1, v___x_2614_);
lean_inc_ref(v_a_2608_);
v___x_2616_ = lean_apply_2(v_a_2608_, v___x_2615_, lean_box(0));
v_tag_2617_ = 0;
struct lean_results_1 _res = {v___x_2616_, v_tag_2617_};
return _res;
}
v___jp_2618_:
{
size_t v___x_2622_; size_t v___x_2623_; lean_object* v___x_2624_; 
v___x_2622_ = ((size_t)0ULL);
v___x_2623_ = lean_usize_of_nat(v___y_2619_);
v___x_2624_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___y_2619_, v___y_2620_, v___x_2622_, v___x_2623_, v___y_2621_);
lean_dec_ref(v___y_2620_);
lean_dec(v___y_2619_);
v___y_2613_ = v___x_2624_;
goto v___jp_2612_;
}
v___jp_2625_:
{
lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; 
lean_inc_ref(v___y_2628_);
v___x_2633_ = lean_string_append(v___y_2628_, v___y_2632_);
lean_dec_ref(v___y_2632_);
v___x_2634_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_2635_ = lean_string_append(v___x_2633_, v___x_2634_);
v___x_2636_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_2631_, v___y_2626_);
v___x_2637_ = lean_string_append(v___x_2635_, v___x_2636_);
lean_dec_ref(v___x_2636_);
v___x_2638_ = lean_string_append(v___x_2637_, v___y_2629_);
if (v___y_2626_ == 0)
{
lean_dec_ref(v___y_2630_);
lean_dec(v___y_2627_);
v___y_2613_ = v___x_2638_;
goto v___jp_2612_;
}
else
{
v___y_2619_ = v___y_2627_;
v___y_2620_ = v___y_2630_;
v___y_2621_ = v___x_2638_;
goto v___jp_2618_;
}
}
v___jp_2639_:
{
lean_object* v___x_2646_; lean_object* v_toString_2647_; 
v___x_2646_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__0));
v_toString_2647_ = lean_ctor_get(v___y_2641_, 0);
lean_inc_ref(v_toString_2647_);
lean_dec_ref(v___y_2641_);
v___y_2626_ = v___y_2640_;
v___y_2627_ = v___y_2642_;
v___y_2628_ = v___x_2646_;
v___y_2629_ = v___y_2645_;
v___y_2630_ = v___y_2643_;
v___y_2631_ = v___y_2644_;
v___y_2632_ = v_toString_2647_;
goto v___jp_2625_;
}
v___jp_2658_:
{
lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; uint8_t v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___y_2669_; uint8_t v___y_2670_; 
lean_inc_ref(v___y_2660_);
v___x_2663_ = lean_string_append(v___y_2660_, v___y_2662_);
v___x_2664_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_2665_ = lean_string_append(v___x_2663_, v___x_2664_);
v___x_2666_ = 1;
v___x_2667_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2667_, 0, v___x_2665_);
lean_ctor_set_uint8(v___x_2667_, sizeof(void*)*1, v___x_2666_);
lean_inc_ref(v_a_2608_);
v___x_2668_ = lean_apply_2(v_a_2608_, v___x_2667_, lean_box(0));
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_rootToolchainFile_2657_, v___y_2662_);
v___y_2669_ = _res.v0;
v___y_2670_ = _res.v1;
}
lean_dec_ref(v_rootToolchainFile_2657_);
if (v___y_2670_ == 0)
{
lean_dec(v___y_2669_);
if (lean_obj_tag(v_lakeArgs_x3f_2649_) == 1)
{
lean_object* v_elan_x3f_2671_; 
v_elan_x3f_2671_ = lean_ctor_get(v_lakeEnv_2648_, 2);
if (lean_obj_tag(v_elan_x3f_2671_) == 1)
{
lean_object* v_val_2672_; lean_object* v_val_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v_elan_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; 
v_val_2672_ = lean_ctor_get(v_lakeArgs_x3f_2649_, 0);
lean_inc(v_val_2672_);
lean_dec_ref_known(v_lakeArgs_x3f_2649_, 1);
v_val_2673_ = lean_ctor_get(v_elan_x3f_2671_, 0);
v___x_2674_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2));
lean_inc_ref(v_a_2608_);
v___x_2675_ = lean_apply_2(v_a_2608_, v___x_2674_, lean_box(0));
v___x_2676_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3));
v_elan_2677_ = lean_ctor_get(v_val_2673_, 1);
lean_inc_ref(v_elan_2677_);
v___x_2678_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6));
v___x_2679_ = lean_unsigned_to_nat(4u);
v___x_2680_ = lean_mk_empty_array_with_capacity(v___x_2679_);
lean_dec_ref(v___x_2680_);
v___x_2681_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8);
v___x_2682_ = lean_array_push(v___x_2681_, v___y_2662_);
v___x_2683_ = lean_array_push(v___x_2682_, v___x_2678_);
v___x_2684_ = l_Array_append___redArg(v___x_2683_, v_val_2672_);
lean_dec(v_val_2672_);
v___x_2685_ = lean_box(0);
v___x_2686_ = l_Lake_Env_noToolchainVars(v_lakeEnv_2648_);
v___x_2687_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_2687_, 0, v___x_2676_);
lean_ctor_set(v___x_2687_, 1, v_elan_2677_);
lean_ctor_set(v___x_2687_, 2, v___x_2684_);
lean_ctor_set(v___x_2687_, 3, v___x_2685_);
lean_ctor_set(v___x_2687_, 4, v___x_2686_);
lean_ctor_set_uint8(v___x_2687_, sizeof(void*)*5, v___y_2661_);
lean_ctor_set_uint8(v___x_2687_, sizeof(void*)*5 + 1, v___y_2659_);
v___x_2688_ = lean_io_process_spawn(v___x_2687_);
if (lean_ptr_tag(v___x_2688_) == 0)
{
lean_object* v_a_2689_; lean_object* v___y_2690_; uint8_t v___y_2691_; 
v_a_2689_ = lean_ctor_get(v___x_2688_, 0);
lean_inc(v_a_2689_);
lean_dec_ref_known(v___x_2688_, 1);
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v___x_2676_, v_a_2689_);
v___y_2690_ = _res.v0;
v___y_2691_ = _res.v1;
}
lean_dec(v_a_2689_);
if (v___y_2691_ == 0)
{
uint32_t v___x_2692_; uint8_t v___x_2693_; uint32_t v___x_2694_; lean_object* v___x_2695_; 
v___x_2692_ = lean_unbox_uint32(v___y_2690_);
lean_dec(v___y_2690_);
v___x_2693_ = lean_uint32_to_uint8(v___x_2692_);
v___x_2694_ = 2000;
v___x_2695_ = lean_io_exit(v___x_2693_, v___x_2694_);
if (lean_ptr_tag(v___x_2695_) == 0)
{
lean_object* v_a_2696_; uint8_t v_tag_2697_; 
v_a_2696_ = lean_ctor_get(v___x_2695_, 0);
lean_inc(v_a_2696_);
lean_dec_ref_known(v___x_2695_, 1);
v_tag_2697_ = 0;
struct lean_results_1 _res = {v_a_2696_, v_tag_2697_};
return _res;
}
else
{
lean_object* v_a_2698_; lean_object* v___x_2699_; uint8_t v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; uint8_t v_tag_2704_; 
v_a_2698_ = lean_ctor_get(v___x_2695_, 0);
lean_inc(v_a_2698_);
lean_dec_ref_known(v___x_2695_, 1);
v___x_2699_ = lean_io_error_to_string(v_a_2698_);
v___x_2700_ = 3;
v___x_2701_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2701_, 0, v___x_2699_);
lean_ctor_set_uint8(v___x_2701_, sizeof(void*)*1, v___x_2700_);
lean_inc_ref(v_a_2608_);
v___x_2702_ = lean_apply_2(v_a_2608_, v___x_2701_, lean_box(0));
v___x_2703_ = lean_box(0);
v_tag_2704_ = 1;
struct lean_results_1 _res = {v___x_2703_, v_tag_2704_};
return _res;
}
}
else
{
lean_object* v___x_2705_; uint8_t v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; uint8_t v_tag_2710_; 
v___x_2705_ = lean_io_error_to_string(v___y_2690_);
v___x_2706_ = 3;
v___x_2707_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2707_, 0, v___x_2705_);
lean_ctor_set_uint8(v___x_2707_, sizeof(void*)*1, v___x_2706_);
lean_inc_ref(v_a_2608_);
v___x_2708_ = lean_apply_2(v_a_2608_, v___x_2707_, lean_box(0));
v___x_2709_ = lean_box(0);
v_tag_2710_ = 1;
struct lean_results_1 _res = {v___x_2709_, v_tag_2710_};
return _res;
}
}
else
{
lean_object* v_a_2711_; lean_object* v___x_2712_; uint8_t v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; uint8_t v_tag_2717_; 
v_a_2711_ = lean_ctor_get(v___x_2688_, 0);
lean_inc(v_a_2711_);
lean_dec_ref_known(v___x_2688_, 1);
v___x_2712_ = lean_io_error_to_string(v_a_2711_);
v___x_2713_ = 3;
v___x_2714_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2714_, 0, v___x_2712_);
lean_ctor_set_uint8(v___x_2714_, sizeof(void*)*1, v___x_2713_);
lean_inc_ref(v_a_2608_);
v___x_2715_ = lean_apply_2(v_a_2608_, v___x_2714_, lean_box(0));
v___x_2716_ = lean_box(0);
v_tag_2717_ = 1;
struct lean_results_1 _res = {v___x_2716_, v_tag_2717_};
return _res;
}
}
else
{
lean_object* v___x_2718_; lean_object* v___x_2719_; uint8_t v___x_2720_; uint32_t v___x_2721_; lean_object* v___x_2722_; 
lean_dec_ref_known(v_lakeArgs_x3f_2649_, 1);
lean_dec_ref(v___y_2662_);
lean_dec_ref(v_lakeEnv_2648_);
v___x_2718_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10));
lean_inc_ref(v_a_2608_);
v___x_2719_ = lean_apply_2(v_a_2608_, v___x_2718_, lean_box(0));
v___x_2720_ = 4;
v___x_2721_ = 2000;
v___x_2722_ = lean_io_exit(v___x_2720_, v___x_2721_);
if (lean_ptr_tag(v___x_2722_) == 0)
{
lean_object* v_a_2723_; uint8_t v_tag_2724_; 
v_a_2723_ = lean_ctor_get(v___x_2722_, 0);
lean_inc(v_a_2723_);
lean_dec_ref_known(v___x_2722_, 1);
v_tag_2724_ = 0;
struct lean_results_1 _res = {v_a_2723_, v_tag_2724_};
return _res;
}
else
{
lean_object* v_a_2725_; lean_object* v___x_2726_; uint8_t v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; uint8_t v_tag_2731_; 
v_a_2725_ = lean_ctor_get(v___x_2722_, 0);
lean_inc(v_a_2725_);
lean_dec_ref_known(v___x_2722_, 1);
v___x_2726_ = lean_io_error_to_string(v_a_2725_);
v___x_2727_ = 3;
v___x_2728_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2728_, 0, v___x_2726_);
lean_ctor_set_uint8(v___x_2728_, sizeof(void*)*1, v___x_2727_);
lean_inc_ref(v_a_2608_);
v___x_2729_ = lean_apply_2(v_a_2608_, v___x_2728_, lean_box(0));
v___x_2730_ = lean_box(0);
v_tag_2731_ = 1;
struct lean_results_1 _res = {v___x_2730_, v_tag_2731_};
return _res;
}
}
}
else
{
lean_object* v___x_2732_; lean_object* v___x_2733_; uint8_t v___x_2734_; uint32_t v___x_2735_; lean_object* v___x_2736_; 
lean_dec_ref(v___y_2662_);
lean_dec(v_lakeArgs_x3f_2649_);
lean_dec_ref(v_lakeEnv_2648_);
v___x_2732_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12));
lean_inc_ref(v_a_2608_);
v___x_2733_ = lean_apply_2(v_a_2608_, v___x_2732_, lean_box(0));
v___x_2734_ = 4;
v___x_2735_ = 2000;
v___x_2736_ = lean_io_exit(v___x_2734_, v___x_2735_);
if (lean_ptr_tag(v___x_2736_) == 0)
{
lean_object* v_a_2737_; uint8_t v_tag_2738_; 
v_a_2737_ = lean_ctor_get(v___x_2736_, 0);
lean_inc(v_a_2737_);
lean_dec_ref_known(v___x_2736_, 1);
v_tag_2738_ = 0;
struct lean_results_1 _res = {v_a_2737_, v_tag_2738_};
return _res;
}
else
{
lean_object* v_a_2739_; lean_object* v___x_2740_; uint8_t v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; uint8_t v_tag_2745_; 
v_a_2739_ = lean_ctor_get(v___x_2736_, 0);
lean_inc(v_a_2739_);
lean_dec_ref_known(v___x_2736_, 1);
v___x_2740_ = lean_io_error_to_string(v_a_2739_);
v___x_2741_ = 3;
v___x_2742_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2742_, 0, v___x_2740_);
lean_ctor_set_uint8(v___x_2742_, sizeof(void*)*1, v___x_2741_);
lean_inc_ref(v_a_2608_);
v___x_2743_ = lean_apply_2(v_a_2608_, v___x_2742_, lean_box(0));
v___x_2744_ = lean_box(0);
v_tag_2745_ = 1;
struct lean_results_1 _res = {v___x_2744_, v_tag_2745_};
return _res;
}
}
}
else
{
lean_object* v___x_2746_; uint8_t v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; uint8_t v_tag_2751_; 
lean_dec_ref(v___y_2662_);
lean_dec(v_lakeArgs_x3f_2649_);
lean_dec_ref(v_lakeEnv_2648_);
v___x_2746_ = lean_io_error_to_string(v___y_2669_);
v___x_2747_ = 3;
v___x_2748_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2748_, 0, v___x_2746_);
lean_ctor_set_uint8(v___x_2748_, sizeof(void*)*1, v___x_2747_);
lean_inc_ref(v_a_2608_);
v___x_2749_ = lean_apply_2(v_a_2608_, v___x_2748_, lean_box(0));
v___x_2750_ = lean_box(0);
v_tag_2751_ = 1;
struct lean_results_1 _res = {v___x_2750_, v_tag_2751_};
return _res;
}
}
v___jp_2752_:
{
uint8_t v___x_2755_; lean_object* v___x_2756_; lean_object* v_toString_2757_; 
v___x_2755_ = 1;
v___x_2756_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13));
v_toString_2757_ = lean_ctor_get(v___y_2753_, 0);
lean_inc_ref(v_toString_2757_);
lean_dec_ref(v___y_2753_);
v___y_2659_ = v___y_2754_;
v___y_2660_ = v___x_2756_;
v___y_2661_ = v___x_2755_;
v___y_2662_ = v_toString_2757_;
goto v___jp_2658_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9___boxed(lean_object* v_a_2804_, lean_object* v_ws_2805_, lean_object* v_rootDeps_2806_, lean_object* v_a_2807_){
_start:
{
lean_object* v_res_2808_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_2804_, v_ws_2805_, v_rootDeps_2806_);
v_res_2808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2808_, 0, _res.v0);
}
lean_dec_ref(v_rootDeps_2806_);
lean_dec_ref(v_a_2804_);
return v_res_2808_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(lean_object* v_msg_2809_){
_start:
{
lean_object* v___x_2810_; lean_object* v___x_2811_; 
v___x_2810_ = lean_box(1);
v___x_2811_ = lean_panic_fn_borrowed(v___x_2810_, v_msg_2809_);
return v___x_2811_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; 
v___x_2815_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__2));
v___x_2816_ = lean_unsigned_to_nat(35u);
v___x_2817_ = lean_unsigned_to_nat(182u);
v___x_2818_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__1));
v___x_2819_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_2820_ = l_mkPanicMessageWithDecl(v___x_2819_, v___x_2818_, v___x_2817_, v___x_2816_, v___x_2815_);
return v___x_2820_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4(void){
_start:
{
lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; 
v___x_2821_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__2));
v___x_2822_ = lean_unsigned_to_nat(21u);
v___x_2823_ = lean_unsigned_to_nat(183u);
v___x_2824_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__1));
v___x_2825_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_2826_ = l_mkPanicMessageWithDecl(v___x_2825_, v___x_2824_, v___x_2823_, v___x_2822_, v___x_2821_);
return v___x_2826_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7(void){
_start:
{
lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; 
v___x_2829_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__6));
v___x_2830_ = lean_unsigned_to_nat(35u);
v___x_2831_ = lean_unsigned_to_nat(276u);
v___x_2832_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__5));
v___x_2833_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_2834_ = l_mkPanicMessageWithDecl(v___x_2833_, v___x_2832_, v___x_2831_, v___x_2830_, v___x_2829_);
return v___x_2834_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8(void){
_start:
{
lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; 
v___x_2835_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__6));
v___x_2836_ = lean_unsigned_to_nat(21u);
v___x_2837_ = lean_unsigned_to_nat(277u);
v___x_2838_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__5));
v___x_2839_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_2840_ = l_mkPanicMessageWithDecl(v___x_2839_, v___x_2838_, v___x_2837_, v___x_2836_, v___x_2835_);
return v___x_2840_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(lean_object* v_k_2841_, lean_object* v_v_2842_, lean_object* v_t_2843_){
_start:
{
if (!lean_is_scalar(v_t_2843_))
{
lean_object* v_size_2844_; lean_object* v_k_2845_; lean_object* v_v_2846_; lean_object* v_l_2847_; lean_object* v_r_2848_; lean_object* v___x_2850_; uint8_t v_isShared_2851_; uint8_t v_isSharedCheck_3186_; 
v_size_2844_ = lean_ctor_get(v_t_2843_, 0);
v_k_2845_ = lean_ctor_get(v_t_2843_, 1);
v_v_2846_ = lean_ctor_get(v_t_2843_, 2);
v_l_2847_ = lean_ctor_get(v_t_2843_, 3);
v_r_2848_ = lean_ctor_get(v_t_2843_, 4);
v_isSharedCheck_3186_ = !lean_is_exclusive(v_t_2843_);
if (v_isSharedCheck_3186_ == 0)
{
v___x_2850_ = v_t_2843_;
v_isShared_2851_ = v_isSharedCheck_3186_;
goto v_resetjp_2849_;
}
else
{
lean_inc(v_r_2848_);
lean_inc(v_l_2847_);
lean_inc(v_v_2846_);
lean_inc(v_k_2845_);
lean_inc(v_size_2844_);
lean_dec(v_t_2843_);
v___x_2850_ = lean_box(0);
v_isShared_2851_ = v_isSharedCheck_3186_;
goto v_resetjp_2849_;
}
v_resetjp_2849_:
{
uint8_t v___x_2852_; 
v___x_2852_ = lean_string_compare(v_k_2841_, v_k_2845_);
switch(v___x_2852_)
{
case 0:
{
lean_object* v___x_2853_; 
lean_dec(v_size_2844_);
v___x_2853_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_2841_, v_v_2842_, v_l_2847_);
if (!lean_is_scalar(v_r_2848_))
{
if (!lean_is_scalar(v___x_2853_))
{
lean_object* v_size_2854_; lean_object* v_size_2855_; lean_object* v_k_2856_; lean_object* v_v_2857_; lean_object* v_l_2858_; lean_object* v_r_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; uint8_t v___x_2862_; 
v_size_2854_ = lean_ctor_get(v_r_2848_, 0);
v_size_2855_ = lean_ctor_get(v___x_2853_, 0);
v_k_2856_ = lean_ctor_get(v___x_2853_, 1);
v_v_2857_ = lean_ctor_get(v___x_2853_, 2);
v_l_2858_ = lean_ctor_get(v___x_2853_, 3);
v_r_2859_ = lean_ctor_get(v___x_2853_, 4);
lean_inc(v_r_2859_);
v___x_2860_ = lean_unsigned_to_nat(3u);
v___x_2861_ = lean_nat_mul(v___x_2860_, v_size_2854_);
v___x_2862_ = lean_nat_dec_lt(v___x_2861_, v_size_2855_);
lean_dec(v___x_2861_);
if (v___x_2862_ == 0)
{
lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2867_; 
lean_dec(v_r_2859_);
v___x_2863_ = lean_unsigned_to_nat(1u);
v___x_2864_ = lean_nat_add(v___x_2863_, v_size_2855_);
v___x_2865_ = lean_nat_add(v___x_2864_, v_size_2854_);
lean_dec(v___x_2864_);
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 3, v___x_2853_);
lean_ctor_set(v___x_2850_, 0, v___x_2865_);
v___x_2867_ = v___x_2850_;
goto v_reusejp_2866_;
}
else
{
lean_object* v_reuseFailAlloc_2868_; 
v_reuseFailAlloc_2868_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2868_, 0, v___x_2865_);
lean_ctor_set(v_reuseFailAlloc_2868_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_2868_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_2868_, 3, v___x_2853_);
lean_ctor_set(v_reuseFailAlloc_2868_, 4, v_r_2848_);
v___x_2867_ = v_reuseFailAlloc_2868_;
goto v_reusejp_2866_;
}
v_reusejp_2866_:
{
return v___x_2867_;
}
}
else
{
lean_object* v___x_2870_; uint8_t v_isShared_2871_; uint8_t v_isSharedCheck_2931_; 
lean_inc(v_l_2858_);
lean_inc(v_v_2857_);
lean_inc(v_k_2856_);
lean_inc(v_size_2855_);
v_isSharedCheck_2931_ = !lean_is_exclusive(v___x_2853_);
if (v_isSharedCheck_2931_ == 0)
{
lean_object* v_unused_2932_; lean_object* v_unused_2933_; lean_object* v_unused_2934_; lean_object* v_unused_2935_; lean_object* v_unused_2936_; 
v_unused_2932_ = lean_ctor_get(v___x_2853_, 4);
lean_dec(v_unused_2932_);
v_unused_2933_ = lean_ctor_get(v___x_2853_, 3);
lean_dec(v_unused_2933_);
v_unused_2934_ = lean_ctor_get(v___x_2853_, 2);
lean_dec(v_unused_2934_);
v_unused_2935_ = lean_ctor_get(v___x_2853_, 1);
lean_dec(v_unused_2935_);
v_unused_2936_ = lean_ctor_get(v___x_2853_, 0);
lean_dec(v_unused_2936_);
v___x_2870_ = v___x_2853_;
v_isShared_2871_ = v_isSharedCheck_2931_;
goto v_resetjp_2869_;
}
else
{
lean_dec(v___x_2853_);
v___x_2870_ = lean_box(0);
v_isShared_2871_ = v_isSharedCheck_2931_;
goto v_resetjp_2869_;
}
v_resetjp_2869_:
{
if (!lean_is_scalar(v_l_2858_))
{
if (!lean_is_scalar(v_r_2859_))
{
lean_object* v_size_2872_; lean_object* v_size_2873_; lean_object* v_k_2874_; lean_object* v_v_2875_; lean_object* v_l_2876_; lean_object* v_r_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; uint8_t v___x_2880_; 
v_size_2872_ = lean_ctor_get(v_l_2858_, 0);
v_size_2873_ = lean_ctor_get(v_r_2859_, 0);
v_k_2874_ = lean_ctor_get(v_r_2859_, 1);
v_v_2875_ = lean_ctor_get(v_r_2859_, 2);
v_l_2876_ = lean_ctor_get(v_r_2859_, 3);
v_r_2877_ = lean_ctor_get(v_r_2859_, 4);
v___x_2878_ = lean_unsigned_to_nat(2u);
v___x_2879_ = lean_nat_mul(v___x_2878_, v_size_2872_);
v___x_2880_ = lean_nat_dec_lt(v_size_2873_, v___x_2879_);
lean_dec(v___x_2879_);
if (v___x_2880_ == 0)
{
lean_object* v___x_2882_; uint8_t v_isShared_2883_; uint8_t v_isSharedCheck_2910_; 
lean_inc(v_r_2877_);
lean_inc(v_l_2876_);
lean_inc(v_v_2875_);
lean_inc(v_k_2874_);
v_isSharedCheck_2910_ = !lean_is_exclusive(v_r_2859_);
if (v_isSharedCheck_2910_ == 0)
{
lean_object* v_unused_2911_; lean_object* v_unused_2912_; lean_object* v_unused_2913_; lean_object* v_unused_2914_; lean_object* v_unused_2915_; 
v_unused_2911_ = lean_ctor_get(v_r_2859_, 4);
lean_dec(v_unused_2911_);
v_unused_2912_ = lean_ctor_get(v_r_2859_, 3);
lean_dec(v_unused_2912_);
v_unused_2913_ = lean_ctor_get(v_r_2859_, 2);
lean_dec(v_unused_2913_);
v_unused_2914_ = lean_ctor_get(v_r_2859_, 1);
lean_dec(v_unused_2914_);
v_unused_2915_ = lean_ctor_get(v_r_2859_, 0);
lean_dec(v_unused_2915_);
v___x_2882_ = v_r_2859_;
v_isShared_2883_ = v_isSharedCheck_2910_;
goto v_resetjp_2881_;
}
else
{
lean_dec(v_r_2859_);
v___x_2882_ = lean_box(0);
v_isShared_2883_ = v_isSharedCheck_2910_;
goto v_resetjp_2881_;
}
v_resetjp_2881_:
{
lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___y_2888_; lean_object* v___y_2889_; lean_object* v___y_2890_; lean_object* v___x_2898_; lean_object* v___y_2900_; 
v___x_2884_ = lean_unsigned_to_nat(1u);
v___x_2885_ = lean_nat_add(v___x_2884_, v_size_2855_);
lean_dec(v_size_2855_);
v___x_2886_ = lean_nat_add(v___x_2885_, v_size_2854_);
lean_dec(v___x_2885_);
v___x_2898_ = lean_nat_add(v___x_2884_, v_size_2872_);
if (!lean_is_scalar(v_l_2876_))
{
lean_object* v_size_2908_; 
v_size_2908_ = lean_ctor_get(v_l_2876_, 0);
lean_inc(v_size_2908_);
v___y_2900_ = v_size_2908_;
goto v___jp_2899_;
}
else
{
lean_object* v___x_2909_; 
v___x_2909_ = lean_unsigned_to_nat(0u);
v___y_2900_ = v___x_2909_;
goto v___jp_2899_;
}
v___jp_2887_:
{
lean_object* v___x_2891_; lean_object* v___x_2893_; 
v___x_2891_ = lean_nat_add(v___y_2888_, v___y_2890_);
lean_dec(v___y_2890_);
lean_dec(v___y_2888_);
if (v_isShared_2883_ == 0)
{
lean_ctor_set(v___x_2882_, 4, v_r_2848_);
lean_ctor_set(v___x_2882_, 3, v_r_2877_);
lean_ctor_set(v___x_2882_, 2, v_v_2846_);
lean_ctor_set(v___x_2882_, 1, v_k_2845_);
lean_ctor_set(v___x_2882_, 0, v___x_2891_);
v___x_2893_ = v___x_2882_;
goto v_reusejp_2892_;
}
else
{
lean_object* v_reuseFailAlloc_2897_; 
v_reuseFailAlloc_2897_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2897_, 0, v___x_2891_);
lean_ctor_set(v_reuseFailAlloc_2897_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_2897_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_2897_, 3, v_r_2877_);
lean_ctor_set(v_reuseFailAlloc_2897_, 4, v_r_2848_);
v___x_2893_ = v_reuseFailAlloc_2897_;
goto v_reusejp_2892_;
}
v_reusejp_2892_:
{
lean_object* v___x_2895_; 
if (v_isShared_2871_ == 0)
{
lean_ctor_set(v___x_2870_, 4, v___x_2893_);
lean_ctor_set(v___x_2870_, 3, v___y_2889_);
lean_ctor_set(v___x_2870_, 2, v_v_2875_);
lean_ctor_set(v___x_2870_, 1, v_k_2874_);
lean_ctor_set(v___x_2870_, 0, v___x_2886_);
v___x_2895_ = v___x_2870_;
goto v_reusejp_2894_;
}
else
{
lean_object* v_reuseFailAlloc_2896_; 
v_reuseFailAlloc_2896_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2896_, 0, v___x_2886_);
lean_ctor_set(v_reuseFailAlloc_2896_, 1, v_k_2874_);
lean_ctor_set(v_reuseFailAlloc_2896_, 2, v_v_2875_);
lean_ctor_set(v_reuseFailAlloc_2896_, 3, v___y_2889_);
lean_ctor_set(v_reuseFailAlloc_2896_, 4, v___x_2893_);
v___x_2895_ = v_reuseFailAlloc_2896_;
goto v_reusejp_2894_;
}
v_reusejp_2894_:
{
return v___x_2895_;
}
}
}
v___jp_2899_:
{
lean_object* v___x_2901_; lean_object* v___x_2903_; 
v___x_2901_ = lean_nat_add(v___x_2898_, v___y_2900_);
lean_dec(v___y_2900_);
lean_dec(v___x_2898_);
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v_l_2876_);
lean_ctor_set(v___x_2850_, 3, v_l_2858_);
lean_ctor_set(v___x_2850_, 2, v_v_2857_);
lean_ctor_set(v___x_2850_, 1, v_k_2856_);
lean_ctor_set(v___x_2850_, 0, v___x_2901_);
v___x_2903_ = v___x_2850_;
goto v_reusejp_2902_;
}
else
{
lean_object* v_reuseFailAlloc_2907_; 
v_reuseFailAlloc_2907_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2907_, 0, v___x_2901_);
lean_ctor_set(v_reuseFailAlloc_2907_, 1, v_k_2856_);
lean_ctor_set(v_reuseFailAlloc_2907_, 2, v_v_2857_);
lean_ctor_set(v_reuseFailAlloc_2907_, 3, v_l_2858_);
lean_ctor_set(v_reuseFailAlloc_2907_, 4, v_l_2876_);
v___x_2903_ = v_reuseFailAlloc_2907_;
goto v_reusejp_2902_;
}
v_reusejp_2902_:
{
lean_object* v___x_2904_; 
v___x_2904_ = lean_nat_add(v___x_2884_, v_size_2854_);
if (!lean_is_scalar(v_r_2877_))
{
lean_object* v_size_2905_; 
v_size_2905_ = lean_ctor_get(v_r_2877_, 0);
lean_inc(v_size_2905_);
v___y_2888_ = v___x_2904_;
v___y_2889_ = v___x_2903_;
v___y_2890_ = v_size_2905_;
goto v___jp_2887_;
}
else
{
lean_object* v___x_2906_; 
v___x_2906_ = lean_unsigned_to_nat(0u);
v___y_2888_ = v___x_2904_;
v___y_2889_ = v___x_2903_;
v___y_2890_ = v___x_2906_;
goto v___jp_2887_;
}
}
}
}
}
else
{
lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2922_; 
v___x_2916_ = lean_unsigned_to_nat(1u);
v___x_2917_ = lean_nat_add(v___x_2916_, v_size_2855_);
lean_dec(v_size_2855_);
v___x_2918_ = lean_nat_add(v___x_2917_, v_size_2854_);
lean_dec(v___x_2917_);
v___x_2919_ = lean_nat_add(v___x_2916_, v_size_2854_);
v___x_2920_ = lean_nat_add(v___x_2919_, v_size_2873_);
lean_dec(v___x_2919_);
if (v_isShared_2871_ == 0)
{
lean_ctor_set(v___x_2870_, 4, v_r_2848_);
lean_ctor_set(v___x_2870_, 3, v_r_2859_);
lean_ctor_set(v___x_2870_, 2, v_v_2846_);
lean_ctor_set(v___x_2870_, 1, v_k_2845_);
lean_ctor_set(v___x_2870_, 0, v___x_2920_);
v___x_2922_ = v___x_2870_;
goto v_reusejp_2921_;
}
else
{
lean_object* v_reuseFailAlloc_2926_; 
v_reuseFailAlloc_2926_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2926_, 0, v___x_2920_);
lean_ctor_set(v_reuseFailAlloc_2926_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_2926_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_2926_, 3, v_r_2859_);
lean_ctor_set(v_reuseFailAlloc_2926_, 4, v_r_2848_);
v___x_2922_ = v_reuseFailAlloc_2926_;
goto v_reusejp_2921_;
}
v_reusejp_2921_:
{
lean_object* v___x_2924_; 
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v___x_2922_);
lean_ctor_set(v___x_2850_, 3, v_l_2858_);
lean_ctor_set(v___x_2850_, 2, v_v_2857_);
lean_ctor_set(v___x_2850_, 1, v_k_2856_);
lean_ctor_set(v___x_2850_, 0, v___x_2918_);
v___x_2924_ = v___x_2850_;
goto v_reusejp_2923_;
}
else
{
lean_object* v_reuseFailAlloc_2925_; 
v_reuseFailAlloc_2925_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2925_, 0, v___x_2918_);
lean_ctor_set(v_reuseFailAlloc_2925_, 1, v_k_2856_);
lean_ctor_set(v_reuseFailAlloc_2925_, 2, v_v_2857_);
lean_ctor_set(v_reuseFailAlloc_2925_, 3, v_l_2858_);
lean_ctor_set(v_reuseFailAlloc_2925_, 4, v___x_2922_);
v___x_2924_ = v_reuseFailAlloc_2925_;
goto v_reusejp_2923_;
}
v_reusejp_2923_:
{
return v___x_2924_;
}
}
}
}
else
{
lean_object* v___x_2927_; lean_object* v___x_2928_; 
lean_dec_ref_known(v_l_2858_, 5);
lean_del_object(v___x_2870_);
lean_dec(v_v_2857_);
lean_dec(v_k_2856_);
lean_dec(v_size_2855_);
lean_dec_ref_known(v_r_2848_, 5);
lean_del_object(v___x_2850_);
lean_dec(v_v_2846_);
lean_dec(v_k_2845_);
v___x_2927_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3);
v___x_2928_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_2927_);
return v___x_2928_;
}
}
else
{
lean_object* v___x_2929_; lean_object* v___x_2930_; 
lean_del_object(v___x_2870_);
lean_dec(v_r_2859_);
lean_dec(v_v_2857_);
lean_dec(v_k_2856_);
lean_dec(v_size_2855_);
lean_dec_ref_known(v_r_2848_, 5);
lean_del_object(v___x_2850_);
lean_dec(v_v_2846_);
lean_dec(v_k_2845_);
v___x_2929_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4);
v___x_2930_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_2929_);
return v___x_2930_;
}
}
}
}
else
{
lean_object* v_size_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2941_; 
v_size_2937_ = lean_ctor_get(v_r_2848_, 0);
v___x_2938_ = lean_unsigned_to_nat(1u);
v___x_2939_ = lean_nat_add(v___x_2938_, v_size_2937_);
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 3, v___x_2853_);
lean_ctor_set(v___x_2850_, 0, v___x_2939_);
v___x_2941_ = v___x_2850_;
goto v_reusejp_2940_;
}
else
{
lean_object* v_reuseFailAlloc_2942_; 
v_reuseFailAlloc_2942_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2942_, 0, v___x_2939_);
lean_ctor_set(v_reuseFailAlloc_2942_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_2942_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_2942_, 3, v___x_2853_);
lean_ctor_set(v_reuseFailAlloc_2942_, 4, v_r_2848_);
v___x_2941_ = v_reuseFailAlloc_2942_;
goto v_reusejp_2940_;
}
v_reusejp_2940_:
{
return v___x_2941_;
}
}
}
else
{
if (!lean_is_scalar(v___x_2853_))
{
lean_object* v_l_2943_; 
v_l_2943_ = lean_ctor_get(v___x_2853_, 3);
if (!lean_is_scalar(v_l_2943_))
{
lean_object* v_r_2944_; 
lean_inc_ref(v_l_2943_);
v_r_2944_ = lean_ctor_get(v___x_2853_, 4);
lean_inc(v_r_2944_);
if (!lean_is_scalar(v_r_2944_))
{
lean_object* v_size_2945_; lean_object* v_k_2946_; lean_object* v_v_2947_; lean_object* v___x_2949_; uint8_t v_isShared_2950_; uint8_t v_isSharedCheck_2961_; 
v_size_2945_ = lean_ctor_get(v___x_2853_, 0);
v_k_2946_ = lean_ctor_get(v___x_2853_, 1);
v_v_2947_ = lean_ctor_get(v___x_2853_, 2);
v_isSharedCheck_2961_ = !lean_is_exclusive(v___x_2853_);
if (v_isSharedCheck_2961_ == 0)
{
lean_object* v_unused_2962_; lean_object* v_unused_2963_; 
v_unused_2962_ = lean_ctor_get(v___x_2853_, 4);
lean_dec(v_unused_2962_);
v_unused_2963_ = lean_ctor_get(v___x_2853_, 3);
lean_dec(v_unused_2963_);
v___x_2949_ = v___x_2853_;
v_isShared_2950_ = v_isSharedCheck_2961_;
goto v_resetjp_2948_;
}
else
{
lean_inc(v_v_2947_);
lean_inc(v_k_2946_);
lean_inc(v_size_2945_);
lean_dec(v___x_2853_);
v___x_2949_ = lean_box(0);
v_isShared_2950_ = v_isSharedCheck_2961_;
goto v_resetjp_2948_;
}
v_resetjp_2948_:
{
lean_object* v_size_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2956_; 
v_size_2951_ = lean_ctor_get(v_r_2944_, 0);
v___x_2952_ = lean_unsigned_to_nat(1u);
v___x_2953_ = lean_nat_add(v___x_2952_, v_size_2945_);
lean_dec(v_size_2945_);
v___x_2954_ = lean_nat_add(v___x_2952_, v_size_2951_);
if (v_isShared_2950_ == 0)
{
lean_ctor_set(v___x_2949_, 4, v_r_2848_);
lean_ctor_set(v___x_2949_, 3, v_r_2944_);
lean_ctor_set(v___x_2949_, 2, v_v_2846_);
lean_ctor_set(v___x_2949_, 1, v_k_2845_);
lean_ctor_set(v___x_2949_, 0, v___x_2954_);
v___x_2956_ = v___x_2949_;
goto v_reusejp_2955_;
}
else
{
lean_object* v_reuseFailAlloc_2960_; 
v_reuseFailAlloc_2960_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2960_, 0, v___x_2954_);
lean_ctor_set(v_reuseFailAlloc_2960_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_2960_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_2960_, 3, v_r_2944_);
lean_ctor_set(v_reuseFailAlloc_2960_, 4, v_r_2848_);
v___x_2956_ = v_reuseFailAlloc_2960_;
goto v_reusejp_2955_;
}
v_reusejp_2955_:
{
lean_object* v___x_2958_; 
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v___x_2956_);
lean_ctor_set(v___x_2850_, 3, v_l_2943_);
lean_ctor_set(v___x_2850_, 2, v_v_2947_);
lean_ctor_set(v___x_2850_, 1, v_k_2946_);
lean_ctor_set(v___x_2850_, 0, v___x_2953_);
v___x_2958_ = v___x_2850_;
goto v_reusejp_2957_;
}
else
{
lean_object* v_reuseFailAlloc_2959_; 
v_reuseFailAlloc_2959_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2959_, 0, v___x_2953_);
lean_ctor_set(v_reuseFailAlloc_2959_, 1, v_k_2946_);
lean_ctor_set(v_reuseFailAlloc_2959_, 2, v_v_2947_);
lean_ctor_set(v_reuseFailAlloc_2959_, 3, v_l_2943_);
lean_ctor_set(v_reuseFailAlloc_2959_, 4, v___x_2956_);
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
else
{
lean_object* v_k_2964_; lean_object* v_v_2965_; lean_object* v___x_2967_; uint8_t v_isShared_2968_; uint8_t v_isSharedCheck_2977_; 
v_k_2964_ = lean_ctor_get(v___x_2853_, 1);
v_v_2965_ = lean_ctor_get(v___x_2853_, 2);
v_isSharedCheck_2977_ = !lean_is_exclusive(v___x_2853_);
if (v_isSharedCheck_2977_ == 0)
{
lean_object* v_unused_2978_; lean_object* v_unused_2979_; lean_object* v_unused_2980_; 
v_unused_2978_ = lean_ctor_get(v___x_2853_, 4);
lean_dec(v_unused_2978_);
v_unused_2979_ = lean_ctor_get(v___x_2853_, 3);
lean_dec(v_unused_2979_);
v_unused_2980_ = lean_ctor_get(v___x_2853_, 0);
lean_dec(v_unused_2980_);
v___x_2967_ = v___x_2853_;
v_isShared_2968_ = v_isSharedCheck_2977_;
goto v_resetjp_2966_;
}
else
{
lean_inc(v_v_2965_);
lean_inc(v_k_2964_);
lean_dec(v___x_2853_);
v___x_2967_ = lean_box(0);
v_isShared_2968_ = v_isSharedCheck_2977_;
goto v_resetjp_2966_;
}
v_resetjp_2966_:
{
lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2972_; 
v___x_2969_ = lean_unsigned_to_nat(3u);
v___x_2970_ = lean_unsigned_to_nat(1u);
if (v_isShared_2968_ == 0)
{
lean_ctor_set(v___x_2967_, 3, v_r_2944_);
lean_ctor_set(v___x_2967_, 2, v_v_2846_);
lean_ctor_set(v___x_2967_, 1, v_k_2845_);
lean_ctor_set(v___x_2967_, 0, v___x_2970_);
v___x_2972_ = v___x_2967_;
goto v_reusejp_2971_;
}
else
{
lean_object* v_reuseFailAlloc_2976_; 
v_reuseFailAlloc_2976_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2976_, 0, v___x_2970_);
lean_ctor_set(v_reuseFailAlloc_2976_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_2976_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_2976_, 3, v_r_2944_);
lean_ctor_set(v_reuseFailAlloc_2976_, 4, v_r_2944_);
v___x_2972_ = v_reuseFailAlloc_2976_;
goto v_reusejp_2971_;
}
v_reusejp_2971_:
{
lean_object* v___x_2974_; 
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v___x_2972_);
lean_ctor_set(v___x_2850_, 3, v_l_2943_);
lean_ctor_set(v___x_2850_, 2, v_v_2965_);
lean_ctor_set(v___x_2850_, 1, v_k_2964_);
lean_ctor_set(v___x_2850_, 0, v___x_2969_);
v___x_2974_ = v___x_2850_;
goto v_reusejp_2973_;
}
else
{
lean_object* v_reuseFailAlloc_2975_; 
v_reuseFailAlloc_2975_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2975_, 0, v___x_2969_);
lean_ctor_set(v_reuseFailAlloc_2975_, 1, v_k_2964_);
lean_ctor_set(v_reuseFailAlloc_2975_, 2, v_v_2965_);
lean_ctor_set(v_reuseFailAlloc_2975_, 3, v_l_2943_);
lean_ctor_set(v_reuseFailAlloc_2975_, 4, v___x_2972_);
v___x_2974_ = v_reuseFailAlloc_2975_;
goto v_reusejp_2973_;
}
v_reusejp_2973_:
{
return v___x_2974_;
}
}
}
}
}
else
{
lean_object* v_r_2981_; 
v_r_2981_ = lean_ctor_get(v___x_2853_, 4);
lean_inc(v_r_2981_);
if (!lean_is_scalar(v_r_2981_))
{
lean_object* v_k_2982_; lean_object* v_v_2983_; lean_object* v___x_2985_; uint8_t v_isShared_2986_; uint8_t v_isSharedCheck_3007_; 
lean_inc(v_l_2943_);
v_k_2982_ = lean_ctor_get(v___x_2853_, 1);
v_v_2983_ = lean_ctor_get(v___x_2853_, 2);
v_isSharedCheck_3007_ = !lean_is_exclusive(v___x_2853_);
if (v_isSharedCheck_3007_ == 0)
{
lean_object* v_unused_3008_; lean_object* v_unused_3009_; lean_object* v_unused_3010_; 
v_unused_3008_ = lean_ctor_get(v___x_2853_, 4);
lean_dec(v_unused_3008_);
v_unused_3009_ = lean_ctor_get(v___x_2853_, 3);
lean_dec(v_unused_3009_);
v_unused_3010_ = lean_ctor_get(v___x_2853_, 0);
lean_dec(v_unused_3010_);
v___x_2985_ = v___x_2853_;
v_isShared_2986_ = v_isSharedCheck_3007_;
goto v_resetjp_2984_;
}
else
{
lean_inc(v_v_2983_);
lean_inc(v_k_2982_);
lean_dec(v___x_2853_);
v___x_2985_ = lean_box(0);
v_isShared_2986_ = v_isSharedCheck_3007_;
goto v_resetjp_2984_;
}
v_resetjp_2984_:
{
lean_object* v_k_2987_; lean_object* v_v_2988_; lean_object* v___x_2990_; uint8_t v_isShared_2991_; uint8_t v_isSharedCheck_3003_; 
v_k_2987_ = lean_ctor_get(v_r_2981_, 1);
v_v_2988_ = lean_ctor_get(v_r_2981_, 2);
v_isSharedCheck_3003_ = !lean_is_exclusive(v_r_2981_);
if (v_isSharedCheck_3003_ == 0)
{
lean_object* v_unused_3004_; lean_object* v_unused_3005_; lean_object* v_unused_3006_; 
v_unused_3004_ = lean_ctor_get(v_r_2981_, 4);
lean_dec(v_unused_3004_);
v_unused_3005_ = lean_ctor_get(v_r_2981_, 3);
lean_dec(v_unused_3005_);
v_unused_3006_ = lean_ctor_get(v_r_2981_, 0);
lean_dec(v_unused_3006_);
v___x_2990_ = v_r_2981_;
v_isShared_2991_ = v_isSharedCheck_3003_;
goto v_resetjp_2989_;
}
else
{
lean_inc(v_v_2988_);
lean_inc(v_k_2987_);
lean_dec(v_r_2981_);
v___x_2990_ = lean_box(0);
v_isShared_2991_ = v_isSharedCheck_3003_;
goto v_resetjp_2989_;
}
v_resetjp_2989_:
{
lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2995_; 
v___x_2992_ = lean_unsigned_to_nat(3u);
v___x_2993_ = lean_unsigned_to_nat(1u);
if (v_isShared_2991_ == 0)
{
lean_ctor_set(v___x_2990_, 4, v_l_2943_);
lean_ctor_set(v___x_2990_, 3, v_l_2943_);
lean_ctor_set(v___x_2990_, 2, v_v_2983_);
lean_ctor_set(v___x_2990_, 1, v_k_2982_);
lean_ctor_set(v___x_2990_, 0, v___x_2993_);
v___x_2995_ = v___x_2990_;
goto v_reusejp_2994_;
}
else
{
lean_object* v_reuseFailAlloc_3002_; 
v_reuseFailAlloc_3002_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3002_, 0, v___x_2993_);
lean_ctor_set(v_reuseFailAlloc_3002_, 1, v_k_2982_);
lean_ctor_set(v_reuseFailAlloc_3002_, 2, v_v_2983_);
lean_ctor_set(v_reuseFailAlloc_3002_, 3, v_l_2943_);
lean_ctor_set(v_reuseFailAlloc_3002_, 4, v_l_2943_);
v___x_2995_ = v_reuseFailAlloc_3002_;
goto v_reusejp_2994_;
}
v_reusejp_2994_:
{
lean_object* v___x_2997_; 
if (v_isShared_2986_ == 0)
{
lean_ctor_set(v___x_2985_, 4, v_l_2943_);
lean_ctor_set(v___x_2985_, 2, v_v_2846_);
lean_ctor_set(v___x_2985_, 1, v_k_2845_);
lean_ctor_set(v___x_2985_, 0, v___x_2993_);
v___x_2997_ = v___x_2985_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_3001_; 
v_reuseFailAlloc_3001_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3001_, 0, v___x_2993_);
lean_ctor_set(v_reuseFailAlloc_3001_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_3001_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_3001_, 3, v_l_2943_);
lean_ctor_set(v_reuseFailAlloc_3001_, 4, v_l_2943_);
v___x_2997_ = v_reuseFailAlloc_3001_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
lean_object* v___x_2999_; 
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v___x_2997_);
lean_ctor_set(v___x_2850_, 3, v___x_2995_);
lean_ctor_set(v___x_2850_, 2, v_v_2988_);
lean_ctor_set(v___x_2850_, 1, v_k_2987_);
lean_ctor_set(v___x_2850_, 0, v___x_2992_);
v___x_2999_ = v___x_2850_;
goto v_reusejp_2998_;
}
else
{
lean_object* v_reuseFailAlloc_3000_; 
v_reuseFailAlloc_3000_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3000_, 0, v___x_2992_);
lean_ctor_set(v_reuseFailAlloc_3000_, 1, v_k_2987_);
lean_ctor_set(v_reuseFailAlloc_3000_, 2, v_v_2988_);
lean_ctor_set(v_reuseFailAlloc_3000_, 3, v___x_2995_);
lean_ctor_set(v_reuseFailAlloc_3000_, 4, v___x_2997_);
v___x_2999_ = v_reuseFailAlloc_3000_;
goto v_reusejp_2998_;
}
v_reusejp_2998_:
{
return v___x_2999_;
}
}
}
}
}
}
else
{
lean_object* v___x_3011_; lean_object* v___x_3013_; 
v___x_3011_ = lean_unsigned_to_nat(2u);
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v_r_2981_);
lean_ctor_set(v___x_2850_, 3, v___x_2853_);
lean_ctor_set(v___x_2850_, 0, v___x_3011_);
v___x_3013_ = v___x_2850_;
goto v_reusejp_3012_;
}
else
{
lean_object* v_reuseFailAlloc_3014_; 
v_reuseFailAlloc_3014_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3014_, 0, v___x_3011_);
lean_ctor_set(v_reuseFailAlloc_3014_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_3014_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_3014_, 3, v___x_2853_);
lean_ctor_set(v_reuseFailAlloc_3014_, 4, v_r_2981_);
v___x_3013_ = v_reuseFailAlloc_3014_;
goto v_reusejp_3012_;
}
v_reusejp_3012_:
{
return v___x_3013_;
}
}
}
}
else
{
lean_object* v___x_3015_; lean_object* v___x_3017_; 
v___x_3015_ = lean_unsigned_to_nat(1u);
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v___x_2853_);
lean_ctor_set(v___x_2850_, 3, v___x_2853_);
lean_ctor_set(v___x_2850_, 0, v___x_3015_);
v___x_3017_ = v___x_2850_;
goto v_reusejp_3016_;
}
else
{
lean_object* v_reuseFailAlloc_3018_; 
v_reuseFailAlloc_3018_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3018_, 0, v___x_3015_);
lean_ctor_set(v_reuseFailAlloc_3018_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_3018_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_3018_, 3, v___x_2853_);
lean_ctor_set(v_reuseFailAlloc_3018_, 4, v___x_2853_);
v___x_3017_ = v_reuseFailAlloc_3018_;
goto v_reusejp_3016_;
}
v_reusejp_3016_:
{
return v___x_3017_;
}
}
}
}
case 1:
{
lean_object* v___x_3020_; 
lean_dec(v_v_2846_);
lean_dec(v_k_2845_);
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 2, v_v_2842_);
lean_ctor_set(v___x_2850_, 1, v_k_2841_);
v___x_3020_ = v___x_2850_;
goto v_reusejp_3019_;
}
else
{
lean_object* v_reuseFailAlloc_3021_; 
v_reuseFailAlloc_3021_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3021_, 0, v_size_2844_);
lean_ctor_set(v_reuseFailAlloc_3021_, 1, v_k_2841_);
lean_ctor_set(v_reuseFailAlloc_3021_, 2, v_v_2842_);
lean_ctor_set(v_reuseFailAlloc_3021_, 3, v_l_2847_);
lean_ctor_set(v_reuseFailAlloc_3021_, 4, v_r_2848_);
v___x_3020_ = v_reuseFailAlloc_3021_;
goto v_reusejp_3019_;
}
v_reusejp_3019_:
{
return v___x_3020_;
}
}
case 2:
{
lean_object* v___x_3022_; 
lean_dec(v_size_2844_);
v___x_3022_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_2841_, v_v_2842_, v_r_2848_);
if (!lean_is_scalar(v_l_2847_))
{
if (!lean_is_scalar(v___x_3022_))
{
lean_object* v_size_3023_; lean_object* v_size_3024_; lean_object* v_k_3025_; lean_object* v_v_3026_; lean_object* v_l_3027_; lean_object* v_r_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; uint8_t v___x_3031_; 
v_size_3023_ = lean_ctor_get(v_l_2847_, 0);
v_size_3024_ = lean_ctor_get(v___x_3022_, 0);
v_k_3025_ = lean_ctor_get(v___x_3022_, 1);
v_v_3026_ = lean_ctor_get(v___x_3022_, 2);
v_l_3027_ = lean_ctor_get(v___x_3022_, 3);
lean_inc(v_l_3027_);
v_r_3028_ = lean_ctor_get(v___x_3022_, 4);
v___x_3029_ = lean_unsigned_to_nat(3u);
v___x_3030_ = lean_nat_mul(v___x_3029_, v_size_3023_);
v___x_3031_ = lean_nat_dec_lt(v___x_3030_, v_size_3024_);
lean_dec(v___x_3030_);
if (v___x_3031_ == 0)
{
lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3036_; 
lean_dec(v_l_3027_);
v___x_3032_ = lean_unsigned_to_nat(1u);
v___x_3033_ = lean_nat_add(v___x_3032_, v_size_3023_);
v___x_3034_ = lean_nat_add(v___x_3033_, v_size_3024_);
lean_dec(v___x_3033_);
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v___x_3022_);
lean_ctor_set(v___x_2850_, 0, v___x_3034_);
v___x_3036_ = v___x_2850_;
goto v_reusejp_3035_;
}
else
{
lean_object* v_reuseFailAlloc_3037_; 
v_reuseFailAlloc_3037_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3037_, 0, v___x_3034_);
lean_ctor_set(v_reuseFailAlloc_3037_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_3037_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_3037_, 3, v_l_2847_);
lean_ctor_set(v_reuseFailAlloc_3037_, 4, v___x_3022_);
v___x_3036_ = v_reuseFailAlloc_3037_;
goto v_reusejp_3035_;
}
v_reusejp_3035_:
{
return v___x_3036_;
}
}
else
{
lean_object* v___x_3039_; uint8_t v_isShared_3040_; uint8_t v_isSharedCheck_3098_; 
lean_inc(v_r_3028_);
lean_inc(v_v_3026_);
lean_inc(v_k_3025_);
lean_inc(v_size_3024_);
v_isSharedCheck_3098_ = !lean_is_exclusive(v___x_3022_);
if (v_isSharedCheck_3098_ == 0)
{
lean_object* v_unused_3099_; lean_object* v_unused_3100_; lean_object* v_unused_3101_; lean_object* v_unused_3102_; lean_object* v_unused_3103_; 
v_unused_3099_ = lean_ctor_get(v___x_3022_, 4);
lean_dec(v_unused_3099_);
v_unused_3100_ = lean_ctor_get(v___x_3022_, 3);
lean_dec(v_unused_3100_);
v_unused_3101_ = lean_ctor_get(v___x_3022_, 2);
lean_dec(v_unused_3101_);
v_unused_3102_ = lean_ctor_get(v___x_3022_, 1);
lean_dec(v_unused_3102_);
v_unused_3103_ = lean_ctor_get(v___x_3022_, 0);
lean_dec(v_unused_3103_);
v___x_3039_ = v___x_3022_;
v_isShared_3040_ = v_isSharedCheck_3098_;
goto v_resetjp_3038_;
}
else
{
lean_dec(v___x_3022_);
v___x_3039_ = lean_box(0);
v_isShared_3040_ = v_isSharedCheck_3098_;
goto v_resetjp_3038_;
}
v_resetjp_3038_:
{
if (!lean_is_scalar(v_l_3027_))
{
if (!lean_is_scalar(v_r_3028_))
{
lean_object* v_size_3041_; lean_object* v_k_3042_; lean_object* v_v_3043_; lean_object* v_l_3044_; lean_object* v_r_3045_; lean_object* v_size_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; uint8_t v___x_3049_; 
v_size_3041_ = lean_ctor_get(v_l_3027_, 0);
v_k_3042_ = lean_ctor_get(v_l_3027_, 1);
v_v_3043_ = lean_ctor_get(v_l_3027_, 2);
v_l_3044_ = lean_ctor_get(v_l_3027_, 3);
v_r_3045_ = lean_ctor_get(v_l_3027_, 4);
v_size_3046_ = lean_ctor_get(v_r_3028_, 0);
v___x_3047_ = lean_unsigned_to_nat(2u);
v___x_3048_ = lean_nat_mul(v___x_3047_, v_size_3046_);
v___x_3049_ = lean_nat_dec_lt(v_size_3041_, v___x_3048_);
lean_dec(v___x_3048_);
if (v___x_3049_ == 0)
{
lean_object* v___x_3051_; uint8_t v_isShared_3052_; uint8_t v_isSharedCheck_3078_; 
lean_inc(v_r_3045_);
lean_inc(v_l_3044_);
lean_inc(v_v_3043_);
lean_inc(v_k_3042_);
v_isSharedCheck_3078_ = !lean_is_exclusive(v_l_3027_);
if (v_isSharedCheck_3078_ == 0)
{
lean_object* v_unused_3079_; lean_object* v_unused_3080_; lean_object* v_unused_3081_; lean_object* v_unused_3082_; lean_object* v_unused_3083_; 
v_unused_3079_ = lean_ctor_get(v_l_3027_, 4);
lean_dec(v_unused_3079_);
v_unused_3080_ = lean_ctor_get(v_l_3027_, 3);
lean_dec(v_unused_3080_);
v_unused_3081_ = lean_ctor_get(v_l_3027_, 2);
lean_dec(v_unused_3081_);
v_unused_3082_ = lean_ctor_get(v_l_3027_, 1);
lean_dec(v_unused_3082_);
v_unused_3083_ = lean_ctor_get(v_l_3027_, 0);
lean_dec(v_unused_3083_);
v___x_3051_ = v_l_3027_;
v_isShared_3052_ = v_isSharedCheck_3078_;
goto v_resetjp_3050_;
}
else
{
lean_dec(v_l_3027_);
v___x_3051_ = lean_box(0);
v_isShared_3052_ = v_isSharedCheck_3078_;
goto v_resetjp_3050_;
}
v_resetjp_3050_:
{
lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___y_3057_; lean_object* v___y_3058_; lean_object* v___y_3059_; lean_object* v___y_3068_; 
v___x_3053_ = lean_unsigned_to_nat(1u);
v___x_3054_ = lean_nat_add(v___x_3053_, v_size_3023_);
v___x_3055_ = lean_nat_add(v___x_3054_, v_size_3024_);
lean_dec(v_size_3024_);
if (!lean_is_scalar(v_l_3044_))
{
lean_object* v_size_3076_; 
v_size_3076_ = lean_ctor_get(v_l_3044_, 0);
lean_inc(v_size_3076_);
v___y_3068_ = v_size_3076_;
goto v___jp_3067_;
}
else
{
lean_object* v___x_3077_; 
v___x_3077_ = lean_unsigned_to_nat(0u);
v___y_3068_ = v___x_3077_;
goto v___jp_3067_;
}
v___jp_3056_:
{
lean_object* v___x_3060_; lean_object* v___x_3062_; 
v___x_3060_ = lean_nat_add(v___y_3057_, v___y_3059_);
lean_dec(v___y_3059_);
lean_dec(v___y_3057_);
if (v_isShared_3052_ == 0)
{
lean_ctor_set(v___x_3051_, 4, v_r_3028_);
lean_ctor_set(v___x_3051_, 3, v_r_3045_);
lean_ctor_set(v___x_3051_, 2, v_v_3026_);
lean_ctor_set(v___x_3051_, 1, v_k_3025_);
lean_ctor_set(v___x_3051_, 0, v___x_3060_);
v___x_3062_ = v___x_3051_;
goto v_reusejp_3061_;
}
else
{
lean_object* v_reuseFailAlloc_3066_; 
v_reuseFailAlloc_3066_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3066_, 0, v___x_3060_);
lean_ctor_set(v_reuseFailAlloc_3066_, 1, v_k_3025_);
lean_ctor_set(v_reuseFailAlloc_3066_, 2, v_v_3026_);
lean_ctor_set(v_reuseFailAlloc_3066_, 3, v_r_3045_);
lean_ctor_set(v_reuseFailAlloc_3066_, 4, v_r_3028_);
v___x_3062_ = v_reuseFailAlloc_3066_;
goto v_reusejp_3061_;
}
v_reusejp_3061_:
{
lean_object* v___x_3064_; 
if (v_isShared_3040_ == 0)
{
lean_ctor_set(v___x_3039_, 4, v___x_3062_);
lean_ctor_set(v___x_3039_, 3, v___y_3058_);
lean_ctor_set(v___x_3039_, 2, v_v_3043_);
lean_ctor_set(v___x_3039_, 1, v_k_3042_);
lean_ctor_set(v___x_3039_, 0, v___x_3055_);
v___x_3064_ = v___x_3039_;
goto v_reusejp_3063_;
}
else
{
lean_object* v_reuseFailAlloc_3065_; 
v_reuseFailAlloc_3065_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3065_, 0, v___x_3055_);
lean_ctor_set(v_reuseFailAlloc_3065_, 1, v_k_3042_);
lean_ctor_set(v_reuseFailAlloc_3065_, 2, v_v_3043_);
lean_ctor_set(v_reuseFailAlloc_3065_, 3, v___y_3058_);
lean_ctor_set(v_reuseFailAlloc_3065_, 4, v___x_3062_);
v___x_3064_ = v_reuseFailAlloc_3065_;
goto v_reusejp_3063_;
}
v_reusejp_3063_:
{
return v___x_3064_;
}
}
}
v___jp_3067_:
{
lean_object* v___x_3069_; lean_object* v___x_3071_; 
v___x_3069_ = lean_nat_add(v___x_3054_, v___y_3068_);
lean_dec(v___y_3068_);
lean_dec(v___x_3054_);
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v_l_3044_);
lean_ctor_set(v___x_2850_, 0, v___x_3069_);
v___x_3071_ = v___x_2850_;
goto v_reusejp_3070_;
}
else
{
lean_object* v_reuseFailAlloc_3075_; 
v_reuseFailAlloc_3075_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3075_, 0, v___x_3069_);
lean_ctor_set(v_reuseFailAlloc_3075_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_3075_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_3075_, 3, v_l_2847_);
lean_ctor_set(v_reuseFailAlloc_3075_, 4, v_l_3044_);
v___x_3071_ = v_reuseFailAlloc_3075_;
goto v_reusejp_3070_;
}
v_reusejp_3070_:
{
lean_object* v___x_3072_; 
v___x_3072_ = lean_nat_add(v___x_3053_, v_size_3046_);
if (!lean_is_scalar(v_r_3045_))
{
lean_object* v_size_3073_; 
v_size_3073_ = lean_ctor_get(v_r_3045_, 0);
lean_inc(v_size_3073_);
v___y_3057_ = v___x_3072_;
v___y_3058_ = v___x_3071_;
v___y_3059_ = v_size_3073_;
goto v___jp_3056_;
}
else
{
lean_object* v___x_3074_; 
v___x_3074_ = lean_unsigned_to_nat(0u);
v___y_3057_ = v___x_3072_;
v___y_3058_ = v___x_3071_;
v___y_3059_ = v___x_3074_;
goto v___jp_3056_;
}
}
}
}
}
else
{
lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3089_; 
v___x_3084_ = lean_unsigned_to_nat(1u);
v___x_3085_ = lean_nat_add(v___x_3084_, v_size_3023_);
v___x_3086_ = lean_nat_add(v___x_3085_, v_size_3024_);
lean_dec(v_size_3024_);
v___x_3087_ = lean_nat_add(v___x_3085_, v_size_3041_);
lean_dec(v___x_3085_);
if (v_isShared_3040_ == 0)
{
lean_ctor_set(v___x_3039_, 4, v_l_3027_);
lean_ctor_set(v___x_3039_, 3, v_l_2847_);
lean_ctor_set(v___x_3039_, 2, v_v_2846_);
lean_ctor_set(v___x_3039_, 1, v_k_2845_);
lean_ctor_set(v___x_3039_, 0, v___x_3087_);
v___x_3089_ = v___x_3039_;
goto v_reusejp_3088_;
}
else
{
lean_object* v_reuseFailAlloc_3093_; 
v_reuseFailAlloc_3093_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3093_, 0, v___x_3087_);
lean_ctor_set(v_reuseFailAlloc_3093_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_3093_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_3093_, 3, v_l_2847_);
lean_ctor_set(v_reuseFailAlloc_3093_, 4, v_l_3027_);
v___x_3089_ = v_reuseFailAlloc_3093_;
goto v_reusejp_3088_;
}
v_reusejp_3088_:
{
lean_object* v___x_3091_; 
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v_r_3028_);
lean_ctor_set(v___x_2850_, 3, v___x_3089_);
lean_ctor_set(v___x_2850_, 2, v_v_3026_);
lean_ctor_set(v___x_2850_, 1, v_k_3025_);
lean_ctor_set(v___x_2850_, 0, v___x_3086_);
v___x_3091_ = v___x_2850_;
goto v_reusejp_3090_;
}
else
{
lean_object* v_reuseFailAlloc_3092_; 
v_reuseFailAlloc_3092_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3092_, 0, v___x_3086_);
lean_ctor_set(v_reuseFailAlloc_3092_, 1, v_k_3025_);
lean_ctor_set(v_reuseFailAlloc_3092_, 2, v_v_3026_);
lean_ctor_set(v_reuseFailAlloc_3092_, 3, v___x_3089_);
lean_ctor_set(v_reuseFailAlloc_3092_, 4, v_r_3028_);
v___x_3091_ = v_reuseFailAlloc_3092_;
goto v_reusejp_3090_;
}
v_reusejp_3090_:
{
return v___x_3091_;
}
}
}
}
else
{
lean_object* v___x_3094_; lean_object* v___x_3095_; 
lean_dec_ref_known(v_l_3027_, 5);
lean_del_object(v___x_3039_);
lean_dec(v_v_3026_);
lean_dec(v_k_3025_);
lean_dec(v_size_3024_);
lean_dec_ref_known(v_l_2847_, 5);
lean_del_object(v___x_2850_);
lean_dec(v_v_2846_);
lean_dec(v_k_2845_);
v___x_3094_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7);
v___x_3095_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3094_);
return v___x_3095_;
}
}
else
{
lean_object* v___x_3096_; lean_object* v___x_3097_; 
lean_del_object(v___x_3039_);
lean_dec(v_r_3028_);
lean_dec(v_v_3026_);
lean_dec(v_k_3025_);
lean_dec(v_size_3024_);
lean_dec_ref_known(v_l_2847_, 5);
lean_del_object(v___x_2850_);
lean_dec(v_v_2846_);
lean_dec(v_k_2845_);
v___x_3096_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8);
v___x_3097_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3096_);
return v___x_3097_;
}
}
}
}
else
{
lean_object* v_size_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3108_; 
v_size_3104_ = lean_ctor_get(v_l_2847_, 0);
v___x_3105_ = lean_unsigned_to_nat(1u);
v___x_3106_ = lean_nat_add(v___x_3105_, v_size_3104_);
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v___x_3022_);
lean_ctor_set(v___x_2850_, 0, v___x_3106_);
v___x_3108_ = v___x_2850_;
goto v_reusejp_3107_;
}
else
{
lean_object* v_reuseFailAlloc_3109_; 
v_reuseFailAlloc_3109_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3109_, 0, v___x_3106_);
lean_ctor_set(v_reuseFailAlloc_3109_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_3109_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_3109_, 3, v_l_2847_);
lean_ctor_set(v_reuseFailAlloc_3109_, 4, v___x_3022_);
v___x_3108_ = v_reuseFailAlloc_3109_;
goto v_reusejp_3107_;
}
v_reusejp_3107_:
{
return v___x_3108_;
}
}
}
else
{
if (!lean_is_scalar(v___x_3022_))
{
lean_object* v_l_3110_; 
v_l_3110_ = lean_ctor_get(v___x_3022_, 3);
lean_inc(v_l_3110_);
if (!lean_is_scalar(v_l_3110_))
{
lean_object* v_r_3111_; 
v_r_3111_ = lean_ctor_get(v___x_3022_, 4);
lean_inc(v_r_3111_);
if (!lean_is_scalar(v_r_3111_))
{
lean_object* v_size_3112_; lean_object* v_k_3113_; lean_object* v_v_3114_; lean_object* v___x_3116_; uint8_t v_isShared_3117_; uint8_t v_isSharedCheck_3128_; 
v_size_3112_ = lean_ctor_get(v___x_3022_, 0);
v_k_3113_ = lean_ctor_get(v___x_3022_, 1);
v_v_3114_ = lean_ctor_get(v___x_3022_, 2);
v_isSharedCheck_3128_ = !lean_is_exclusive(v___x_3022_);
if (v_isSharedCheck_3128_ == 0)
{
lean_object* v_unused_3129_; lean_object* v_unused_3130_; 
v_unused_3129_ = lean_ctor_get(v___x_3022_, 4);
lean_dec(v_unused_3129_);
v_unused_3130_ = lean_ctor_get(v___x_3022_, 3);
lean_dec(v_unused_3130_);
v___x_3116_ = v___x_3022_;
v_isShared_3117_ = v_isSharedCheck_3128_;
goto v_resetjp_3115_;
}
else
{
lean_inc(v_v_3114_);
lean_inc(v_k_3113_);
lean_inc(v_size_3112_);
lean_dec(v___x_3022_);
v___x_3116_ = lean_box(0);
v_isShared_3117_ = v_isSharedCheck_3128_;
goto v_resetjp_3115_;
}
v_resetjp_3115_:
{
lean_object* v_size_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3123_; 
v_size_3118_ = lean_ctor_get(v_l_3110_, 0);
v___x_3119_ = lean_unsigned_to_nat(1u);
v___x_3120_ = lean_nat_add(v___x_3119_, v_size_3112_);
lean_dec(v_size_3112_);
v___x_3121_ = lean_nat_add(v___x_3119_, v_size_3118_);
if (v_isShared_3117_ == 0)
{
lean_ctor_set(v___x_3116_, 4, v_l_3110_);
lean_ctor_set(v___x_3116_, 3, v_l_2847_);
lean_ctor_set(v___x_3116_, 2, v_v_2846_);
lean_ctor_set(v___x_3116_, 1, v_k_2845_);
lean_ctor_set(v___x_3116_, 0, v___x_3121_);
v___x_3123_ = v___x_3116_;
goto v_reusejp_3122_;
}
else
{
lean_object* v_reuseFailAlloc_3127_; 
v_reuseFailAlloc_3127_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3127_, 0, v___x_3121_);
lean_ctor_set(v_reuseFailAlloc_3127_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_3127_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_3127_, 3, v_l_2847_);
lean_ctor_set(v_reuseFailAlloc_3127_, 4, v_l_3110_);
v___x_3123_ = v_reuseFailAlloc_3127_;
goto v_reusejp_3122_;
}
v_reusejp_3122_:
{
lean_object* v___x_3125_; 
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v_r_3111_);
lean_ctor_set(v___x_2850_, 3, v___x_3123_);
lean_ctor_set(v___x_2850_, 2, v_v_3114_);
lean_ctor_set(v___x_2850_, 1, v_k_3113_);
lean_ctor_set(v___x_2850_, 0, v___x_3120_);
v___x_3125_ = v___x_2850_;
goto v_reusejp_3124_;
}
else
{
lean_object* v_reuseFailAlloc_3126_; 
v_reuseFailAlloc_3126_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3126_, 0, v___x_3120_);
lean_ctor_set(v_reuseFailAlloc_3126_, 1, v_k_3113_);
lean_ctor_set(v_reuseFailAlloc_3126_, 2, v_v_3114_);
lean_ctor_set(v_reuseFailAlloc_3126_, 3, v___x_3123_);
lean_ctor_set(v_reuseFailAlloc_3126_, 4, v_r_3111_);
v___x_3125_ = v_reuseFailAlloc_3126_;
goto v_reusejp_3124_;
}
v_reusejp_3124_:
{
return v___x_3125_;
}
}
}
}
else
{
lean_object* v_k_3131_; lean_object* v_v_3132_; lean_object* v___x_3134_; uint8_t v_isShared_3135_; uint8_t v_isSharedCheck_3156_; 
v_k_3131_ = lean_ctor_get(v___x_3022_, 1);
v_v_3132_ = lean_ctor_get(v___x_3022_, 2);
v_isSharedCheck_3156_ = !lean_is_exclusive(v___x_3022_);
if (v_isSharedCheck_3156_ == 0)
{
lean_object* v_unused_3157_; lean_object* v_unused_3158_; lean_object* v_unused_3159_; 
v_unused_3157_ = lean_ctor_get(v___x_3022_, 4);
lean_dec(v_unused_3157_);
v_unused_3158_ = lean_ctor_get(v___x_3022_, 3);
lean_dec(v_unused_3158_);
v_unused_3159_ = lean_ctor_get(v___x_3022_, 0);
lean_dec(v_unused_3159_);
v___x_3134_ = v___x_3022_;
v_isShared_3135_ = v_isSharedCheck_3156_;
goto v_resetjp_3133_;
}
else
{
lean_inc(v_v_3132_);
lean_inc(v_k_3131_);
lean_dec(v___x_3022_);
v___x_3134_ = lean_box(0);
v_isShared_3135_ = v_isSharedCheck_3156_;
goto v_resetjp_3133_;
}
v_resetjp_3133_:
{
lean_object* v_k_3136_; lean_object* v_v_3137_; lean_object* v___x_3139_; uint8_t v_isShared_3140_; uint8_t v_isSharedCheck_3152_; 
v_k_3136_ = lean_ctor_get(v_l_3110_, 1);
v_v_3137_ = lean_ctor_get(v_l_3110_, 2);
v_isSharedCheck_3152_ = !lean_is_exclusive(v_l_3110_);
if (v_isSharedCheck_3152_ == 0)
{
lean_object* v_unused_3153_; lean_object* v_unused_3154_; lean_object* v_unused_3155_; 
v_unused_3153_ = lean_ctor_get(v_l_3110_, 4);
lean_dec(v_unused_3153_);
v_unused_3154_ = lean_ctor_get(v_l_3110_, 3);
lean_dec(v_unused_3154_);
v_unused_3155_ = lean_ctor_get(v_l_3110_, 0);
lean_dec(v_unused_3155_);
v___x_3139_ = v_l_3110_;
v_isShared_3140_ = v_isSharedCheck_3152_;
goto v_resetjp_3138_;
}
else
{
lean_inc(v_v_3137_);
lean_inc(v_k_3136_);
lean_dec(v_l_3110_);
v___x_3139_ = lean_box(0);
v_isShared_3140_ = v_isSharedCheck_3152_;
goto v_resetjp_3138_;
}
v_resetjp_3138_:
{
lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3144_; 
v___x_3141_ = lean_unsigned_to_nat(3u);
v___x_3142_ = lean_unsigned_to_nat(1u);
if (v_isShared_3140_ == 0)
{
lean_ctor_set(v___x_3139_, 4, v_r_3111_);
lean_ctor_set(v___x_3139_, 3, v_r_3111_);
lean_ctor_set(v___x_3139_, 2, v_v_2846_);
lean_ctor_set(v___x_3139_, 1, v_k_2845_);
lean_ctor_set(v___x_3139_, 0, v___x_3142_);
v___x_3144_ = v___x_3139_;
goto v_reusejp_3143_;
}
else
{
lean_object* v_reuseFailAlloc_3151_; 
v_reuseFailAlloc_3151_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3151_, 0, v___x_3142_);
lean_ctor_set(v_reuseFailAlloc_3151_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_3151_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_3151_, 3, v_r_3111_);
lean_ctor_set(v_reuseFailAlloc_3151_, 4, v_r_3111_);
v___x_3144_ = v_reuseFailAlloc_3151_;
goto v_reusejp_3143_;
}
v_reusejp_3143_:
{
lean_object* v___x_3146_; 
if (v_isShared_3135_ == 0)
{
lean_ctor_set(v___x_3134_, 3, v_r_3111_);
lean_ctor_set(v___x_3134_, 0, v___x_3142_);
v___x_3146_ = v___x_3134_;
goto v_reusejp_3145_;
}
else
{
lean_object* v_reuseFailAlloc_3150_; 
v_reuseFailAlloc_3150_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3150_, 0, v___x_3142_);
lean_ctor_set(v_reuseFailAlloc_3150_, 1, v_k_3131_);
lean_ctor_set(v_reuseFailAlloc_3150_, 2, v_v_3132_);
lean_ctor_set(v_reuseFailAlloc_3150_, 3, v_r_3111_);
lean_ctor_set(v_reuseFailAlloc_3150_, 4, v_r_3111_);
v___x_3146_ = v_reuseFailAlloc_3150_;
goto v_reusejp_3145_;
}
v_reusejp_3145_:
{
lean_object* v___x_3148_; 
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v___x_3146_);
lean_ctor_set(v___x_2850_, 3, v___x_3144_);
lean_ctor_set(v___x_2850_, 2, v_v_3137_);
lean_ctor_set(v___x_2850_, 1, v_k_3136_);
lean_ctor_set(v___x_2850_, 0, v___x_3141_);
v___x_3148_ = v___x_2850_;
goto v_reusejp_3147_;
}
else
{
lean_object* v_reuseFailAlloc_3149_; 
v_reuseFailAlloc_3149_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3149_, 0, v___x_3141_);
lean_ctor_set(v_reuseFailAlloc_3149_, 1, v_k_3136_);
lean_ctor_set(v_reuseFailAlloc_3149_, 2, v_v_3137_);
lean_ctor_set(v_reuseFailAlloc_3149_, 3, v___x_3144_);
lean_ctor_set(v_reuseFailAlloc_3149_, 4, v___x_3146_);
v___x_3148_ = v_reuseFailAlloc_3149_;
goto v_reusejp_3147_;
}
v_reusejp_3147_:
{
return v___x_3148_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_3160_; 
v_r_3160_ = lean_ctor_get(v___x_3022_, 4);
lean_inc(v_r_3160_);
if (!lean_is_scalar(v_r_3160_))
{
lean_object* v_k_3161_; lean_object* v_v_3162_; lean_object* v___x_3164_; uint8_t v_isShared_3165_; uint8_t v_isSharedCheck_3174_; 
v_k_3161_ = lean_ctor_get(v___x_3022_, 1);
v_v_3162_ = lean_ctor_get(v___x_3022_, 2);
v_isSharedCheck_3174_ = !lean_is_exclusive(v___x_3022_);
if (v_isSharedCheck_3174_ == 0)
{
lean_object* v_unused_3175_; lean_object* v_unused_3176_; lean_object* v_unused_3177_; 
v_unused_3175_ = lean_ctor_get(v___x_3022_, 4);
lean_dec(v_unused_3175_);
v_unused_3176_ = lean_ctor_get(v___x_3022_, 3);
lean_dec(v_unused_3176_);
v_unused_3177_ = lean_ctor_get(v___x_3022_, 0);
lean_dec(v_unused_3177_);
v___x_3164_ = v___x_3022_;
v_isShared_3165_ = v_isSharedCheck_3174_;
goto v_resetjp_3163_;
}
else
{
lean_inc(v_v_3162_);
lean_inc(v_k_3161_);
lean_dec(v___x_3022_);
v___x_3164_ = lean_box(0);
v_isShared_3165_ = v_isSharedCheck_3174_;
goto v_resetjp_3163_;
}
v_resetjp_3163_:
{
lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3169_; 
v___x_3166_ = lean_unsigned_to_nat(3u);
v___x_3167_ = lean_unsigned_to_nat(1u);
if (v_isShared_3165_ == 0)
{
lean_ctor_set(v___x_3164_, 4, v_l_3110_);
lean_ctor_set(v___x_3164_, 2, v_v_2846_);
lean_ctor_set(v___x_3164_, 1, v_k_2845_);
lean_ctor_set(v___x_3164_, 0, v___x_3167_);
v___x_3169_ = v___x_3164_;
goto v_reusejp_3168_;
}
else
{
lean_object* v_reuseFailAlloc_3173_; 
v_reuseFailAlloc_3173_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3173_, 0, v___x_3167_);
lean_ctor_set(v_reuseFailAlloc_3173_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_3173_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_3173_, 3, v_l_3110_);
lean_ctor_set(v_reuseFailAlloc_3173_, 4, v_l_3110_);
v___x_3169_ = v_reuseFailAlloc_3173_;
goto v_reusejp_3168_;
}
v_reusejp_3168_:
{
lean_object* v___x_3171_; 
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v_r_3160_);
lean_ctor_set(v___x_2850_, 3, v___x_3169_);
lean_ctor_set(v___x_2850_, 2, v_v_3162_);
lean_ctor_set(v___x_2850_, 1, v_k_3161_);
lean_ctor_set(v___x_2850_, 0, v___x_3166_);
v___x_3171_ = v___x_2850_;
goto v_reusejp_3170_;
}
else
{
lean_object* v_reuseFailAlloc_3172_; 
v_reuseFailAlloc_3172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3172_, 0, v___x_3166_);
lean_ctor_set(v_reuseFailAlloc_3172_, 1, v_k_3161_);
lean_ctor_set(v_reuseFailAlloc_3172_, 2, v_v_3162_);
lean_ctor_set(v_reuseFailAlloc_3172_, 3, v___x_3169_);
lean_ctor_set(v_reuseFailAlloc_3172_, 4, v_r_3160_);
v___x_3171_ = v_reuseFailAlloc_3172_;
goto v_reusejp_3170_;
}
v_reusejp_3170_:
{
return v___x_3171_;
}
}
}
}
else
{
lean_object* v___x_3178_; lean_object* v___x_3180_; 
v___x_3178_ = lean_unsigned_to_nat(2u);
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v___x_3022_);
lean_ctor_set(v___x_2850_, 3, v_r_3160_);
lean_ctor_set(v___x_2850_, 0, v___x_3178_);
v___x_3180_ = v___x_2850_;
goto v_reusejp_3179_;
}
else
{
lean_object* v_reuseFailAlloc_3181_; 
v_reuseFailAlloc_3181_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3181_, 0, v___x_3178_);
lean_ctor_set(v_reuseFailAlloc_3181_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_3181_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_3181_, 3, v_r_3160_);
lean_ctor_set(v_reuseFailAlloc_3181_, 4, v___x_3022_);
v___x_3180_ = v_reuseFailAlloc_3181_;
goto v_reusejp_3179_;
}
v_reusejp_3179_:
{
return v___x_3180_;
}
}
}
}
else
{
lean_object* v___x_3182_; lean_object* v___x_3184_; 
v___x_3182_ = lean_unsigned_to_nat(1u);
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 4, v___x_3022_);
lean_ctor_set(v___x_2850_, 3, v___x_3022_);
lean_ctor_set(v___x_2850_, 0, v___x_3182_);
v___x_3184_ = v___x_2850_;
goto v_reusejp_3183_;
}
else
{
lean_object* v_reuseFailAlloc_3185_; 
v_reuseFailAlloc_3185_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3185_, 0, v___x_3182_);
lean_ctor_set(v_reuseFailAlloc_3185_, 1, v_k_2845_);
lean_ctor_set(v_reuseFailAlloc_3185_, 2, v_v_2846_);
lean_ctor_set(v_reuseFailAlloc_3185_, 3, v___x_3022_);
lean_ctor_set(v_reuseFailAlloc_3185_, 4, v___x_3022_);
v___x_3184_ = v_reuseFailAlloc_3185_;
goto v_reusejp_3183_;
}
v_reusejp_3183_:
{
return v___x_3184_;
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
lean_object* v___x_3187_; lean_object* v___x_3188_; 
v___x_3187_ = lean_unsigned_to_nat(1u);
v___x_3188_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3188_, 0, v___x_3187_);
lean_ctor_set(v___x_3188_, 1, v_k_2841_);
lean_ctor_set(v___x_3188_, 2, v_v_2842_);
lean_ctor_set(v___x_3188_, 3, v_t_2843_);
lean_ctor_set(v___x_3188_, 4, v_t_2843_);
return v___x_3188_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(lean_object* v_init_3189_, lean_object* v_x_3190_){
_start:
{
if (!lean_is_scalar(v_x_3190_))
{
lean_object* v_k_3191_; lean_object* v_v_3192_; lean_object* v_l_3193_; lean_object* v_r_3194_; lean_object* v___x_3195_; uint8_t v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; 
v_k_3191_ = lean_ctor_get(v_x_3190_, 1);
lean_inc(v_k_3191_);
v_v_3192_ = lean_ctor_get(v_x_3190_, 2);
lean_inc(v_v_3192_);
v_l_3193_ = lean_ctor_get(v_x_3190_, 3);
lean_inc(v_l_3193_);
v_r_3194_ = lean_ctor_get(v_x_3190_, 4);
lean_inc(v_r_3194_);
lean_dec_ref_known(v_x_3190_, 5);
v___x_3195_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v_init_3189_, v_l_3193_);
v___x_3196_ = 1;
v___x_3197_ = l_Lean_Name_toString(v_k_3191_, v___x_3196_);
v___x_3198_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3198_, 0, v_v_3192_);
v___x_3199_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v___x_3197_, v___x_3198_, v___x_3195_);
v_init_3189_ = v___x_3199_;
v_x_3190_ = v_r_3194_;
goto _start;
}
else
{
return v_init_3189_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4(lean_object* v_m_3201_){
_start:
{
lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; 
v___x_3202_ = lean_box(1);
v___x_3203_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v___x_3202_, v_m_3201_);
v___x_3204_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_3204_, 0, v___x_3203_);
return v___x_3204_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0(lean_object* v_baseName_3207_, lean_object* v_ws_3208_, lean_object* v___x_3209_, lean_object* v_dep_3210_, lean_object* v___y_3211_, lean_object* v___y_3212_){
_start:
{
lean_object* v_name_3214_; lean_object* v_opts_3215_; uint8_t v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; uint8_t v___x_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; uint8_t v___x_3229_; lean_object* v___x_3230_; lean_object* v___x_3231_; 
v_name_3214_ = lean_ctor_get(v_dep_3210_, 0);
v_opts_3215_ = lean_ctor_get(v_dep_3210_, 4);
v___x_3216_ = 0;
v___x_3217_ = l_Lean_Name_toString(v_baseName_3207_, v___x_3216_);
v___x_3218_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__0));
v___x_3219_ = lean_string_append(v___x_3217_, v___x_3218_);
v___x_3220_ = 1;
lean_inc(v_name_3214_);
v___x_3221_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3214_, v___x_3220_);
v___x_3222_ = lean_string_append(v___x_3219_, v___x_3221_);
lean_dec_ref(v___x_3221_);
v___x_3223_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__1));
v___x_3224_ = lean_string_append(v___x_3222_, v___x_3223_);
lean_inc(v_opts_3215_);
v___x_3225_ = l_Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4(v_opts_3215_);
v___x_3226_ = lean_unsigned_to_nat(80u);
v___x_3227_ = l_Lean_Json_pretty(v___x_3225_, v___x_3226_);
v___x_3228_ = lean_string_append(v___x_3224_, v___x_3227_);
lean_dec_ref(v___x_3227_);
v___x_3229_ = 0;
v___x_3230_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3230_, 0, v___x_3228_);
lean_ctor_set_uint8(v___x_3230_, sizeof(void*)*1, v___x_3229_);
lean_inc_ref(v___y_3212_);
v___x_3231_ = lean_apply_2(v___y_3212_, v___x_3230_, lean_box(0));
return l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_3208_, v___x_3209_, v_dep_3210_, v___y_3211_, v___y_3212_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed(lean_object* v_baseName_3234_, lean_object* v_ws_3235_, lean_object* v___x_3236_, lean_object* v_dep_3237_, lean_object* v___y_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_){
_start:
{
lean_object* v_res_3241_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0(v_baseName_3234_, v_ws_3235_, v___x_3236_, v_dep_3237_, v___y_3238_, v___y_3239_);
v_res_3241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3241_, 0, _res.v0);
}
lean_dec_ref(v___y_3239_);
return v_res_3241_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0(lean_object* v___x_3242_, lean_object* v_x_3243_){
_start:
{
lean_object* v_baseName_3244_; lean_object* v_name_3245_; uint8_t v___x_3246_; 
v_baseName_3244_ = lean_ctor_get(v_x_3243_, 1);
v_name_3245_ = lean_ctor_get(v___x_3242_, 0);
v___x_3246_ = lean_name_eq(v_baseName_3244_, v_name_3245_);
return v___x_3246_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed(lean_object* v___x_3247_, lean_object* v_x_3248_){
_start:
{
uint8_t v_res_3249_; lean_object* v_r_3250_; 
v_res_3249_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0(v___x_3247_, v_x_3248_);
lean_dec_ref(v_x_3248_);
lean_dec_ref(v___x_3247_);
v_r_3250_ = lean_box(v_res_3249_);
return v_r_3250_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(lean_object* v_pkg_3251_, lean_object* v_leanOpts_3252_, uint8_t v_reconfigure_3253_, lean_object* v_as_3254_, size_t v_i_3255_, size_t v_stop_3256_, lean_object* v_b_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_){
_start:
{
uint8_t v___x_3261_; 
v___x_3261_ = lean_usize_dec_eq(v_i_3255_, v_stop_3256_);
if (v___x_3261_ == 0)
{
lean_object* v_ws_3262_; lean_object* v_depIdxs_3263_; lean_object* v___x_3265_; uint8_t v_isShared_3266_; uint8_t v_isSharedCheck_3331_; 
v_ws_3262_ = lean_ctor_get(v_b_3257_, 0);
v_depIdxs_3263_ = lean_ctor_get(v_b_3257_, 1);
v_isSharedCheck_3331_ = !lean_is_exclusive(v_b_3257_);
if (v_isSharedCheck_3331_ == 0)
{
v___x_3265_ = v_b_3257_;
v_isShared_3266_ = v_isSharedCheck_3331_;
goto v_resetjp_3264_;
}
else
{
lean_inc(v_depIdxs_3263_);
lean_inc(v_ws_3262_);
lean_dec(v_b_3257_);
v___x_3265_ = lean_box(0);
v_isShared_3266_ = v_isSharedCheck_3331_;
goto v_resetjp_3264_;
}
v_resetjp_3264_:
{
lean_object* v_packages_3267_; size_t v___x_3268_; size_t v___x_3269_; lean_object* v___x_3270_; lean_object* v___f_3271_; lean_object* v___x_3272_; lean_object* v___x_3273_; 
v_packages_3267_ = lean_ctor_get(v_ws_3262_, 4);
v___x_3268_ = ((size_t)1ULL);
v___x_3269_ = lean_usize_sub(v_i_3255_, v___x_3268_);
v___x_3270_ = lean_array_uget_borrowed(v_as_3254_, v___x_3269_);
lean_inc(v___x_3270_);
v___f_3271_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3271_, 0, v___x_3270_);
v___x_3272_ = lean_unsigned_to_nat(0u);
v___x_3273_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_3271_, v_packages_3267_, v___x_3272_);
if (lean_obj_tag(v___x_3273_) == 1)
{
lean_object* v_val_3274_; lean_object* v___x_3275_; lean_object* v___x_3277_; 
v_val_3274_ = lean_ctor_get(v___x_3273_, 0);
lean_inc(v_val_3274_);
lean_dec_ref_known(v___x_3273_, 1);
v___x_3275_ = lean_array_push(v_depIdxs_3263_, v_val_3274_);
if (v_isShared_3266_ == 0)
{
lean_ctor_set(v___x_3265_, 1, v___x_3275_);
v___x_3277_ = v___x_3265_;
goto v_reusejp_3276_;
}
else
{
lean_object* v_reuseFailAlloc_3280_; 
v_reuseFailAlloc_3280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3280_, 0, v_ws_3262_);
lean_ctor_set(v_reuseFailAlloc_3280_, 1, v___x_3275_);
v___x_3277_ = v_reuseFailAlloc_3280_;
goto v_reusejp_3276_;
}
v_reusejp_3276_:
{
v_i_3255_ = v___x_3269_;
v_b_3257_ = v___x_3277_;
goto _start;
}
}
else
{
lean_object* v_baseName_3281_; lean_object* v_name_3282_; lean_object* v_opts_3283_; uint8_t v___x_3284_; 
lean_dec(v___x_3273_);
v_baseName_3281_ = lean_ctor_get(v_pkg_3251_, 1);
v_name_3282_ = lean_ctor_get(v___x_3270_, 0);
v_opts_3283_ = lean_ctor_get(v___x_3270_, 4);
v___x_3284_ = lean_name_eq(v_baseName_3281_, v_name_3282_);
if (v___x_3284_ == 0)
{
lean_object* v___y_3285_; uint8_t v___y_3286_; 
lean_inc_ref(v___y_3259_);
lean_inc_ref(v_ws_3262_);
lean_inc(v___x_3270_);
lean_inc_ref(v_pkg_3251_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(v_pkg_3251_, v___x_3270_, v_ws_3262_, v___y_3258_, v___y_3259_);
v___y_3285_ = _res.v0;
v___y_3286_ = _res.v1;
}
if (v___y_3286_ == 0)
{
lean_object* v_fst_3287_; lean_object* v_snd_3288_; lean_object* v___x_3289_; lean_object* v_wsIdx_3290_; lean_object* v___x_3291_; 
v_fst_3287_ = lean_ctor_get(v___y_3285_, 0);
lean_inc(v_fst_3287_);
v_snd_3288_ = lean_ctor_get(v___y_3285_, 1);
lean_inc(v_snd_3288_);
lean_dec(v___y_3285_);
v___x_3289_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_3290_ = lean_array_get_size(v_packages_3267_);
lean_inc_ref(v_leanOpts_3252_);
lean_inc(v_opts_3283_);
v___x_3291_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_3262_, v_fst_3287_, v_opts_3283_, v_leanOpts_3252_, v_reconfigure_3253_, v___x_3289_);
if (lean_ptr_tag(v___x_3291_) == 0)
{
lean_object* v_a_3292_; lean_object* v_a_3293_; lean_object* v___x_3294_; lean_object* v___x_3296_; 
v_a_3292_ = lean_ctor_get(v___x_3291_, 0);
lean_inc(v_a_3292_);
v_a_3293_ = lean_ctor_get(v___x_3291_, 1);
lean_inc(v_a_3293_);
lean_dec_ref_known(v___x_3291_, 2);
v___x_3294_ = lean_array_push(v_depIdxs_3263_, v_wsIdx_3290_);
if (v_isShared_3266_ == 0)
{
lean_ctor_set(v___x_3265_, 1, v___x_3294_);
lean_ctor_set(v___x_3265_, 0, v_a_3292_);
v___x_3296_ = v___x_3265_;
goto v_reusejp_3295_;
}
else
{
lean_object* v_reuseFailAlloc_3309_; 
v_reuseFailAlloc_3309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3309_, 0, v_a_3292_);
lean_ctor_set(v_reuseFailAlloc_3309_, 1, v___x_3294_);
v___x_3296_ = v_reuseFailAlloc_3309_;
goto v_reusejp_3295_;
}
v_reusejp_3295_:
{
lean_object* v___x_3297_; uint8_t v___x_3298_; 
v___x_3297_ = lean_array_get_size(v_a_3293_);
v___x_3298_ = lean_nat_dec_lt(v___x_3272_, v___x_3297_);
if (v___x_3298_ == 0)
{
lean_dec(v_a_3293_);
v_i_3255_ = v___x_3269_;
v_b_3257_ = v___x_3296_;
v___y_3258_ = v_snd_3288_;
goto _start;
}
else
{
lean_object* v___x_3301_; size_t v___x_3302_; size_t v___x_3303_; lean_object* v___y_3304_; uint8_t v___y_3305_; 
v___x_3301_ = lean_box(0);
v___x_3302_ = ((size_t)0ULL);
v___x_3303_ = lean_usize_of_nat(v___x_3297_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3293_, v___x_3302_, v___x_3303_, v___x_3301_, v___y_3259_);
v___y_3304_ = _res.v0;
v___y_3305_ = _res.v1;
}
lean_dec(v_a_3293_);
if (v___y_3305_ == 0)
{
lean_dec(v___y_3304_);
v_i_3255_ = v___x_3269_;
v_b_3257_ = v___x_3296_;
v___y_3258_ = v_snd_3288_;
goto _start;
}
else
{
uint8_t v_tag_3308_; 
lean_dec_ref(v___x_3296_);
lean_dec(v_snd_3288_);
lean_dec_ref(v_leanOpts_3252_);
lean_dec_ref(v_pkg_3251_);
v_tag_3308_ = 1;
struct lean_results_1 _res = {v___y_3304_, v_tag_3308_};
return _res;
}
}
}
}
else
{
lean_object* v_a_3310_; lean_object* v___x_3311_; uint8_t v___x_3312_; 
lean_dec(v_snd_3288_);
lean_del_object(v___x_3265_);
lean_dec_ref(v_depIdxs_3263_);
lean_dec_ref(v_leanOpts_3252_);
lean_dec_ref(v_pkg_3251_);
v_a_3310_ = lean_ctor_get(v___x_3291_, 1);
lean_inc(v_a_3310_);
lean_dec_ref_known(v___x_3291_, 2);
v___x_3311_ = lean_array_get_size(v_a_3310_);
v___x_3312_ = lean_nat_dec_lt(v___x_3272_, v___x_3311_);
if (v___x_3312_ == 0)
{
lean_object* v___x_3313_; uint8_t v_tag_3314_; 
lean_dec(v_a_3310_);
v___x_3313_ = lean_box(0);
v_tag_3314_ = 1;
struct lean_results_1 _res = {v___x_3313_, v_tag_3314_};
return _res;
}
else
{
lean_object* v___x_3315_; size_t v___x_3316_; size_t v___x_3317_; lean_object* v___y_3318_; uint8_t v___y_3319_; 
v___x_3315_ = lean_box(0);
v___x_3316_ = ((size_t)0ULL);
v___x_3317_ = lean_usize_of_nat(v___x_3311_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3310_, v___x_3316_, v___x_3317_, v___x_3315_, v___y_3259_);
v___y_3318_ = _res.v0;
v___y_3319_ = _res.v1;
}
lean_dec(v_a_3310_);
if (v___y_3319_ == 0)
{
uint8_t v_tag_3320_; 
lean_dec(v___y_3318_);
v_tag_3320_ = 1;
struct lean_results_1 _res = {v___x_3315_, v_tag_3320_};
return _res;
}
else
{
uint8_t v_tag_3321_; 
v_tag_3321_ = 1;
struct lean_results_1 _res = {v___y_3318_, v_tag_3321_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3322_; 
lean_del_object(v___x_3265_);
lean_dec_ref(v_depIdxs_3263_);
lean_dec_ref(v_ws_3262_);
lean_dec_ref(v_leanOpts_3252_);
lean_dec_ref(v_pkg_3251_);
v_tag_3322_ = 1;
struct lean_results_1 _res = {v___y_3285_, v_tag_3322_};
return _res;
}
}
else
{
lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; uint8_t v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; uint8_t v_tag_3330_; 
lean_inc(v_baseName_3281_);
lean_del_object(v___x_3265_);
lean_dec_ref(v_depIdxs_3263_);
lean_dec_ref(v_ws_3262_);
lean_dec(v___y_3258_);
lean_dec_ref(v_leanOpts_3252_);
lean_dec_ref(v_pkg_3251_);
v___x_3323_ = l_Lean_Name_toString(v_baseName_3281_, v___x_3261_);
v___x_3324_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_3325_ = lean_string_append(v___x_3323_, v___x_3324_);
v___x_3326_ = 3;
v___x_3327_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3327_, 0, v___x_3325_);
lean_ctor_set_uint8(v___x_3327_, sizeof(void*)*1, v___x_3326_);
lean_inc_ref(v___y_3259_);
v___x_3328_ = lean_apply_2(v___y_3259_, v___x_3327_, lean_box(0));
v___x_3329_ = lean_box(0);
v_tag_3330_ = 1;
struct lean_results_1 _res = {v___x_3329_, v_tag_3330_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3332_; uint8_t v_tag_3333_; 
lean_dec_ref(v_leanOpts_3252_);
lean_dec_ref(v_pkg_3251_);
v___x_3332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3332_, 0, v_b_3257_);
lean_ctor_set(v___x_3332_, 1, v___y_3258_);
v_tag_3333_ = 0;
struct lean_results_1 _res = {v___x_3332_, v_tag_3333_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___boxed(lean_object* v_pkg_3334_, lean_object* v_leanOpts_3335_, lean_object* v_reconfigure_3336_, lean_object* v_as_3337_, lean_object* v_i_3338_, lean_object* v_stop_3339_, lean_object* v_b_3340_, lean_object* v___y_3341_, lean_object* v___y_3342_, lean_object* v___y_3343_){
_start:
{
uint8_t v_reconfigure_boxed_3344_; size_t v_i_boxed_3345_; size_t v_stop_boxed_3346_; lean_object* v_res_3347_; 
v_reconfigure_boxed_3344_ = lean_unbox(v_reconfigure_3336_);
v_i_boxed_3345_ = lean_unbox_usize(v_i_3338_);
lean_dec(v_i_3338_);
v_stop_boxed_3346_ = lean_unbox_usize(v_stop_3339_);
lean_dec(v_stop_3339_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3334_, v_leanOpts_3335_, v_reconfigure_boxed_3344_, v_as_3337_, v_i_boxed_3345_, v_stop_boxed_3346_, v_b_3340_, v___y_3341_, v___y_3342_);
v_res_3347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3347_, 0, _res.v0);
}
lean_dec_ref(v___y_3342_);
lean_dec_ref(v_as_3337_);
return v_res_3347_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(lean_object* v_leanOpts_3348_, uint8_t v_reconfigure_3349_, lean_object* v_ws_3350_, lean_object* v_i_3351_, lean_object* v_next_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_){
_start:
{
lean_object* v_packages_3356_; lean_object* v_pkg_3357_; lean_object* v_ws_3359_; lean_object* v_depIdxs_3360_; lean_object* v___y_3361_; lean_object* v___y_3362_; lean_object* v_____x_3374_; lean_object* v___y_3375_; lean_object* v___y_3376_; lean_object* v_depConfigs_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v_s_3382_; lean_object* v___x_3383_; uint8_t v___x_3384_; 
v_packages_3356_ = lean_ctor_get(v_ws_3350_, 4);
v_pkg_3357_ = lean_array_fget(v_packages_3356_, v_i_3351_);
lean_dec(v_i_3351_);
v_depConfigs_3379_ = lean_ctor_get(v_pkg_3357_, 12);
v___x_3380_ = lean_array_get_size(v_depConfigs_3379_);
v___x_3381_ = lean_mk_empty_array_with_capacity(v___x_3380_);
lean_inc_ref(v___x_3381_);
lean_inc_ref(v_ws_3350_);
v_s_3382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_3382_, 0, v_ws_3350_);
lean_ctor_set(v_s_3382_, 1, v___x_3381_);
v___x_3383_ = lean_unsigned_to_nat(0u);
v___x_3384_ = lean_nat_dec_le(v___x_3380_, v___x_3380_);
if (v___x_3384_ == 0)
{
uint8_t v___x_3385_; 
v___x_3385_ = lean_nat_dec_lt(v___x_3383_, v___x_3380_);
if (v___x_3385_ == 0)
{
lean_object* v_ws_3386_; lean_object* v_packages_3387_; lean_object* v___x_3388_; uint8_t v___x_3389_; 
lean_dec_ref_known(v_s_3382_, 2);
v_ws_3386_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_3350_, v_pkg_3357_, v___x_3381_);
v_packages_3387_ = lean_ctor_get(v_ws_3386_, 4);
v___x_3388_ = lean_array_get_size(v_packages_3387_);
v___x_3389_ = lean_nat_dec_lt(v_next_3352_, v___x_3388_);
if (v___x_3389_ == 0)
{
lean_object* v___x_3390_; uint8_t v_tag_3391_; 
lean_dec(v_next_3352_);
lean_dec_ref(v_leanOpts_3348_);
v___x_3390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3390_, 0, v_ws_3386_);
lean_ctor_set(v___x_3390_, 1, v___y_3353_);
v_tag_3391_ = 0;
struct lean_results_1 _res = {v___x_3390_, v_tag_3391_};
return _res;
}
else
{
lean_object* v___x_3392_; lean_object* v___x_3393_; 
v___x_3392_ = lean_unsigned_to_nat(1u);
v___x_3393_ = lean_nat_add(v_next_3352_, v___x_3392_);
v_ws_3350_ = v_ws_3386_;
v_i_3351_ = v_next_3352_;
v_next_3352_ = v___x_3393_;
goto _start;
}
}
else
{
size_t v___x_3396_; size_t v___x_3397_; lean_object* v___y_3398_; uint8_t v___y_3399_; 
lean_dec_ref(v___x_3381_);
lean_dec_ref(v_ws_3350_);
v___x_3396_ = lean_usize_of_nat(v___x_3380_);
v___x_3397_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_3348_);
lean_inc(v_pkg_3357_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3357_, v_leanOpts_3348_, v_reconfigure_3349_, v_depConfigs_3379_, v___x_3396_, v___x_3397_, v_s_3382_, v___y_3353_, v___y_3354_);
v___y_3398_ = _res.v0;
v___y_3399_ = _res.v1;
}
if (v___y_3399_ == 0)
{
lean_object* v_fst_3400_; lean_object* v_snd_3401_; 
v_fst_3400_ = lean_ctor_get(v___y_3398_, 0);
lean_inc(v_fst_3400_);
v_snd_3401_ = lean_ctor_get(v___y_3398_, 1);
lean_inc(v_snd_3401_);
lean_dec(v___y_3398_);
v_____x_3374_ = v_fst_3400_;
v___y_3375_ = v_snd_3401_;
v___y_3376_ = v___y_3354_;
goto v___jp_3373_;
}
else
{
uint8_t v_tag_3402_; 
lean_dec(v_pkg_3357_);
lean_dec(v_next_3352_);
lean_dec_ref(v_leanOpts_3348_);
v_tag_3402_ = 1;
struct lean_results_1 _res = {v___y_3398_, v_tag_3402_};
return _res;
}
}
}
else
{
uint8_t v___x_3403_; 
v___x_3403_ = lean_nat_dec_lt(v___x_3383_, v___x_3380_);
if (v___x_3403_ == 0)
{
lean_dec_ref_known(v_s_3382_, 2);
v_ws_3359_ = v_ws_3350_;
v_depIdxs_3360_ = v___x_3381_;
v___y_3361_ = v___y_3353_;
v___y_3362_ = v___y_3354_;
goto v___jp_3358_;
}
else
{
size_t v___x_3404_; size_t v___x_3405_; lean_object* v___y_3406_; uint8_t v___y_3407_; 
lean_dec_ref(v___x_3381_);
lean_dec_ref(v_ws_3350_);
v___x_3404_ = lean_usize_of_nat(v___x_3380_);
v___x_3405_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_3348_);
lean_inc(v_pkg_3357_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3357_, v_leanOpts_3348_, v_reconfigure_3349_, v_depConfigs_3379_, v___x_3404_, v___x_3405_, v_s_3382_, v___y_3353_, v___y_3354_);
v___y_3406_ = _res.v0;
v___y_3407_ = _res.v1;
}
if (v___y_3407_ == 0)
{
lean_object* v_fst_3408_; lean_object* v_snd_3409_; 
v_fst_3408_ = lean_ctor_get(v___y_3406_, 0);
lean_inc(v_fst_3408_);
v_snd_3409_ = lean_ctor_get(v___y_3406_, 1);
lean_inc(v_snd_3409_);
lean_dec(v___y_3406_);
v_____x_3374_ = v_fst_3408_;
v___y_3375_ = v_snd_3409_;
v___y_3376_ = v___y_3354_;
goto v___jp_3373_;
}
else
{
uint8_t v_tag_3410_; 
lean_dec(v_pkg_3357_);
lean_dec(v_next_3352_);
lean_dec_ref(v_leanOpts_3348_);
v_tag_3410_ = 1;
struct lean_results_1 _res = {v___y_3406_, v_tag_3410_};
return _res;
}
}
}
v___jp_3358_:
{
lean_object* v_ws_3363_; lean_object* v_packages_3364_; lean_object* v___x_3365_; uint8_t v___x_3366_; 
v_ws_3363_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_3359_, v_pkg_3357_, v_depIdxs_3360_);
v_packages_3364_ = lean_ctor_get(v_ws_3363_, 4);
v___x_3365_ = lean_array_get_size(v_packages_3364_);
v___x_3366_ = lean_nat_dec_lt(v_next_3352_, v___x_3365_);
if (v___x_3366_ == 0)
{
lean_object* v___x_3367_; uint8_t v_tag_3368_; 
lean_dec(v_next_3352_);
lean_dec_ref(v_leanOpts_3348_);
v___x_3367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3367_, 0, v_ws_3363_);
lean_ctor_set(v___x_3367_, 1, v___y_3361_);
v_tag_3368_ = 0;
struct lean_results_1 _res = {v___x_3367_, v_tag_3368_};
return _res;
}
else
{
lean_object* v___x_3369_; lean_object* v___x_3370_; 
v___x_3369_ = lean_unsigned_to_nat(1u);
v___x_3370_ = lean_nat_add(v_next_3352_, v___x_3369_);
v_ws_3350_ = v_ws_3363_;
v_i_3351_ = v_next_3352_;
v_next_3352_ = v___x_3370_;
v___y_3353_ = v___y_3361_;
v___y_3354_ = v___y_3362_;
goto _start;
}
}
v___jp_3373_:
{
lean_object* v_ws_3377_; lean_object* v_depIdxs_3378_; 
v_ws_3377_ = lean_ctor_get(v_____x_3374_, 0);
lean_inc_ref(v_ws_3377_);
v_depIdxs_3378_ = lean_ctor_get(v_____x_3374_, 1);
lean_inc_ref(v_depIdxs_3378_);
lean_dec_ref(v_____x_3374_);
v_ws_3359_ = v_ws_3377_;
v_depIdxs_3360_ = v_depIdxs_3378_;
v___y_3361_ = v___y_3375_;
v___y_3362_ = v___y_3376_;
goto v___jp_3358_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg___boxed(lean_object* v_leanOpts_3411_, lean_object* v_reconfigure_3412_, lean_object* v_ws_3413_, lean_object* v_i_3414_, lean_object* v_next_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_){
_start:
{
uint8_t v_reconfigure_boxed_3419_; lean_object* v_res_3420_; 
v_reconfigure_boxed_3419_ = lean_unbox(v_reconfigure_3412_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_3411_, v_reconfigure_boxed_3419_, v_ws_3413_, v_i_3414_, v_next_3415_, v___y_3416_, v___y_3417_);
v_res_3420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3420_, 0, _res.v0);
}
lean_dec_ref(v___y_3417_);
return v_res_3420_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(lean_object* v_n_3421_, lean_object* v_f_3422_, lean_object* v_xs_3423_, lean_object* v_k_3424_, lean_object* v_acc_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_){
_start:
{
uint8_t v___x_3429_; 
v___x_3429_ = lean_nat_dec_lt(v_k_3424_, v_n_3421_);
if (v___x_3429_ == 0)
{
lean_object* v___x_3430_; uint8_t v_tag_3431_; 
lean_dec(v_k_3424_);
lean_dec_ref(v_f_3422_);
v___x_3430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3430_, 0, v_acc_3425_);
lean_ctor_set(v___x_3430_, 1, v___y_3426_);
v_tag_3431_ = 0;
struct lean_results_1 _res = {v___x_3430_, v_tag_3431_};
return _res;
}
else
{
lean_object* v___x_3432_; lean_object* v___x_3433_; 
v___x_3432_ = lean_array_fget_borrowed(v_xs_3423_, v_k_3424_);
lean_inc_ref(v_f_3422_);
lean_inc_ref(v___y_3427_);
lean_inc(v___x_3432_);
v___x_3433_ = lean_apply_4(v_f_3422_, v___x_3432_, v___y_3426_, v___y_3427_, lean_box(0));
if (lean_ptr_tag(v___x_3433_) == 0)
{
lean_object* v_a_3434_; lean_object* v_fst_3435_; lean_object* v_snd_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; 
v_a_3434_ = lean_ctor_get(v___x_3433_, 0);
lean_inc(v_a_3434_);
lean_dec_ref_known(v___x_3433_, 1);
v_fst_3435_ = lean_ctor_get(v_a_3434_, 0);
lean_inc(v_fst_3435_);
v_snd_3436_ = lean_ctor_get(v_a_3434_, 1);
lean_inc(v_snd_3436_);
lean_dec(v_a_3434_);
v___x_3437_ = lean_unsigned_to_nat(1u);
v___x_3438_ = lean_nat_add(v_k_3424_, v___x_3437_);
lean_dec(v_k_3424_);
v___x_3439_ = lean_array_push(v_acc_3425_, v_fst_3435_);
v_k_3424_ = v___x_3438_;
v_acc_3425_ = v___x_3439_;
v___y_3426_ = v_snd_3436_;
goto _start;
}
else
{
lean_object* v_a_3442_; uint8_t v_tag_3443_; 
lean_dec_ref(v_acc_3425_);
lean_dec(v_k_3424_);
lean_dec_ref(v_f_3422_);
v_a_3442_ = lean_ctor_get(v___x_3433_, 0);
lean_inc(v_a_3442_);
lean_dec_ref_known(v___x_3433_, 1);
v_tag_3443_ = 1;
struct lean_results_1 _res = {v_a_3442_, v_tag_3443_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg___boxed(lean_object* v_n_3444_, lean_object* v_f_3445_, lean_object* v_xs_3446_, lean_object* v_k_3447_, lean_object* v_acc_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_){
_start:
{
lean_object* v_res_3452_; 
{
struct lean_results_1 _res = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v_n_3444_, v_f_3445_, v_xs_3446_, v_k_3447_, v_acc_3448_, v___y_3449_, v___y_3450_);
v_res_3452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3452_, 0, _res.v0);
}
lean_dec_ref(v___y_3450_);
lean_dec_ref(v_xs_3446_);
lean_dec(v_n_3444_);
return v_res_3452_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(lean_object* v_upperBound_3453_, lean_object* v_fst_3454_, lean_object* v___x_3455_, lean_object* v_leanOpts_3456_, lean_object* v_a_3457_, lean_object* v_b_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_){
_start:
{
lean_object* v_fst_3463_; lean_object* v_snd_3464_; uint8_t v___x_3469_; 
v___x_3469_ = lean_nat_dec_lt(v_a_3457_, v_upperBound_3453_);
if (v___x_3469_ == 0)
{
lean_object* v___x_3470_; uint8_t v_tag_3471_; 
lean_dec(v_a_3457_);
lean_dec_ref(v_leanOpts_3456_);
v___x_3470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3470_, 0, v_b_3458_);
lean_ctor_set(v___x_3470_, 1, v___y_3459_);
v_tag_3471_ = 0;
struct lean_results_1 _res = {v___x_3470_, v_tag_3471_};
return _res;
}
else
{
lean_object* v___x_3472_; lean_object* v___y_3473_; uint8_t v___y_3474_; 
v___x_3472_ = lean_array_fget_borrowed(v_fst_3454_, v_a_3457_);
lean_inc(v___x_3472_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v___x_3472_, v___y_3459_, v___y_3460_);
v___y_3473_ = _res.v0;
v___y_3474_ = _res.v1;
}
if (v___y_3474_ == 0)
{
lean_object* v_snd_3475_; lean_object* v___x_3476_; lean_object* v_opts_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; 
v_snd_3475_ = lean_ctor_get(v___y_3473_, 1);
lean_inc(v_snd_3475_);
lean_dec(v___y_3473_);
v___x_3476_ = lean_array_fget_borrowed(v___x_3455_, v_a_3457_);
v_opts_3477_ = lean_ctor_get(v___x_3476_, 4);
v___x_3478_ = lean_unsigned_to_nat(0u);
v___x_3479_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v_leanOpts_3456_);
lean_inc(v_opts_3477_);
lean_inc(v___x_3472_);
v___x_3480_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_b_3458_, v___x_3472_, v_opts_3477_, v_leanOpts_3456_, v___x_3469_, v___x_3479_);
if (lean_ptr_tag(v___x_3480_) == 0)
{
lean_object* v_a_3481_; lean_object* v_a_3482_; lean_object* v___x_3483_; uint8_t v___x_3484_; 
v_a_3481_ = lean_ctor_get(v___x_3480_, 0);
lean_inc(v_a_3481_);
v_a_3482_ = lean_ctor_get(v___x_3480_, 1);
lean_inc(v_a_3482_);
lean_dec_ref_known(v___x_3480_, 2);
v___x_3483_ = lean_array_get_size(v_a_3482_);
v___x_3484_ = lean_nat_dec_lt(v___x_3478_, v___x_3483_);
if (v___x_3484_ == 0)
{
lean_dec(v_a_3482_);
v_fst_3463_ = v_a_3481_;
v_snd_3464_ = v_snd_3475_;
goto v___jp_3462_;
}
else
{
lean_object* v___x_3485_; size_t v___x_3486_; size_t v___x_3487_; lean_object* v___y_3488_; uint8_t v___y_3489_; 
v___x_3485_ = lean_box(0);
v___x_3486_ = ((size_t)0ULL);
v___x_3487_ = lean_usize_of_nat(v___x_3483_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3482_, v___x_3486_, v___x_3487_, v___x_3485_, v___y_3460_);
v___y_3488_ = _res.v0;
v___y_3489_ = _res.v1;
}
lean_dec(v_a_3482_);
if (v___y_3489_ == 0)
{
lean_dec(v___y_3488_);
v_fst_3463_ = v_a_3481_;
v_snd_3464_ = v_snd_3475_;
goto v___jp_3462_;
}
else
{
uint8_t v_tag_3490_; 
lean_dec(v_a_3481_);
lean_dec(v_snd_3475_);
lean_dec(v_a_3457_);
lean_dec_ref(v_leanOpts_3456_);
v_tag_3490_ = 1;
struct lean_results_1 _res = {v___y_3488_, v_tag_3490_};
return _res;
}
}
}
else
{
lean_object* v_a_3491_; lean_object* v___x_3492_; uint8_t v___x_3493_; 
lean_dec(v_snd_3475_);
lean_dec(v_a_3457_);
lean_dec_ref(v_leanOpts_3456_);
v_a_3491_ = lean_ctor_get(v___x_3480_, 1);
lean_inc(v_a_3491_);
lean_dec_ref_known(v___x_3480_, 2);
v___x_3492_ = lean_array_get_size(v_a_3491_);
v___x_3493_ = lean_nat_dec_lt(v___x_3478_, v___x_3492_);
if (v___x_3493_ == 0)
{
lean_object* v___x_3494_; uint8_t v_tag_3495_; 
lean_dec(v_a_3491_);
v___x_3494_ = lean_box(0);
v_tag_3495_ = 1;
struct lean_results_1 _res = {v___x_3494_, v_tag_3495_};
return _res;
}
else
{
lean_object* v___x_3496_; size_t v___x_3497_; size_t v___x_3498_; lean_object* v___y_3499_; uint8_t v___y_3500_; 
v___x_3496_ = lean_box(0);
v___x_3497_ = ((size_t)0ULL);
v___x_3498_ = lean_usize_of_nat(v___x_3492_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3491_, v___x_3497_, v___x_3498_, v___x_3496_, v___y_3460_);
v___y_3499_ = _res.v0;
v___y_3500_ = _res.v1;
}
lean_dec(v_a_3491_);
if (v___y_3500_ == 0)
{
uint8_t v_tag_3501_; 
lean_dec(v___y_3499_);
v_tag_3501_ = 1;
struct lean_results_1 _res = {v___x_3496_, v_tag_3501_};
return _res;
}
else
{
uint8_t v_tag_3502_; 
v_tag_3502_ = 1;
struct lean_results_1 _res = {v___y_3499_, v_tag_3502_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3503_; 
lean_dec_ref(v_b_3458_);
lean_dec(v_a_3457_);
lean_dec_ref(v_leanOpts_3456_);
v_tag_3503_ = 1;
struct lean_results_1 _res = {v___y_3473_, v_tag_3503_};
return _res;
}
}
v___jp_3462_:
{
lean_object* v___x_3465_; lean_object* v___x_3466_; 
v___x_3465_ = lean_unsigned_to_nat(1u);
v___x_3466_ = lean_nat_add(v_a_3457_, v___x_3465_);
lean_dec(v_a_3457_);
v_a_3457_ = v___x_3466_;
v_b_3458_ = v_fst_3463_;
v___y_3459_ = v_snd_3464_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg___boxed(lean_object* v_upperBound_3504_, lean_object* v_fst_3505_, lean_object* v___x_3506_, lean_object* v_leanOpts_3507_, lean_object* v_a_3508_, lean_object* v_b_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_){
_start:
{
lean_object* v_res_3513_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v_upperBound_3504_, v_fst_3505_, v___x_3506_, v_leanOpts_3507_, v_a_3508_, v_b_3509_, v___y_3510_, v___y_3511_);
v_res_3513_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3513_, 0, _res.v0);
}
lean_dec_ref(v___y_3511_);
lean_dec_ref(v___x_3506_);
lean_dec_ref(v_fst_3505_);
lean_dec(v_upperBound_3504_);
return v_res_3513_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(lean_object* v_a_3514_, lean_object* v_b_3515_){
_start:
{
lean_object* v_next_3516_; 
v_next_3516_ = lean_ctor_get(v_a_3514_, 0);
lean_inc(v_next_3516_);
if (!lean_is_scalar(v_next_3516_))
{
lean_object* v_upperBound_3517_; lean_object* v___x_3519_; uint8_t v_isShared_3520_; uint8_t v_isSharedCheck_3537_; 
v_upperBound_3517_ = lean_ctor_get(v_a_3514_, 1);
v_isSharedCheck_3537_ = !lean_is_exclusive(v_a_3514_);
if (v_isSharedCheck_3537_ == 0)
{
lean_object* v_unused_3538_; 
v_unused_3538_ = lean_ctor_get(v_a_3514_, 0);
lean_dec(v_unused_3538_);
v___x_3519_ = v_a_3514_;
v_isShared_3520_ = v_isSharedCheck_3537_;
goto v_resetjp_3518_;
}
else
{
lean_inc(v_upperBound_3517_);
lean_dec(v_a_3514_);
v___x_3519_ = lean_box(0);
v_isShared_3520_ = v_isSharedCheck_3537_;
goto v_resetjp_3518_;
}
v_resetjp_3518_:
{
lean_object* v_val_3521_; lean_object* v___x_3523_; uint8_t v_isShared_3524_; uint8_t v_isSharedCheck_3536_; 
v_val_3521_ = lean_ctor_get(v_next_3516_, 0);
v_isSharedCheck_3536_ = !lean_is_exclusive(v_next_3516_);
if (v_isSharedCheck_3536_ == 0)
{
v___x_3523_ = v_next_3516_;
v_isShared_3524_ = v_isSharedCheck_3536_;
goto v_resetjp_3522_;
}
else
{
lean_inc(v_val_3521_);
lean_dec(v_next_3516_);
v___x_3523_ = lean_box(0);
v_isShared_3524_ = v_isSharedCheck_3536_;
goto v_resetjp_3522_;
}
v_resetjp_3522_:
{
uint8_t v___x_3525_; 
v___x_3525_ = lean_nat_dec_lt(v_val_3521_, v_upperBound_3517_);
if (v___x_3525_ == 0)
{
lean_del_object(v___x_3523_);
lean_dec(v_val_3521_);
lean_del_object(v___x_3519_);
lean_dec(v_upperBound_3517_);
return v_b_3515_;
}
else
{
lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3529_; 
v___x_3526_ = lean_unsigned_to_nat(1u);
v___x_3527_ = lean_nat_add(v_val_3521_, v___x_3526_);
if (v_isShared_3524_ == 0)
{
lean_ctor_set(v___x_3523_, 0, v___x_3527_);
v___x_3529_ = v___x_3523_;
goto v_reusejp_3528_;
}
else
{
lean_object* v_reuseFailAlloc_3535_; 
v_reuseFailAlloc_3535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3535_, 0, v___x_3527_);
v___x_3529_ = v_reuseFailAlloc_3535_;
goto v_reusejp_3528_;
}
v_reusejp_3528_:
{
lean_object* v___x_3531_; 
if (v_isShared_3520_ == 0)
{
lean_ctor_set(v___x_3519_, 0, v___x_3529_);
v___x_3531_ = v___x_3519_;
goto v_reusejp_3530_;
}
else
{
lean_object* v_reuseFailAlloc_3534_; 
v_reuseFailAlloc_3534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3534_, 0, v___x_3529_);
lean_ctor_set(v_reuseFailAlloc_3534_, 1, v_upperBound_3517_);
v___x_3531_ = v_reuseFailAlloc_3534_;
goto v_reusejp_3530_;
}
v_reusejp_3530_:
{
lean_object* v___x_3532_; 
v___x_3532_ = lean_array_push(v_b_3515_, v_val_3521_);
v_a_3514_ = v___x_3531_;
v_b_3515_ = v___x_3532_;
goto _start;
}
}
}
}
}
}
else
{
lean_dec_ref(v_a_3514_);
return v_b_3515_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore(lean_object* v_ws_3541_, lean_object* v_toUpdate_3542_, lean_object* v_leanOpts_3543_, uint8_t v_updateToolchain_3544_, lean_object* v_a_3545_){
_start:
{
lean_object* v___x_3547_; lean_object* v___y_3548_; uint8_t v___y_3549_; 
v___x_3547_ = lean_box(1);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_3545_, v_ws_3541_, v_toUpdate_3542_, v___x_3547_);
v___y_3548_ = _res.v0;
v___y_3549_ = _res.v1;
}
if (v___y_3549_ == 0)
{
lean_object* v_snd_3550_; lean_object* v_packages_3551_; lean_object* v___x_3552_; lean_object* v___x_3553_; lean_object* v_baseName_3554_; lean_object* v_depConfigs_3555_; lean_object* v___f_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; lean_object* v___y_3560_; uint8_t v___y_3561_; 
v_snd_3550_ = lean_ctor_get(v___y_3548_, 1);
lean_inc(v_snd_3550_);
lean_dec(v___y_3548_);
v_packages_3551_ = lean_ctor_get(v_ws_3541_, 4);
v___x_3552_ = lean_unsigned_to_nat(0u);
v___x_3553_ = lean_array_fget_borrowed(v_packages_3551_, v___x_3552_);
v_baseName_3554_ = lean_ctor_get(v___x_3553_, 1);
v_depConfigs_3555_ = lean_ctor_get(v___x_3553_, 12);
lean_inc(v___x_3553_);
lean_inc_ref(v_ws_3541_);
lean_inc(v_baseName_3554_);
v___f_3556_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed), 7, 3);
lean_closure_set(v___f_3556_, 0, v_baseName_3554_);
lean_closure_set(v___f_3556_, 1, v_ws_3541_);
lean_closure_set(v___f_3556_, 2, v___x_3553_);
v___x_3557_ = lean_array_get_size(v_depConfigs_3555_);
lean_inc_ref(v_depConfigs_3555_);
v___x_3558_ = l_Array_reverse___redArg(v_depConfigs_3555_);
v___x_3559_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0));
{
struct lean_results_1 _res = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v___x_3557_, v___f_3556_, v___x_3558_, v___x_3552_, v___x_3559_, v_snd_3550_, v_a_3545_);
v___y_3560_ = _res.v0;
v___y_3561_ = _res.v1;
}
if (v___y_3561_ == 0)
{
lean_object* v_fst_3562_; lean_object* v_snd_3563_; lean_object* v___x_3565_; uint8_t v_isShared_3566_; uint8_t v_isSharedCheck_3613_; 
v_fst_3562_ = lean_ctor_get(v___y_3560_, 0);
v_snd_3563_ = lean_ctor_get(v___y_3560_, 1);
v_isSharedCheck_3613_ = !lean_is_exclusive(v___y_3560_);
if (v_isSharedCheck_3613_ == 0)
{
v___x_3565_ = v___y_3560_;
v_isShared_3566_ = v_isSharedCheck_3613_;
goto v_resetjp_3564_;
}
else
{
lean_inc(v_snd_3563_);
lean_inc(v_fst_3562_);
lean_dec(v___y_3560_);
v___x_3565_ = lean_box(0);
v_isShared_3566_ = v_isSharedCheck_3613_;
goto v_resetjp_3564_;
}
v_resetjp_3564_:
{
lean_object* v___y_3568_; 
if (v_updateToolchain_3544_ == 0)
{
v___y_3568_ = v_a_3545_;
goto v___jp_3567_;
}
else
{
lean_object* v___y_3610_; uint8_t v___y_3611_; 
lean_inc_ref(v_ws_3541_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_3545_, v_ws_3541_, v_fst_3562_);
v___y_3610_ = _res.v0;
v___y_3611_ = _res.v1;
}
if (v___y_3611_ == 0)
{
lean_dec(v___y_3610_);
v___y_3568_ = v_a_3545_;
goto v___jp_3567_;
}
else
{
uint8_t v_tag_3612_; 
lean_del_object(v___x_3565_);
lean_dec(v_snd_3563_);
lean_dec(v_fst_3562_);
lean_dec_ref(v___x_3558_);
lean_dec_ref(v_leanOpts_3543_);
lean_dec_ref(v_ws_3541_);
v_tag_3612_ = 1;
struct lean_results_1 _res = {v___y_3610_, v_tag_3612_};
return _res;
}
}
v___jp_3567_:
{
lean_object* v___x_3569_; lean_object* v___y_3570_; uint8_t v___y_3571_; 
v___x_3569_ = lean_array_get_size(v_packages_3551_);
lean_inc_ref(v_leanOpts_3543_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v___x_3557_, v_fst_3562_, v___x_3558_, v_leanOpts_3543_, v___x_3552_, v_ws_3541_, v_snd_3563_, v___y_3568_);
v___y_3570_ = _res.v0;
v___y_3571_ = _res.v1;
}
lean_dec_ref(v___x_3558_);
lean_dec(v_fst_3562_);
if (v___y_3571_ == 0)
{
lean_object* v_fst_3572_; lean_object* v_snd_3573_; lean_object* v___x_3575_; uint8_t v_isShared_3576_; uint8_t v_isSharedCheck_3608_; 
v_fst_3572_ = lean_ctor_get(v___y_3570_, 0);
v_snd_3573_ = lean_ctor_get(v___y_3570_, 1);
v_isSharedCheck_3608_ = !lean_is_exclusive(v___y_3570_);
if (v_isSharedCheck_3608_ == 0)
{
v___x_3575_ = v___y_3570_;
v_isShared_3576_ = v_isSharedCheck_3608_;
goto v_resetjp_3574_;
}
else
{
lean_inc(v_snd_3573_);
lean_inc(v_fst_3572_);
lean_dec(v___y_3570_);
v___x_3575_ = lean_box(0);
v_isShared_3576_ = v_isSharedCheck_3608_;
goto v_resetjp_3574_;
}
v_resetjp_3574_:
{
lean_object* v_packages_3577_; lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3582_; 
v_packages_3577_ = lean_ctor_get(v_fst_3572_, 4);
v___x_3578_ = lean_array_get_size(v_packages_3577_);
v___x_3579_ = lean_array_fget(v_packages_3577_, v___x_3552_);
v___x_3580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3580_, 0, v___x_3569_);
if (v_isShared_3566_ == 0)
{
lean_ctor_set(v___x_3565_, 1, v___x_3578_);
lean_ctor_set(v___x_3565_, 0, v___x_3580_);
v___x_3582_ = v___x_3565_;
goto v_reusejp_3581_;
}
else
{
lean_object* v_reuseFailAlloc_3607_; 
v_reuseFailAlloc_3607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3607_, 0, v___x_3580_);
lean_ctor_set(v_reuseFailAlloc_3607_, 1, v___x_3578_);
v___x_3582_ = v_reuseFailAlloc_3607_;
goto v_reusejp_3581_;
}
v_reusejp_3581_:
{
lean_object* v___x_3583_; lean_object* v___x_3584_; uint8_t v___x_3585_; 
v___x_3583_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v___x_3582_, v___x_3559_);
v___x_3584_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_fst_3572_, v___x_3579_, v___x_3583_);
v___x_3585_ = lean_nat_dec_eq(v___x_3569_, v___x_3578_);
if (v___x_3585_ == 0)
{
uint8_t v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3588_; lean_object* v___y_3589_; uint8_t v___y_3590_; 
lean_del_object(v___x_3575_);
v___x_3586_ = 1;
v___x_3587_ = lean_unsigned_to_nat(1u);
v___x_3588_ = lean_nat_add(v___x_3569_, v___x_3587_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_3543_, v___x_3586_, v___x_3584_, v___x_3569_, v___x_3588_, v_snd_3573_, v___y_3568_);
v___y_3589_ = _res.v0;
v___y_3590_ = _res.v1;
}
if (v___y_3590_ == 0)
{
lean_object* v_fst_3591_; lean_object* v_snd_3592_; lean_object* v___x_3594_; uint8_t v_isShared_3595_; uint8_t v_isSharedCheck_3601_; 
v_fst_3591_ = lean_ctor_get(v___y_3589_, 0);
v_snd_3592_ = lean_ctor_get(v___y_3589_, 1);
v_isSharedCheck_3601_ = !lean_is_exclusive(v___y_3589_);
if (v_isSharedCheck_3601_ == 0)
{
v___x_3594_ = v___y_3589_;
v_isShared_3595_ = v_isSharedCheck_3601_;
goto v_resetjp_3593_;
}
else
{
lean_inc(v_snd_3592_);
lean_inc(v_fst_3591_);
lean_dec(v___y_3589_);
v___x_3594_ = lean_box(0);
v_isShared_3595_ = v_isSharedCheck_3601_;
goto v_resetjp_3593_;
}
v_resetjp_3593_:
{
lean_object* v___x_3596_; lean_object* v___x_3598_; 
v___x_3596_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v_fst_3591_);
if (v_isShared_3595_ == 0)
{
lean_ctor_set(v___x_3594_, 0, v___x_3596_);
v___x_3598_ = v___x_3594_;
goto v_reusejp_3597_;
}
else
{
lean_object* v_reuseFailAlloc_3600_; 
v_reuseFailAlloc_3600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3600_, 0, v___x_3596_);
lean_ctor_set(v_reuseFailAlloc_3600_, 1, v_snd_3592_);
v___x_3598_ = v_reuseFailAlloc_3600_;
goto v_reusejp_3597_;
}
v_reusejp_3597_:
{
uint8_t v_tag_3599_; 
v_tag_3599_ = 0;
struct lean_results_1 _res = {v___x_3598_, v_tag_3599_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_3589_, v___y_3590_};
return _res;
}
}
else
{
lean_object* v___x_3602_; lean_object* v___x_3604_; 
lean_dec_ref(v_leanOpts_3543_);
v___x_3602_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v___x_3584_);
if (v_isShared_3576_ == 0)
{
lean_ctor_set(v___x_3575_, 0, v___x_3602_);
v___x_3604_ = v___x_3575_;
goto v_reusejp_3603_;
}
else
{
lean_object* v_reuseFailAlloc_3606_; 
v_reuseFailAlloc_3606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3606_, 0, v___x_3602_);
lean_ctor_set(v_reuseFailAlloc_3606_, 1, v_snd_3573_);
v___x_3604_ = v_reuseFailAlloc_3606_;
goto v_reusejp_3603_;
}
v_reusejp_3603_:
{
uint8_t v_tag_3605_; 
v_tag_3605_ = 0;
struct lean_results_1 _res = {v___x_3604_, v_tag_3605_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3609_; 
lean_del_object(v___x_3565_);
lean_dec_ref(v_leanOpts_3543_);
v_tag_3609_ = 1;
struct lean_results_1 _res = {v___y_3570_, v_tag_3609_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3614_; 
lean_dec_ref(v___x_3558_);
lean_dec_ref(v_leanOpts_3543_);
lean_dec_ref(v_ws_3541_);
v_tag_3614_ = 1;
struct lean_results_1 _res = {v___y_3560_, v_tag_3614_};
return _res;
}
}
else
{
uint8_t v_tag_3615_; 
lean_dec_ref(v_leanOpts_3543_);
lean_dec_ref(v_ws_3541_);
v_tag_3615_ = 1;
struct lean_results_1 _res = {v___y_3548_, v_tag_3615_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___boxed(lean_object* v_ws_3616_, lean_object* v_toUpdate_3617_, lean_object* v_leanOpts_3618_, lean_object* v_updateToolchain_3619_, lean_object* v_a_3620_, lean_object* v_a_3621_){
_start:
{
uint8_t v_updateToolchain_boxed_3622_; lean_object* v_res_3623_; 
v_updateToolchain_boxed_3622_ = lean_unbox(v_updateToolchain_3619_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore(v_ws_3616_, v_toUpdate_3617_, v_leanOpts_3618_, v_updateToolchain_boxed_3622_, v_a_3620_);
v_res_3623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3623_, 0, _res.v0);
}
lean_dec_ref(v_a_3620_);
return v_res_3623_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5(lean_object* v_00_u03b1_3624_, lean_object* v_00_u03b2_3625_, lean_object* v_n_3626_, lean_object* v_f_3627_, lean_object* v_xs_3628_, lean_object* v_k_3629_, lean_object* v_h_3630_, lean_object* v_acc_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_){
_start:
{
return l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v_n_3626_, v_f_3627_, v_xs_3628_, v_k_3629_, v_acc_3631_, v___y_3632_, v___y_3633_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___boxed(lean_object* v_00_u03b1_3637_, lean_object* v_00_u03b2_3638_, lean_object* v_n_3639_, lean_object* v_f_3640_, lean_object* v_xs_3641_, lean_object* v_k_3642_, lean_object* v_h_3643_, lean_object* v_acc_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_){
_start:
{
lean_object* v_res_3648_; 
{
struct lean_results_1 _res = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5(v_00_u03b1_3637_, v_00_u03b2_3638_, v_n_3639_, v_f_3640_, v_xs_3641_, v_k_3642_, v_h_3643_, v_acc_3644_, v___y_3645_, v___y_3646_);
v_res_3648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3648_, 0, _res.v0);
}
lean_dec_ref(v___y_3646_);
lean_dec_ref(v_xs_3641_);
lean_dec(v_n_3639_);
return v_res_3648_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6(lean_object* v_inst_3649_, lean_object* v_R_3650_, lean_object* v_a_3651_, lean_object* v_b_3652_){
_start:
{
lean_object* v___x_3653_; 
v___x_3653_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v_a_3651_, v_b_3652_);
return v___x_3653_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7(lean_object* v_leanOpts_3654_, uint8_t v_reconfigure_3655_, lean_object* v_ws_3656_, lean_object* v_i_3657_, lean_object* v_i__lt_3658_, lean_object* v_next_3659_, lean_object* v_lt__next_3660_, lean_object* v___y_3661_, lean_object* v___y_3662_){
_start:
{
return l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_3654_, v_reconfigure_3655_, v_ws_3656_, v_i_3657_, v_next_3659_, v___y_3661_, v___y_3662_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___boxed(lean_object* v_leanOpts_3666_, lean_object* v_reconfigure_3667_, lean_object* v_ws_3668_, lean_object* v_i_3669_, lean_object* v_i__lt_3670_, lean_object* v_next_3671_, lean_object* v_lt__next_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_, lean_object* v___y_3675_){
_start:
{
uint8_t v_reconfigure_boxed_3676_; lean_object* v_res_3677_; 
v_reconfigure_boxed_3676_ = lean_unbox(v_reconfigure_3667_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7(v_leanOpts_3666_, v_reconfigure_boxed_3676_, v_ws_3668_, v_i_3669_, v_i__lt_3670_, v_next_3671_, v_lt__next_3672_, v___y_3673_, v___y_3674_);
v_res_3677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3677_, 0, _res.v0);
}
lean_dec_ref(v___y_3674_);
return v_res_3677_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8(lean_object* v_upperBound_3678_, lean_object* v_fst_3679_, lean_object* v___x_3680_, lean_object* v_leanOpts_3681_, lean_object* v_inst_3682_, lean_object* v_R_3683_, lean_object* v_a_3684_, lean_object* v_b_3685_, lean_object* v_c_3686_, lean_object* v___y_3687_, lean_object* v___y_3688_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v_upperBound_3678_, v_fst_3679_, v___x_3680_, v_leanOpts_3681_, v_a_3684_, v_b_3685_, v___y_3687_, v___y_3688_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___boxed(lean_object* v_upperBound_3692_, lean_object* v_fst_3693_, lean_object* v___x_3694_, lean_object* v_leanOpts_3695_, lean_object* v_inst_3696_, lean_object* v_R_3697_, lean_object* v_a_3698_, lean_object* v_b_3699_, lean_object* v_c_3700_, lean_object* v___y_3701_, lean_object* v___y_3702_, lean_object* v___y_3703_){
_start:
{
lean_object* v_res_3704_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8(v_upperBound_3692_, v_fst_3693_, v___x_3694_, v_leanOpts_3695_, v_inst_3696_, v_R_3697_, v_a_3698_, v_b_3699_, v_c_3700_, v___y_3701_, v___y_3702_);
v_res_3704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3704_, 0, _res.v0);
}
lean_dec_ref(v___y_3702_);
lean_dec_ref(v___x_3694_);
lean_dec_ref(v_fst_3693_);
lean_dec(v_upperBound_3692_);
return v_res_3704_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6(lean_object* v_00_u03b2_3705_, lean_object* v_msg_3706_){
_start:
{
lean_object* v___x_3707_; 
v___x_3707_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v_msg_3706_);
return v___x_3707_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4(lean_object* v_00_u03b2_3708_, lean_object* v_k_3709_, lean_object* v_v_3710_, lean_object* v_t_3711_){
_start:
{
lean_object* v___x_3712_; 
v___x_3712_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_3709_, v_v_3710_, v_t_3711_);
return v___x_3712_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5(lean_object* v_init_3713_, lean_object* v_t_3714_){
_start:
{
lean_object* v___x_3715_; 
v___x_3715_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v_init_3713_, v_t_3714_);
return v___x_3715_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9(lean_object* v_start_3716_, lean_object* v_pkg_3717_, lean_object* v_leanOpts_3718_, uint8_t v_reconfigure_3719_, lean_object* v_as_3720_, size_t v_i_3721_, size_t v_stop_3722_, lean_object* v_b_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3717_, v_leanOpts_3718_, v_reconfigure_3719_, v_as_3720_, v_i_3721_, v_stop_3722_, v_b_3723_, v___y_3724_, v___y_3725_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___boxed(lean_object* v_start_3729_, lean_object* v_pkg_3730_, lean_object* v_leanOpts_3731_, lean_object* v_reconfigure_3732_, lean_object* v_as_3733_, lean_object* v_i_3734_, lean_object* v_stop_3735_, lean_object* v_b_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_){
_start:
{
uint8_t v_reconfigure_boxed_3740_; size_t v_i_boxed_3741_; size_t v_stop_boxed_3742_; lean_object* v_res_3743_; 
v_reconfigure_boxed_3740_ = lean_unbox(v_reconfigure_3732_);
v_i_boxed_3741_ = lean_unbox_usize(v_i_3734_);
lean_dec(v_i_3734_);
v_stop_boxed_3742_ = lean_unbox_usize(v_stop_3735_);
lean_dec(v_stop_3735_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9(v_start_3729_, v_pkg_3730_, v_leanOpts_3731_, v_reconfigure_boxed_3740_, v_as_3733_, v_i_boxed_3741_, v_stop_boxed_3742_, v_b_3736_, v___y_3737_, v___y_3738_);
v_res_3743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3743_, 0, _res.v0);
}
lean_dec_ref(v___y_3738_);
lean_dec_ref(v_as_3733_);
lean_dec(v_start_3729_);
return v_res_3743_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(lean_object* v_entries_3744_, lean_object* v_as_3745_, size_t v_i_3746_, size_t v_stop_3747_, lean_object* v_b_3748_){
_start:
{
lean_object* v___y_3750_; uint8_t v___x_3754_; 
v___x_3754_ = lean_usize_dec_eq(v_i_3746_, v_stop_3747_);
if (v___x_3754_ == 0)
{
lean_object* v___x_3755_; lean_object* v_baseName_3756_; lean_object* v_relConfigFile_3757_; lean_object* v_relManifestFile_3758_; lean_object* v___x_3759_; 
v___x_3755_ = lean_array_uget_borrowed(v_as_3745_, v_i_3746_);
v_baseName_3756_ = lean_ctor_get(v___x_3755_, 1);
v_relConfigFile_3757_ = lean_ctor_get(v___x_3755_, 8);
v_relManifestFile_3758_ = lean_ctor_get(v___x_3755_, 9);
v___x_3759_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_entries_3744_, v_baseName_3756_);
if (!lean_is_scalar(v___x_3759_))
{
lean_object* v_val_3760_; lean_object* v___x_3762_; uint8_t v_isShared_3763_; uint8_t v_isSharedCheck_3781_; 
v_val_3760_ = lean_ctor_get(v___x_3759_, 0);
v_isSharedCheck_3781_ = !lean_is_exclusive(v___x_3759_);
if (v_isSharedCheck_3781_ == 0)
{
v___x_3762_ = v___x_3759_;
v_isShared_3763_ = v_isSharedCheck_3781_;
goto v_resetjp_3761_;
}
else
{
lean_inc(v_val_3760_);
lean_dec(v___x_3759_);
v___x_3762_ = lean_box(0);
v_isShared_3763_ = v_isSharedCheck_3781_;
goto v_resetjp_3761_;
}
v_resetjp_3761_:
{
lean_object* v_name_3764_; lean_object* v_scope_3765_; uint8_t v_inherited_3766_; lean_object* v_src_3767_; lean_object* v___x_3769_; uint8_t v_isShared_3770_; uint8_t v_isSharedCheck_3778_; 
v_name_3764_ = lean_ctor_get(v_val_3760_, 0);
v_scope_3765_ = lean_ctor_get(v_val_3760_, 1);
v_inherited_3766_ = lean_ctor_get_uint8(v_val_3760_, sizeof(void*)*5);
v_src_3767_ = lean_ctor_get(v_val_3760_, 4);
v_isSharedCheck_3778_ = !lean_is_exclusive(v_val_3760_);
if (v_isSharedCheck_3778_ == 0)
{
lean_object* v_unused_3779_; lean_object* v_unused_3780_; 
v_unused_3779_ = lean_ctor_get(v_val_3760_, 3);
lean_dec(v_unused_3779_);
v_unused_3780_ = lean_ctor_get(v_val_3760_, 2);
lean_dec(v_unused_3780_);
v___x_3769_ = v_val_3760_;
v_isShared_3770_ = v_isSharedCheck_3778_;
goto v_resetjp_3768_;
}
else
{
lean_inc(v_src_3767_);
lean_inc(v_scope_3765_);
lean_inc(v_name_3764_);
lean_dec(v_val_3760_);
v___x_3769_ = lean_box(0);
v_isShared_3770_ = v_isSharedCheck_3778_;
goto v_resetjp_3768_;
}
v_resetjp_3768_:
{
lean_object* v___x_3772_; 
lean_inc_ref(v_relManifestFile_3758_);
if (v_isShared_3763_ == 0)
{
lean_ctor_set(v___x_3762_, 0, v_relManifestFile_3758_);
v___x_3772_ = v___x_3762_;
goto v_reusejp_3771_;
}
else
{
lean_object* v_reuseFailAlloc_3777_; 
v_reuseFailAlloc_3777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3777_, 0, v_relManifestFile_3758_);
v___x_3772_ = v_reuseFailAlloc_3777_;
goto v_reusejp_3771_;
}
v_reusejp_3771_:
{
lean_object* v___x_3774_; 
lean_inc_ref(v_relConfigFile_3757_);
if (v_isShared_3770_ == 0)
{
lean_ctor_set(v___x_3769_, 3, v___x_3772_);
lean_ctor_set(v___x_3769_, 2, v_relConfigFile_3757_);
v___x_3774_ = v___x_3769_;
goto v_reusejp_3773_;
}
else
{
lean_object* v_reuseFailAlloc_3776_; 
v_reuseFailAlloc_3776_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3776_, 0, v_name_3764_);
lean_ctor_set(v_reuseFailAlloc_3776_, 1, v_scope_3765_);
lean_ctor_set(v_reuseFailAlloc_3776_, 2, v_relConfigFile_3757_);
lean_ctor_set(v_reuseFailAlloc_3776_, 3, v___x_3772_);
lean_ctor_set(v_reuseFailAlloc_3776_, 4, v_src_3767_);
lean_ctor_set_uint8(v_reuseFailAlloc_3776_, sizeof(void*)*5, v_inherited_3766_);
v___x_3774_ = v_reuseFailAlloc_3776_;
goto v_reusejp_3773_;
}
v_reusejp_3773_:
{
lean_object* v___x_3775_; 
v___x_3775_ = lean_array_push(v_b_3748_, v___x_3774_);
v___y_3750_ = v___x_3775_;
goto v___jp_3749_;
}
}
}
}
}
else
{
v___y_3750_ = v_b_3748_;
goto v___jp_3749_;
}
}
else
{
return v_b_3748_;
}
v___jp_3749_:
{
size_t v___x_3751_; size_t v___x_3752_; 
v___x_3751_ = ((size_t)1ULL);
v___x_3752_ = lean_usize_add(v_i_3746_, v___x_3751_);
v_i_3746_ = v___x_3752_;
v_b_3748_ = v___y_3750_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0___boxed(lean_object* v_entries_3782_, lean_object* v_as_3783_, lean_object* v_i_3784_, lean_object* v_stop_3785_, lean_object* v_b_3786_){
_start:
{
size_t v_i_boxed_3787_; size_t v_stop_boxed_3788_; lean_object* v_res_3789_; 
v_i_boxed_3787_ = lean_unbox_usize(v_i_3784_);
lean_dec(v_i_3784_);
v_stop_boxed_3788_ = lean_unbox_usize(v_stop_3785_);
lean_dec(v_stop_3785_);
v_res_3789_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(v_entries_3782_, v_as_3783_, v_i_boxed_3787_, v_stop_boxed_3788_, v_b_3786_);
lean_dec_ref(v_as_3783_);
lean_dec(v_entries_3782_);
return v_res_3789_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(lean_object* v_ws_3790_, lean_object* v_entries_3791_){
_start:
{
lean_object* v_packages_3793_; lean_object* v___y_3795_; lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; uint8_t v___x_3814_; 
v_packages_3793_ = lean_ctor_get(v_ws_3790_, 4);
v___x_3811_ = lean_unsigned_to_nat(0u);
v___x_3812_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_3813_ = lean_array_get_size(v_packages_3793_);
v___x_3814_ = lean_nat_dec_lt(v___x_3811_, v___x_3813_);
if (v___x_3814_ == 0)
{
v___y_3795_ = v___x_3812_;
goto v___jp_3794_;
}
else
{
size_t v___x_3815_; size_t v___x_3816_; lean_object* v___x_3817_; 
v___x_3815_ = ((size_t)0ULL);
v___x_3816_ = lean_usize_of_nat(v___x_3813_);
v___x_3817_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(v_entries_3791_, v_packages_3793_, v___x_3815_, v___x_3816_, v___x_3812_);
v___y_3795_ = v___x_3817_;
goto v___jp_3794_;
}
v___jp_3794_:
{
lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v_config_3798_; lean_object* v_baseName_3799_; lean_object* v_dir_3800_; lean_object* v_relManifestFile_3801_; lean_object* v_toWorkspaceConfig_3802_; uint8_t v_fixedToolchain_3803_; lean_object* v___x_3804_; lean_object* v___x_3805_; lean_object* v___x_3806_; lean_object* v_manifest_3807_; lean_object* v___x_3808_; lean_object* v___y_3809_; uint8_t v___y_3810_; 
v___x_3796_ = lean_unsigned_to_nat(0u);
v___x_3797_ = lean_array_fget_borrowed(v_packages_3793_, v___x_3796_);
v_config_3798_ = lean_ctor_get(v___x_3797_, 6);
v_baseName_3799_ = lean_ctor_get(v___x_3797_, 1);
v_dir_3800_ = lean_ctor_get(v___x_3797_, 4);
v_relManifestFile_3801_ = lean_ctor_get(v___x_3797_, 9);
v_toWorkspaceConfig_3802_ = lean_ctor_get(v_config_3798_, 0);
v_fixedToolchain_3803_ = lean_ctor_get_uint8(v_config_3798_, sizeof(void*)*29 + 6);
v___x_3804_ = l_Lake_defaultLakeDir;
lean_inc_ref(v_toWorkspaceConfig_3802_);
v___x_3805_ = l_System_FilePath_normalize(v_toWorkspaceConfig_3802_);
v___x_3806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3806_, 0, v___x_3805_);
lean_inc(v_baseName_3799_);
v_manifest_3807_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_manifest_3807_, 0, v_baseName_3799_);
lean_ctor_set(v_manifest_3807_, 1, v___x_3804_);
lean_ctor_set(v_manifest_3807_, 2, v___x_3806_);
lean_ctor_set(v_manifest_3807_, 3, v___y_3795_);
lean_ctor_set_uint8(v_manifest_3807_, sizeof(void*)*4, v_fixedToolchain_3803_);
lean_inc_ref(v_relManifestFile_3801_);
lean_inc_ref(v_dir_3800_);
v___x_3808_ = l_Lake_joinRelative(v_dir_3800_, v_relManifestFile_3801_);
{
struct lean_results_1 _res = l_Lake_Manifest_save(v_manifest_3807_, v___x_3808_);
v___y_3809_ = _res.v0;
v___y_3810_ = _res.v1;
}
lean_dec_ref(v___x_3808_);
struct lean_results_1 _res = {v___y_3809_, v___y_3810_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest___boxed(lean_object* v_ws_3818_, lean_object* v_entries_3819_, lean_object* v_a_3820_){
_start:
{
lean_object* v_res_3821_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(v_ws_3818_, v_entries_3819_);
v_res_3821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3821_, 0, _res.v0);
}
lean_dec(v_entries_3819_);
lean_dec_ref(v_ws_3818_);
return v_res_3821_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(lean_object* v_pkg_3822_, lean_object* v_as_3823_, size_t v_i_3824_, size_t v_stop_3825_, lean_object* v_b_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_){
_start:
{
lean_object* v_a_3831_; uint8_t v___x_3836_; 
v___x_3836_ = lean_usize_dec_eq(v_i_3824_, v_stop_3825_);
if (v___x_3836_ == 0)
{
lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_4999__overap_3839_; lean_object* v___x_3840_; 
v___x_3837_ = lean_unsigned_to_nat(0u);
v___x_3838_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_4999__overap_3839_ = lean_array_uget_borrowed(v_as_3823_, v_i_3824_);
lean_inc(v___x_4999__overap_3839_);
lean_inc(v___y_3827_);
lean_inc_ref(v_pkg_3822_);
v___x_3840_ = lean_apply_4(v___x_4999__overap_3839_, v_pkg_3822_, v___y_3827_, v___x_3838_, lean_box(0));
if (lean_ptr_tag(v___x_3840_) == 0)
{
lean_object* v_a_3841_; lean_object* v_a_3842_; lean_object* v___x_3843_; uint8_t v___x_3844_; 
v_a_3841_ = lean_ctor_get(v___x_3840_, 0);
lean_inc(v_a_3841_);
v_a_3842_ = lean_ctor_get(v___x_3840_, 1);
lean_inc(v_a_3842_);
lean_dec_ref_known(v___x_3840_, 2);
v___x_3843_ = lean_array_get_size(v_a_3842_);
v___x_3844_ = lean_nat_dec_lt(v___x_3837_, v___x_3843_);
if (v___x_3844_ == 0)
{
lean_dec(v_a_3842_);
v_a_3831_ = v_a_3841_;
goto v___jp_3830_;
}
else
{
lean_object* v___x_3845_; size_t v___x_3846_; size_t v___x_3847_; lean_object* v___y_3848_; uint8_t v___y_3849_; 
v___x_3845_ = lean_box(0);
v___x_3846_ = ((size_t)0ULL);
v___x_3847_ = lean_usize_of_nat(v___x_3843_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3842_, v___x_3846_, v___x_3847_, v___x_3845_, v___y_3828_);
v___y_3848_ = _res.v0;
v___y_3849_ = _res.v1;
}
lean_dec(v_a_3842_);
if (v___y_3849_ == 0)
{
lean_dec(v___y_3848_);
v_a_3831_ = v_a_3841_;
goto v___jp_3830_;
}
else
{
lean_dec(v_a_3841_);
lean_dec_ref(v_pkg_3822_);
struct lean_results_1 _res = {v___y_3848_, v___y_3849_};
return _res;
}
}
}
else
{
lean_object* v_a_3850_; lean_object* v___x_3851_; uint8_t v___x_3852_; 
lean_dec_ref(v_pkg_3822_);
v_a_3850_ = lean_ctor_get(v___x_3840_, 1);
lean_inc(v_a_3850_);
lean_dec_ref_known(v___x_3840_, 2);
v___x_3851_ = lean_array_get_size(v_a_3850_);
v___x_3852_ = lean_nat_dec_lt(v___x_3837_, v___x_3851_);
if (v___x_3852_ == 0)
{
lean_object* v___x_3853_; uint8_t v_tag_3854_; 
lean_dec(v_a_3850_);
v___x_3853_ = lean_box(0);
v_tag_3854_ = 1;
struct lean_results_1 _res = {v___x_3853_, v_tag_3854_};
return _res;
}
else
{
lean_object* v___x_3855_; size_t v___x_3856_; size_t v___x_3857_; lean_object* v___y_3858_; uint8_t v___y_3859_; 
v___x_3855_ = lean_box(0);
v___x_3856_ = ((size_t)0ULL);
v___x_3857_ = lean_usize_of_nat(v___x_3851_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3850_, v___x_3856_, v___x_3857_, v___x_3855_, v___y_3828_);
v___y_3858_ = _res.v0;
v___y_3859_ = _res.v1;
}
lean_dec(v_a_3850_);
if (v___y_3859_ == 0)
{
uint8_t v_tag_3860_; 
lean_dec(v___y_3858_);
v_tag_3860_ = 1;
struct lean_results_1 _res = {v___x_3855_, v_tag_3860_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3858_, v___y_3859_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3861_; 
lean_dec_ref(v_pkg_3822_);
v_tag_3861_ = 0;
struct lean_results_1 _res = {v_b_3826_, v_tag_3861_};
return _res;
}
v___jp_3830_:
{
size_t v___x_3832_; size_t v___x_3833_; 
v___x_3832_ = ((size_t)1ULL);
v___x_3833_ = lean_usize_add(v_i_3824_, v___x_3832_);
v_i_3824_ = v___x_3833_;
v_b_3826_ = v_a_3831_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0___boxed(lean_object* v_pkg_3862_, lean_object* v_as_3863_, lean_object* v_i_3864_, lean_object* v_stop_3865_, lean_object* v_b_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_){
_start:
{
size_t v_i_boxed_3870_; size_t v_stop_boxed_3871_; lean_object* v_res_3872_; 
v_i_boxed_3870_ = lean_unbox_usize(v_i_3864_);
lean_dec(v_i_3864_);
v_stop_boxed_3871_ = lean_unbox_usize(v_stop_3865_);
lean_dec(v_stop_3865_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(v_pkg_3862_, v_as_3863_, v_i_boxed_3870_, v_stop_boxed_3871_, v_b_3866_, v___y_3867_, v___y_3868_);
v_res_3872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3872_, 0, _res.v0);
}
lean_dec_ref(v___y_3868_);
lean_dec(v___y_3867_);
lean_dec_ref(v_as_3863_);
return v_res_3872_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(lean_object* v_pkg_3874_, lean_object* v_a_3875_, lean_object* v_a_3876_){
_start:
{
lean_object* v_baseName_3878_; lean_object* v_postUpdateHooks_3879_; lean_object* v___x_3880_; lean_object* v___x_3881_; uint8_t v___x_3882_; 
v_baseName_3878_ = lean_ctor_get(v_pkg_3874_, 1);
v_postUpdateHooks_3879_ = lean_ctor_get(v_pkg_3874_, 21);
lean_inc_ref(v_postUpdateHooks_3879_);
v___x_3880_ = lean_array_get_size(v_postUpdateHooks_3879_);
v___x_3881_ = lean_unsigned_to_nat(0u);
v___x_3882_ = lean_nat_dec_eq(v___x_3880_, v___x_3881_);
if (v___x_3882_ == 0)
{
lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; uint8_t v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; uint8_t v___x_3890_; 
lean_inc(v_baseName_3878_);
v___x_3883_ = l_Lean_Name_toString(v_baseName_3878_, v___x_3882_);
v___x_3884_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___closed__0));
v___x_3885_ = lean_string_append(v___x_3883_, v___x_3884_);
v___x_3886_ = 1;
v___x_3887_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3887_, 0, v___x_3885_);
lean_ctor_set_uint8(v___x_3887_, sizeof(void*)*1, v___x_3886_);
lean_inc_ref(v_a_3876_);
v___x_3888_ = lean_apply_2(v_a_3876_, v___x_3887_, lean_box(0));
v___x_3889_ = lean_box(0);
v___x_3890_ = lean_nat_dec_lt(v___x_3881_, v___x_3880_);
if (v___x_3890_ == 0)
{
uint8_t v_tag_3891_; 
lean_dec_ref(v_postUpdateHooks_3879_);
lean_dec_ref(v_pkg_3874_);
v_tag_3891_ = 0;
struct lean_results_1 _res = {v___x_3889_, v_tag_3891_};
return _res;
}
else
{
size_t v___x_3892_; size_t v___x_3893_; lean_object* v___y_3894_; uint8_t v___y_3895_; 
v___x_3892_ = ((size_t)0ULL);
v___x_3893_ = lean_usize_of_nat(v___x_3880_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(v_pkg_3874_, v_postUpdateHooks_3879_, v___x_3892_, v___x_3893_, v___x_3889_, v_a_3875_, v_a_3876_);
v___y_3894_ = _res.v0;
v___y_3895_ = _res.v1;
}
lean_dec_ref(v_postUpdateHooks_3879_);
struct lean_results_1 _res = {v___y_3894_, v___y_3895_};
return _res;
}
}
else
{
lean_object* v___x_3896_; uint8_t v_tag_3897_; 
lean_dec_ref(v_postUpdateHooks_3879_);
lean_dec_ref(v_pkg_3874_);
v___x_3896_ = lean_box(0);
v_tag_3897_ = 0;
struct lean_results_1 _res = {v___x_3896_, v_tag_3897_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___boxed(lean_object* v_pkg_3898_, lean_object* v_a_3899_, lean_object* v_a_3900_, lean_object* v_a_3901_){
_start:
{
lean_object* v_res_3902_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(v_pkg_3898_, v_a_3899_, v_a_3900_);
v_res_3902_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3902_, 0, _res.v0);
}
lean_dec_ref(v_a_3900_);
lean_dec(v_a_3899_);
return v_res_3902_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(lean_object* v_a_3903_, lean_object* v_ws_3904_, lean_object* v_toUpdate_3905_, lean_object* v_leanOpts_3906_, uint8_t v_updateToolchain_3907_){
_start:
{
lean_object* v___x_3909_; lean_object* v___y_3910_; uint8_t v___y_3911_; 
v___x_3909_ = lean_box(1);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_3903_, v_ws_3904_, v_toUpdate_3905_, v___x_3909_);
v___y_3910_ = _res.v0;
v___y_3911_ = _res.v1;
}
if (v___y_3911_ == 0)
{
lean_object* v_snd_3912_; lean_object* v_packages_3913_; lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v_baseName_3916_; lean_object* v_depConfigs_3917_; lean_object* v___f_3918_; lean_object* v___x_3919_; lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___y_3922_; uint8_t v___y_3923_; 
v_snd_3912_ = lean_ctor_get(v___y_3910_, 1);
lean_inc(v_snd_3912_);
lean_dec(v___y_3910_);
v_packages_3913_ = lean_ctor_get(v_ws_3904_, 4);
v___x_3914_ = lean_unsigned_to_nat(0u);
v___x_3915_ = lean_array_fget_borrowed(v_packages_3913_, v___x_3914_);
v_baseName_3916_ = lean_ctor_get(v___x_3915_, 1);
v_depConfigs_3917_ = lean_ctor_get(v___x_3915_, 12);
lean_inc(v___x_3915_);
lean_inc_ref(v_ws_3904_);
lean_inc(v_baseName_3916_);
v___f_3918_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed), 7, 3);
lean_closure_set(v___f_3918_, 0, v_baseName_3916_);
lean_closure_set(v___f_3918_, 1, v_ws_3904_);
lean_closure_set(v___f_3918_, 2, v___x_3915_);
v___x_3919_ = lean_array_get_size(v_depConfigs_3917_);
lean_inc_ref(v_depConfigs_3917_);
v___x_3920_ = l_Array_reverse___redArg(v_depConfigs_3917_);
v___x_3921_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0));
{
struct lean_results_1 _res = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v___x_3919_, v___f_3918_, v___x_3920_, v___x_3914_, v___x_3921_, v_snd_3912_, v_a_3903_);
v___y_3922_ = _res.v0;
v___y_3923_ = _res.v1;
}
if (v___y_3923_ == 0)
{
lean_object* v_fst_3924_; lean_object* v_snd_3925_; lean_object* v___x_3927_; uint8_t v_isShared_3928_; uint8_t v_isSharedCheck_3975_; 
v_fst_3924_ = lean_ctor_get(v___y_3922_, 0);
v_snd_3925_ = lean_ctor_get(v___y_3922_, 1);
v_isSharedCheck_3975_ = !lean_is_exclusive(v___y_3922_);
if (v_isSharedCheck_3975_ == 0)
{
v___x_3927_ = v___y_3922_;
v_isShared_3928_ = v_isSharedCheck_3975_;
goto v_resetjp_3926_;
}
else
{
lean_inc(v_snd_3925_);
lean_inc(v_fst_3924_);
lean_dec(v___y_3922_);
v___x_3927_ = lean_box(0);
v_isShared_3928_ = v_isSharedCheck_3975_;
goto v_resetjp_3926_;
}
v_resetjp_3926_:
{
lean_object* v___y_3930_; 
if (v_updateToolchain_3907_ == 0)
{
v___y_3930_ = v_a_3903_;
goto v___jp_3929_;
}
else
{
lean_object* v___y_3972_; uint8_t v___y_3973_; 
lean_inc_ref(v_ws_3904_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_3903_, v_ws_3904_, v_fst_3924_);
v___y_3972_ = _res.v0;
v___y_3973_ = _res.v1;
}
if (v___y_3973_ == 0)
{
lean_dec(v___y_3972_);
v___y_3930_ = v_a_3903_;
goto v___jp_3929_;
}
else
{
uint8_t v_tag_3974_; 
lean_del_object(v___x_3927_);
lean_dec(v_snd_3925_);
lean_dec(v_fst_3924_);
lean_dec_ref(v___x_3920_);
lean_dec_ref(v_leanOpts_3906_);
lean_dec_ref(v_ws_3904_);
v_tag_3974_ = 1;
struct lean_results_1 _res = {v___y_3972_, v_tag_3974_};
return _res;
}
}
v___jp_3929_:
{
lean_object* v___x_3931_; lean_object* v___y_3932_; uint8_t v___y_3933_; 
v___x_3931_ = lean_array_get_size(v_packages_3913_);
lean_inc_ref(v_leanOpts_3906_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v___x_3919_, v_fst_3924_, v___x_3920_, v_leanOpts_3906_, v___x_3914_, v_ws_3904_, v_snd_3925_, v___y_3930_);
v___y_3932_ = _res.v0;
v___y_3933_ = _res.v1;
}
lean_dec_ref(v___x_3920_);
lean_dec(v_fst_3924_);
if (v___y_3933_ == 0)
{
lean_object* v_fst_3934_; lean_object* v_snd_3935_; lean_object* v___x_3937_; uint8_t v_isShared_3938_; uint8_t v_isSharedCheck_3970_; 
v_fst_3934_ = lean_ctor_get(v___y_3932_, 0);
v_snd_3935_ = lean_ctor_get(v___y_3932_, 1);
v_isSharedCheck_3970_ = !lean_is_exclusive(v___y_3932_);
if (v_isSharedCheck_3970_ == 0)
{
v___x_3937_ = v___y_3932_;
v_isShared_3938_ = v_isSharedCheck_3970_;
goto v_resetjp_3936_;
}
else
{
lean_inc(v_snd_3935_);
lean_inc(v_fst_3934_);
lean_dec(v___y_3932_);
v___x_3937_ = lean_box(0);
v_isShared_3938_ = v_isSharedCheck_3970_;
goto v_resetjp_3936_;
}
v_resetjp_3936_:
{
lean_object* v_packages_3939_; lean_object* v___x_3940_; lean_object* v___x_3941_; lean_object* v___x_3942_; lean_object* v___x_3944_; 
v_packages_3939_ = lean_ctor_get(v_fst_3934_, 4);
v___x_3940_ = lean_array_get_size(v_packages_3939_);
v___x_3941_ = lean_array_fget(v_packages_3939_, v___x_3914_);
v___x_3942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3942_, 0, v___x_3931_);
if (v_isShared_3928_ == 0)
{
lean_ctor_set(v___x_3927_, 1, v___x_3940_);
lean_ctor_set(v___x_3927_, 0, v___x_3942_);
v___x_3944_ = v___x_3927_;
goto v_reusejp_3943_;
}
else
{
lean_object* v_reuseFailAlloc_3969_; 
v_reuseFailAlloc_3969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3969_, 0, v___x_3942_);
lean_ctor_set(v_reuseFailAlloc_3969_, 1, v___x_3940_);
v___x_3944_ = v_reuseFailAlloc_3969_;
goto v_reusejp_3943_;
}
v_reusejp_3943_:
{
lean_object* v___x_3945_; lean_object* v___x_3946_; uint8_t v___x_3947_; 
v___x_3945_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v___x_3944_, v___x_3921_);
v___x_3946_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_fst_3934_, v___x_3941_, v___x_3945_);
v___x_3947_ = lean_nat_dec_eq(v___x_3931_, v___x_3940_);
if (v___x_3947_ == 0)
{
uint8_t v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___y_3951_; uint8_t v___y_3952_; 
lean_del_object(v___x_3937_);
v___x_3948_ = 1;
v___x_3949_ = lean_unsigned_to_nat(1u);
v___x_3950_ = lean_nat_add(v___x_3931_, v___x_3949_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_3906_, v___x_3948_, v___x_3946_, v___x_3931_, v___x_3950_, v_snd_3935_, v___y_3930_);
v___y_3951_ = _res.v0;
v___y_3952_ = _res.v1;
}
if (v___y_3952_ == 0)
{
lean_object* v_fst_3953_; lean_object* v_snd_3954_; lean_object* v___x_3956_; uint8_t v_isShared_3957_; uint8_t v_isSharedCheck_3963_; 
v_fst_3953_ = lean_ctor_get(v___y_3951_, 0);
v_snd_3954_ = lean_ctor_get(v___y_3951_, 1);
v_isSharedCheck_3963_ = !lean_is_exclusive(v___y_3951_);
if (v_isSharedCheck_3963_ == 0)
{
v___x_3956_ = v___y_3951_;
v_isShared_3957_ = v_isSharedCheck_3963_;
goto v_resetjp_3955_;
}
else
{
lean_inc(v_snd_3954_);
lean_inc(v_fst_3953_);
lean_dec(v___y_3951_);
v___x_3956_ = lean_box(0);
v_isShared_3957_ = v_isSharedCheck_3963_;
goto v_resetjp_3955_;
}
v_resetjp_3955_:
{
lean_object* v___x_3958_; lean_object* v___x_3960_; 
v___x_3958_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v_fst_3953_);
if (v_isShared_3957_ == 0)
{
lean_ctor_set(v___x_3956_, 0, v___x_3958_);
v___x_3960_ = v___x_3956_;
goto v_reusejp_3959_;
}
else
{
lean_object* v_reuseFailAlloc_3962_; 
v_reuseFailAlloc_3962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3962_, 0, v___x_3958_);
lean_ctor_set(v_reuseFailAlloc_3962_, 1, v_snd_3954_);
v___x_3960_ = v_reuseFailAlloc_3962_;
goto v_reusejp_3959_;
}
v_reusejp_3959_:
{
uint8_t v_tag_3961_; 
v_tag_3961_ = 0;
struct lean_results_1 _res = {v___x_3960_, v_tag_3961_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_3951_, v___y_3952_};
return _res;
}
}
else
{
lean_object* v___x_3964_; lean_object* v___x_3966_; 
lean_dec_ref(v_leanOpts_3906_);
v___x_3964_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v___x_3946_);
if (v_isShared_3938_ == 0)
{
lean_ctor_set(v___x_3937_, 0, v___x_3964_);
v___x_3966_ = v___x_3937_;
goto v_reusejp_3965_;
}
else
{
lean_object* v_reuseFailAlloc_3968_; 
v_reuseFailAlloc_3968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3968_, 0, v___x_3964_);
lean_ctor_set(v_reuseFailAlloc_3968_, 1, v_snd_3935_);
v___x_3966_ = v_reuseFailAlloc_3968_;
goto v_reusejp_3965_;
}
v_reusejp_3965_:
{
uint8_t v_tag_3967_; 
v_tag_3967_ = 0;
struct lean_results_1 _res = {v___x_3966_, v_tag_3967_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3971_; 
lean_del_object(v___x_3927_);
lean_dec_ref(v_leanOpts_3906_);
v_tag_3971_ = 1;
struct lean_results_1 _res = {v___y_3932_, v_tag_3971_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3976_; 
lean_dec_ref(v___x_3920_);
lean_dec_ref(v_leanOpts_3906_);
lean_dec_ref(v_ws_3904_);
v_tag_3976_ = 1;
struct lean_results_1 _res = {v___y_3922_, v_tag_3976_};
return _res;
}
}
else
{
uint8_t v_tag_3977_; 
lean_dec_ref(v_leanOpts_3906_);
lean_dec_ref(v_ws_3904_);
v_tag_3977_ = 1;
struct lean_results_1 _res = {v___y_3910_, v_tag_3977_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0___boxed(lean_object* v_a_3978_, lean_object* v_ws_3979_, lean_object* v_toUpdate_3980_, lean_object* v_leanOpts_3981_, lean_object* v_updateToolchain_3982_, lean_object* v_a_3983_){
_start:
{
uint8_t v_updateToolchain_boxed_3984_; lean_object* v_res_3985_; 
v_updateToolchain_boxed_3984_ = lean_unbox(v_updateToolchain_3982_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(v_a_3978_, v_ws_3979_, v_toUpdate_3980_, v_leanOpts_3981_, v_updateToolchain_boxed_3984_);
v_res_3985_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3985_, 0, _res.v0);
}
lean_dec_ref(v_a_3978_);
return v_res_3985_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(lean_object* v_as_3986_, size_t v_i_3987_, size_t v_stop_3988_, lean_object* v_b_3989_, lean_object* v___y_3990_, lean_object* v___y_3991_){
_start:
{
uint8_t v___x_3993_; 
v___x_3993_ = lean_usize_dec_eq(v_i_3987_, v_stop_3988_);
if (v___x_3993_ == 0)
{
lean_object* v___x_3994_; lean_object* v___y_3995_; uint8_t v___y_3996_; 
v___x_3994_ = lean_array_uget_borrowed(v_as_3986_, v_i_3987_);
lean_inc(v___x_3994_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(v___x_3994_, v___y_3990_, v___y_3991_);
v___y_3995_ = _res.v0;
v___y_3996_ = _res.v1;
}
if (v___y_3996_ == 0)
{
size_t v___x_3997_; size_t v___x_3998_; 
v___x_3997_ = ((size_t)1ULL);
v___x_3998_ = lean_usize_add(v_i_3987_, v___x_3997_);
v_i_3987_ = v___x_3998_;
v_b_3989_ = v___y_3995_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3995_, v___y_3996_};
return _res;
}
}
else
{
uint8_t v_tag_4001_; 
v_tag_4001_ = 0;
struct lean_results_1 _res = {v_b_3989_, v_tag_4001_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1___boxed(lean_object* v_as_4002_, lean_object* v_i_4003_, lean_object* v_stop_4004_, lean_object* v_b_4005_, lean_object* v___y_4006_, lean_object* v___y_4007_, lean_object* v___y_4008_){
_start:
{
size_t v_i_boxed_4009_; size_t v_stop_boxed_4010_; lean_object* v_res_4011_; 
v_i_boxed_4009_ = lean_unbox_usize(v_i_4003_);
lean_dec(v_i_4003_);
v_stop_boxed_4010_ = lean_unbox_usize(v_stop_4004_);
lean_dec(v_stop_4004_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(v_as_4002_, v_i_boxed_4009_, v_stop_boxed_4010_, v_b_4005_, v___y_4006_, v___y_4007_);
v_res_4011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4011_, 0, _res.v0);
}
lean_dec_ref(v___y_4007_);
lean_dec(v___y_4006_);
lean_dec_ref(v_as_4002_);
return v_res_4011_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Workspace_updateAndMaterialize(lean_object* v_ws_4012_, lean_object* v_toUpdate_4013_, lean_object* v_leanOpts_4014_, uint8_t v_updateToolchain_4015_, lean_object* v_a_4016_){
_start:
{
lean_object* v___y_4018_; uint8_t v___y_4019_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(v_a_4016_, v_ws_4012_, v_toUpdate_4013_, v_leanOpts_4014_, v_updateToolchain_4015_);
v___y_4018_ = _res.v0;
v___y_4019_ = _res.v1;
}
if (v___y_4019_ == 0)
{
lean_object* v_fst_4020_; lean_object* v_snd_4021_; lean_object* v___y_4022_; uint8_t v___y_4023_; 
v_fst_4020_ = lean_ctor_get(v___y_4018_, 0);
lean_inc(v_fst_4020_);
v_snd_4021_ = lean_ctor_get(v___y_4018_, 1);
lean_inc(v_snd_4021_);
lean_dec(v___y_4018_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(v_fst_4020_, v_snd_4021_);
v___y_4022_ = _res.v0;
v___y_4023_ = _res.v1;
}
lean_dec(v_snd_4021_);
if (v___y_4023_ == 0)
{
lean_object* v_packages_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; uint8_t v___x_4027_; 
lean_dec(v___y_4022_);
v_packages_4024_ = lean_ctor_get(v_fst_4020_, 4);
v___x_4025_ = lean_unsigned_to_nat(0u);
v___x_4026_ = lean_array_get_size(v_packages_4024_);
v___x_4027_ = lean_nat_dec_lt(v___x_4025_, v___x_4026_);
if (v___x_4027_ == 0)
{
uint8_t v_tag_4028_; 
v_tag_4028_ = 0;
struct lean_results_1 _res = {v_fst_4020_, v_tag_4028_};
return _res;
}
else
{
lean_object* v___x_4029_; size_t v___x_4030_; size_t v___x_4031_; lean_object* v___y_4032_; uint8_t v___y_4033_; 
v___x_4029_ = lean_box(0);
v___x_4030_ = ((size_t)0ULL);
v___x_4031_ = lean_usize_of_nat(v___x_4026_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(v_packages_4024_, v___x_4030_, v___x_4031_, v___x_4029_, v_fst_4020_, v_a_4016_);
v___y_4032_ = _res.v0;
v___y_4033_ = _res.v1;
}
if (v___y_4033_ == 0)
{
uint8_t v_tag_4034_; 
lean_dec(v___y_4032_);
v_tag_4034_ = 0;
struct lean_results_1 _res = {v_fst_4020_, v_tag_4034_};
return _res;
}
else
{
uint8_t v_tag_4035_; 
lean_dec(v_fst_4020_);
v_tag_4035_ = 1;
struct lean_results_1 _res = {v___y_4032_, v_tag_4035_};
return _res;
}
}
}
else
{
lean_object* v___x_4036_; uint8_t v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; uint8_t v_tag_4041_; 
lean_dec(v_fst_4020_);
v___x_4036_ = lean_io_error_to_string(v___y_4022_);
v___x_4037_ = 3;
v___x_4038_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4038_, 0, v___x_4036_);
lean_ctor_set_uint8(v___x_4038_, sizeof(void*)*1, v___x_4037_);
lean_inc_ref(v_a_4016_);
v___x_4039_ = lean_apply_2(v_a_4016_, v___x_4038_, lean_box(0));
v___x_4040_ = lean_box(0);
v_tag_4041_ = 1;
struct lean_results_1 _res = {v___x_4040_, v_tag_4041_};
return _res;
}
}
else
{
uint8_t v_tag_4042_; 
v_tag_4042_ = 1;
struct lean_results_1 _res = {v___y_4018_, v_tag_4042_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_updateAndMaterialize___boxed(lean_object* v_ws_4043_, lean_object* v_toUpdate_4044_, lean_object* v_leanOpts_4045_, lean_object* v_updateToolchain_4046_, lean_object* v_a_4047_, lean_object* v_a_4048_){
_start:
{
uint8_t v_updateToolchain_boxed_4049_; lean_object* v_res_4050_; 
v_updateToolchain_boxed_4049_ = lean_unbox(v_updateToolchain_4046_);
{
struct lean_results_1 _res = l_Lake_Workspace_updateAndMaterialize(v_ws_4043_, v_toUpdate_4044_, v_leanOpts_4045_, v_updateToolchain_boxed_4049_, v_a_4047_);
v_res_4050_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4050_, 0, _res.v0);
}
lean_dec_ref(v_a_4047_);
return v_res_4050_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(lean_object* v_name_4055_, lean_object* v_what_4056_, lean_object* v___y_4057_){
_start:
{
lean_object* v___x_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; uint8_t v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v___x_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; uint8_t v___x_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; uint8_t v_tag_4074_; 
v___x_4059_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__0));
v___x_4060_ = lean_string_append(v___x_4059_, v_what_4056_);
v___x_4061_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__1));
v___x_4062_ = lean_string_append(v___x_4060_, v___x_4061_);
v___x_4063_ = 1;
v___x_4064_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4055_, v___x_4063_);
v___x_4065_ = lean_string_append(v___x_4062_, v___x_4064_);
v___x_4066_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__2));
v___x_4067_ = lean_string_append(v___x_4065_, v___x_4066_);
v___x_4068_ = lean_string_append(v___x_4067_, v___x_4064_);
lean_dec_ref(v___x_4064_);
v___x_4069_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__3));
v___x_4070_ = lean_string_append(v___x_4068_, v___x_4069_);
v___x_4071_ = 2;
v___x_4072_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4072_, 0, v___x_4070_);
lean_ctor_set_uint8(v___x_4072_, sizeof(void*)*1, v___x_4071_);
lean_inc_ref(v___y_4057_);
v___x_4073_ = lean_apply_2(v___y_4057_, v___x_4072_, lean_box(0));
v_tag_4074_ = 0;
struct lean_results_1 _res = {v___x_4073_, v_tag_4074_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___boxed(lean_object* v_name_4075_, lean_object* v_what_4076_, lean_object* v___y_4077_, lean_object* v___y_4078_){
_start:
{
lean_object* v_res_4079_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4075_, v_what_4076_, v___y_4077_);
v_res_4079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4079_, 0, _res.v0);
}
lean_dec_ref(v___y_4077_);
lean_dec_ref(v_what_4076_);
return v_res_4079_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(lean_object* v_pkgEntries_4083_, lean_object* v_as_4084_, size_t v_i_4085_, size_t v_stop_4086_, lean_object* v_b_4087_, lean_object* v___y_4088_){
_start:
{
lean_object* v_a_4091_; lean_object* v___y_4097_; uint8_t v___x_4099_; 
v___x_4099_ = lean_usize_dec_eq(v_i_4085_, v_stop_4086_);
if (v___x_4099_ == 0)
{
lean_object* v___x_4100_; lean_object* v_src_x3f_4101_; 
v___x_4100_ = lean_array_uget_borrowed(v_as_4084_, v_i_4085_);
v_src_x3f_4101_ = lean_ctor_get(v___x_4100_, 3);
if (lean_obj_tag(v_src_x3f_4101_) == 1)
{
lean_object* v_name_4102_; lean_object* v_val_4103_; lean_object* v___x_4104_; 
v_name_4102_ = lean_ctor_get(v___x_4100_, 0);
v_val_4103_ = lean_ctor_get(v_src_x3f_4101_, 0);
v___x_4104_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_pkgEntries_4083_, v_name_4102_);
if (lean_obj_tag(v___x_4104_) == 1)
{
lean_object* v_val_4105_; lean_object* v___y_4107_; 
v_val_4105_ = lean_ctor_get(v___x_4104_, 0);
lean_inc(v_val_4105_);
lean_dec_ref_known(v___x_4104_, 1);
if (lean_obj_tag(v_val_4103_) == 0)
{
lean_object* v_src_4110_; 
v_src_4110_ = lean_ctor_get(v_val_4105_, 4);
lean_inc_ref(v_src_4110_);
lean_dec(v_val_4105_);
if (lean_ptr_tag(v_src_4110_) == 0)
{
lean_object* v___x_4111_; 
lean_dec_ref_known(v_src_4110_, 1);
v___x_4111_ = lean_box(0);
v_a_4091_ = v___x_4111_;
goto v___jp_4090_;
}
else
{
lean_dec_ref(v_src_4110_);
v___y_4107_ = v___y_4088_;
goto v___jp_4106_;
}
}
else
{
lean_object* v_src_4112_; 
v_src_4112_ = lean_ctor_get(v_val_4105_, 4);
lean_inc_ref(v_src_4112_);
lean_dec(v_val_4105_);
if (lean_ptr_tag(v_src_4112_) == 1)
{
lean_object* v_url_4113_; lean_object* v_rev_4114_; lean_object* v_url_4115_; lean_object* v_inputRev_x3f_4116_; lean_object* v___y_4118_; uint8_t v___x_4124_; 
v_url_4113_ = lean_ctor_get(v_val_4103_, 0);
v_rev_4114_ = lean_ctor_get(v_val_4103_, 1);
v_url_4115_ = lean_ctor_get(v_src_4112_, 0);
lean_inc_ref(v_url_4115_);
v_inputRev_x3f_4116_ = lean_ctor_get(v_src_4112_, 2);
lean_inc(v_inputRev_x3f_4116_);
lean_dec_ref_known(v_src_4112_, 4);
v___x_4124_ = lean_string_dec_eq(v_url_4113_, v_url_4115_);
lean_dec_ref(v_url_4115_);
if (v___x_4124_ == 0)
{
lean_object* v___x_4125_; lean_object* v___y_4126_; uint8_t v___y_4127_; 
v___x_4125_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__2));
lean_inc(v_name_4102_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4102_, v___x_4125_, v___y_4088_);
v___y_4126_ = _res.v0;
v___y_4127_ = _res.v1;
}
if (v___y_4127_ == 0)
{
lean_dec(v___y_4126_);
v___y_4118_ = v___y_4088_;
goto v___jp_4117_;
}
else
{
lean_dec(v_inputRev_x3f_4116_);
struct lean_results_1 _res = {v___y_4126_, v___y_4127_};
return _res;
}
}
else
{
v___y_4118_ = v___y_4088_;
goto v___jp_4117_;
}
v___jp_4117_:
{
lean_object* v___x_4119_; uint8_t v___x_4120_; 
v___x_4119_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
lean_inc(v_rev_4114_);
v___x_4120_ = l_Option_instDecidableEq___redArg(v___x_4119_, v_rev_4114_, v_inputRev_x3f_4116_);
if (v___x_4120_ == 0)
{
lean_object* v___x_4121_; lean_object* v___x_4122_; 
v___x_4121_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__1));
lean_inc(v_name_4102_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4102_, v___x_4121_, v___y_4118_);
v___x_4122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4122_, 0, _res.v0);
}
v___y_4097_ = v___x_4122_;
goto v___jp_4096_;
}
else
{
lean_object* v___x_4123_; 
v___x_4123_ = lean_box(0);
v_a_4091_ = v___x_4123_;
goto v___jp_4090_;
}
}
}
else
{
lean_dec_ref(v_src_4112_);
v___y_4107_ = v___y_4088_;
goto v___jp_4106_;
}
}
v___jp_4106_:
{
lean_object* v___x_4108_; lean_object* v___x_4109_; 
v___x_4108_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__0));
lean_inc(v_name_4102_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4102_, v___x_4108_, v___y_4107_);
v___x_4109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4109_, 0, _res.v0);
}
v___y_4097_ = v___x_4109_;
goto v___jp_4096_;
}
}
else
{
lean_object* v___x_4128_; 
lean_dec(v___x_4104_);
v___x_4128_ = lean_box(0);
v_a_4091_ = v___x_4128_;
goto v___jp_4090_;
}
}
else
{
lean_object* v___x_4129_; 
v___x_4129_ = lean_box(0);
v_a_4091_ = v___x_4129_;
goto v___jp_4090_;
}
}
else
{
uint8_t v_tag_4130_; 
v_tag_4130_ = 0;
struct lean_results_1 _res = {v_b_4087_, v_tag_4130_};
return _res;
}
v___jp_4090_:
{
size_t v___x_4092_; size_t v___x_4093_; 
v___x_4092_ = ((size_t)1ULL);
v___x_4093_ = lean_usize_add(v_i_4085_, v___x_4092_);
v_i_4085_ = v___x_4093_;
v_b_4087_ = v_a_4091_;
goto _start;
}
v___jp_4096_:
{
if (lean_ptr_tag(v___y_4097_) == 0)
{
lean_object* v_a_4098_; 
v_a_4098_ = lean_ctor_get(v___y_4097_, 0);
lean_inc(v_a_4098_);
lean_dec_ref_known(v___y_4097_, 1);
v_a_4091_ = v_a_4098_;
goto v___jp_4090_;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_4097_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_4097_);
lean_dec_ref(v___y_4097_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___boxed(lean_object* v_pkgEntries_4131_, lean_object* v_as_4132_, lean_object* v_i_4133_, lean_object* v_stop_4134_, lean_object* v_b_4135_, lean_object* v___y_4136_, lean_object* v___y_4137_){
_start:
{
size_t v_i_boxed_4138_; size_t v_stop_boxed_4139_; lean_object* v_res_4140_; 
v_i_boxed_4138_ = lean_unbox_usize(v_i_4133_);
lean_dec(v_i_4133_);
v_stop_boxed_4139_ = lean_unbox_usize(v_stop_4134_);
lean_dec(v_stop_4134_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(v_pkgEntries_4131_, v_as_4132_, v_i_boxed_4138_, v_stop_boxed_4139_, v_b_4135_, v___y_4136_);
v_res_4140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4140_, 0, _res.v0);
}
lean_dec_ref(v___y_4136_);
lean_dec_ref(v_as_4132_);
lean_dec(v_pkgEntries_4131_);
return v_res_4140_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_validateManifest(lean_object* v_pkgEntries_4141_, lean_object* v_deps_4142_, lean_object* v_a_4143_){
_start:
{
lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; uint8_t v___x_4148_; 
v___x_4145_ = lean_unsigned_to_nat(0u);
v___x_4146_ = lean_array_get_size(v_deps_4142_);
v___x_4147_ = lean_box(0);
v___x_4148_ = lean_nat_dec_lt(v___x_4145_, v___x_4146_);
if (v___x_4148_ == 0)
{
uint8_t v_tag_4149_; 
v_tag_4149_ = 0;
struct lean_results_1 _res = {v___x_4147_, v_tag_4149_};
return _res;
}
else
{
size_t v___x_4150_; size_t v___x_4151_; 
v___x_4150_ = ((size_t)0ULL);
v___x_4151_ = lean_usize_of_nat(v___x_4146_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(v_pkgEntries_4141_, v_deps_4142_, v___x_4150_, v___x_4151_, v___x_4147_, v_a_4143_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_validateManifest___boxed(lean_object* v_pkgEntries_4154_, lean_object* v_deps_4155_, lean_object* v_a_4156_, lean_object* v_a_4157_){
_start:
{
lean_object* v_res_4158_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_validateManifest(v_pkgEntries_4154_, v_deps_4155_, v_a_4156_);
v_res_4158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4158_, 0, _res.v0);
}
lean_dec_ref(v_a_4156_);
lean_dec_ref(v_deps_4155_);
lean_dec(v_pkgEntries_4154_);
return v_res_4158_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(lean_object* v_x_4159_, lean_object* v_x_4160_){
_start:
{
if (!lean_is_scalar(v_x_4159_))
{
if (!lean_is_scalar(v_x_4160_))
{
lean_object* v_val_4164_; lean_object* v_val_4165_; uint8_t v___x_4166_; 
v_val_4164_ = lean_ctor_get(v_x_4159_, 0);
v_val_4165_ = lean_ctor_get(v_x_4160_, 0);
v___x_4166_ = lean_string_dec_eq(v_val_4164_, v_val_4165_);
return v___x_4166_;
}
else
{
uint8_t v___x_4163_; 
v___x_4163_ = 0;
return v___x_4163_;
}
}
else
{
if (!lean_is_scalar(v_x_4160_))
{
uint8_t v___x_4162_; 
v___x_4162_ = 0;
return v___x_4162_;
}
else
{
uint8_t v___x_4161_; 
v___x_4161_ = 1;
return v___x_4161_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2___boxed(lean_object* v_x_4167_, lean_object* v_x_4168_){
_start:
{
uint8_t v_res_4169_; lean_object* v_r_4170_; 
v_res_4169_ = l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(v_x_4167_, v_x_4168_);
lean_dec(v_x_4168_);
lean_dec(v_x_4167_);
v_r_4170_ = lean_box(v_res_4169_);
return v_r_4170_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(lean_object* v_pkg_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_, lean_object* v_leanOpts_4179_, uint8_t v_reconfigure_4180_, lean_object* v_as_4181_, size_t v_i_4182_, size_t v_stop_4183_, lean_object* v_b_4184_, lean_object* v___y_4185_){
_start:
{
uint8_t v___x_4187_; 
v___x_4187_ = lean_usize_dec_eq(v_i_4182_, v_stop_4183_);
if (v___x_4187_ == 0)
{
lean_object* v_ws_4188_; lean_object* v_depIdxs_4189_; lean_object* v___x_4191_; uint8_t v_isShared_4192_; uint8_t v_isSharedCheck_4290_; 
v_ws_4188_ = lean_ctor_get(v_b_4184_, 0);
v_depIdxs_4189_ = lean_ctor_get(v_b_4184_, 1);
v_isSharedCheck_4290_ = !lean_is_exclusive(v_b_4184_);
if (v_isSharedCheck_4290_ == 0)
{
v___x_4191_ = v_b_4184_;
v_isShared_4192_ = v_isSharedCheck_4290_;
goto v_resetjp_4190_;
}
else
{
lean_inc(v_depIdxs_4189_);
lean_inc(v_ws_4188_);
lean_dec(v_b_4184_);
v___x_4191_ = lean_box(0);
v_isShared_4192_ = v_isSharedCheck_4290_;
goto v_resetjp_4190_;
}
v_resetjp_4190_:
{
lean_object* v_lakeEnv_4193_; lean_object* v_packages_4194_; size_t v___x_4195_; size_t v___x_4196_; lean_object* v___x_4197_; lean_object* v___f_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; 
v_lakeEnv_4193_ = lean_ctor_get(v_ws_4188_, 0);
v_packages_4194_ = lean_ctor_get(v_ws_4188_, 4);
v___x_4195_ = ((size_t)1ULL);
v___x_4196_ = lean_usize_sub(v_i_4182_, v___x_4195_);
v___x_4197_ = lean_array_uget_borrowed(v_as_4181_, v___x_4196_);
lean_inc(v___x_4197_);
v___f_4198_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4198_, 0, v___x_4197_);
v___x_4199_ = lean_unsigned_to_nat(0u);
v___x_4200_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_4198_, v_packages_4194_, v___x_4199_);
if (lean_obj_tag(v___x_4200_) == 1)
{
lean_object* v_val_4201_; lean_object* v___x_4202_; lean_object* v___x_4204_; 
v_val_4201_ = lean_ctor_get(v___x_4200_, 0);
lean_inc(v_val_4201_);
lean_dec_ref_known(v___x_4200_, 1);
v___x_4202_ = lean_array_push(v_depIdxs_4189_, v_val_4201_);
if (v_isShared_4192_ == 0)
{
lean_ctor_set(v___x_4191_, 1, v___x_4202_);
v___x_4204_ = v___x_4191_;
goto v_reusejp_4203_;
}
else
{
lean_object* v_reuseFailAlloc_4207_; 
v_reuseFailAlloc_4207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4207_, 0, v_ws_4188_);
lean_ctor_set(v_reuseFailAlloc_4207_, 1, v___x_4202_);
v___x_4204_ = v_reuseFailAlloc_4207_;
goto v_reusejp_4203_;
}
v_reusejp_4203_:
{
v_i_4182_ = v___x_4196_;
v_b_4184_ = v___x_4204_;
goto _start;
}
}
else
{
lean_object* v_wsIdx_4208_; lean_object* v_baseName_4209_; lean_object* v_name_4210_; lean_object* v_opts_4211_; uint8_t v___x_4212_; 
lean_dec(v___x_4200_);
v_wsIdx_4208_ = lean_ctor_get(v_pkg_4176_, 0);
v_baseName_4209_ = lean_ctor_get(v_pkg_4176_, 1);
v_name_4210_ = lean_ctor_get(v___x_4197_, 0);
v_opts_4211_ = lean_ctor_get(v___x_4197_, 4);
v___x_4212_ = lean_name_eq(v_baseName_4209_, v_name_4210_);
if (v___x_4212_ == 0)
{
lean_object* v___x_4213_; 
v___x_4213_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___y_4177_, v_name_4210_);
if (lean_obj_tag(v___x_4213_) == 1)
{
lean_object* v_val_4214_; lean_object* v___x_4215_; lean_object* v_dir_4216_; lean_object* v___y_4217_; uint8_t v___y_4218_; 
v_val_4214_ = lean_ctor_get(v___x_4213_, 0);
lean_inc(v_val_4214_);
lean_dec_ref_known(v___x_4213_, 1);
v___x_4215_ = lean_array_fget_borrowed(v_packages_4194_, v___x_4199_);
v_dir_4216_ = lean_ctor_get(v___x_4215_, 4);
lean_inc_ref(v___y_4178_);
lean_inc_ref(v_dir_4216_);
{
struct lean_results_1 _res = l_Lake_PackageEntry_materialize(v_val_4214_, v_lakeEnv_4193_, v_dir_4216_, v___y_4178_, v___y_4185_);
v___y_4217_ = _res.v0;
v___y_4218_ = _res.v1;
}
if (v___y_4218_ == 0)
{
lean_object* v___x_4219_; lean_object* v_wsIdx_4220_; lean_object* v___x_4221_; 
v___x_4219_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_4220_ = lean_array_get_size(v_packages_4194_);
lean_inc_ref(v_leanOpts_4179_);
lean_inc(v_opts_4211_);
v___x_4221_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_4188_, v___y_4217_, v_opts_4211_, v_leanOpts_4179_, v_reconfigure_4180_, v___x_4219_);
if (lean_ptr_tag(v___x_4221_) == 0)
{
lean_object* v_a_4222_; lean_object* v_a_4223_; lean_object* v___x_4224_; lean_object* v___x_4226_; 
v_a_4222_ = lean_ctor_get(v___x_4221_, 0);
lean_inc(v_a_4222_);
v_a_4223_ = lean_ctor_get(v___x_4221_, 1);
lean_inc(v_a_4223_);
lean_dec_ref_known(v___x_4221_, 2);
v___x_4224_ = lean_array_push(v_depIdxs_4189_, v_wsIdx_4220_);
if (v_isShared_4192_ == 0)
{
lean_ctor_set(v___x_4191_, 1, v___x_4224_);
lean_ctor_set(v___x_4191_, 0, v_a_4222_);
v___x_4226_ = v___x_4191_;
goto v_reusejp_4225_;
}
else
{
lean_object* v_reuseFailAlloc_4239_; 
v_reuseFailAlloc_4239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4239_, 0, v_a_4222_);
lean_ctor_set(v_reuseFailAlloc_4239_, 1, v___x_4224_);
v___x_4226_ = v_reuseFailAlloc_4239_;
goto v_reusejp_4225_;
}
v_reusejp_4225_:
{
lean_object* v___x_4227_; uint8_t v___x_4228_; 
v___x_4227_ = lean_array_get_size(v_a_4223_);
v___x_4228_ = lean_nat_dec_lt(v___x_4199_, v___x_4227_);
if (v___x_4228_ == 0)
{
lean_dec(v_a_4223_);
v_i_4182_ = v___x_4196_;
v_b_4184_ = v___x_4226_;
goto _start;
}
else
{
lean_object* v___x_4231_; size_t v___x_4232_; size_t v___x_4233_; lean_object* v___y_4234_; uint8_t v___y_4235_; 
v___x_4231_ = lean_box(0);
v___x_4232_ = ((size_t)0ULL);
v___x_4233_ = lean_usize_of_nat(v___x_4227_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4223_, v___x_4232_, v___x_4233_, v___x_4231_, v___y_4185_);
v___y_4234_ = _res.v0;
v___y_4235_ = _res.v1;
}
lean_dec(v_a_4223_);
if (v___y_4235_ == 0)
{
lean_dec(v___y_4234_);
v_i_4182_ = v___x_4196_;
v_b_4184_ = v___x_4226_;
goto _start;
}
else
{
uint8_t v_tag_4238_; 
lean_dec_ref(v___x_4226_);
lean_dec_ref(v_leanOpts_4179_);
lean_dec_ref(v___y_4178_);
lean_dec_ref(v_pkg_4176_);
v_tag_4238_ = 1;
struct lean_results_1 _res = {v___y_4234_, v_tag_4238_};
return _res;
}
}
}
}
else
{
lean_object* v_a_4240_; lean_object* v___x_4241_; uint8_t v___x_4242_; 
lean_del_object(v___x_4191_);
lean_dec_ref(v_depIdxs_4189_);
lean_dec_ref(v_leanOpts_4179_);
lean_dec_ref(v___y_4178_);
lean_dec_ref(v_pkg_4176_);
v_a_4240_ = lean_ctor_get(v___x_4221_, 1);
lean_inc(v_a_4240_);
lean_dec_ref_known(v___x_4221_, 2);
v___x_4241_ = lean_array_get_size(v_a_4240_);
v___x_4242_ = lean_nat_dec_lt(v___x_4199_, v___x_4241_);
if (v___x_4242_ == 0)
{
lean_object* v___x_4243_; uint8_t v_tag_4244_; 
lean_dec(v_a_4240_);
v___x_4243_ = lean_box(0);
v_tag_4244_ = 1;
struct lean_results_1 _res = {v___x_4243_, v_tag_4244_};
return _res;
}
else
{
lean_object* v___x_4245_; size_t v___x_4246_; size_t v___x_4247_; lean_object* v___y_4248_; uint8_t v___y_4249_; 
v___x_4245_ = lean_box(0);
v___x_4246_ = ((size_t)0ULL);
v___x_4247_ = lean_usize_of_nat(v___x_4241_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4240_, v___x_4246_, v___x_4247_, v___x_4245_, v___y_4185_);
v___y_4248_ = _res.v0;
v___y_4249_ = _res.v1;
}
lean_dec(v_a_4240_);
if (v___y_4249_ == 0)
{
uint8_t v_tag_4250_; 
lean_dec(v___y_4248_);
v_tag_4250_ = 1;
struct lean_results_1 _res = {v___x_4245_, v_tag_4250_};
return _res;
}
else
{
uint8_t v_tag_4251_; 
v_tag_4251_ = 1;
struct lean_results_1 _res = {v___y_4248_, v_tag_4251_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4252_; 
lean_del_object(v___x_4191_);
lean_dec_ref(v_depIdxs_4189_);
lean_dec_ref(v_ws_4188_);
lean_dec_ref(v_leanOpts_4179_);
lean_dec_ref(v___y_4178_);
lean_dec_ref(v_pkg_4176_);
v_tag_4252_ = 1;
struct lean_results_1 _res = {v___y_4217_, v_tag_4252_};
return _res;
}
}
else
{
uint8_t v___x_4253_; 
lean_inc(v_baseName_4209_);
lean_inc(v_wsIdx_4208_);
lean_dec(v___x_4213_);
lean_del_object(v___x_4191_);
lean_dec_ref(v_depIdxs_4189_);
lean_dec_ref(v_ws_4188_);
lean_dec_ref(v_leanOpts_4179_);
lean_dec_ref(v___y_4178_);
lean_dec_ref(v_pkg_4176_);
v___x_4253_ = lean_nat_dec_eq(v_wsIdx_4208_, v___x_4199_);
lean_dec(v_wsIdx_4208_);
if (v___x_4253_ == 0)
{
lean_object* v___x_4254_; uint8_t v___x_4255_; lean_object* v___x_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; lean_object* v___x_4259_; lean_object* v___x_4260_; lean_object* v___x_4261_; lean_object* v___x_4262_; lean_object* v___x_4263_; uint8_t v___x_4264_; lean_object* v___x_4265_; lean_object* v___x_4266_; lean_object* v___x_4267_; uint8_t v_tag_4268_; 
v___x_4254_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
v___x_4255_ = 1;
lean_inc(v_name_4210_);
v___x_4256_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4210_, v___x_4255_);
v___x_4257_ = lean_string_append(v___x_4254_, v___x_4256_);
lean_dec_ref(v___x_4256_);
v___x_4258_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__1));
v___x_4259_ = lean_string_append(v___x_4257_, v___x_4258_);
v___x_4260_ = l_Lean_Name_toString(v_baseName_4209_, v___x_4253_);
v___x_4261_ = lean_string_append(v___x_4259_, v___x_4260_);
lean_dec_ref(v___x_4260_);
v___x_4262_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__2));
v___x_4263_ = lean_string_append(v___x_4261_, v___x_4262_);
v___x_4264_ = 3;
v___x_4265_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4265_, 0, v___x_4263_);
lean_ctor_set_uint8(v___x_4265_, sizeof(void*)*1, v___x_4264_);
lean_inc_ref(v___y_4185_);
v___x_4266_ = lean_apply_2(v___y_4185_, v___x_4265_, lean_box(0));
v___x_4267_ = lean_box(0);
v_tag_4268_ = 1;
struct lean_results_1 _res = {v___x_4267_, v_tag_4268_};
return _res;
}
else
{
lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; lean_object* v___x_4272_; lean_object* v___x_4273_; lean_object* v___x_4274_; lean_object* v___x_4275_; lean_object* v___x_4276_; uint8_t v___x_4277_; lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; uint8_t v_tag_4281_; 
lean_dec(v_baseName_4209_);
v___x_4269_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
lean_inc(v_name_4210_);
v___x_4270_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4210_, v___x_4253_);
v___x_4271_ = lean_string_append(v___x_4269_, v___x_4270_);
v___x_4272_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__3));
v___x_4273_ = lean_string_append(v___x_4271_, v___x_4272_);
v___x_4274_ = lean_string_append(v___x_4273_, v___x_4270_);
lean_dec_ref(v___x_4270_);
v___x_4275_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__4));
v___x_4276_ = lean_string_append(v___x_4274_, v___x_4275_);
v___x_4277_ = 3;
v___x_4278_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4278_, 0, v___x_4276_);
lean_ctor_set_uint8(v___x_4278_, sizeof(void*)*1, v___x_4277_);
lean_inc_ref(v___y_4185_);
v___x_4279_ = lean_apply_2(v___y_4185_, v___x_4278_, lean_box(0));
v___x_4280_ = lean_box(0);
v_tag_4281_ = 1;
struct lean_results_1 _res = {v___x_4280_, v_tag_4281_};
return _res;
}
}
}
else
{
lean_object* v___x_4282_; lean_object* v___x_4283_; lean_object* v___x_4284_; uint8_t v___x_4285_; lean_object* v___x_4286_; lean_object* v___x_4287_; lean_object* v___x_4288_; uint8_t v_tag_4289_; 
lean_inc(v_baseName_4209_);
lean_del_object(v___x_4191_);
lean_dec_ref(v_depIdxs_4189_);
lean_dec_ref(v_ws_4188_);
lean_dec_ref(v_leanOpts_4179_);
lean_dec_ref(v___y_4178_);
lean_dec_ref(v_pkg_4176_);
v___x_4282_ = l_Lean_Name_toString(v_baseName_4209_, v___x_4187_);
v___x_4283_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_4284_ = lean_string_append(v___x_4282_, v___x_4283_);
v___x_4285_ = 3;
v___x_4286_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4286_, 0, v___x_4284_);
lean_ctor_set_uint8(v___x_4286_, sizeof(void*)*1, v___x_4285_);
lean_inc_ref(v___y_4185_);
v___x_4287_ = lean_apply_2(v___y_4185_, v___x_4286_, lean_box(0));
v___x_4288_ = lean_box(0);
v_tag_4289_ = 1;
struct lean_results_1 _res = {v___x_4288_, v_tag_4289_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4291_; 
lean_dec_ref(v_leanOpts_4179_);
lean_dec_ref(v___y_4178_);
lean_dec_ref(v_pkg_4176_);
v_tag_4291_ = 0;
struct lean_results_1 _res = {v_b_4184_, v_tag_4291_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_pkg_4292_, lean_object* v___y_4293_, lean_object* v___y_4294_, lean_object* v_leanOpts_4295_, lean_object* v_reconfigure_4296_, lean_object* v_as_4297_, lean_object* v_i_4298_, lean_object* v_stop_4299_, lean_object* v_b_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_){
_start:
{
uint8_t v_reconfigure_boxed_4303_; size_t v_i_boxed_4304_; size_t v_stop_boxed_4305_; lean_object* v_res_4306_; 
v_reconfigure_boxed_4303_ = lean_unbox(v_reconfigure_4296_);
v_i_boxed_4304_ = lean_unbox_usize(v_i_4298_);
lean_dec(v_i_4298_);
v_stop_boxed_4305_ = lean_unbox_usize(v_stop_4299_);
lean_dec(v_stop_4299_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_4292_, v___y_4293_, v___y_4294_, v_leanOpts_4295_, v_reconfigure_boxed_4303_, v_as_4297_, v_i_boxed_4304_, v_stop_boxed_4305_, v_b_4300_, v___y_4301_);
v_res_4306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4306_, 0, _res.v0);
}
lean_dec_ref(v___y_4301_);
lean_dec_ref(v_as_4297_);
lean_dec(v___y_4293_);
return v_res_4306_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(lean_object* v_start_4307_, lean_object* v_pkg_4308_, lean_object* v___y_4309_, lean_object* v___y_4310_, lean_object* v_leanOpts_4311_, uint8_t v_reconfigure_4312_, lean_object* v_as_4313_, size_t v_i_4314_, size_t v_stop_4315_, lean_object* v_b_4316_, lean_object* v___y_4317_){
_start:
{
uint8_t v___x_4319_; 
v___x_4319_ = lean_usize_dec_eq(v_i_4314_, v_stop_4315_);
if (v___x_4319_ == 0)
{
lean_object* v_ws_4320_; lean_object* v_depIdxs_4321_; lean_object* v___x_4323_; uint8_t v_isShared_4324_; uint8_t v_isSharedCheck_4422_; 
v_ws_4320_ = lean_ctor_get(v_b_4316_, 0);
v_depIdxs_4321_ = lean_ctor_get(v_b_4316_, 1);
v_isSharedCheck_4422_ = !lean_is_exclusive(v_b_4316_);
if (v_isSharedCheck_4422_ == 0)
{
v___x_4323_ = v_b_4316_;
v_isShared_4324_ = v_isSharedCheck_4422_;
goto v_resetjp_4322_;
}
else
{
lean_inc(v_depIdxs_4321_);
lean_inc(v_ws_4320_);
lean_dec(v_b_4316_);
v___x_4323_ = lean_box(0);
v_isShared_4324_ = v_isSharedCheck_4422_;
goto v_resetjp_4322_;
}
v_resetjp_4322_:
{
lean_object* v_lakeEnv_4325_; lean_object* v_packages_4326_; size_t v___x_4327_; size_t v___x_4328_; lean_object* v___x_4329_; lean_object* v___f_4330_; lean_object* v___x_4331_; lean_object* v___x_4332_; 
v_lakeEnv_4325_ = lean_ctor_get(v_ws_4320_, 0);
v_packages_4326_ = lean_ctor_get(v_ws_4320_, 4);
v___x_4327_ = ((size_t)1ULL);
v___x_4328_ = lean_usize_sub(v_i_4314_, v___x_4327_);
v___x_4329_ = lean_array_uget_borrowed(v_as_4313_, v___x_4328_);
lean_inc(v___x_4329_);
v___f_4330_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4330_, 0, v___x_4329_);
v___x_4331_ = lean_unsigned_to_nat(0u);
v___x_4332_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_4330_, v_packages_4326_, v___x_4331_);
if (lean_obj_tag(v___x_4332_) == 1)
{
lean_object* v_val_4333_; lean_object* v___x_4334_; lean_object* v___x_4336_; 
v_val_4333_ = lean_ctor_get(v___x_4332_, 0);
lean_inc(v_val_4333_);
lean_dec_ref_known(v___x_4332_, 1);
v___x_4334_ = lean_array_push(v_depIdxs_4321_, v_val_4333_);
if (v_isShared_4324_ == 0)
{
lean_ctor_set(v___x_4323_, 1, v___x_4334_);
v___x_4336_ = v___x_4323_;
goto v_reusejp_4335_;
}
else
{
lean_object* v_reuseFailAlloc_4339_; 
v_reuseFailAlloc_4339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4339_, 0, v_ws_4320_);
lean_ctor_set(v_reuseFailAlloc_4339_, 1, v___x_4334_);
v___x_4336_ = v_reuseFailAlloc_4339_;
goto v_reusejp_4335_;
}
v_reusejp_4335_:
{
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_4308_, v___y_4309_, v___y_4310_, v_leanOpts_4311_, v_reconfigure_4312_, v_as_4313_, v___x_4328_, v_stop_4315_, v___x_4336_, v___y_4317_);
}
}
else
{
lean_object* v_wsIdx_4340_; lean_object* v_baseName_4341_; lean_object* v_name_4342_; lean_object* v_opts_4343_; uint8_t v___x_4344_; 
lean_dec(v___x_4332_);
v_wsIdx_4340_ = lean_ctor_get(v_pkg_4308_, 0);
v_baseName_4341_ = lean_ctor_get(v_pkg_4308_, 1);
v_name_4342_ = lean_ctor_get(v___x_4329_, 0);
v_opts_4343_ = lean_ctor_get(v___x_4329_, 4);
v___x_4344_ = lean_name_eq(v_baseName_4341_, v_name_4342_);
if (v___x_4344_ == 0)
{
lean_object* v___x_4345_; 
v___x_4345_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___y_4309_, v_name_4342_);
if (lean_obj_tag(v___x_4345_) == 1)
{
lean_object* v_val_4346_; lean_object* v___x_4347_; lean_object* v_dir_4348_; lean_object* v___y_4349_; uint8_t v___y_4350_; 
v_val_4346_ = lean_ctor_get(v___x_4345_, 0);
lean_inc(v_val_4346_);
lean_dec_ref_known(v___x_4345_, 1);
v___x_4347_ = lean_array_fget_borrowed(v_packages_4326_, v___x_4331_);
v_dir_4348_ = lean_ctor_get(v___x_4347_, 4);
lean_inc_ref(v___y_4310_);
lean_inc_ref(v_dir_4348_);
{
struct lean_results_1 _res = l_Lake_PackageEntry_materialize(v_val_4346_, v_lakeEnv_4325_, v_dir_4348_, v___y_4310_, v___y_4317_);
v___y_4349_ = _res.v0;
v___y_4350_ = _res.v1;
}
if (v___y_4350_ == 0)
{
lean_object* v___x_4351_; lean_object* v_wsIdx_4352_; lean_object* v___x_4353_; 
v___x_4351_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_4352_ = lean_array_get_size(v_packages_4326_);
lean_inc_ref(v_leanOpts_4311_);
lean_inc(v_opts_4343_);
v___x_4353_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_4320_, v___y_4349_, v_opts_4343_, v_leanOpts_4311_, v_reconfigure_4312_, v___x_4351_);
if (lean_ptr_tag(v___x_4353_) == 0)
{
lean_object* v_a_4354_; lean_object* v_a_4355_; lean_object* v___x_4356_; lean_object* v___x_4358_; 
v_a_4354_ = lean_ctor_get(v___x_4353_, 0);
lean_inc(v_a_4354_);
v_a_4355_ = lean_ctor_get(v___x_4353_, 1);
lean_inc(v_a_4355_);
lean_dec_ref_known(v___x_4353_, 2);
v___x_4356_ = lean_array_push(v_depIdxs_4321_, v_wsIdx_4352_);
if (v_isShared_4324_ == 0)
{
lean_ctor_set(v___x_4323_, 1, v___x_4356_);
lean_ctor_set(v___x_4323_, 0, v_a_4354_);
v___x_4358_ = v___x_4323_;
goto v_reusejp_4357_;
}
else
{
lean_object* v_reuseFailAlloc_4371_; 
v_reuseFailAlloc_4371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4371_, 0, v_a_4354_);
lean_ctor_set(v_reuseFailAlloc_4371_, 1, v___x_4356_);
v___x_4358_ = v_reuseFailAlloc_4371_;
goto v_reusejp_4357_;
}
v_reusejp_4357_:
{
lean_object* v___x_4359_; uint8_t v___x_4360_; 
v___x_4359_ = lean_array_get_size(v_a_4355_);
v___x_4360_ = lean_nat_dec_lt(v___x_4331_, v___x_4359_);
if (v___x_4360_ == 0)
{
lean_dec(v_a_4355_);
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_4308_, v___y_4309_, v___y_4310_, v_leanOpts_4311_, v_reconfigure_4312_, v_as_4313_, v___x_4328_, v_stop_4315_, v___x_4358_, v___y_4317_);
}
else
{
lean_object* v___x_4363_; size_t v___x_4364_; size_t v___x_4365_; lean_object* v___y_4366_; uint8_t v___y_4367_; 
v___x_4363_ = lean_box(0);
v___x_4364_ = ((size_t)0ULL);
v___x_4365_ = lean_usize_of_nat(v___x_4359_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4355_, v___x_4364_, v___x_4365_, v___x_4363_, v___y_4317_);
v___y_4366_ = _res.v0;
v___y_4367_ = _res.v1;
}
lean_dec(v_a_4355_);
if (v___y_4367_ == 0)
{
lean_dec(v___y_4366_);
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_4308_, v___y_4309_, v___y_4310_, v_leanOpts_4311_, v_reconfigure_4312_, v_as_4313_, v___x_4328_, v_stop_4315_, v___x_4358_, v___y_4317_);
}
else
{
uint8_t v_tag_4370_; 
lean_dec_ref(v___x_4358_);
lean_dec_ref(v_leanOpts_4311_);
lean_dec_ref(v___y_4310_);
lean_dec_ref(v_pkg_4308_);
v_tag_4370_ = 1;
struct lean_results_1 _res = {v___y_4366_, v_tag_4370_};
return _res;
}
}
}
}
else
{
lean_object* v_a_4372_; lean_object* v___x_4373_; uint8_t v___x_4374_; 
lean_del_object(v___x_4323_);
lean_dec_ref(v_depIdxs_4321_);
lean_dec_ref(v_leanOpts_4311_);
lean_dec_ref(v___y_4310_);
lean_dec_ref(v_pkg_4308_);
v_a_4372_ = lean_ctor_get(v___x_4353_, 1);
lean_inc(v_a_4372_);
lean_dec_ref_known(v___x_4353_, 2);
v___x_4373_ = lean_array_get_size(v_a_4372_);
v___x_4374_ = lean_nat_dec_lt(v___x_4331_, v___x_4373_);
if (v___x_4374_ == 0)
{
lean_object* v___x_4375_; uint8_t v_tag_4376_; 
lean_dec(v_a_4372_);
v___x_4375_ = lean_box(0);
v_tag_4376_ = 1;
struct lean_results_1 _res = {v___x_4375_, v_tag_4376_};
return _res;
}
else
{
lean_object* v___x_4377_; size_t v___x_4378_; size_t v___x_4379_; lean_object* v___y_4380_; uint8_t v___y_4381_; 
v___x_4377_ = lean_box(0);
v___x_4378_ = ((size_t)0ULL);
v___x_4379_ = lean_usize_of_nat(v___x_4373_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4372_, v___x_4378_, v___x_4379_, v___x_4377_, v___y_4317_);
v___y_4380_ = _res.v0;
v___y_4381_ = _res.v1;
}
lean_dec(v_a_4372_);
if (v___y_4381_ == 0)
{
uint8_t v_tag_4382_; 
lean_dec(v___y_4380_);
v_tag_4382_ = 1;
struct lean_results_1 _res = {v___x_4377_, v_tag_4382_};
return _res;
}
else
{
uint8_t v_tag_4383_; 
v_tag_4383_ = 1;
struct lean_results_1 _res = {v___y_4380_, v_tag_4383_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4384_; 
lean_del_object(v___x_4323_);
lean_dec_ref(v_depIdxs_4321_);
lean_dec_ref(v_ws_4320_);
lean_dec_ref(v_leanOpts_4311_);
lean_dec_ref(v___y_4310_);
lean_dec_ref(v_pkg_4308_);
v_tag_4384_ = 1;
struct lean_results_1 _res = {v___y_4349_, v_tag_4384_};
return _res;
}
}
else
{
uint8_t v___x_4385_; 
lean_inc(v_baseName_4341_);
lean_inc(v_wsIdx_4340_);
lean_dec(v___x_4345_);
lean_del_object(v___x_4323_);
lean_dec_ref(v_depIdxs_4321_);
lean_dec_ref(v_ws_4320_);
lean_dec_ref(v_leanOpts_4311_);
lean_dec_ref(v___y_4310_);
lean_dec_ref(v_pkg_4308_);
v___x_4385_ = lean_nat_dec_eq(v_wsIdx_4340_, v___x_4331_);
lean_dec(v_wsIdx_4340_);
if (v___x_4385_ == 0)
{
lean_object* v___x_4386_; uint8_t v___x_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; lean_object* v___x_4390_; lean_object* v___x_4391_; lean_object* v___x_4392_; lean_object* v___x_4393_; lean_object* v___x_4394_; lean_object* v___x_4395_; uint8_t v___x_4396_; lean_object* v___x_4397_; lean_object* v___x_4398_; lean_object* v___x_4399_; uint8_t v_tag_4400_; 
v___x_4386_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
v___x_4387_ = 1;
lean_inc(v_name_4342_);
v___x_4388_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4342_, v___x_4387_);
v___x_4389_ = lean_string_append(v___x_4386_, v___x_4388_);
lean_dec_ref(v___x_4388_);
v___x_4390_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__1));
v___x_4391_ = lean_string_append(v___x_4389_, v___x_4390_);
v___x_4392_ = l_Lean_Name_toString(v_baseName_4341_, v___x_4385_);
v___x_4393_ = lean_string_append(v___x_4391_, v___x_4392_);
lean_dec_ref(v___x_4392_);
v___x_4394_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__2));
v___x_4395_ = lean_string_append(v___x_4393_, v___x_4394_);
v___x_4396_ = 3;
v___x_4397_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4397_, 0, v___x_4395_);
lean_ctor_set_uint8(v___x_4397_, sizeof(void*)*1, v___x_4396_);
lean_inc_ref(v___y_4317_);
v___x_4398_ = lean_apply_2(v___y_4317_, v___x_4397_, lean_box(0));
v___x_4399_ = lean_box(0);
v_tag_4400_ = 1;
struct lean_results_1 _res = {v___x_4399_, v_tag_4400_};
return _res;
}
else
{
lean_object* v___x_4401_; lean_object* v___x_4402_; lean_object* v___x_4403_; lean_object* v___x_4404_; lean_object* v___x_4405_; lean_object* v___x_4406_; lean_object* v___x_4407_; lean_object* v___x_4408_; uint8_t v___x_4409_; lean_object* v___x_4410_; lean_object* v___x_4411_; lean_object* v___x_4412_; uint8_t v_tag_4413_; 
lean_dec(v_baseName_4341_);
v___x_4401_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
lean_inc(v_name_4342_);
v___x_4402_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4342_, v___x_4385_);
v___x_4403_ = lean_string_append(v___x_4401_, v___x_4402_);
v___x_4404_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__3));
v___x_4405_ = lean_string_append(v___x_4403_, v___x_4404_);
v___x_4406_ = lean_string_append(v___x_4405_, v___x_4402_);
lean_dec_ref(v___x_4402_);
v___x_4407_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__4));
v___x_4408_ = lean_string_append(v___x_4406_, v___x_4407_);
v___x_4409_ = 3;
v___x_4410_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4410_, 0, v___x_4408_);
lean_ctor_set_uint8(v___x_4410_, sizeof(void*)*1, v___x_4409_);
lean_inc_ref(v___y_4317_);
v___x_4411_ = lean_apply_2(v___y_4317_, v___x_4410_, lean_box(0));
v___x_4412_ = lean_box(0);
v_tag_4413_ = 1;
struct lean_results_1 _res = {v___x_4412_, v_tag_4413_};
return _res;
}
}
}
else
{
lean_object* v___x_4414_; lean_object* v___x_4415_; lean_object* v___x_4416_; uint8_t v___x_4417_; lean_object* v___x_4418_; lean_object* v___x_4419_; lean_object* v___x_4420_; uint8_t v_tag_4421_; 
lean_inc(v_baseName_4341_);
lean_del_object(v___x_4323_);
lean_dec_ref(v_depIdxs_4321_);
lean_dec_ref(v_ws_4320_);
lean_dec_ref(v_leanOpts_4311_);
lean_dec_ref(v___y_4310_);
lean_dec_ref(v_pkg_4308_);
v___x_4414_ = l_Lean_Name_toString(v_baseName_4341_, v___x_4319_);
v___x_4415_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_4416_ = lean_string_append(v___x_4414_, v___x_4415_);
v___x_4417_ = 3;
v___x_4418_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4418_, 0, v___x_4416_);
lean_ctor_set_uint8(v___x_4418_, sizeof(void*)*1, v___x_4417_);
lean_inc_ref(v___y_4317_);
v___x_4419_ = lean_apply_2(v___y_4317_, v___x_4418_, lean_box(0));
v___x_4420_ = lean_box(0);
v_tag_4421_ = 1;
struct lean_results_1 _res = {v___x_4420_, v_tag_4421_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4423_; 
lean_dec_ref(v_leanOpts_4311_);
lean_dec_ref(v___y_4310_);
lean_dec_ref(v_pkg_4308_);
v_tag_4423_ = 0;
struct lean_results_1 _res = {v_b_4316_, v_tag_4423_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0___boxed(lean_object* v_start_4424_, lean_object* v_pkg_4425_, lean_object* v___y_4426_, lean_object* v___y_4427_, lean_object* v_leanOpts_4428_, lean_object* v_reconfigure_4429_, lean_object* v_as_4430_, lean_object* v_i_4431_, lean_object* v_stop_4432_, lean_object* v_b_4433_, lean_object* v___y_4434_, lean_object* v___y_4435_){
_start:
{
uint8_t v_reconfigure_boxed_4436_; size_t v_i_boxed_4437_; size_t v_stop_boxed_4438_; lean_object* v_res_4439_; 
v_reconfigure_boxed_4436_ = lean_unbox(v_reconfigure_4429_);
v_i_boxed_4437_ = lean_unbox_usize(v_i_4431_);
lean_dec(v_i_4431_);
v_stop_boxed_4438_ = lean_unbox_usize(v_stop_4432_);
lean_dec(v_stop_4432_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_start_4424_, v_pkg_4425_, v___y_4426_, v___y_4427_, v_leanOpts_4428_, v_reconfigure_boxed_4436_, v_as_4430_, v_i_boxed_4437_, v_stop_boxed_4438_, v_b_4433_, v___y_4434_);
v_res_4439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4439_, 0, _res.v0);
}
lean_dec_ref(v___y_4434_);
lean_dec_ref(v_as_4430_);
lean_dec(v___y_4426_);
lean_dec(v_start_4424_);
return v_res_4439_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(lean_object* v___y_4440_, lean_object* v___y_4441_, lean_object* v_leanOpts_4442_, uint8_t v_reconfigure_4443_, lean_object* v_ws_4444_, lean_object* v_i_4445_, lean_object* v_next_4446_, lean_object* v___y_4447_){
_start:
{
lean_object* v_packages_4449_; lean_object* v_pkg_4450_; lean_object* v_ws_4452_; lean_object* v_depIdxs_4453_; lean_object* v___y_4454_; lean_object* v_____x_4465_; lean_object* v___y_4466_; lean_object* v_depConfigs_4469_; lean_object* v_start_4470_; lean_object* v___x_4471_; lean_object* v___x_4472_; lean_object* v_s_4473_; lean_object* v___x_4474_; uint8_t v___x_4475_; 
v_packages_4449_ = lean_ctor_get(v_ws_4444_, 4);
v_pkg_4450_ = lean_array_fget(v_packages_4449_, v_i_4445_);
lean_dec(v_i_4445_);
v_depConfigs_4469_ = lean_ctor_get(v_pkg_4450_, 12);
v_start_4470_ = lean_array_get_size(v_packages_4449_);
v___x_4471_ = lean_array_get_size(v_depConfigs_4469_);
v___x_4472_ = lean_mk_empty_array_with_capacity(v___x_4471_);
lean_inc_ref(v___x_4472_);
lean_inc_ref(v_ws_4444_);
v_s_4473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_4473_, 0, v_ws_4444_);
lean_ctor_set(v_s_4473_, 1, v___x_4472_);
v___x_4474_ = lean_unsigned_to_nat(0u);
v___x_4475_ = lean_nat_dec_le(v___x_4471_, v___x_4471_);
if (v___x_4475_ == 0)
{
uint8_t v___x_4476_; 
v___x_4476_ = lean_nat_dec_lt(v___x_4474_, v___x_4471_);
if (v___x_4476_ == 0)
{
lean_object* v_ws_4477_; lean_object* v_packages_4478_; lean_object* v___x_4479_; uint8_t v___x_4480_; 
lean_dec_ref_known(v_s_4473_, 2);
v_ws_4477_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_4444_, v_pkg_4450_, v___x_4472_);
v_packages_4478_ = lean_ctor_get(v_ws_4477_, 4);
v___x_4479_ = lean_array_get_size(v_packages_4478_);
v___x_4480_ = lean_nat_dec_lt(v_next_4446_, v___x_4479_);
if (v___x_4480_ == 0)
{
uint8_t v_tag_4481_; 
lean_dec(v_next_4446_);
lean_dec_ref(v_leanOpts_4442_);
lean_dec_ref(v___y_4441_);
v_tag_4481_ = 0;
struct lean_results_1 _res = {v_ws_4477_, v_tag_4481_};
return _res;
}
else
{
lean_object* v___x_4482_; lean_object* v___x_4483_; 
v___x_4482_ = lean_unsigned_to_nat(1u);
v___x_4483_ = lean_nat_add(v_next_4446_, v___x_4482_);
v_ws_4444_ = v_ws_4477_;
v_i_4445_ = v_next_4446_;
v_next_4446_ = v___x_4483_;
goto _start;
}
}
else
{
size_t v___x_4486_; size_t v___x_4487_; lean_object* v___y_4488_; uint8_t v___y_4489_; 
lean_dec_ref(v___x_4472_);
lean_dec_ref(v_ws_4444_);
v___x_4486_ = lean_usize_of_nat(v___x_4471_);
v___x_4487_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_4442_);
lean_inc_ref(v___y_4441_);
lean_inc(v_pkg_4450_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_start_4470_, v_pkg_4450_, v___y_4440_, v___y_4441_, v_leanOpts_4442_, v_reconfigure_4443_, v_depConfigs_4469_, v___x_4486_, v___x_4487_, v_s_4473_, v___y_4447_);
v___y_4488_ = _res.v0;
v___y_4489_ = _res.v1;
}
if (v___y_4489_ == 0)
{
v_____x_4465_ = v___y_4488_;
v___y_4466_ = v___y_4447_;
goto v___jp_4464_;
}
else
{
uint8_t v_tag_4490_; 
lean_dec(v_pkg_4450_);
lean_dec(v_next_4446_);
lean_dec_ref(v_leanOpts_4442_);
lean_dec_ref(v___y_4441_);
v_tag_4490_ = 1;
struct lean_results_1 _res = {v___y_4488_, v_tag_4490_};
return _res;
}
}
}
else
{
uint8_t v___x_4491_; 
v___x_4491_ = lean_nat_dec_lt(v___x_4474_, v___x_4471_);
if (v___x_4491_ == 0)
{
lean_dec_ref_known(v_s_4473_, 2);
v_ws_4452_ = v_ws_4444_;
v_depIdxs_4453_ = v___x_4472_;
v___y_4454_ = v___y_4447_;
goto v___jp_4451_;
}
else
{
size_t v___x_4492_; size_t v___x_4493_; lean_object* v___y_4494_; uint8_t v___y_4495_; 
lean_dec_ref(v___x_4472_);
lean_dec_ref(v_ws_4444_);
v___x_4492_ = lean_usize_of_nat(v___x_4471_);
v___x_4493_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_4442_);
lean_inc_ref(v___y_4441_);
lean_inc(v_pkg_4450_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_start_4470_, v_pkg_4450_, v___y_4440_, v___y_4441_, v_leanOpts_4442_, v_reconfigure_4443_, v_depConfigs_4469_, v___x_4492_, v___x_4493_, v_s_4473_, v___y_4447_);
v___y_4494_ = _res.v0;
v___y_4495_ = _res.v1;
}
if (v___y_4495_ == 0)
{
v_____x_4465_ = v___y_4494_;
v___y_4466_ = v___y_4447_;
goto v___jp_4464_;
}
else
{
uint8_t v_tag_4496_; 
lean_dec(v_pkg_4450_);
lean_dec(v_next_4446_);
lean_dec_ref(v_leanOpts_4442_);
lean_dec_ref(v___y_4441_);
v_tag_4496_ = 1;
struct lean_results_1 _res = {v___y_4494_, v_tag_4496_};
return _res;
}
}
}
v___jp_4451_:
{
lean_object* v_ws_4455_; lean_object* v_packages_4456_; lean_object* v___x_4457_; uint8_t v___x_4458_; 
v_ws_4455_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_4452_, v_pkg_4450_, v_depIdxs_4453_);
v_packages_4456_ = lean_ctor_get(v_ws_4455_, 4);
v___x_4457_ = lean_array_get_size(v_packages_4456_);
v___x_4458_ = lean_nat_dec_lt(v_next_4446_, v___x_4457_);
if (v___x_4458_ == 0)
{
uint8_t v_tag_4459_; 
lean_dec(v_next_4446_);
lean_dec_ref(v_leanOpts_4442_);
lean_dec_ref(v___y_4441_);
v_tag_4459_ = 0;
struct lean_results_1 _res = {v_ws_4455_, v_tag_4459_};
return _res;
}
else
{
lean_object* v___x_4460_; lean_object* v___x_4461_; 
v___x_4460_ = lean_unsigned_to_nat(1u);
v___x_4461_ = lean_nat_add(v_next_4446_, v___x_4460_);
v_ws_4444_ = v_ws_4455_;
v_i_4445_ = v_next_4446_;
v_next_4446_ = v___x_4461_;
v___y_4447_ = v___y_4454_;
goto _start;
}
}
v___jp_4464_:
{
lean_object* v_ws_4467_; lean_object* v_depIdxs_4468_; 
v_ws_4467_ = lean_ctor_get(v_____x_4465_, 0);
lean_inc_ref(v_ws_4467_);
v_depIdxs_4468_ = lean_ctor_get(v_____x_4465_, 1);
lean_inc_ref(v_depIdxs_4468_);
lean_dec_ref(v_____x_4465_);
v_ws_4452_ = v_ws_4467_;
v_depIdxs_4453_ = v_depIdxs_4468_;
v___y_4454_ = v___y_4466_;
goto v___jp_4451_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg___boxed(lean_object* v___y_4497_, lean_object* v___y_4498_, lean_object* v_leanOpts_4499_, lean_object* v_reconfigure_4500_, lean_object* v_ws_4501_, lean_object* v_i_4502_, lean_object* v_next_4503_, lean_object* v___y_4504_, lean_object* v___y_4505_){
_start:
{
uint8_t v_reconfigure_boxed_4506_; lean_object* v_res_4507_; 
v_reconfigure_boxed_4506_ = lean_unbox(v_reconfigure_4500_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_4497_, v___y_4498_, v_leanOpts_4499_, v_reconfigure_boxed_4506_, v_ws_4501_, v_i_4502_, v_next_4503_, v___y_4504_);
v_res_4507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4507_, 0, _res.v0);
}
lean_dec_ref(v___y_4504_);
lean_dec(v___y_4497_);
return v_res_4507_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(lean_object* v_as_4508_, size_t v_i_4509_, size_t v_stop_4510_, lean_object* v_b_4511_){
_start:
{
uint8_t v___x_4512_; 
v___x_4512_ = lean_usize_dec_eq(v_i_4509_, v_stop_4510_);
if (v___x_4512_ == 0)
{
lean_object* v___x_4513_; lean_object* v_name_4514_; lean_object* v___x_4515_; size_t v___x_4516_; size_t v___x_4517_; 
v___x_4513_ = lean_array_uget_borrowed(v_as_4508_, v_i_4509_);
v_name_4514_ = lean_ctor_get(v___x_4513_, 0);
lean_inc(v___x_4513_);
lean_inc(v_name_4514_);
v___x_4515_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_4514_, v___x_4513_, v_b_4511_);
v___x_4516_ = ((size_t)1ULL);
v___x_4517_ = lean_usize_add(v_i_4509_, v___x_4516_);
v_i_4509_ = v___x_4517_;
v_b_4511_ = v___x_4515_;
goto _start;
}
else
{
return v_b_4511_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2___boxed(lean_object* v_as_4519_, lean_object* v_i_4520_, lean_object* v_stop_4521_, lean_object* v_b_4522_){
_start:
{
size_t v_i_boxed_4523_; size_t v_stop_boxed_4524_; lean_object* v_res_4525_; 
v_i_boxed_4523_ = lean_unbox_usize(v_i_4520_);
lean_dec(v_i_4520_);
v_stop_boxed_4524_ = lean_unbox_usize(v_stop_4521_);
lean_dec(v_stop_4521_);
v_res_4525_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(v_as_4519_, v_i_boxed_4523_, v_stop_boxed_4524_, v_b_4522_);
lean_dec_ref(v_as_4519_);
return v_res_4525_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(lean_object* v_as_4526_, size_t v_i_4527_, size_t v_stop_4528_, lean_object* v_b_4529_){
_start:
{
uint8_t v___x_4530_; 
v___x_4530_ = lean_usize_dec_eq(v_i_4527_, v_stop_4528_);
if (v___x_4530_ == 0)
{
lean_object* v___x_4531_; lean_object* v_name_4532_; lean_object* v___x_4533_; size_t v___x_4534_; size_t v___x_4535_; lean_object* v___x_4536_; 
v___x_4531_ = lean_array_uget_borrowed(v_as_4526_, v_i_4527_);
v_name_4532_ = lean_ctor_get(v___x_4531_, 0);
lean_inc(v___x_4531_);
lean_inc(v_name_4532_);
v___x_4533_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_4532_, v___x_4531_, v_b_4529_);
v___x_4534_ = ((size_t)1ULL);
v___x_4535_ = lean_usize_add(v_i_4527_, v___x_4534_);
v___x_4536_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(v_as_4526_, v___x_4535_, v_stop_4528_, v___x_4533_);
return v___x_4536_;
}
else
{
return v_b_4529_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1___boxed(lean_object* v_as_4537_, lean_object* v_i_4538_, lean_object* v_stop_4539_, lean_object* v_b_4540_){
_start:
{
size_t v_i_boxed_4541_; size_t v_stop_boxed_4542_; lean_object* v_res_4543_; 
v_i_boxed_4541_ = lean_unbox_usize(v_i_4538_);
lean_dec(v_i_4538_);
v_stop_boxed_4542_ = lean_unbox_usize(v_stop_4539_);
lean_dec(v_stop_4539_);
v_res_4543_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_as_4537_, v_i_boxed_4541_, v_stop_boxed_4542_, v_b_4540_);
lean_dec_ref(v_as_4537_);
return v_res_4543_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Workspace_materializeDeps(lean_object* v_ws_4553_, lean_object* v_manifest_4554_, lean_object* v_leanOpts_4555_, uint8_t v_reconfigure_4556_, lean_object* v_overrides_4557_, lean_object* v_a_4558_){
_start:
{
lean_object* v___y_4561_; lean_object* v___y_4562_; lean_object* v___y_4563_; lean_object* v___y_4564_; lean_object* v___y_4565_; lean_object* v___y_4572_; lean_object* v___y_4573_; lean_object* v___y_4574_; lean_object* v___y_4575_; lean_object* v___y_4576_; lean_object* v___y_4577_; lean_object* v___y_4578_; lean_object* v___y_4586_; lean_object* v___y_4587_; lean_object* v___y_4588_; lean_object* v___y_4589_; lean_object* v___y_4590_; lean_object* v___y_4591_; lean_object* v___y_4592_; lean_object* v___y_4599_; lean_object* v___y_4600_; lean_object* v___y_4601_; lean_object* v___y_4602_; lean_object* v_packagesDir_x3f_4628_; lean_object* v_packages_4629_; lean_object* v___y_4631_; lean_object* v___y_4632_; lean_object* v___y_4641_; lean_object* v___x_4649_; lean_object* v___x_4650_; uint8_t v___x_4651_; 
v_packagesDir_x3f_4628_ = lean_ctor_get(v_manifest_4554_, 2);
lean_inc(v_packagesDir_x3f_4628_);
v_packages_4629_ = lean_ctor_get(v_manifest_4554_, 3);
lean_inc_ref(v_packages_4629_);
lean_dec_ref(v_manifest_4554_);
v___x_4649_ = lean_array_get_size(v_packages_4629_);
v___x_4650_ = lean_unsigned_to_nat(0u);
v___x_4651_ = lean_nat_dec_eq(v___x_4649_, v___x_4650_);
if (v___x_4651_ == 0)
{
lean_object* v_packages_4652_; lean_object* v___x_4653_; lean_object* v_config_4654_; lean_object* v_toWorkspaceConfig_4655_; lean_object* v___x_4656_; lean_object* v___x_4657_; lean_object* v___x_4658_; uint8_t v___x_4659_; 
v_packages_4652_ = lean_ctor_get(v_ws_4553_, 4);
v___x_4653_ = lean_array_fget_borrowed(v_packages_4652_, v___x_4650_);
v_config_4654_ = lean_ctor_get(v___x_4653_, 6);
v_toWorkspaceConfig_4655_ = lean_ctor_get(v_config_4654_, 0);
lean_inc_ref(v_toWorkspaceConfig_4655_);
v___x_4656_ = l_System_FilePath_normalize(v_toWorkspaceConfig_4655_);
v___x_4657_ = l_Lake_mkRelPathString(v___x_4656_);
v___x_4658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4658_, 0, v___x_4657_);
v___x_4659_ = l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(v_packagesDir_x3f_4628_, v___x_4658_);
lean_dec_ref_known(v___x_4658_, 1);
if (v___x_4659_ == 0)
{
lean_object* v___x_4660_; lean_object* v___x_4661_; 
v___x_4660_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__4));
lean_inc_ref(v_a_4558_);
v___x_4661_ = lean_apply_2(v_a_4558_, v___x_4660_, lean_box(0));
v___y_4641_ = v_a_4558_;
goto v___jp_4640_;
}
else
{
v___y_4641_ = v_a_4558_;
goto v___jp_4640_;
}
}
else
{
v___y_4641_ = v_a_4558_;
goto v___jp_4640_;
}
v___jp_4560_:
{
lean_object* v___x_4566_; lean_object* v___y_4567_; uint8_t v___y_4568_; 
v___x_4566_ = lean_array_get_size(v___y_4562_);
lean_dec_ref(v___y_4562_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_4565_, v___y_4561_, v_leanOpts_4555_, v_reconfigure_4556_, v_ws_4553_, v___y_4563_, v___x_4566_, v___y_4564_);
v___y_4567_ = _res.v0;
v___y_4568_ = _res.v1;
}
lean_dec(v___y_4565_);
if (v___y_4568_ == 0)
{
lean_object* v___x_4569_; uint8_t v_tag_4570_; 
v___x_4569_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v___y_4567_);
v_tag_4570_ = 0;
struct lean_results_1 _res = {v___x_4569_, v_tag_4570_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_4567_, v___y_4568_};
return _res;
}
}
v___jp_4571_:
{
if (!lean_is_scalar(v___y_4578_))
{
lean_dec_ref(v___y_4577_);
v___y_4561_ = v___y_4573_;
v___y_4562_ = v___y_4574_;
v___y_4563_ = v___y_4575_;
v___y_4564_ = v___y_4576_;
v___y_4565_ = v___y_4578_;
goto v___jp_4560_;
}
else
{
lean_object* v___x_4579_; uint8_t v___x_4580_; 
v___x_4579_ = lean_array_get_size(v___y_4577_);
lean_dec_ref(v___y_4577_);
v___x_4580_ = lean_nat_dec_eq(v___x_4579_, v___y_4572_);
if (v___x_4580_ == 0)
{
lean_object* v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4583_; uint8_t v_tag_4584_; 
lean_dec(v___y_4575_);
lean_dec_ref(v___y_4574_);
lean_dec_ref(v___y_4573_);
lean_dec_ref(v_leanOpts_4555_);
lean_dec_ref(v_ws_4553_);
v___x_4581_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__1));
lean_inc_ref(v___y_4576_);
v___x_4582_ = lean_apply_2(v___y_4576_, v___x_4581_, lean_box(0));
v___x_4583_ = lean_box(0);
v_tag_4584_ = 1;
struct lean_results_1 _res = {v___x_4583_, v_tag_4584_};
return _res;
}
else
{
v___y_4561_ = v___y_4573_;
v___y_4562_ = v___y_4574_;
v___y_4563_ = v___y_4575_;
v___y_4564_ = v___y_4576_;
v___y_4565_ = v___y_4578_;
goto v___jp_4560_;
}
}
}
v___jp_4585_:
{
lean_object* v___x_4593_; uint8_t v___x_4594_; 
v___x_4593_ = lean_array_get_size(v_overrides_4557_);
v___x_4594_ = lean_nat_dec_lt(v___y_4586_, v___x_4593_);
if (v___x_4594_ == 0)
{
v___y_4572_ = v___y_4586_;
v___y_4573_ = v___y_4587_;
v___y_4574_ = v___y_4588_;
v___y_4575_ = v___y_4589_;
v___y_4576_ = v___y_4590_;
v___y_4577_ = v___y_4591_;
v___y_4578_ = v___y_4592_;
goto v___jp_4571_;
}
else
{
size_t v___x_4595_; size_t v___x_4596_; lean_object* v___x_4597_; 
v___x_4595_ = ((size_t)0ULL);
v___x_4596_ = lean_usize_of_nat(v___x_4593_);
v___x_4597_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_overrides_4557_, v___x_4595_, v___x_4596_, v___y_4592_);
v___y_4572_ = v___y_4586_;
v___y_4573_ = v___y_4587_;
v___y_4574_ = v___y_4588_;
v___y_4575_ = v___y_4589_;
v___y_4576_ = v___y_4590_;
v___y_4577_ = v___y_4591_;
v___y_4578_ = v___x_4597_;
goto v___jp_4571_;
}
}
v___jp_4598_:
{
lean_object* v_packages_4603_; lean_object* v___x_4604_; lean_object* v_wsIdx_4605_; lean_object* v_dir_4606_; lean_object* v_depConfigs_4607_; lean_object* v___y_4608_; uint8_t v___y_4609_; 
v_packages_4603_ = lean_ctor_get(v_ws_4553_, 4);
v___x_4604_ = lean_array_fget_borrowed(v_packages_4603_, v___y_4599_);
v_wsIdx_4605_ = lean_ctor_get(v___x_4604_, 0);
v_dir_4606_ = lean_ctor_get(v___x_4604_, 4);
v_depConfigs_4607_ = lean_ctor_get(v___x_4604_, 12);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_validateManifest(v___y_4602_, v_depConfigs_4607_, v___y_4601_);
v___y_4608_ = _res.v0;
v___y_4609_ = _res.v1;
}
if (v___y_4609_ == 0)
{
lean_object* v___x_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; lean_object* v___x_4613_; lean_object* v___y_4614_; uint8_t v___y_4615_; 
lean_dec(v___y_4608_);
v___x_4610_ = l_Lake_defaultLakeDir;
lean_inc_ref(v_dir_4606_);
v___x_4611_ = l_Lake_joinRelative(v_dir_4606_, v___x_4610_);
v___x_4612_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__2));
v___x_4613_ = l_Lake_joinRelative(v___x_4611_, v___x_4612_);
{
struct lean_results_1 _res = l_Lake_Manifest_tryLoadEntries(v___x_4613_);
v___y_4614_ = _res.v0;
v___y_4615_ = _res.v1;
}
if (v___y_4615_ == 0)
{
lean_object* v___x_4616_; uint8_t v___x_4617_; 
v___x_4616_ = lean_array_get_size(v___y_4614_);
v___x_4617_ = lean_nat_dec_lt(v___y_4599_, v___x_4616_);
if (v___x_4617_ == 0)
{
lean_dec(v___y_4614_);
lean_inc_ref(v_depConfigs_4607_);
lean_inc(v_wsIdx_4605_);
lean_inc_ref(v_packages_4603_);
v___y_4586_ = v___y_4599_;
v___y_4587_ = v___y_4600_;
v___y_4588_ = v_packages_4603_;
v___y_4589_ = v_wsIdx_4605_;
v___y_4590_ = v___y_4601_;
v___y_4591_ = v_depConfigs_4607_;
v___y_4592_ = v___y_4602_;
goto v___jp_4585_;
}
else
{
size_t v___x_4618_; size_t v___x_4619_; lean_object* v___x_4620_; 
v___x_4618_ = ((size_t)0ULL);
v___x_4619_ = lean_usize_of_nat(v___x_4616_);
v___x_4620_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v___y_4614_, v___x_4618_, v___x_4619_, v___y_4602_);
lean_dec(v___y_4614_);
lean_inc_ref(v_depConfigs_4607_);
lean_inc(v_wsIdx_4605_);
lean_inc_ref(v_packages_4603_);
v___y_4586_ = v___y_4599_;
v___y_4587_ = v___y_4600_;
v___y_4588_ = v_packages_4603_;
v___y_4589_ = v_wsIdx_4605_;
v___y_4590_ = v___y_4601_;
v___y_4591_ = v_depConfigs_4607_;
v___y_4592_ = v___x_4620_;
goto v___jp_4585_;
}
}
else
{
lean_object* v___x_4621_; uint8_t v___x_4622_; lean_object* v___x_4623_; lean_object* v___x_4624_; lean_object* v___x_4625_; uint8_t v_tag_4626_; 
lean_dec(v___y_4602_);
lean_dec_ref(v___y_4600_);
lean_dec_ref(v_leanOpts_4555_);
lean_dec_ref(v_ws_4553_);
v___x_4621_ = lean_io_error_to_string(v___y_4614_);
v___x_4622_ = 3;
v___x_4623_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4623_, 0, v___x_4621_);
lean_ctor_set_uint8(v___x_4623_, sizeof(void*)*1, v___x_4622_);
lean_inc_ref(v___y_4601_);
v___x_4624_ = lean_apply_2(v___y_4601_, v___x_4623_, lean_box(0));
v___x_4625_ = lean_box(0);
v_tag_4626_ = 1;
struct lean_results_1 _res = {v___x_4625_, v_tag_4626_};
return _res;
}
}
else
{
uint8_t v_tag_4627_; 
lean_dec(v___y_4602_);
lean_dec_ref(v___y_4600_);
lean_dec_ref(v_leanOpts_4555_);
lean_dec_ref(v_ws_4553_);
v_tag_4627_ = 1;
struct lean_results_1 _res = {v___y_4608_, v_tag_4627_};
return _res;
}
}
v___jp_4630_:
{
lean_object* v_pkgEntries_4633_; lean_object* v___x_4634_; lean_object* v___x_4635_; uint8_t v___x_4636_; 
v_pkgEntries_4633_ = lean_box(1);
v___x_4634_ = lean_unsigned_to_nat(0u);
v___x_4635_ = lean_array_get_size(v_packages_4629_);
v___x_4636_ = lean_nat_dec_lt(v___x_4634_, v___x_4635_);
if (v___x_4636_ == 0)
{
lean_dec_ref(v_packages_4629_);
v___y_4599_ = v___x_4634_;
v___y_4600_ = v___y_4632_;
v___y_4601_ = v___y_4631_;
v___y_4602_ = v_pkgEntries_4633_;
goto v___jp_4598_;
}
else
{
size_t v___x_4637_; size_t v___x_4638_; lean_object* v___x_4639_; 
v___x_4637_ = ((size_t)0ULL);
v___x_4638_ = lean_usize_of_nat(v___x_4635_);
v___x_4639_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_packages_4629_, v___x_4637_, v___x_4638_, v_pkgEntries_4633_);
lean_dec_ref(v_packages_4629_);
v___y_4599_ = v___x_4634_;
v___y_4600_ = v___y_4632_;
v___y_4601_ = v___y_4631_;
v___y_4602_ = v___x_4639_;
goto v___jp_4598_;
}
}
v___jp_4640_:
{
if (!lean_is_scalar(v_packagesDir_x3f_4628_))
{
lean_object* v_val_4648_; 
v_val_4648_ = lean_ctor_get(v_packagesDir_x3f_4628_, 0);
lean_inc(v_val_4648_);
lean_dec_ref_known(v_packagesDir_x3f_4628_, 1);
v___y_4631_ = v___y_4641_;
v___y_4632_ = v_val_4648_;
goto v___jp_4630_;
}
else
{
lean_object* v_packages_4642_; lean_object* v___x_4643_; lean_object* v___x_4644_; lean_object* v_config_4645_; lean_object* v_toWorkspaceConfig_4646_; lean_object* v___x_4647_; 
v_packages_4642_ = lean_ctor_get(v_ws_4553_, 4);
v___x_4643_ = lean_unsigned_to_nat(0u);
v___x_4644_ = lean_array_fget_borrowed(v_packages_4642_, v___x_4643_);
v_config_4645_ = lean_ctor_get(v___x_4644_, 6);
v_toWorkspaceConfig_4646_ = lean_ctor_get(v_config_4645_, 0);
lean_inc_ref(v_toWorkspaceConfig_4646_);
v___x_4647_ = l_System_FilePath_normalize(v_toWorkspaceConfig_4646_);
v___y_4631_ = v___y_4641_;
v___y_4632_ = v___x_4647_;
goto v___jp_4630_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_materializeDeps___boxed(lean_object* v_ws_4662_, lean_object* v_manifest_4663_, lean_object* v_leanOpts_4664_, lean_object* v_reconfigure_4665_, lean_object* v_overrides_4666_, lean_object* v_a_4667_, lean_object* v_a_4668_){
_start:
{
uint8_t v_reconfigure_boxed_4669_; lean_object* v_res_4670_; 
v_reconfigure_boxed_4669_ = lean_unbox(v_reconfigure_4665_);
{
struct lean_results_1 _res = l_Lake_Workspace_materializeDeps(v_ws_4662_, v_manifest_4663_, v_leanOpts_4664_, v_reconfigure_boxed_4669_, v_overrides_4666_, v_a_4667_);
v_res_4670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4670_, 0, _res.v0);
}
lean_dec_ref(v_a_4667_);
lean_dec_ref(v_overrides_4666_);
return v_res_4670_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0(lean_object* v___y_4671_, lean_object* v___y_4672_, lean_object* v_leanOpts_4673_, uint8_t v_reconfigure_4674_, lean_object* v_ws_4675_, lean_object* v_i_4676_, lean_object* v_i__lt_4677_, lean_object* v_next_4678_, lean_object* v_lt__next_4679_, lean_object* v___y_4680_){
_start:
{
return l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_4671_, v___y_4672_, v_leanOpts_4673_, v_reconfigure_4674_, v_ws_4675_, v_i_4676_, v_next_4678_, v___y_4680_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___boxed(lean_object* v___y_4684_, lean_object* v___y_4685_, lean_object* v_leanOpts_4686_, lean_object* v_reconfigure_4687_, lean_object* v_ws_4688_, lean_object* v_i_4689_, lean_object* v_i__lt_4690_, lean_object* v_next_4691_, lean_object* v_lt__next_4692_, lean_object* v___y_4693_, lean_object* v___y_4694_){
_start:
{
uint8_t v_reconfigure_boxed_4695_; lean_object* v_res_4696_; 
v_reconfigure_boxed_4695_ = lean_unbox(v_reconfigure_4687_);
{
struct lean_results_1 _res = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0(v___y_4684_, v___y_4685_, v_leanOpts_4686_, v_reconfigure_boxed_4695_, v_ws_4688_, v_i_4689_, v_i__lt_4690_, v_next_4691_, v_lt__next_4692_, v___y_4693_);
v_res_4696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4696_, 0, _res.v0);
}
lean_dec_ref(v___y_4693_);
lean_dec(v___y_4684_);
return v_res_4696_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2(lean_object* v_start_4697_, lean_object* v_pkg_4698_, lean_object* v___y_4699_, lean_object* v___y_4700_, lean_object* v_leanOpts_4701_, uint8_t v_reconfigure_4702_, lean_object* v_as_4703_, size_t v_i_4704_, size_t v_stop_4705_, lean_object* v_b_4706_, lean_object* v___y_4707_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_4698_, v___y_4699_, v___y_4700_, v_leanOpts_4701_, v_reconfigure_4702_, v_as_4703_, v_i_4704_, v_stop_4705_, v_b_4706_, v___y_4707_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___boxed(lean_object* v_start_4711_, lean_object* v_pkg_4712_, lean_object* v___y_4713_, lean_object* v___y_4714_, lean_object* v_leanOpts_4715_, lean_object* v_reconfigure_4716_, lean_object* v_as_4717_, lean_object* v_i_4718_, lean_object* v_stop_4719_, lean_object* v_b_4720_, lean_object* v___y_4721_, lean_object* v___y_4722_){
_start:
{
uint8_t v_reconfigure_boxed_4723_; size_t v_i_boxed_4724_; size_t v_stop_boxed_4725_; lean_object* v_res_4726_; 
v_reconfigure_boxed_4723_ = lean_unbox(v_reconfigure_4716_);
v_i_boxed_4724_ = lean_unbox_usize(v_i_4718_);
lean_dec(v_i_4718_);
v_stop_boxed_4725_ = lean_unbox_usize(v_stop_4719_);
lean_dec(v_stop_4719_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2(v_start_4711_, v_pkg_4712_, v___y_4713_, v___y_4714_, v_leanOpts_4715_, v_reconfigure_boxed_4723_, v_as_4717_, v_i_boxed_4724_, v_stop_boxed_4725_, v_b_4720_, v___y_4721_);
v_res_4726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4726_, 0, _res.v0);
}
lean_dec_ref(v___y_4721_);
lean_dec_ref(v_as_4717_);
lean_dec(v___y_4713_);
lean_dec(v_start_4711_);
return v_res_4726_;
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
