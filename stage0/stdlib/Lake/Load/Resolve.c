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
lean_object* lean_io_process_child_wait(lean_object*, lean_object*);
uint8_t lean_uint32_to_uint8(uint32_t);
lean_object* lean_io_exit(uint8_t);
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
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__1_splitter___redArg(lean_object* v_x_1066_, lean_object* v_h__1_1067_, lean_object* v_h__2_1068_){
_start:
{
if (lean_obj_tag(v_x_1066_) == 1)
{
lean_object* v_val_1069_; lean_object* v___x_1070_; 
lean_dec(v_h__2_1068_);
v_val_1069_ = lean_ctor_get(v_x_1066_, 0);
lean_inc(v_val_1069_);
lean_dec_ref_known(v_x_1066_, 1);
v___x_1070_ = lean_apply_1(v_h__1_1067_, v_val_1069_);
return v___x_1070_;
}
else
{
lean_object* v___x_1071_; 
lean_dec(v_h__1_1067_);
v___x_1071_ = lean_apply_2(v_h__2_1068_, v_x_1066_, lean_box(0));
return v___x_1071_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__1_splitter(lean_object* v_ws_1072_, lean_object* v_s_1073_, lean_object* v_motive_1074_, lean_object* v_x_1075_, lean_object* v_h__1_1076_, lean_object* v_h__2_1077_){
_start:
{
if (lean_obj_tag(v_x_1075_) == 1)
{
lean_object* v_val_1078_; lean_object* v___x_1079_; 
lean_dec(v_h__2_1077_);
v_val_1078_ = lean_ctor_get(v_x_1075_, 0);
lean_inc(v_val_1078_);
lean_dec_ref_known(v_x_1075_, 1);
v___x_1079_ = lean_apply_1(v_h__1_1076_, v_val_1078_);
return v___x_1079_;
}
else
{
lean_object* v___x_1080_; 
lean_dec(v_h__1_1076_);
v___x_1080_ = lean_apply_2(v_h__2_1077_, v_x_1075_, lean_box(0));
return v___x_1080_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__1_splitter___boxed(lean_object* v_ws_1081_, lean_object* v_s_1082_, lean_object* v_motive_1083_, lean_object* v_x_1084_, lean_object* v_h__1_1085_, lean_object* v_h__2_1086_){
_start:
{
lean_object* v_res_1087_; 
v_res_1087_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__1_splitter(v_ws_1081_, v_s_1082_, v_motive_1083_, v_x_1084_, v_h__1_1085_, v_h__2_1086_);
lean_dec_ref(v_s_1082_);
lean_dec_ref(v_ws_1081_);
return v_res_1087_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg(lean_object* v_inst_1089_, lean_object* v_inst_1090_, lean_object* v_inst_1091_, lean_object* v_ws_1092_, lean_object* v_resolve_1093_, lean_object* v_root_1094_, lean_object* v_next_1095_, lean_object* v_leanOpts_1096_, uint8_t v_reconfigure_1097_){
_start:
{
lean_object* v_toApplicative_1098_; lean_object* v_toFunctor_1099_; lean_object* v_map_1100_; lean_object* v___f_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; 
v_toApplicative_1098_ = lean_ctor_get(v_inst_1089_, 0);
v_toFunctor_1099_ = lean_ctor_get(v_toApplicative_1098_, 0);
v_map_1100_ = lean_ctor_get(v_toFunctor_1099_, 0);
lean_inc(v_map_1100_);
v___f_1101_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___closed__0));
v___x_1102_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(v_inst_1089_, v_inst_1090_, v_inst_1091_, v_resolve_1093_, v_leanOpts_1096_, v_reconfigure_1097_, v_ws_1092_, v_root_1094_, v_next_1095_);
v___x_1103_ = lean_apply_4(v_map_1100_, lean_box(0), lean_box(0), v___f_1101_, v___x_1102_);
return v___x_1103_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___boxed(lean_object* v_inst_1104_, lean_object* v_inst_1105_, lean_object* v_inst_1106_, lean_object* v_ws_1107_, lean_object* v_resolve_1108_, lean_object* v_root_1109_, lean_object* v_next_1110_, lean_object* v_leanOpts_1111_, lean_object* v_reconfigure_1112_){
_start:
{
uint8_t v_reconfigure_boxed_1113_; lean_object* v_res_1114_; 
v_reconfigure_boxed_1113_ = lean_unbox(v_reconfigure_1112_);
v_res_1114_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg(v_inst_1104_, v_inst_1105_, v_inst_1106_, v_ws_1107_, v_resolve_1108_, v_root_1109_, v_next_1110_, v_leanOpts_1111_, v_reconfigure_boxed_1113_);
lean_dec(v_root_1109_);
return v_res_1114_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore(lean_object* v_m_1115_, lean_object* v_inst_1116_, lean_object* v_inst_1117_, lean_object* v_inst_1118_, lean_object* v_ws_1119_, lean_object* v_resolve_1120_, lean_object* v_root_1121_, lean_object* v_root__lt_1122_, lean_object* v_next_1123_, lean_object* v_next__lt_1124_, lean_object* v_leanOpts_1125_, uint8_t v_reconfigure_1126_){
_start:
{
lean_object* v_toApplicative_1127_; lean_object* v_toFunctor_1128_; lean_object* v_map_1129_; lean_object* v___f_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; 
v_toApplicative_1127_ = lean_ctor_get(v_inst_1116_, 0);
v_toFunctor_1128_ = lean_ctor_get(v_toApplicative_1127_, 0);
v_map_1129_ = lean_ctor_get(v_toFunctor_1128_, 0);
lean_inc(v_map_1129_);
v___f_1130_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___closed__0));
v___x_1131_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(v_inst_1116_, v_inst_1117_, v_inst_1118_, v_resolve_1120_, v_leanOpts_1125_, v_reconfigure_1126_, v_ws_1119_, v_root_1121_, v_next_1123_);
v___x_1132_ = lean_apply_4(v_map_1129_, lean_box(0), lean_box(0), v___f_1130_, v___x_1131_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___boxed(lean_object* v_m_1133_, lean_object* v_inst_1134_, lean_object* v_inst_1135_, lean_object* v_inst_1136_, lean_object* v_ws_1137_, lean_object* v_resolve_1138_, lean_object* v_root_1139_, lean_object* v_root__lt_1140_, lean_object* v_next_1141_, lean_object* v_next__lt_1142_, lean_object* v_leanOpts_1143_, lean_object* v_reconfigure_1144_){
_start:
{
uint8_t v_reconfigure_boxed_1145_; lean_object* v_res_1146_; 
v_reconfigure_boxed_1145_ = lean_unbox(v_reconfigure_1144_);
v_res_1146_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore(v_m_1133_, v_inst_1134_, v_inst_1135_, v_inst_1136_, v_ws_1137_, v_resolve_1138_, v_root_1139_, v_root__lt_1140_, v_next_1141_, v_next__lt_1142_, v_leanOpts_1143_, v_reconfigure_boxed_1145_);
lean_dec(v_root_1139_);
return v_res_1146_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_UpdateT_run___redArg(lean_object* v_x_1147_, lean_object* v_init_1148_){
_start:
{
lean_object* v___x_1149_; 
v___x_1149_ = lean_apply_1(v_x_1147_, v_init_1148_);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_UpdateT_run(lean_object* v_m_1150_, lean_object* v_00_u03b1_1151_, lean_object* v_x_1152_, lean_object* v_init_1153_){
_start:
{
lean_object* v___x_1154_; 
v___x_1154_ = lean_apply_1(v_x_1152_, v_init_1153_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2(lean_object* v_as_1155_, size_t v_i_1156_, size_t v_stop_1157_, lean_object* v_b_1158_){
_start:
{
uint8_t v___x_1159_; 
v___x_1159_ = lean_usize_dec_eq(v_i_1156_, v_stop_1157_);
if (v___x_1159_ == 0)
{
lean_object* v___x_1160_; lean_object* v_name_1161_; lean_object* v___x_1162_; size_t v___x_1163_; size_t v___x_1164_; 
v___x_1160_ = lean_array_uget_borrowed(v_as_1155_, v_i_1156_);
v_name_1161_ = lean_ctor_get(v___x_1160_, 0);
lean_inc(v_name_1161_);
v___x_1162_ = l_Lean_NameSet_insert(v_b_1158_, v_name_1161_);
v___x_1163_ = ((size_t)1ULL);
v___x_1164_ = lean_usize_add(v_i_1156_, v___x_1163_);
v_i_1156_ = v___x_1164_;
v_b_1158_ = v___x_1162_;
goto _start;
}
else
{
return v_b_1158_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2___boxed(lean_object* v_as_1166_, lean_object* v_i_1167_, lean_object* v_stop_1168_, lean_object* v_b_1169_){
_start:
{
size_t v_i_boxed_1170_; size_t v_stop_boxed_1171_; lean_object* v_res_1172_; 
v_i_boxed_1170_ = lean_unbox_usize(v_i_1167_);
lean_dec(v_i_1167_);
v_stop_boxed_1171_ = lean_unbox_usize(v_stop_1168_);
lean_dec(v_stop_1168_);
v_res_1172_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2(v_as_1166_, v_i_boxed_1170_, v_stop_boxed_1171_, v_b_1169_);
lean_dec_ref(v_as_1166_);
return v_res_1172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(lean_object* v_as_1173_, size_t v_sz_1174_, size_t v_i_1175_, lean_object* v_b_1176_, lean_object* v___y_1177_){
_start:
{
uint8_t v___x_1179_; 
v___x_1179_ = lean_usize_dec_lt(v_i_1175_, v_sz_1174_);
if (v___x_1179_ == 0)
{
lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1180_, 0, v_b_1176_);
lean_ctor_set(v___x_1180_, 1, v___y_1177_);
v___x_1181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1180_);
return v___x_1181_;
}
else
{
lean_object* v_a_1182_; lean_object* v_name_1183_; lean_object* v___x_1184_; size_t v___x_1185_; size_t v___x_1186_; 
v_a_1182_ = lean_array_uget_borrowed(v_as_1173_, v_i_1175_);
v_name_1183_ = lean_ctor_get(v_a_1182_, 0);
lean_inc(v_name_1183_);
v___x_1184_ = l_Lean_NameSet_insert(v_b_1176_, v_name_1183_);
v___x_1185_ = ((size_t)1ULL);
v___x_1186_ = lean_usize_add(v_i_1175_, v___x_1185_);
v_i_1175_ = v___x_1186_;
v_b_1176_ = v___x_1184_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg___boxed(lean_object* v_as_1188_, lean_object* v_sz_1189_, lean_object* v_i_1190_, lean_object* v_b_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
size_t v_sz_boxed_1194_; size_t v_i_boxed_1195_; lean_object* v_res_1196_; 
v_sz_boxed_1194_ = lean_unbox_usize(v_sz_1189_);
lean_dec(v_sz_1189_);
v_i_boxed_1195_ = lean_unbox_usize(v_i_1190_);
lean_dec(v_i_1190_);
v_res_1196_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(v_as_1188_, v_sz_boxed_1194_, v_i_boxed_1195_, v_b_1191_, v___y_1192_);
lean_dec_ref(v_as_1188_);
return v_res_1196_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(lean_object* v_fst_1199_, lean_object* v_init_1200_, lean_object* v_x_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_){
_start:
{
if (lean_obj_tag(v_x_1201_) == 0)
{
lean_object* v_k_1205_; lean_object* v_l_1206_; lean_object* v_r_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; 
v_k_1205_ = lean_ctor_get(v_x_1201_, 1);
lean_inc(v_k_1205_);
v_l_1206_ = lean_ctor_get(v_x_1201_, 3);
lean_inc(v_l_1206_);
v_r_1207_ = lean_ctor_get(v_x_1201_, 4);
lean_inc(v_r_1207_);
lean_dec_ref_known(v_x_1201_, 5);
v___x_1208_ = lean_box(0);
v___x_1209_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(v_fst_1199_, v_init_1200_, v_l_1206_, v___y_1202_, v___y_1203_);
if (lean_obj_tag(v___x_1209_) == 0)
{
lean_object* v_a_1210_; lean_object* v___x_1212_; uint8_t v_isShared_1213_; uint8_t v_isSharedCheck_1228_; 
v_a_1210_ = lean_ctor_get(v___x_1209_, 0);
v_isSharedCheck_1228_ = !lean_is_exclusive(v___x_1209_);
if (v_isSharedCheck_1228_ == 0)
{
v___x_1212_ = v___x_1209_;
v_isShared_1213_ = v_isSharedCheck_1228_;
goto v_resetjp_1211_;
}
else
{
lean_inc(v_a_1210_);
lean_dec(v___x_1209_);
v___x_1212_ = lean_box(0);
v_isShared_1213_ = v_isSharedCheck_1228_;
goto v_resetjp_1211_;
}
v_resetjp_1211_:
{
lean_object* v_snd_1214_; uint8_t v___x_1215_; 
v_snd_1214_ = lean_ctor_get(v_a_1210_, 1);
lean_inc(v_snd_1214_);
lean_dec(v_a_1210_);
v___x_1215_ = l_Lean_NameSet_contains(v_fst_1199_, v_k_1205_);
if (v___x_1215_ == 0)
{
lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; uint8_t v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1225_; 
lean_dec(v_snd_1214_);
lean_dec(v_r_1207_);
v___x_1216_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__0));
v___x_1217_ = l_Lean_Name_toString(v_k_1205_, v___x_1215_);
v___x_1218_ = lean_string_append(v___x_1216_, v___x_1217_);
lean_dec_ref(v___x_1217_);
v___x_1219_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__1));
v___x_1220_ = lean_string_append(v___x_1218_, v___x_1219_);
v___x_1221_ = 3;
v___x_1222_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1222_, 0, v___x_1220_);
lean_ctor_set_uint8(v___x_1222_, sizeof(void*)*1, v___x_1221_);
lean_inc_ref(v___y_1203_);
v___x_1223_ = lean_apply_2(v___y_1203_, v___x_1222_, lean_box(0));
if (v_isShared_1213_ == 0)
{
lean_ctor_set_tag(v___x_1212_, 1);
lean_ctor_set(v___x_1212_, 0, v___x_1208_);
v___x_1225_ = v___x_1212_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1226_; 
v_reuseFailAlloc_1226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1226_, 0, v___x_1208_);
v___x_1225_ = v_reuseFailAlloc_1226_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
return v___x_1225_;
}
}
else
{
lean_del_object(v___x_1212_);
lean_dec(v_k_1205_);
v_init_1200_ = v___x_1208_;
v_x_1201_ = v_r_1207_;
v___y_1202_ = v_snd_1214_;
goto _start;
}
}
}
else
{
lean_dec(v_r_1207_);
lean_dec(v_k_1205_);
return v___x_1209_;
}
}
else
{
lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; 
v___x_1229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1229_, 0, v_init_1200_);
v___x_1230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1230_, 0, v___x_1229_);
lean_ctor_set(v___x_1230_, 1, v___y_1202_);
v___x_1231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1231_, 0, v___x_1230_);
return v___x_1231_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___boxed(lean_object* v_fst_1232_, lean_object* v_init_1233_, lean_object* v_x_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_){
_start:
{
lean_object* v_res_1238_; 
v_res_1238_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(v_fst_1232_, v_init_1233_, v_x_1234_, v___y_1235_, v___y_1236_);
lean_dec_ref(v___y_1236_);
lean_dec(v_fst_1232_);
return v_res_1238_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(lean_object* v_toUpdate_1239_, lean_object* v_depConfigs_1240_, lean_object* v___x_1241_, lean_object* v_entries_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_){
_start:
{
lean_object* v___y_1247_; 
if (lean_obj_tag(v_toUpdate_1239_) == 0)
{
lean_object* v___x_1289_; lean_object* v___x_1290_; uint8_t v___x_1291_; 
v___x_1289_ = l_Lean_NameSet_empty;
v___x_1290_ = lean_array_get_size(v_depConfigs_1240_);
v___x_1291_ = lean_nat_dec_lt(v___x_1241_, v___x_1290_);
if (v___x_1291_ == 0)
{
v___y_1247_ = v___x_1289_;
goto v___jp_1246_;
}
else
{
size_t v___x_1292_; size_t v___x_1293_; lean_object* v___x_1294_; 
v___x_1292_ = ((size_t)0ULL);
v___x_1293_ = lean_usize_of_nat(v___x_1290_);
v___x_1294_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2(v_depConfigs_1240_, v___x_1292_, v___x_1293_, v___x_1289_);
v___y_1247_ = v___x_1294_;
goto v___jp_1246_;
}
}
else
{
lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1295_ = lean_box(0);
v___x_1296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1296_, 0, v___x_1295_);
lean_ctor_set(v___x_1296_, 1, v___y_1243_);
v___x_1297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1296_);
return v___x_1297_;
}
v___jp_1246_:
{
size_t v_sz_1248_; size_t v___x_1249_; lean_object* v___x_1250_; 
v_sz_1248_ = lean_array_size(v_entries_1242_);
v___x_1249_ = ((size_t)0ULL);
v___x_1250_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(v_entries_1242_, v_sz_1248_, v___x_1249_, v___y_1247_, v___y_1243_);
if (lean_obj_tag(v___x_1250_) == 0)
{
lean_object* v_a_1251_; lean_object* v_fst_1252_; lean_object* v_snd_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; 
v_a_1251_ = lean_ctor_get(v___x_1250_, 0);
lean_inc(v_a_1251_);
lean_dec_ref_known(v___x_1250_, 1);
v_fst_1252_ = lean_ctor_get(v_a_1251_, 0);
lean_inc(v_fst_1252_);
v_snd_1253_ = lean_ctor_get(v_a_1251_, 1);
lean_inc(v_snd_1253_);
lean_dec(v_a_1251_);
v___x_1254_ = lean_box(0);
v___x_1255_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(v_fst_1252_, v___x_1254_, v_toUpdate_1239_, v_snd_1253_, v___y_1244_);
lean_dec(v_fst_1252_);
if (lean_obj_tag(v___x_1255_) == 0)
{
lean_object* v_a_1256_; lean_object* v___x_1258_; uint8_t v_isShared_1259_; uint8_t v_isSharedCheck_1272_; 
v_a_1256_ = lean_ctor_get(v___x_1255_, 0);
v_isSharedCheck_1272_ = !lean_is_exclusive(v___x_1255_);
if (v_isSharedCheck_1272_ == 0)
{
v___x_1258_ = v___x_1255_;
v_isShared_1259_ = v_isSharedCheck_1272_;
goto v_resetjp_1257_;
}
else
{
lean_inc(v_a_1256_);
lean_dec(v___x_1255_);
v___x_1258_ = lean_box(0);
v_isShared_1259_ = v_isSharedCheck_1272_;
goto v_resetjp_1257_;
}
v_resetjp_1257_:
{
lean_object* v_snd_1260_; lean_object* v___x_1262_; uint8_t v_isShared_1263_; uint8_t v_isSharedCheck_1270_; 
v_snd_1260_ = lean_ctor_get(v_a_1256_, 1);
v_isSharedCheck_1270_ = !lean_is_exclusive(v_a_1256_);
if (v_isSharedCheck_1270_ == 0)
{
lean_object* v_unused_1271_; 
v_unused_1271_ = lean_ctor_get(v_a_1256_, 0);
lean_dec(v_unused_1271_);
v___x_1262_ = v_a_1256_;
v_isShared_1263_ = v_isSharedCheck_1270_;
goto v_resetjp_1261_;
}
else
{
lean_inc(v_snd_1260_);
lean_dec(v_a_1256_);
v___x_1262_ = lean_box(0);
v_isShared_1263_ = v_isSharedCheck_1270_;
goto v_resetjp_1261_;
}
v_resetjp_1261_:
{
lean_object* v___x_1265_; 
if (v_isShared_1263_ == 0)
{
lean_ctor_set(v___x_1262_, 0, v___x_1254_);
v___x_1265_ = v___x_1262_;
goto v_reusejp_1264_;
}
else
{
lean_object* v_reuseFailAlloc_1269_; 
v_reuseFailAlloc_1269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1269_, 0, v___x_1254_);
lean_ctor_set(v_reuseFailAlloc_1269_, 1, v_snd_1260_);
v___x_1265_ = v_reuseFailAlloc_1269_;
goto v_reusejp_1264_;
}
v_reusejp_1264_:
{
lean_object* v___x_1267_; 
if (v_isShared_1259_ == 0)
{
lean_ctor_set(v___x_1258_, 0, v___x_1265_);
v___x_1267_ = v___x_1258_;
goto v_reusejp_1266_;
}
else
{
lean_object* v_reuseFailAlloc_1268_; 
v_reuseFailAlloc_1268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1268_, 0, v___x_1265_);
v___x_1267_ = v_reuseFailAlloc_1268_;
goto v_reusejp_1266_;
}
v_reusejp_1266_:
{
return v___x_1267_;
}
}
}
}
}
else
{
lean_object* v_a_1273_; lean_object* v___x_1275_; uint8_t v_isShared_1276_; uint8_t v_isSharedCheck_1280_; 
v_a_1273_ = lean_ctor_get(v___x_1255_, 0);
v_isSharedCheck_1280_ = !lean_is_exclusive(v___x_1255_);
if (v_isSharedCheck_1280_ == 0)
{
v___x_1275_ = v___x_1255_;
v_isShared_1276_ = v_isSharedCheck_1280_;
goto v_resetjp_1274_;
}
else
{
lean_inc(v_a_1273_);
lean_dec(v___x_1255_);
v___x_1275_ = lean_box(0);
v_isShared_1276_ = v_isSharedCheck_1280_;
goto v_resetjp_1274_;
}
v_resetjp_1274_:
{
lean_object* v___x_1278_; 
if (v_isShared_1276_ == 0)
{
v___x_1278_ = v___x_1275_;
goto v_reusejp_1277_;
}
else
{
lean_object* v_reuseFailAlloc_1279_; 
v_reuseFailAlloc_1279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1279_, 0, v_a_1273_);
v___x_1278_ = v_reuseFailAlloc_1279_;
goto v_reusejp_1277_;
}
v_reusejp_1277_:
{
return v___x_1278_;
}
}
}
}
else
{
lean_object* v_a_1281_; lean_object* v___x_1283_; uint8_t v_isShared_1284_; uint8_t v_isSharedCheck_1288_; 
lean_dec(v_toUpdate_1239_);
v_a_1281_ = lean_ctor_get(v___x_1250_, 0);
v_isSharedCheck_1288_ = !lean_is_exclusive(v___x_1250_);
if (v_isSharedCheck_1288_ == 0)
{
v___x_1283_ = v___x_1250_;
v_isShared_1284_ = v_isSharedCheck_1288_;
goto v_resetjp_1282_;
}
else
{
lean_inc(v_a_1281_);
lean_dec(v___x_1250_);
v___x_1283_ = lean_box(0);
v_isShared_1284_ = v_isSharedCheck_1288_;
goto v_resetjp_1282_;
}
v_resetjp_1282_:
{
lean_object* v___x_1286_; 
if (v_isShared_1284_ == 0)
{
v___x_1286_ = v___x_1283_;
goto v_reusejp_1285_;
}
else
{
lean_object* v_reuseFailAlloc_1287_; 
v_reuseFailAlloc_1287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1287_, 0, v_a_1281_);
v___x_1286_ = v_reuseFailAlloc_1287_;
goto v_reusejp_1285_;
}
v_reusejp_1285_:
{
return v___x_1286_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0___boxed(lean_object* v_toUpdate_1298_, lean_object* v_depConfigs_1299_, lean_object* v___x_1300_, lean_object* v_entries_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
lean_object* v_res_1305_; 
v_res_1305_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_1298_, v_depConfigs_1299_, v___x_1300_, v_entries_1301_, v___y_1302_, v___y_1303_);
lean_dec_ref(v___y_1303_);
lean_dec_ref(v_entries_1301_);
lean_dec(v___x_1300_);
lean_dec_ref(v_depConfigs_1299_);
return v_res_1305_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(lean_object* v_as_1306_, size_t v_i_1307_, size_t v_stop_1308_, lean_object* v_b_1309_, lean_object* v___y_1310_){
_start:
{
uint8_t v___x_1312_; 
v___x_1312_ = lean_usize_dec_eq(v_i_1307_, v_stop_1308_);
if (v___x_1312_ == 0)
{
lean_object* v___x_1313_; lean_object* v___x_1314_; size_t v___x_1315_; size_t v___x_1316_; 
v___x_1313_ = lean_array_uget_borrowed(v_as_1306_, v_i_1307_);
lean_inc_ref(v___y_1310_);
lean_inc(v___x_1313_);
v___x_1314_ = lean_apply_2(v___y_1310_, v___x_1313_, lean_box(0));
v___x_1315_ = ((size_t)1ULL);
v___x_1316_ = lean_usize_add(v_i_1307_, v___x_1315_);
v_i_1307_ = v___x_1316_;
v_b_1309_ = v___x_1314_;
goto _start;
}
else
{
lean_object* v___x_1318_; 
v___x_1318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1318_, 0, v_b_1309_);
return v___x_1318_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3___boxed(lean_object* v_as_1319_, lean_object* v_i_1320_, lean_object* v_stop_1321_, lean_object* v_b_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_){
_start:
{
size_t v_i_boxed_1325_; size_t v_stop_boxed_1326_; lean_object* v_res_1327_; 
v_i_boxed_1325_ = lean_unbox_usize(v_i_1320_);
lean_dec(v_i_1320_);
v_stop_boxed_1326_ = lean_unbox_usize(v_stop_1321_);
lean_dec(v_stop_1321_);
v_res_1327_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_as_1319_, v_i_boxed_1325_, v_stop_boxed_1326_, v_b_1322_, v___y_1323_);
lean_dec_ref(v___y_1323_);
lean_dec_ref(v_as_1319_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(lean_object* v_toUpdate_1328_, lean_object* v_as_1329_, size_t v_i_1330_, size_t v_stop_1331_, lean_object* v_b_1332_, lean_object* v___y_1333_){
_start:
{
lean_object* v_fst_1336_; lean_object* v_snd_1337_; uint8_t v___x_1343_; 
v___x_1343_ = lean_usize_dec_eq(v_i_1330_, v_stop_1331_);
if (v___x_1343_ == 0)
{
lean_object* v___x_1344_; uint8_t v_inherited_1345_; 
v___x_1344_ = lean_array_uget_borrowed(v_as_1329_, v_i_1330_);
v_inherited_1345_ = lean_ctor_get_uint8(v___x_1344_, sizeof(void*)*5);
if (v_inherited_1345_ == 0)
{
lean_object* v_name_1346_; uint8_t v___x_1347_; 
v_name_1346_ = lean_ctor_get(v___x_1344_, 0);
v___x_1347_ = l_Lean_NameSet_contains(v_toUpdate_1328_, v_name_1346_);
if (v___x_1347_ == 0)
{
lean_object* v___x_1348_; lean_object* v___x_1349_; 
v___x_1348_ = lean_box(0);
lean_inc(v___x_1344_);
lean_inc(v_name_1346_);
v___x_1349_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1346_, v___x_1344_, v___y_1333_);
v_fst_1336_ = v___x_1348_;
v_snd_1337_ = v___x_1349_;
goto v___jp_1335_;
}
else
{
goto v___jp_1341_;
}
}
else
{
goto v___jp_1341_;
}
}
else
{
lean_object* v___x_1350_; lean_object* v___x_1351_; 
v___x_1350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1350_, 0, v_b_1332_);
lean_ctor_set(v___x_1350_, 1, v___y_1333_);
v___x_1351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1351_, 0, v___x_1350_);
return v___x_1351_;
}
v___jp_1335_:
{
size_t v___x_1338_; size_t v___x_1339_; 
v___x_1338_ = ((size_t)1ULL);
v___x_1339_ = lean_usize_add(v_i_1330_, v___x_1338_);
v_i_1330_ = v___x_1339_;
v_b_1332_ = v_fst_1336_;
v___y_1333_ = v_snd_1337_;
goto _start;
}
v___jp_1341_:
{
lean_object* v___x_1342_; 
v___x_1342_ = lean_box(0);
v_fst_1336_ = v___x_1342_;
v_snd_1337_ = v___y_1333_;
goto v___jp_1335_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg___boxed(lean_object* v_toUpdate_1352_, lean_object* v_as_1353_, lean_object* v_i_1354_, lean_object* v_stop_1355_, lean_object* v_b_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_){
_start:
{
size_t v_i_boxed_1359_; size_t v_stop_boxed_1360_; lean_object* v_res_1361_; 
v_i_boxed_1359_ = lean_unbox_usize(v_i_1354_);
lean_dec(v_i_1354_);
v_stop_boxed_1360_ = lean_unbox_usize(v_stop_1355_);
lean_dec(v_stop_1355_);
v_res_1361_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_1352_, v_as_1353_, v_i_boxed_1359_, v_stop_boxed_1360_, v_b_1356_, v___y_1357_);
lean_dec_ref(v_as_1353_);
lean_dec(v_toUpdate_1352_);
return v_res_1361_;
}
}
static lean_object* _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5(void){
_start:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; 
v___x_1368_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_1369_ = lean_array_get_size(v___x_1368_);
return v___x_1369_;
}
}
static uint8_t _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6(void){
_start:
{
lean_object* v___x_1370_; lean_object* v___x_1371_; uint8_t v___x_1372_; 
v___x_1370_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5);
v___x_1371_ = lean_unsigned_to_nat(0u);
v___x_1372_ = lean_nat_dec_lt(v___x_1371_, v___x_1370_);
return v___x_1372_;
}
}
static size_t _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7(void){
_start:
{
lean_object* v___x_1373_; size_t v___x_1374_; 
v___x_1373_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5);
v___x_1374_ = lean_usize_of_nat(v___x_1373_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest(lean_object* v_ws_1377_, lean_object* v_toUpdate_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_){
_start:
{
lean_object* v___y_1383_; lean_object* v___y_1388_; lean_object* v_fst_1389_; lean_object* v_snd_1390_; lean_object* v_packages_1409_; lean_object* v___x_1410_; lean_object* v___y_1412_; lean_object* v___y_1413_; lean_object* v___y_1414_; lean_object* v_val_1415_; lean_object* v___y_1431_; lean_object* v___y_1432_; lean_object* v___y_1433_; lean_object* v_a_1434_; lean_object* v___x_1436_; lean_object* v_baseName_1437_; lean_object* v_dir_1438_; lean_object* v_config_1439_; lean_object* v_relManifestFile_1440_; lean_object* v_depConfigs_1441_; lean_object* v___y_1443_; lean_object* v___y_1444_; lean_object* v___y_1445_; uint8_t v_fst_1446_; lean_object* v_snd_1447_; lean_object* v_packagesDir_x3f_1478_; lean_object* v___y_1479_; lean_object* v___y_1480_; uint8_t v___x_1501_; lean_object* v_rootName_1502_; lean_object* v_fst_1504_; lean_object* v_snd_1505_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v_val_1572_; lean_object* v___x_1586_; 
v_packages_1409_ = lean_ctor_get(v_ws_1377_, 4);
v___x_1410_ = lean_unsigned_to_nat(0u);
v___x_1436_ = lean_array_fget_borrowed(v_packages_1409_, v___x_1410_);
v_baseName_1437_ = lean_ctor_get(v___x_1436_, 1);
v_dir_1438_ = lean_ctor_get(v___x_1436_, 4);
v_config_1439_ = lean_ctor_get(v___x_1436_, 6);
v_relManifestFile_1440_ = lean_ctor_get(v___x_1436_, 9);
v_depConfigs_1441_ = lean_ctor_get(v___x_1436_, 12);
v___x_1501_ = 0;
lean_inc(v_baseName_1437_);
v_rootName_1502_ = l_Lean_Name_toString(v_baseName_1437_, v___x_1501_);
lean_inc_ref(v_relManifestFile_1440_);
lean_inc_ref(v_dir_1438_);
v___x_1569_ = l_Lake_joinRelative(v_dir_1438_, v_relManifestFile_1440_);
v___x_1570_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_1586_ = l_Lake_Manifest_load(v___x_1569_);
if (lean_obj_tag(v___x_1586_) == 0)
{
lean_object* v_a_1587_; lean_object* v___x_1589_; uint8_t v_isShared_1590_; uint8_t v_isSharedCheck_1594_; 
v_a_1587_ = lean_ctor_get(v___x_1586_, 0);
v_isSharedCheck_1594_ = !lean_is_exclusive(v___x_1586_);
if (v_isSharedCheck_1594_ == 0)
{
v___x_1589_ = v___x_1586_;
v_isShared_1590_ = v_isSharedCheck_1594_;
goto v_resetjp_1588_;
}
else
{
lean_inc(v_a_1587_);
lean_dec(v___x_1586_);
v___x_1589_ = lean_box(0);
v_isShared_1590_ = v_isSharedCheck_1594_;
goto v_resetjp_1588_;
}
v_resetjp_1588_:
{
lean_object* v___x_1592_; 
if (v_isShared_1590_ == 0)
{
lean_ctor_set_tag(v___x_1589_, 1);
v___x_1592_ = v___x_1589_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v_a_1587_);
v___x_1592_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
v_val_1572_ = v___x_1592_;
goto v___jp_1571_;
}
}
}
else
{
lean_object* v_a_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1602_; 
v_a_1595_ = lean_ctor_get(v___x_1586_, 0);
v_isSharedCheck_1602_ = !lean_is_exclusive(v___x_1586_);
if (v_isSharedCheck_1602_ == 0)
{
v___x_1597_ = v___x_1586_;
v_isShared_1598_ = v_isSharedCheck_1602_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_a_1595_);
lean_dec(v___x_1586_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1602_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
lean_object* v___x_1600_; 
if (v_isShared_1598_ == 0)
{
lean_ctor_set_tag(v___x_1597_, 0);
v___x_1600_ = v___x_1597_;
goto v_reusejp_1599_;
}
else
{
lean_object* v_reuseFailAlloc_1601_; 
v_reuseFailAlloc_1601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1601_, 0, v_a_1595_);
v___x_1600_ = v_reuseFailAlloc_1601_;
goto v_reusejp_1599_;
}
v_reusejp_1599_:
{
v_val_1572_ = v___x_1600_;
goto v___jp_1571_;
}
}
}
v___jp_1382_:
{
lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1384_ = lean_box(0);
v___x_1385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1385_, 0, v___x_1384_);
lean_ctor_set(v___x_1385_, 1, v___y_1383_);
v___x_1386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1386_, 0, v___x_1385_);
return v___x_1386_;
}
v___jp_1387_:
{
if (lean_obj_tag(v_fst_1389_) == 0)
{
lean_object* v_a_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1405_; 
lean_dec(v_snd_1390_);
v_a_1391_ = lean_ctor_get(v_fst_1389_, 0);
v_isSharedCheck_1405_ = !lean_is_exclusive(v_fst_1389_);
if (v_isSharedCheck_1405_ == 0)
{
v___x_1393_ = v_fst_1389_;
v_isShared_1394_ = v_isSharedCheck_1405_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_a_1391_);
lean_dec(v_fst_1389_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1405_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; uint8_t v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1403_; 
v___x_1395_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__0));
v___x_1396_ = lean_io_error_to_string(v_a_1391_);
v___x_1397_ = lean_string_append(v___x_1395_, v___x_1396_);
lean_dec_ref(v___x_1396_);
v___x_1398_ = 3;
v___x_1399_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1399_, 0, v___x_1397_);
lean_ctor_set_uint8(v___x_1399_, sizeof(void*)*1, v___x_1398_);
lean_inc_ref(v___y_1388_);
v___x_1400_ = lean_apply_2(v___y_1388_, v___x_1399_, lean_box(0));
v___x_1401_ = lean_box(0);
if (v_isShared_1394_ == 0)
{
lean_ctor_set_tag(v___x_1393_, 1);
lean_ctor_set(v___x_1393_, 0, v___x_1401_);
v___x_1403_ = v___x_1393_;
goto v_reusejp_1402_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v___x_1401_);
v___x_1403_ = v_reuseFailAlloc_1404_;
goto v_reusejp_1402_;
}
v_reusejp_1402_:
{
return v___x_1403_;
}
}
}
else
{
lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; 
lean_dec_ref(v_fst_1389_);
v___x_1406_ = lean_box(0);
v___x_1407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1407_, 0, v___x_1406_);
lean_ctor_set(v___x_1407_, 1, v_snd_1390_);
v___x_1408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1408_, 0, v___x_1407_);
return v___x_1408_;
}
}
v___jp_1411_:
{
lean_object* v___x_1416_; uint8_t v___x_1417_; 
v___x_1416_ = lean_array_get_size(v___y_1414_);
v___x_1417_ = lean_nat_dec_lt(v___x_1410_, v___x_1416_);
if (v___x_1417_ == 0)
{
v___y_1388_ = v___y_1412_;
v_fst_1389_ = v_val_1415_;
v_snd_1390_ = v___y_1413_;
goto v___jp_1387_;
}
else
{
lean_object* v___x_1418_; size_t v___x_1419_; size_t v___x_1420_; lean_object* v___x_1421_; 
v___x_1418_ = lean_box(0);
v___x_1419_ = ((size_t)0ULL);
v___x_1420_ = lean_usize_of_nat(v___x_1416_);
v___x_1421_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_1414_, v___x_1419_, v___x_1420_, v___x_1418_, v___y_1412_);
if (lean_obj_tag(v___x_1421_) == 0)
{
lean_dec_ref_known(v___x_1421_, 1);
v___y_1388_ = v___y_1412_;
v_fst_1389_ = v_val_1415_;
v_snd_1390_ = v___y_1413_;
goto v___jp_1387_;
}
else
{
lean_object* v_a_1422_; lean_object* v___x_1424_; uint8_t v_isShared_1425_; uint8_t v_isSharedCheck_1429_; 
lean_dec_ref(v_val_1415_);
lean_dec(v___y_1413_);
v_a_1422_ = lean_ctor_get(v___x_1421_, 0);
v_isSharedCheck_1429_ = !lean_is_exclusive(v___x_1421_);
if (v_isSharedCheck_1429_ == 0)
{
v___x_1424_ = v___x_1421_;
v_isShared_1425_ = v_isSharedCheck_1429_;
goto v_resetjp_1423_;
}
else
{
lean_inc(v_a_1422_);
lean_dec(v___x_1421_);
v___x_1424_ = lean_box(0);
v_isShared_1425_ = v_isSharedCheck_1429_;
goto v_resetjp_1423_;
}
v_resetjp_1423_:
{
lean_object* v___x_1427_; 
if (v_isShared_1425_ == 0)
{
v___x_1427_ = v___x_1424_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v_a_1422_);
v___x_1427_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
return v___x_1427_;
}
}
}
}
}
v___jp_1430_:
{
lean_object* v___x_1435_; 
v___x_1435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1435_, 0, v_a_1434_);
v___y_1412_ = v___y_1431_;
v___y_1413_ = v___y_1432_;
v___y_1414_ = v___y_1433_;
v_val_1415_ = v___x_1435_;
goto v___jp_1411_;
}
v___jp_1442_:
{
lean_object* v_toWorkspaceConfig_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; uint8_t v___x_1452_; 
v_toWorkspaceConfig_1448_ = lean_ctor_get(v_config_1439_, 0);
v___x_1449_ = l_System_FilePath_normalize(v___y_1444_);
lean_inc_ref(v_toWorkspaceConfig_1448_);
v___x_1450_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1448_);
lean_inc_ref(v___x_1450_);
v___x_1451_ = l_System_FilePath_normalize(v___x_1450_);
v___x_1452_ = lean_string_dec_eq(v___x_1449_, v___x_1451_);
lean_dec_ref(v___x_1451_);
lean_dec_ref(v___x_1449_);
if (v___x_1452_ == 0)
{
if (v_fst_1446_ == 0)
{
lean_dec_ref(v___x_1450_);
lean_dec_ref(v___y_1445_);
v___y_1383_ = v_snd_1447_;
goto v___jp_1382_;
}
else
{
lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; uint8_t v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; 
v___x_1453_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__1));
v___x_1454_ = lean_string_append(v___x_1453_, v___y_1445_);
v___x_1455_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__2));
v___x_1456_ = lean_string_append(v___x_1454_, v___x_1455_);
lean_inc_ref(v_dir_1438_);
v___x_1457_ = l_Lake_joinRelative(v_dir_1438_, v___x_1450_);
v___x_1458_ = lean_string_append(v___x_1456_, v___x_1457_);
v___x_1459_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_1460_ = lean_string_append(v___x_1458_, v___x_1459_);
v___x_1461_ = 1;
v___x_1462_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1462_, 0, v___x_1460_);
lean_ctor_set_uint8(v___x_1462_, sizeof(void*)*1, v___x_1461_);
lean_inc_ref(v___y_1443_);
v___x_1463_ = lean_apply_2(v___y_1443_, v___x_1462_, lean_box(0));
v___x_1464_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___x_1457_);
v___x_1465_ = l_Lake_createParentDirs(v___x_1457_);
if (lean_obj_tag(v___x_1465_) == 0)
{
lean_object* v___x_1466_; 
lean_dec_ref_known(v___x_1465_, 1);
v___x_1466_ = lean_io_rename(v___y_1445_, v___x_1457_);
lean_dec_ref(v___x_1457_);
lean_dec_ref(v___y_1445_);
if (lean_obj_tag(v___x_1466_) == 0)
{
lean_object* v_a_1467_; lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1474_; 
v_a_1467_ = lean_ctor_get(v___x_1466_, 0);
v_isSharedCheck_1474_ = !lean_is_exclusive(v___x_1466_);
if (v_isSharedCheck_1474_ == 0)
{
v___x_1469_ = v___x_1466_;
v_isShared_1470_ = v_isSharedCheck_1474_;
goto v_resetjp_1468_;
}
else
{
lean_inc(v_a_1467_);
lean_dec(v___x_1466_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1474_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
lean_object* v___x_1472_; 
if (v_isShared_1470_ == 0)
{
lean_ctor_set_tag(v___x_1469_, 1);
v___x_1472_ = v___x_1469_;
goto v_reusejp_1471_;
}
else
{
lean_object* v_reuseFailAlloc_1473_; 
v_reuseFailAlloc_1473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1473_, 0, v_a_1467_);
v___x_1472_ = v_reuseFailAlloc_1473_;
goto v_reusejp_1471_;
}
v_reusejp_1471_:
{
v___y_1412_ = v___y_1443_;
v___y_1413_ = v_snd_1447_;
v___y_1414_ = v___x_1464_;
v_val_1415_ = v___x_1472_;
goto v___jp_1411_;
}
}
}
else
{
lean_object* v_a_1475_; 
v_a_1475_ = lean_ctor_get(v___x_1466_, 0);
lean_inc(v_a_1475_);
lean_dec_ref_known(v___x_1466_, 1);
v___y_1431_ = v___y_1443_;
v___y_1432_ = v_snd_1447_;
v___y_1433_ = v___x_1464_;
v_a_1434_ = v_a_1475_;
goto v___jp_1430_;
}
}
else
{
lean_object* v_a_1476_; 
lean_dec_ref(v___x_1457_);
lean_dec_ref(v___y_1445_);
v_a_1476_ = lean_ctor_get(v___x_1465_, 0);
lean_inc(v_a_1476_);
lean_dec_ref_known(v___x_1465_, 1);
v___y_1431_ = v___y_1443_;
v___y_1432_ = v_snd_1447_;
v___y_1433_ = v___x_1464_;
v_a_1434_ = v_a_1476_;
goto v___jp_1430_;
}
}
}
else
{
lean_dec_ref(v___x_1450_);
lean_dec_ref(v___y_1445_);
v___y_1383_ = v_snd_1447_;
goto v___jp_1382_;
}
}
v___jp_1477_:
{
if (lean_obj_tag(v_packagesDir_x3f_1478_) == 1)
{
lean_object* v_val_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; uint8_t v___x_1484_; uint8_t v___x_1485_; 
v_val_1481_ = lean_ctor_get(v_packagesDir_x3f_1478_, 0);
lean_inc_n(v_val_1481_, 2);
lean_dec_ref_known(v_packagesDir_x3f_1478_, 1);
lean_inc_ref(v_dir_1438_);
v___x_1482_ = l_Lake_joinRelative(v_dir_1438_, v_val_1481_);
v___x_1483_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_1484_ = l_System_FilePath_pathExists(v___x_1482_);
v___x_1485_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_1485_ == 0)
{
v___y_1443_ = v___y_1480_;
v___y_1444_ = v_val_1481_;
v___y_1445_ = v___x_1482_;
v_fst_1446_ = v___x_1484_;
v_snd_1447_ = v___y_1479_;
goto v___jp_1442_;
}
else
{
lean_object* v___x_1486_; size_t v___x_1487_; size_t v___x_1488_; lean_object* v___x_1489_; 
v___x_1486_ = lean_box(0);
v___x_1487_ = ((size_t)0ULL);
v___x_1488_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_1489_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_1483_, v___x_1487_, v___x_1488_, v___x_1486_, v___y_1480_);
if (lean_obj_tag(v___x_1489_) == 0)
{
lean_dec_ref_known(v___x_1489_, 1);
v___y_1443_ = v___y_1480_;
v___y_1444_ = v_val_1481_;
v___y_1445_ = v___x_1482_;
v_fst_1446_ = v___x_1484_;
v_snd_1447_ = v___y_1479_;
goto v___jp_1442_;
}
else
{
lean_object* v_a_1490_; lean_object* v___x_1492_; uint8_t v_isShared_1493_; uint8_t v_isSharedCheck_1497_; 
lean_dec_ref(v___x_1482_);
lean_dec(v_val_1481_);
lean_dec(v___y_1479_);
v_a_1490_ = lean_ctor_get(v___x_1489_, 0);
v_isSharedCheck_1497_ = !lean_is_exclusive(v___x_1489_);
if (v_isSharedCheck_1497_ == 0)
{
v___x_1492_ = v___x_1489_;
v_isShared_1493_ = v_isSharedCheck_1497_;
goto v_resetjp_1491_;
}
else
{
lean_inc(v_a_1490_);
lean_dec(v___x_1489_);
v___x_1492_ = lean_box(0);
v_isShared_1493_ = v_isSharedCheck_1497_;
goto v_resetjp_1491_;
}
v_resetjp_1491_:
{
lean_object* v___x_1495_; 
if (v_isShared_1493_ == 0)
{
v___x_1495_ = v___x_1492_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v_a_1490_);
v___x_1495_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
return v___x_1495_;
}
}
}
}
}
else
{
lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; 
lean_dec(v_packagesDir_x3f_1478_);
v___x_1498_ = lean_box(0);
v___x_1499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1499_, 0, v___x_1498_);
lean_ctor_set(v___x_1499_, 1, v___y_1479_);
v___x_1500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1500_, 0, v___x_1499_);
return v___x_1500_;
}
}
v___jp_1503_:
{
if (lean_obj_tag(v_fst_1504_) == 0)
{
lean_object* v_a_1506_; lean_object* v___x_1508_; uint8_t v_isShared_1509_; uint8_t v_isSharedCheck_1553_; 
v_a_1506_ = lean_ctor_get(v_fst_1504_, 0);
v_isSharedCheck_1553_ = !lean_is_exclusive(v_fst_1504_);
if (v_isSharedCheck_1553_ == 0)
{
v___x_1508_ = v_fst_1504_;
v_isShared_1509_ = v_isSharedCheck_1553_;
goto v_resetjp_1507_;
}
else
{
lean_inc(v_a_1506_);
lean_dec(v_fst_1504_);
v___x_1508_ = lean_box(0);
v_isShared_1509_ = v_isSharedCheck_1553_;
goto v_resetjp_1507_;
}
v_resetjp_1507_:
{
if (lean_obj_tag(v_a_1506_) == 11)
{
lean_object* v___x_1510_; lean_object* v___x_1511_; 
lean_dec_ref_known(v_a_1506_, 2);
lean_del_object(v___x_1508_);
v___x_1510_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_1511_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_1378_, v_depConfigs_1441_, v___x_1410_, v___x_1510_, v_snd_1505_, v_a_1380_);
if (lean_obj_tag(v___x_1511_) == 0)
{
lean_object* v_a_1512_; lean_object* v___x_1514_; uint8_t v_isShared_1515_; uint8_t v_isSharedCheck_1533_; 
v_a_1512_ = lean_ctor_get(v___x_1511_, 0);
v_isSharedCheck_1533_ = !lean_is_exclusive(v___x_1511_);
if (v_isSharedCheck_1533_ == 0)
{
v___x_1514_ = v___x_1511_;
v_isShared_1515_ = v_isSharedCheck_1533_;
goto v_resetjp_1513_;
}
else
{
lean_inc(v_a_1512_);
lean_dec(v___x_1511_);
v___x_1514_ = lean_box(0);
v_isShared_1515_ = v_isSharedCheck_1533_;
goto v_resetjp_1513_;
}
v_resetjp_1513_:
{
lean_object* v_snd_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1531_; 
v_snd_1516_ = lean_ctor_get(v_a_1512_, 1);
v_isSharedCheck_1531_ = !lean_is_exclusive(v_a_1512_);
if (v_isSharedCheck_1531_ == 0)
{
lean_object* v_unused_1532_; 
v_unused_1532_ = lean_ctor_get(v_a_1512_, 0);
lean_dec(v_unused_1532_);
v___x_1518_ = v_a_1512_;
v_isShared_1519_ = v_isSharedCheck_1531_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_snd_1516_);
lean_dec(v_a_1512_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1531_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; uint8_t v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1526_; 
v___x_1520_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__8));
v___x_1521_ = lean_string_append(v_rootName_1502_, v___x_1520_);
v___x_1522_ = 1;
v___x_1523_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1523_, 0, v___x_1521_);
lean_ctor_set_uint8(v___x_1523_, sizeof(void*)*1, v___x_1522_);
lean_inc_ref(v_a_1380_);
v___x_1524_ = lean_apply_2(v_a_1380_, v___x_1523_, lean_box(0));
if (v_isShared_1519_ == 0)
{
lean_ctor_set(v___x_1518_, 0, v___x_1524_);
v___x_1526_ = v___x_1518_;
goto v_reusejp_1525_;
}
else
{
lean_object* v_reuseFailAlloc_1530_; 
v_reuseFailAlloc_1530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1530_, 0, v___x_1524_);
lean_ctor_set(v_reuseFailAlloc_1530_, 1, v_snd_1516_);
v___x_1526_ = v_reuseFailAlloc_1530_;
goto v_reusejp_1525_;
}
v_reusejp_1525_:
{
lean_object* v___x_1528_; 
if (v_isShared_1515_ == 0)
{
lean_ctor_set(v___x_1514_, 0, v___x_1526_);
v___x_1528_ = v___x_1514_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1529_; 
v_reuseFailAlloc_1529_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1529_, 0, v___x_1526_);
v___x_1528_ = v_reuseFailAlloc_1529_;
goto v_reusejp_1527_;
}
v_reusejp_1527_:
{
return v___x_1528_;
}
}
}
}
}
else
{
lean_dec_ref(v_rootName_1502_);
return v___x_1511_;
}
}
else
{
if (lean_obj_tag(v_toUpdate_1378_) == 0)
{
lean_object* v___x_1534_; uint8_t v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1540_; 
lean_dec_ref_known(v_toUpdate_1378_, 5);
lean_dec(v_snd_1505_);
lean_dec_ref(v_rootName_1502_);
v___x_1534_ = lean_io_error_to_string(v_a_1506_);
v___x_1535_ = 3;
v___x_1536_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1536_, 0, v___x_1534_);
lean_ctor_set_uint8(v___x_1536_, sizeof(void*)*1, v___x_1535_);
lean_inc_ref(v_a_1380_);
v___x_1537_ = lean_apply_2(v_a_1380_, v___x_1536_, lean_box(0));
v___x_1538_ = lean_box(0);
if (v_isShared_1509_ == 0)
{
lean_ctor_set_tag(v___x_1508_, 1);
lean_ctor_set(v___x_1508_, 0, v___x_1538_);
v___x_1540_ = v___x_1508_;
goto v_reusejp_1539_;
}
else
{
lean_object* v_reuseFailAlloc_1541_; 
v_reuseFailAlloc_1541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1541_, 0, v___x_1538_);
v___x_1540_ = v_reuseFailAlloc_1541_;
goto v_reusejp_1539_;
}
v_reusejp_1539_:
{
return v___x_1540_;
}
}
else
{
lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; uint8_t v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1551_; 
v___x_1542_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__9));
v___x_1543_ = lean_string_append(v_rootName_1502_, v___x_1542_);
v___x_1544_ = lean_io_error_to_string(v_a_1506_);
v___x_1545_ = lean_string_append(v___x_1543_, v___x_1544_);
lean_dec_ref(v___x_1544_);
v___x_1546_ = 2;
v___x_1547_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1547_, 0, v___x_1545_);
lean_ctor_set_uint8(v___x_1547_, sizeof(void*)*1, v___x_1546_);
lean_inc_ref(v_a_1380_);
v___x_1548_ = lean_apply_2(v_a_1380_, v___x_1547_, lean_box(0));
v___x_1549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1549_, 0, v___x_1548_);
lean_ctor_set(v___x_1549_, 1, v_snd_1505_);
if (v_isShared_1509_ == 0)
{
lean_ctor_set(v___x_1508_, 0, v___x_1549_);
v___x_1551_ = v___x_1508_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1552_; 
v_reuseFailAlloc_1552_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1552_, 0, v___x_1549_);
v___x_1551_ = v_reuseFailAlloc_1552_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
return v___x_1551_;
}
}
}
}
}
else
{
lean_object* v_a_1554_; lean_object* v_packagesDir_x3f_1555_; lean_object* v_packages_1556_; lean_object* v___x_1557_; 
lean_dec_ref(v_rootName_1502_);
v_a_1554_ = lean_ctor_get(v_fst_1504_, 0);
lean_inc(v_a_1554_);
lean_dec_ref_known(v_fst_1504_, 1);
v_packagesDir_x3f_1555_ = lean_ctor_get(v_a_1554_, 2);
lean_inc(v_packagesDir_x3f_1555_);
v_packages_1556_ = lean_ctor_get(v_a_1554_, 3);
lean_inc_ref(v_packages_1556_);
lean_dec(v_a_1554_);
lean_inc(v_toUpdate_1378_);
v___x_1557_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_1378_, v_depConfigs_1441_, v___x_1410_, v_packages_1556_, v_snd_1505_, v_a_1380_);
if (lean_obj_tag(v___x_1557_) == 0)
{
lean_object* v_a_1558_; 
v_a_1558_ = lean_ctor_get(v___x_1557_, 0);
lean_inc(v_a_1558_);
lean_dec_ref_known(v___x_1557_, 1);
if (lean_obj_tag(v_toUpdate_1378_) == 0)
{
lean_object* v_snd_1559_; lean_object* v___x_1560_; uint8_t v___x_1561_; 
v_snd_1559_ = lean_ctor_get(v_a_1558_, 1);
lean_inc(v_snd_1559_);
lean_dec(v_a_1558_);
v___x_1560_ = lean_array_get_size(v_packages_1556_);
v___x_1561_ = lean_nat_dec_lt(v___x_1410_, v___x_1560_);
if (v___x_1561_ == 0)
{
lean_dec_ref_known(v_toUpdate_1378_, 5);
lean_dec_ref(v_packages_1556_);
v_packagesDir_x3f_1478_ = v_packagesDir_x3f_1555_;
v___y_1479_ = v_snd_1559_;
v___y_1480_ = v_a_1380_;
goto v___jp_1477_;
}
else
{
lean_object* v___x_1562_; size_t v___x_1563_; size_t v___x_1564_; lean_object* v___x_1565_; 
v___x_1562_ = lean_box(0);
v___x_1563_ = ((size_t)0ULL);
v___x_1564_ = lean_usize_of_nat(v___x_1560_);
v___x_1565_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_1378_, v_packages_1556_, v___x_1563_, v___x_1564_, v___x_1562_, v_snd_1559_);
lean_dec_ref(v_packages_1556_);
lean_dec_ref_known(v_toUpdate_1378_, 5);
if (lean_obj_tag(v___x_1565_) == 0)
{
lean_object* v_a_1566_; lean_object* v_snd_1567_; 
v_a_1566_ = lean_ctor_get(v___x_1565_, 0);
lean_inc(v_a_1566_);
lean_dec_ref_known(v___x_1565_, 1);
v_snd_1567_ = lean_ctor_get(v_a_1566_, 1);
lean_inc(v_snd_1567_);
lean_dec(v_a_1566_);
v_packagesDir_x3f_1478_ = v_packagesDir_x3f_1555_;
v___y_1479_ = v_snd_1567_;
v___y_1480_ = v_a_1380_;
goto v___jp_1477_;
}
else
{
lean_dec(v_packagesDir_x3f_1555_);
return v___x_1565_;
}
}
}
else
{
lean_object* v_snd_1568_; 
lean_dec_ref(v_packages_1556_);
v_snd_1568_ = lean_ctor_get(v_a_1558_, 1);
lean_inc(v_snd_1568_);
lean_dec(v_a_1558_);
v_packagesDir_x3f_1478_ = v_packagesDir_x3f_1555_;
v___y_1479_ = v_snd_1568_;
v___y_1480_ = v_a_1380_;
goto v___jp_1477_;
}
}
else
{
lean_dec_ref(v_packages_1556_);
lean_dec(v_packagesDir_x3f_1555_);
lean_dec(v_toUpdate_1378_);
return v___x_1557_;
}
}
}
v___jp_1571_:
{
uint8_t v___x_1573_; 
v___x_1573_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_1573_ == 0)
{
v_fst_1504_ = v_val_1572_;
v_snd_1505_ = v_a_1379_;
goto v___jp_1503_;
}
else
{
lean_object* v___x_1574_; size_t v___x_1575_; size_t v___x_1576_; lean_object* v___x_1577_; 
v___x_1574_ = lean_box(0);
v___x_1575_ = ((size_t)0ULL);
v___x_1576_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_1577_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_1570_, v___x_1575_, v___x_1576_, v___x_1574_, v_a_1380_);
if (lean_obj_tag(v___x_1577_) == 0)
{
lean_dec_ref_known(v___x_1577_, 1);
v_fst_1504_ = v_val_1572_;
v_snd_1505_ = v_a_1379_;
goto v___jp_1503_;
}
else
{
lean_object* v_a_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1585_; 
lean_dec_ref(v_val_1572_);
lean_dec_ref(v_rootName_1502_);
lean_dec(v_a_1379_);
lean_dec(v_toUpdate_1378_);
v_a_1578_ = lean_ctor_get(v___x_1577_, 0);
v_isSharedCheck_1585_ = !lean_is_exclusive(v___x_1577_);
if (v_isSharedCheck_1585_ == 0)
{
v___x_1580_ = v___x_1577_;
v_isShared_1581_ = v_isSharedCheck_1585_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_a_1578_);
lean_dec(v___x_1577_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1585_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1583_; 
if (v_isShared_1581_ == 0)
{
v___x_1583_ = v___x_1580_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v_a_1578_);
v___x_1583_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
return v___x_1583_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___boxed(lean_object* v_ws_1603_, lean_object* v_toUpdate_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_){
_start:
{
lean_object* v_res_1608_; 
v_res_1608_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest(v_ws_1603_, v_toUpdate_1604_, v_a_1605_, v_a_1606_);
lean_dec_ref(v_a_1606_);
lean_dec_ref(v_ws_1603_);
return v_res_1608_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0(lean_object* v_as_1609_, size_t v_sz_1610_, size_t v_i_1611_, lean_object* v_b_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_){
_start:
{
lean_object* v___x_1616_; 
v___x_1616_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(v_as_1609_, v_sz_1610_, v_i_1611_, v_b_1612_, v___y_1613_);
return v___x_1616_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___boxed(lean_object* v_as_1617_, lean_object* v_sz_1618_, lean_object* v_i_1619_, lean_object* v_b_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_){
_start:
{
size_t v_sz_boxed_1624_; size_t v_i_boxed_1625_; lean_object* v_res_1626_; 
v_sz_boxed_1624_ = lean_unbox_usize(v_sz_1618_);
lean_dec(v_sz_1618_);
v_i_boxed_1625_ = lean_unbox_usize(v_i_1619_);
lean_dec(v_i_1619_);
v_res_1626_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0(v_as_1617_, v_sz_boxed_1624_, v_i_boxed_1625_, v_b_1620_, v___y_1621_, v___y_1622_);
lean_dec_ref(v___y_1622_);
lean_dec_ref(v_as_1617_);
return v_res_1626_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4(lean_object* v_toUpdate_1627_, lean_object* v_as_1628_, size_t v_i_1629_, size_t v_stop_1630_, lean_object* v_b_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_){
_start:
{
lean_object* v___x_1635_; 
v___x_1635_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_1627_, v_as_1628_, v_i_1629_, v_stop_1630_, v_b_1631_, v___y_1632_);
return v___x_1635_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___boxed(lean_object* v_toUpdate_1636_, lean_object* v_as_1637_, lean_object* v_i_1638_, lean_object* v_stop_1639_, lean_object* v_b_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_){
_start:
{
size_t v_i_boxed_1644_; size_t v_stop_boxed_1645_; lean_object* v_res_1646_; 
v_i_boxed_1644_ = lean_unbox_usize(v_i_1638_);
lean_dec(v_i_1638_);
v_stop_boxed_1645_ = lean_unbox_usize(v_stop_1639_);
lean_dec(v_stop_1639_);
v_res_1646_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4(v_toUpdate_1636_, v_as_1637_, v_i_boxed_1644_, v_stop_boxed_1645_, v_b_1640_, v___y_1641_, v___y_1642_);
lean_dec_ref(v___y_1642_);
lean_dec_ref(v_as_1637_);
lean_dec(v_toUpdate_1636_);
return v_res_1646_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(lean_object* v_dep_1647_, lean_object* v_as_1648_, size_t v_i_1649_, size_t v_stop_1650_, lean_object* v_b_1651_, lean_object* v___y_1652_){
_start:
{
lean_object* v_fst_1655_; lean_object* v_snd_1656_; lean_object* v___y_1661_; lean_object* v_name_1662_; uint8_t v___x_1665_; 
v___x_1665_ = lean_usize_dec_eq(v_i_1649_, v_stop_1650_);
if (v___x_1665_ == 0)
{
lean_object* v___x_1666_; lean_object* v_name_1667_; lean_object* v_scope_1668_; lean_object* v_configFile_1669_; lean_object* v_manifestFile_x3f_1670_; lean_object* v_src_1671_; lean_object* v___x_1673_; uint8_t v_isShared_1674_; uint8_t v_isSharedCheck_1698_; 
v___x_1666_ = lean_array_uget(v_as_1648_, v_i_1649_);
v_name_1667_ = lean_ctor_get(v___x_1666_, 0);
v_scope_1668_ = lean_ctor_get(v___x_1666_, 1);
v_configFile_1669_ = lean_ctor_get(v___x_1666_, 2);
v_manifestFile_x3f_1670_ = lean_ctor_get(v___x_1666_, 3);
v_src_1671_ = lean_ctor_get(v___x_1666_, 4);
v_isSharedCheck_1698_ = !lean_is_exclusive(v___x_1666_);
if (v_isSharedCheck_1698_ == 0)
{
v___x_1673_ = v___x_1666_;
v_isShared_1674_ = v_isSharedCheck_1698_;
goto v_resetjp_1672_;
}
else
{
lean_inc(v_src_1671_);
lean_inc(v_manifestFile_x3f_1670_);
lean_inc(v_configFile_1669_);
lean_inc(v_scope_1668_);
lean_inc(v_name_1667_);
lean_dec(v___x_1666_);
v___x_1673_ = lean_box(0);
v_isShared_1674_ = v_isSharedCheck_1698_;
goto v_resetjp_1672_;
}
v_resetjp_1672_:
{
uint8_t v___x_1675_; 
v___x_1675_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_name_1667_, v___y_1652_);
if (v___x_1675_ == 0)
{
uint8_t v___x_1676_; 
v___x_1676_ = 1;
if (lean_obj_tag(v_src_1671_) == 0)
{
uint8_t v_copy_1677_; 
v_copy_1677_ = lean_ctor_get_uint8(v_src_1671_, sizeof(void*)*1);
if (v_copy_1677_ == 0)
{
lean_object* v_dir_1678_; lean_object* v___x_1680_; uint8_t v_isShared_1681_; uint8_t v_isSharedCheck_1690_; 
v_dir_1678_ = lean_ctor_get(v_src_1671_, 0);
v_isSharedCheck_1690_ = !lean_is_exclusive(v_src_1671_);
if (v_isSharedCheck_1690_ == 0)
{
v___x_1680_ = v_src_1671_;
v_isShared_1681_ = v_isSharedCheck_1690_;
goto v_resetjp_1679_;
}
else
{
lean_inc(v_dir_1678_);
lean_dec(v_src_1671_);
v___x_1680_ = lean_box(0);
v_isShared_1681_ = v_isSharedCheck_1690_;
goto v_resetjp_1679_;
}
v_resetjp_1679_:
{
lean_object* v_relPkgDir_1682_; lean_object* v___x_1683_; lean_object* v___x_1685_; 
v_relPkgDir_1682_ = lean_ctor_get(v_dep_1647_, 1);
lean_inc_ref(v_relPkgDir_1682_);
v___x_1683_ = l_Lake_joinRelative(v_relPkgDir_1682_, v_dir_1678_);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 0, v___x_1683_);
v___x_1685_ = v___x_1680_;
goto v_reusejp_1684_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v___x_1683_);
lean_ctor_set_uint8(v_reuseFailAlloc_1689_, sizeof(void*)*1, v_copy_1677_);
v___x_1685_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1684_;
}
v_reusejp_1684_:
{
lean_object* v___x_1687_; 
lean_inc(v_name_1667_);
if (v_isShared_1674_ == 0)
{
lean_ctor_set(v___x_1673_, 4, v___x_1685_);
v___x_1687_ = v___x_1673_;
goto v_reusejp_1686_;
}
else
{
lean_object* v_reuseFailAlloc_1688_; 
v_reuseFailAlloc_1688_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1688_, 0, v_name_1667_);
lean_ctor_set(v_reuseFailAlloc_1688_, 1, v_scope_1668_);
lean_ctor_set(v_reuseFailAlloc_1688_, 2, v_configFile_1669_);
lean_ctor_set(v_reuseFailAlloc_1688_, 3, v_manifestFile_x3f_1670_);
lean_ctor_set(v_reuseFailAlloc_1688_, 4, v___x_1685_);
v___x_1687_ = v_reuseFailAlloc_1688_;
goto v_reusejp_1686_;
}
v_reusejp_1686_:
{
lean_ctor_set_uint8(v___x_1687_, sizeof(void*)*5, v___x_1676_);
v___y_1661_ = v___x_1687_;
v_name_1662_ = v_name_1667_;
goto v___jp_1660_;
}
}
}
}
else
{
lean_object* v___x_1692_; 
lean_inc(v_name_1667_);
if (v_isShared_1674_ == 0)
{
v___x_1692_ = v___x_1673_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v_name_1667_);
lean_ctor_set(v_reuseFailAlloc_1693_, 1, v_scope_1668_);
lean_ctor_set(v_reuseFailAlloc_1693_, 2, v_configFile_1669_);
lean_ctor_set(v_reuseFailAlloc_1693_, 3, v_manifestFile_x3f_1670_);
lean_ctor_set(v_reuseFailAlloc_1693_, 4, v_src_1671_);
v___x_1692_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
lean_ctor_set_uint8(v___x_1692_, sizeof(void*)*5, v___x_1676_);
v___y_1661_ = v___x_1692_;
v_name_1662_ = v_name_1667_;
goto v___jp_1660_;
}
}
}
else
{
lean_object* v___x_1695_; 
lean_inc(v_name_1667_);
if (v_isShared_1674_ == 0)
{
v___x_1695_ = v___x_1673_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v_name_1667_);
lean_ctor_set(v_reuseFailAlloc_1696_, 1, v_scope_1668_);
lean_ctor_set(v_reuseFailAlloc_1696_, 2, v_configFile_1669_);
lean_ctor_set(v_reuseFailAlloc_1696_, 3, v_manifestFile_x3f_1670_);
lean_ctor_set(v_reuseFailAlloc_1696_, 4, v_src_1671_);
v___x_1695_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
lean_ctor_set_uint8(v___x_1695_, sizeof(void*)*5, v___x_1676_);
v___y_1661_ = v___x_1695_;
v_name_1662_ = v_name_1667_;
goto v___jp_1660_;
}
}
}
else
{
lean_object* v___x_1697_; 
lean_del_object(v___x_1673_);
lean_dec_ref(v_src_1671_);
lean_dec(v_manifestFile_x3f_1670_);
lean_dec_ref(v_configFile_1669_);
lean_dec_ref(v_scope_1668_);
lean_dec(v_name_1667_);
v___x_1697_ = lean_box(0);
v_fst_1655_ = v___x_1697_;
v_snd_1656_ = v___y_1652_;
goto v___jp_1654_;
}
}
}
else
{
lean_object* v___x_1699_; lean_object* v___x_1700_; 
lean_dec_ref(v_dep_1647_);
v___x_1699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1699_, 0, v_b_1651_);
lean_ctor_set(v___x_1699_, 1, v___y_1652_);
v___x_1700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1700_, 0, v___x_1699_);
return v___x_1700_;
}
v___jp_1654_:
{
size_t v___x_1657_; size_t v___x_1658_; 
v___x_1657_ = ((size_t)1ULL);
v___x_1658_ = lean_usize_add(v_i_1649_, v___x_1657_);
v_i_1649_ = v___x_1658_;
v_b_1651_ = v_fst_1655_;
v___y_1652_ = v_snd_1656_;
goto _start;
}
v___jp_1660_:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; 
v___x_1663_ = lean_box(0);
v___x_1664_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1662_, v___y_1661_, v___y_1652_);
v_fst_1655_ = v___x_1663_;
v_snd_1656_ = v___x_1664_;
goto v___jp_1654_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg___boxed(lean_object* v_dep_1701_, lean_object* v_as_1702_, lean_object* v_i_1703_, lean_object* v_stop_1704_, lean_object* v_b_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_){
_start:
{
size_t v_i_boxed_1708_; size_t v_stop_boxed_1709_; lean_object* v_res_1710_; 
v_i_boxed_1708_ = lean_unbox_usize(v_i_1703_);
lean_dec(v_i_1703_);
v_stop_boxed_1709_ = lean_unbox_usize(v_stop_1704_);
lean_dec(v_stop_1704_);
v_res_1710_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1701_, v_as_1702_, v_i_boxed_1708_, v_stop_boxed_1709_, v_b_1705_, v___y_1706_);
lean_dec_ref(v_as_1702_);
return v_res_1710_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(lean_object* v_dep_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_){
_start:
{
lean_object* v_manifestEntry_1717_; lean_object* v_pkgDir_1718_; lean_object* v_name_1719_; lean_object* v_manifestFile_x3f_1720_; lean_object* v___y_1722_; lean_object* v_fst_1723_; lean_object* v_snd_1724_; lean_object* v___y_1773_; lean_object* v___y_1774_; lean_object* v___y_1775_; lean_object* v_val_1776_; lean_object* v___y_1792_; 
v_manifestEntry_1717_ = lean_ctor_get(v_dep_1713_, 4);
v_pkgDir_1718_ = lean_ctor_get(v_dep_1713_, 0);
v_name_1719_ = lean_ctor_get(v_manifestEntry_1717_, 0);
v_manifestFile_x3f_1720_ = lean_ctor_get(v_manifestEntry_1717_, 3);
if (lean_obj_tag(v_manifestFile_x3f_1720_) == 0)
{
lean_object* v___x_1812_; lean_object* v___x_1813_; 
v___x_1812_ = l_Lake_defaultManifestFile;
lean_inc_ref(v_pkgDir_1718_);
v___x_1813_ = l_Lake_joinRelative(v_pkgDir_1718_, v___x_1812_);
v___y_1792_ = v___x_1813_;
goto v___jp_1791_;
}
else
{
lean_object* v_val_1814_; lean_object* v___x_1815_; 
v_val_1814_ = lean_ctor_get(v_manifestFile_x3f_1720_, 0);
lean_inc(v_val_1814_);
lean_inc_ref(v_pkgDir_1718_);
v___x_1815_ = l_Lake_joinRelative(v_pkgDir_1718_, v_val_1814_);
v___y_1792_ = v___x_1815_;
goto v___jp_1791_;
}
v___jp_1721_:
{
if (lean_obj_tag(v_fst_1723_) == 0)
{
lean_object* v_a_1725_; lean_object* v___x_1727_; uint8_t v_isShared_1728_; uint8_t v_isSharedCheck_1754_; 
lean_inc(v_name_1719_);
lean_dec_ref(v_dep_1713_);
v_a_1725_ = lean_ctor_get(v_fst_1723_, 0);
v_isSharedCheck_1754_ = !lean_is_exclusive(v_fst_1723_);
if (v_isSharedCheck_1754_ == 0)
{
v___x_1727_ = v_fst_1723_;
v_isShared_1728_ = v_isSharedCheck_1754_;
goto v_resetjp_1726_;
}
else
{
lean_inc(v_a_1725_);
lean_dec(v_fst_1723_);
v___x_1727_ = lean_box(0);
v_isShared_1728_ = v_isSharedCheck_1754_;
goto v_resetjp_1726_;
}
v_resetjp_1726_:
{
if (lean_obj_tag(v_a_1725_) == 11)
{
uint8_t v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; uint8_t v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1739_; 
lean_dec_ref_known(v_a_1725_, 2);
v___x_1729_ = 0;
v___x_1730_ = l_Lean_Name_toString(v_name_1719_, v___x_1729_);
v___x_1731_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0));
v___x_1732_ = lean_string_append(v___x_1730_, v___x_1731_);
v___x_1733_ = lean_string_append(v___x_1732_, v___y_1722_);
lean_dec_ref(v___y_1722_);
v___x_1734_ = 2;
v___x_1735_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1735_, 0, v___x_1733_);
lean_ctor_set_uint8(v___x_1735_, sizeof(void*)*1, v___x_1734_);
lean_inc_ref(v_a_1715_);
v___x_1736_ = lean_apply_2(v_a_1715_, v___x_1735_, lean_box(0));
v___x_1737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1737_, 0, v___x_1736_);
lean_ctor_set(v___x_1737_, 1, v_snd_1724_);
if (v_isShared_1728_ == 0)
{
lean_ctor_set(v___x_1727_, 0, v___x_1737_);
v___x_1739_ = v___x_1727_;
goto v_reusejp_1738_;
}
else
{
lean_object* v_reuseFailAlloc_1740_; 
v_reuseFailAlloc_1740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1740_, 0, v___x_1737_);
v___x_1739_ = v_reuseFailAlloc_1740_;
goto v_reusejp_1738_;
}
v_reusejp_1738_:
{
return v___x_1739_;
}
}
else
{
uint8_t v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; uint8_t v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1752_; 
lean_dec_ref(v___y_1722_);
v___x_1741_ = 0;
v___x_1742_ = l_Lean_Name_toString(v_name_1719_, v___x_1741_);
v___x_1743_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1));
v___x_1744_ = lean_string_append(v___x_1742_, v___x_1743_);
v___x_1745_ = lean_io_error_to_string(v_a_1725_);
v___x_1746_ = lean_string_append(v___x_1744_, v___x_1745_);
lean_dec_ref(v___x_1745_);
v___x_1747_ = 2;
v___x_1748_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1748_, 0, v___x_1746_);
lean_ctor_set_uint8(v___x_1748_, sizeof(void*)*1, v___x_1747_);
lean_inc_ref(v_a_1715_);
v___x_1749_ = lean_apply_2(v_a_1715_, v___x_1748_, lean_box(0));
v___x_1750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1750_, 0, v___x_1749_);
lean_ctor_set(v___x_1750_, 1, v_snd_1724_);
if (v_isShared_1728_ == 0)
{
lean_ctor_set(v___x_1727_, 0, v___x_1750_);
v___x_1752_ = v___x_1727_;
goto v_reusejp_1751_;
}
else
{
lean_object* v_reuseFailAlloc_1753_; 
v_reuseFailAlloc_1753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1753_, 0, v___x_1750_);
v___x_1752_ = v_reuseFailAlloc_1753_;
goto v_reusejp_1751_;
}
v_reusejp_1751_:
{
return v___x_1752_;
}
}
}
}
else
{
lean_object* v_a_1755_; lean_object* v___x_1757_; uint8_t v_isShared_1758_; uint8_t v_isSharedCheck_1771_; 
lean_dec_ref(v___y_1722_);
v_a_1755_ = lean_ctor_get(v_fst_1723_, 0);
v_isSharedCheck_1771_ = !lean_is_exclusive(v_fst_1723_);
if (v_isSharedCheck_1771_ == 0)
{
v___x_1757_ = v_fst_1723_;
v_isShared_1758_ = v_isSharedCheck_1771_;
goto v_resetjp_1756_;
}
else
{
lean_inc(v_a_1755_);
lean_dec(v_fst_1723_);
v___x_1757_ = lean_box(0);
v_isShared_1758_ = v_isSharedCheck_1771_;
goto v_resetjp_1756_;
}
v_resetjp_1756_:
{
lean_object* v_packages_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; uint8_t v___x_1763_; 
v_packages_1759_ = lean_ctor_get(v_a_1755_, 3);
lean_inc_ref(v_packages_1759_);
lean_dec(v_a_1755_);
v___x_1760_ = lean_unsigned_to_nat(0u);
v___x_1761_ = lean_array_get_size(v_packages_1759_);
v___x_1762_ = lean_box(0);
v___x_1763_ = lean_nat_dec_lt(v___x_1760_, v___x_1761_);
if (v___x_1763_ == 0)
{
lean_object* v___x_1764_; lean_object* v___x_1766_; 
lean_dec_ref(v_packages_1759_);
lean_dec_ref(v_dep_1713_);
v___x_1764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1764_, 0, v___x_1762_);
lean_ctor_set(v___x_1764_, 1, v_snd_1724_);
if (v_isShared_1758_ == 0)
{
lean_ctor_set_tag(v___x_1757_, 0);
lean_ctor_set(v___x_1757_, 0, v___x_1764_);
v___x_1766_ = v___x_1757_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v___x_1764_);
v___x_1766_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1765_;
}
v_reusejp_1765_:
{
return v___x_1766_;
}
}
else
{
size_t v___x_1768_; size_t v___x_1769_; lean_object* v___x_1770_; 
lean_del_object(v___x_1757_);
v___x_1768_ = ((size_t)0ULL);
v___x_1769_ = lean_usize_of_nat(v___x_1761_);
v___x_1770_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1713_, v_packages_1759_, v___x_1768_, v___x_1769_, v___x_1762_, v_snd_1724_);
lean_dec_ref(v_packages_1759_);
return v___x_1770_;
}
}
}
}
v___jp_1772_:
{
lean_object* v___x_1777_; uint8_t v___x_1778_; 
v___x_1777_ = lean_array_get_size(v___y_1773_);
v___x_1778_ = lean_nat_dec_lt(v___y_1775_, v___x_1777_);
if (v___x_1778_ == 0)
{
v___y_1722_ = v___y_1774_;
v_fst_1723_ = v_val_1776_;
v_snd_1724_ = v_a_1714_;
goto v___jp_1721_;
}
else
{
lean_object* v___x_1779_; size_t v___x_1780_; size_t v___x_1781_; lean_object* v___x_1782_; 
v___x_1779_ = lean_box(0);
v___x_1780_ = ((size_t)0ULL);
v___x_1781_ = lean_usize_of_nat(v___x_1777_);
v___x_1782_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_1773_, v___x_1780_, v___x_1781_, v___x_1779_, v_a_1715_);
if (lean_obj_tag(v___x_1782_) == 0)
{
lean_dec_ref_known(v___x_1782_, 1);
v___y_1722_ = v___y_1774_;
v_fst_1723_ = v_val_1776_;
v_snd_1724_ = v_a_1714_;
goto v___jp_1721_;
}
else
{
lean_object* v_a_1783_; lean_object* v___x_1785_; uint8_t v_isShared_1786_; uint8_t v_isSharedCheck_1790_; 
lean_dec_ref(v_val_1776_);
lean_dec_ref(v___y_1774_);
lean_dec(v_a_1714_);
lean_dec_ref(v_dep_1713_);
v_a_1783_ = lean_ctor_get(v___x_1782_, 0);
v_isSharedCheck_1790_ = !lean_is_exclusive(v___x_1782_);
if (v_isSharedCheck_1790_ == 0)
{
v___x_1785_ = v___x_1782_;
v_isShared_1786_ = v_isSharedCheck_1790_;
goto v_resetjp_1784_;
}
else
{
lean_inc(v_a_1783_);
lean_dec(v___x_1782_);
v___x_1785_ = lean_box(0);
v_isShared_1786_ = v_isSharedCheck_1790_;
goto v_resetjp_1784_;
}
v_resetjp_1784_:
{
lean_object* v___x_1788_; 
if (v_isShared_1786_ == 0)
{
v___x_1788_ = v___x_1785_;
goto v_reusejp_1787_;
}
else
{
lean_object* v_reuseFailAlloc_1789_; 
v_reuseFailAlloc_1789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1789_, 0, v_a_1783_);
v___x_1788_ = v_reuseFailAlloc_1789_;
goto v_reusejp_1787_;
}
v_reusejp_1787_:
{
return v___x_1788_;
}
}
}
}
}
v___jp_1791_:
{
lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; 
v___x_1793_ = lean_unsigned_to_nat(0u);
v___x_1794_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___y_1792_);
v___x_1795_ = l_Lake_Manifest_load(v___y_1792_);
if (lean_obj_tag(v___x_1795_) == 0)
{
lean_object* v_a_1796_; lean_object* v___x_1798_; uint8_t v_isShared_1799_; uint8_t v_isSharedCheck_1803_; 
v_a_1796_ = lean_ctor_get(v___x_1795_, 0);
v_isSharedCheck_1803_ = !lean_is_exclusive(v___x_1795_);
if (v_isSharedCheck_1803_ == 0)
{
v___x_1798_ = v___x_1795_;
v_isShared_1799_ = v_isSharedCheck_1803_;
goto v_resetjp_1797_;
}
else
{
lean_inc(v_a_1796_);
lean_dec(v___x_1795_);
v___x_1798_ = lean_box(0);
v_isShared_1799_ = v_isSharedCheck_1803_;
goto v_resetjp_1797_;
}
v_resetjp_1797_:
{
lean_object* v___x_1801_; 
if (v_isShared_1799_ == 0)
{
lean_ctor_set_tag(v___x_1798_, 1);
v___x_1801_ = v___x_1798_;
goto v_reusejp_1800_;
}
else
{
lean_object* v_reuseFailAlloc_1802_; 
v_reuseFailAlloc_1802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1802_, 0, v_a_1796_);
v___x_1801_ = v_reuseFailAlloc_1802_;
goto v_reusejp_1800_;
}
v_reusejp_1800_:
{
v___y_1773_ = v___x_1794_;
v___y_1774_ = v___y_1792_;
v___y_1775_ = v___x_1793_;
v_val_1776_ = v___x_1801_;
goto v___jp_1772_;
}
}
}
else
{
lean_object* v_a_1804_; lean_object* v___x_1806_; uint8_t v_isShared_1807_; uint8_t v_isSharedCheck_1811_; 
v_a_1804_ = lean_ctor_get(v___x_1795_, 0);
v_isSharedCheck_1811_ = !lean_is_exclusive(v___x_1795_);
if (v_isSharedCheck_1811_ == 0)
{
v___x_1806_ = v___x_1795_;
v_isShared_1807_ = v_isSharedCheck_1811_;
goto v_resetjp_1805_;
}
else
{
lean_inc(v_a_1804_);
lean_dec(v___x_1795_);
v___x_1806_ = lean_box(0);
v_isShared_1807_ = v_isSharedCheck_1811_;
goto v_resetjp_1805_;
}
v_resetjp_1805_:
{
lean_object* v___x_1809_; 
if (v_isShared_1807_ == 0)
{
lean_ctor_set_tag(v___x_1806_, 0);
v___x_1809_ = v___x_1806_;
goto v_reusejp_1808_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v_a_1804_);
v___x_1809_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1808_;
}
v_reusejp_1808_:
{
v___y_1773_ = v___x_1794_;
v___y_1774_ = v___y_1792_;
v___y_1775_ = v___x_1793_;
v_val_1776_ = v___x_1809_;
goto v___jp_1772_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___boxed(lean_object* v_dep_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_){
_start:
{
lean_object* v_res_1820_; 
v_res_1820_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v_dep_1816_, v_a_1817_, v_a_1818_);
lean_dec_ref(v_a_1818_);
return v_res_1820_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0(lean_object* v_dep_1821_, lean_object* v_as_1822_, size_t v_i_1823_, size_t v_stop_1824_, lean_object* v_b_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_){
_start:
{
lean_object* v___x_1829_; 
v___x_1829_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1821_, v_as_1822_, v_i_1823_, v_stop_1824_, v_b_1825_, v___y_1826_);
return v___x_1829_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___boxed(lean_object* v_dep_1830_, lean_object* v_as_1831_, lean_object* v_i_1832_, lean_object* v_stop_1833_, lean_object* v_b_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_){
_start:
{
size_t v_i_boxed_1838_; size_t v_stop_boxed_1839_; lean_object* v_res_1840_; 
v_i_boxed_1838_ = lean_unbox_usize(v_i_1832_);
lean_dec(v_i_1832_);
v_stop_boxed_1839_ = lean_unbox_usize(v_stop_1833_);
lean_dec(v_stop_1833_);
v_res_1840_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0(v_dep_1830_, v_as_1831_, v_i_boxed_1838_, v_stop_boxed_1839_, v_b_1834_, v___y_1835_, v___y_1836_);
lean_dec_ref(v___y_1836_);
lean_dec_ref(v_as_1831_);
return v_res_1840_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(lean_object* v_ws_1842_, lean_object* v_pkg_1843_, lean_object* v_dep_1844_, lean_object* v_a_1845_, lean_object* v_a_1846_){
_start:
{
uint8_t v___y_1849_; lean_object* v___y_1850_; lean_object* v_name_1880_; lean_object* v___x_1881_; 
v_name_1880_ = lean_ctor_get(v_dep_1844_, 0);
v___x_1881_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_1845_, v_name_1880_);
if (lean_obj_tag(v___x_1881_) == 1)
{
lean_object* v_val_1882_; lean_object* v_lakeEnv_1883_; lean_object* v_packages_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v_config_1887_; lean_object* v_dir_1888_; lean_object* v_toWorkspaceConfig_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; 
lean_dec_ref(v_dep_1844_);
lean_dec_ref(v_pkg_1843_);
v_val_1882_ = lean_ctor_get(v___x_1881_, 0);
lean_inc(v_val_1882_);
lean_dec_ref_known(v___x_1881_, 1);
v_lakeEnv_1883_ = lean_ctor_get(v_ws_1842_, 0);
lean_inc_ref(v_lakeEnv_1883_);
v_packages_1884_ = lean_ctor_get(v_ws_1842_, 4);
lean_inc_ref(v_packages_1884_);
lean_dec_ref(v_ws_1842_);
v___x_1885_ = lean_unsigned_to_nat(0u);
v___x_1886_ = lean_array_fget(v_packages_1884_, v___x_1885_);
lean_dec_ref(v_packages_1884_);
v_config_1887_ = lean_ctor_get(v___x_1886_, 6);
lean_inc_ref(v_config_1887_);
v_dir_1888_ = lean_ctor_get(v___x_1886_, 4);
lean_inc_ref(v_dir_1888_);
lean_dec(v___x_1886_);
v_toWorkspaceConfig_1889_ = lean_ctor_get(v_config_1887_, 0);
lean_inc_ref(v_toWorkspaceConfig_1889_);
lean_dec_ref(v_config_1887_);
v___x_1890_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1889_);
v___x_1891_ = l_Lake_PackageEntry_materialize(v_val_1882_, v_lakeEnv_1883_, v_dir_1888_, v___x_1890_, v_a_1846_);
lean_dec_ref(v_lakeEnv_1883_);
if (lean_obj_tag(v___x_1891_) == 0)
{
lean_object* v_a_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1900_; 
v_a_1892_ = lean_ctor_get(v___x_1891_, 0);
v_isSharedCheck_1900_ = !lean_is_exclusive(v___x_1891_);
if (v_isSharedCheck_1900_ == 0)
{
v___x_1894_ = v___x_1891_;
v_isShared_1895_ = v_isSharedCheck_1900_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_a_1892_);
lean_dec(v___x_1891_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1900_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v___x_1896_; lean_object* v___x_1898_; 
v___x_1896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1896_, 0, v_a_1892_);
lean_ctor_set(v___x_1896_, 1, v_a_1845_);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 0, v___x_1896_);
v___x_1898_ = v___x_1894_;
goto v_reusejp_1897_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v___x_1896_);
v___x_1898_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1897_;
}
v_reusejp_1897_:
{
return v___x_1898_;
}
}
}
else
{
lean_object* v_a_1901_; lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1908_; 
lean_dec(v_a_1845_);
v_a_1901_ = lean_ctor_get(v___x_1891_, 0);
v_isSharedCheck_1908_ = !lean_is_exclusive(v___x_1891_);
if (v_isSharedCheck_1908_ == 0)
{
v___x_1903_ = v___x_1891_;
v_isShared_1904_ = v_isSharedCheck_1908_;
goto v_resetjp_1902_;
}
else
{
lean_inc(v_a_1901_);
lean_dec(v___x_1891_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1908_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v___x_1906_; 
if (v_isShared_1904_ == 0)
{
v___x_1906_ = v___x_1903_;
goto v_reusejp_1905_;
}
else
{
lean_object* v_reuseFailAlloc_1907_; 
v_reuseFailAlloc_1907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1907_, 0, v_a_1901_);
v___x_1906_ = v_reuseFailAlloc_1907_;
goto v_reusejp_1905_;
}
v_reusejp_1905_:
{
return v___x_1906_;
}
}
}
}
else
{
lean_object* v_wsIdx_1909_; lean_object* v_relDir_1910_; uint8_t v___y_1912_; lean_object* v___x_1916_; uint8_t v___x_1917_; 
lean_dec(v___x_1881_);
v_wsIdx_1909_ = lean_ctor_get(v_pkg_1843_, 0);
lean_inc(v_wsIdx_1909_);
v_relDir_1910_ = lean_ctor_get(v_pkg_1843_, 5);
lean_inc_ref(v_relDir_1910_);
lean_dec_ref(v_pkg_1843_);
v___x_1916_ = lean_unsigned_to_nat(0u);
v___x_1917_ = lean_nat_dec_eq(v_wsIdx_1909_, v___x_1916_);
lean_dec(v_wsIdx_1909_);
if (v___x_1917_ == 0)
{
uint8_t v___x_1918_; 
v___x_1918_ = 1;
v___y_1912_ = v___x_1918_;
goto v___jp_1911_;
}
else
{
uint8_t v___x_1919_; 
v___x_1919_ = 0;
v___y_1912_ = v___x_1919_;
goto v___jp_1911_;
}
v___jp_1911_:
{
lean_object* v___x_1913_; uint8_t v___x_1914_; 
v___x_1913_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0));
v___x_1914_ = lean_string_dec_eq(v_relDir_1910_, v___x_1913_);
if (v___x_1914_ == 0)
{
lean_object* v___x_1915_; 
v___x_1915_ = l_Lake_joinRelative(v_relDir_1910_, v___x_1913_);
v___y_1849_ = v___y_1912_;
v___y_1850_ = v___x_1915_;
goto v___jp_1848_;
}
else
{
v___y_1849_ = v___y_1912_;
v___y_1850_ = v_relDir_1910_;
goto v___jp_1848_;
}
}
}
v___jp_1848_:
{
lean_object* v_lakeEnv_1851_; lean_object* v_packages_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v_config_1855_; lean_object* v_dir_1856_; lean_object* v_toWorkspaceConfig_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; 
v_lakeEnv_1851_ = lean_ctor_get(v_ws_1842_, 0);
lean_inc_ref(v_lakeEnv_1851_);
v_packages_1852_ = lean_ctor_get(v_ws_1842_, 4);
lean_inc_ref(v_packages_1852_);
lean_dec_ref(v_ws_1842_);
v___x_1853_ = lean_unsigned_to_nat(0u);
v___x_1854_ = lean_array_fget(v_packages_1852_, v___x_1853_);
lean_dec_ref(v_packages_1852_);
v_config_1855_ = lean_ctor_get(v___x_1854_, 6);
lean_inc_ref(v_config_1855_);
v_dir_1856_ = lean_ctor_get(v___x_1854_, 4);
lean_inc_ref(v_dir_1856_);
lean_dec(v___x_1854_);
v_toWorkspaceConfig_1857_ = lean_ctor_get(v_config_1855_, 0);
lean_inc_ref(v_toWorkspaceConfig_1857_);
lean_dec_ref(v_config_1855_);
v___x_1858_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1857_);
v___x_1859_ = l_Lake_Dependency_materialize(v_dep_1844_, v___y_1849_, v_lakeEnv_1851_, v_dir_1856_, v___x_1858_, v___y_1850_, v_a_1846_);
if (lean_obj_tag(v___x_1859_) == 0)
{
lean_object* v_a_1860_; lean_object* v___x_1862_; uint8_t v_isShared_1863_; uint8_t v_isSharedCheck_1871_; 
v_a_1860_ = lean_ctor_get(v___x_1859_, 0);
v_isSharedCheck_1871_ = !lean_is_exclusive(v___x_1859_);
if (v_isSharedCheck_1871_ == 0)
{
v___x_1862_ = v___x_1859_;
v_isShared_1863_ = v_isSharedCheck_1871_;
goto v_resetjp_1861_;
}
else
{
lean_inc(v_a_1860_);
lean_dec(v___x_1859_);
v___x_1862_ = lean_box(0);
v_isShared_1863_ = v_isSharedCheck_1871_;
goto v_resetjp_1861_;
}
v_resetjp_1861_:
{
lean_object* v_manifestEntry_1864_; lean_object* v_name_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1869_; 
v_manifestEntry_1864_ = lean_ctor_get(v_a_1860_, 4);
v_name_1865_ = lean_ctor_get(v_manifestEntry_1864_, 0);
lean_inc_ref(v_manifestEntry_1864_);
lean_inc(v_name_1865_);
v___x_1866_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1865_, v_manifestEntry_1864_, v_a_1845_);
v___x_1867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1867_, 0, v_a_1860_);
lean_ctor_set(v___x_1867_, 1, v___x_1866_);
if (v_isShared_1863_ == 0)
{
lean_ctor_set(v___x_1862_, 0, v___x_1867_);
v___x_1869_ = v___x_1862_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v___x_1867_);
v___x_1869_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
return v___x_1869_;
}
}
}
else
{
lean_object* v_a_1872_; lean_object* v___x_1874_; uint8_t v_isShared_1875_; uint8_t v_isSharedCheck_1879_; 
lean_dec(v_a_1845_);
v_a_1872_ = lean_ctor_get(v___x_1859_, 0);
v_isSharedCheck_1879_ = !lean_is_exclusive(v___x_1859_);
if (v_isSharedCheck_1879_ == 0)
{
v___x_1874_ = v___x_1859_;
v_isShared_1875_ = v_isSharedCheck_1879_;
goto v_resetjp_1873_;
}
else
{
lean_inc(v_a_1872_);
lean_dec(v___x_1859_);
v___x_1874_ = lean_box(0);
v_isShared_1875_ = v_isSharedCheck_1879_;
goto v_resetjp_1873_;
}
v_resetjp_1873_:
{
lean_object* v___x_1877_; 
if (v_isShared_1875_ == 0)
{
v___x_1877_ = v___x_1874_;
goto v_reusejp_1876_;
}
else
{
lean_object* v_reuseFailAlloc_1878_; 
v_reuseFailAlloc_1878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1878_, 0, v_a_1872_);
v___x_1877_ = v_reuseFailAlloc_1878_;
goto v_reusejp_1876_;
}
v_reusejp_1876_:
{
return v___x_1877_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___boxed(lean_object* v_ws_1920_, lean_object* v_pkg_1921_, lean_object* v_dep_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_, lean_object* v_a_1925_){
_start:
{
lean_object* v_res_1926_; 
v_res_1926_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_1920_, v_pkg_1921_, v_dep_1922_, v_a_1923_, v_a_1924_);
lean_dec_ref(v_a_1924_);
return v_res_1926_;
}
}
static uint32_t _init_l_Lake_restartCode(void){
_start:
{
uint32_t v___x_1927_; 
v___x_1927_ = 4;
return v___x_1927_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace(lean_object* v_src_1928_, lean_object* v_tc_x3f_1929_, uint8_t v_fixed_1930_, lean_object* v_self_1931_){
_start:
{
lean_object* v_clashes_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1939_; 
v_clashes_1932_ = lean_ctor_get(v_self_1931_, 2);
v_isSharedCheck_1939_ = !lean_is_exclusive(v_self_1931_);
if (v_isSharedCheck_1939_ == 0)
{
lean_object* v_unused_1940_; lean_object* v_unused_1941_; 
v_unused_1940_ = lean_ctor_get(v_self_1931_, 1);
lean_dec(v_unused_1940_);
v_unused_1941_ = lean_ctor_get(v_self_1931_, 0);
lean_dec(v_unused_1941_);
v___x_1934_ = v_self_1931_;
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_clashes_1932_);
lean_dec(v_self_1931_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
lean_object* v___x_1937_; 
if (v_isShared_1935_ == 0)
{
lean_ctor_set(v___x_1934_, 1, v_tc_x3f_1929_);
lean_ctor_set(v___x_1934_, 0, v_src_1928_);
v___x_1937_ = v___x_1934_;
goto v_reusejp_1936_;
}
else
{
lean_object* v_reuseFailAlloc_1938_; 
v_reuseFailAlloc_1938_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1938_, 0, v_src_1928_);
lean_ctor_set(v_reuseFailAlloc_1938_, 1, v_tc_x3f_1929_);
lean_ctor_set(v_reuseFailAlloc_1938_, 2, v_clashes_1932_);
v___x_1937_ = v_reuseFailAlloc_1938_;
goto v_reusejp_1936_;
}
v_reusejp_1936_:
{
lean_ctor_set_uint8(v___x_1937_, sizeof(void*)*3, v_fixed_1930_);
return v___x_1937_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace___boxed(lean_object* v_src_1942_, lean_object* v_tc_x3f_1943_, lean_object* v_fixed_1944_, lean_object* v_self_1945_){
_start:
{
uint8_t v_fixed_boxed_1946_; lean_object* v_res_1947_; 
v_fixed_boxed_1946_ = lean_unbox(v_fixed_1944_);
v_res_1947_ = l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace(v_src_1942_, v_tc_x3f_1943_, v_fixed_boxed_1946_, v_self_1945_);
return v_res_1947_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash(lean_object* v_src_1948_, lean_object* v_ver_1949_, uint8_t v_fixed_1950_, lean_object* v_self_1951_){
_start:
{
lean_object* v_src_1952_; lean_object* v_tc_x3f_1953_; lean_object* v_clashes_1954_; uint8_t v_fixed_1955_; lean_object* v___x_1957_; uint8_t v_isShared_1958_; uint8_t v_isSharedCheck_1964_; 
v_src_1952_ = lean_ctor_get(v_self_1951_, 0);
v_tc_x3f_1953_ = lean_ctor_get(v_self_1951_, 1);
v_clashes_1954_ = lean_ctor_get(v_self_1951_, 2);
v_fixed_1955_ = lean_ctor_get_uint8(v_self_1951_, sizeof(void*)*3);
v_isSharedCheck_1964_ = !lean_is_exclusive(v_self_1951_);
if (v_isSharedCheck_1964_ == 0)
{
v___x_1957_ = v_self_1951_;
v_isShared_1958_ = v_isSharedCheck_1964_;
goto v_resetjp_1956_;
}
else
{
lean_inc(v_clashes_1954_);
lean_inc(v_tc_x3f_1953_);
lean_inc(v_src_1952_);
lean_dec(v_self_1951_);
v___x_1957_ = lean_box(0);
v_isShared_1958_ = v_isSharedCheck_1964_;
goto v_resetjp_1956_;
}
v_resetjp_1956_:
{
lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1962_; 
v___x_1959_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1959_, 0, v_src_1948_);
lean_ctor_set(v___x_1959_, 1, v_ver_1949_);
lean_ctor_set_uint8(v___x_1959_, sizeof(void*)*2, v_fixed_1950_);
v___x_1960_ = lean_array_push(v_clashes_1954_, v___x_1959_);
if (v_isShared_1958_ == 0)
{
lean_ctor_set(v___x_1957_, 2, v___x_1960_);
v___x_1962_ = v___x_1957_;
goto v_reusejp_1961_;
}
else
{
lean_object* v_reuseFailAlloc_1963_; 
v_reuseFailAlloc_1963_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1963_, 0, v_src_1952_);
lean_ctor_set(v_reuseFailAlloc_1963_, 1, v_tc_x3f_1953_);
lean_ctor_set(v_reuseFailAlloc_1963_, 2, v___x_1960_);
lean_ctor_set_uint8(v_reuseFailAlloc_1963_, sizeof(void*)*3, v_fixed_1955_);
v___x_1962_ = v_reuseFailAlloc_1963_;
goto v_reusejp_1961_;
}
v_reusejp_1961_:
{
return v___x_1962_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash___boxed(lean_object* v_src_1965_, lean_object* v_ver_1966_, lean_object* v_fixed_1967_, lean_object* v_self_1968_){
_start:
{
uint8_t v_fixed_boxed_1969_; lean_object* v_res_1970_; 
v_fixed_boxed_1969_ = lean_unbox(v_fixed_1967_);
v_res_1970_ = l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash(v_src_1965_, v_ver_1966_, v_fixed_boxed_1969_, v_self_1968_);
return v_res_1970_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(lean_object* v___x_1975_, lean_object* v_as_1976_, size_t v_i_1977_, size_t v_stop_1978_, lean_object* v_b_1979_){
_start:
{
uint8_t v___x_1980_; 
v___x_1980_ = lean_usize_dec_eq(v_i_1977_, v_stop_1978_);
if (v___x_1980_ == 0)
{
lean_object* v___x_1981_; lean_object* v_src_1982_; lean_object* v_ver_1983_; uint8_t v_fixed_1984_; lean_object* v___x_1985_; uint8_t v___x_1986_; lean_object* v___y_1988_; lean_object* v___y_1989_; lean_object* v___y_1990_; lean_object* v___y_2001_; 
v___x_1981_ = lean_array_uget_borrowed(v_as_1976_, v_i_1977_);
v_src_1982_ = lean_ctor_get(v___x_1981_, 0);
v_ver_1983_ = lean_ctor_get(v___x_1981_, 1);
v_fixed_1984_ = lean_ctor_get_uint8(v___x_1981_, sizeof(void*)*2);
v___x_1985_ = lean_unsigned_to_nat(0u);
v___x_1986_ = lean_nat_dec_lt(v___x_1985_, v___x_1975_);
if (v_fixed_1984_ == 0)
{
lean_object* v___x_2005_; 
v___x_2005_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_2001_ = v___x_2005_;
goto v___jp_2000_;
}
else
{
lean_object* v___x_2006_; 
v___x_2006_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_2001_ = v___x_2006_;
goto v___jp_2000_;
}
v___jp_1987_:
{
lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; size_t v___x_1997_; size_t v___x_1998_; 
v___x_1991_ = lean_string_append(v___y_1989_, v___y_1990_);
lean_dec_ref(v___y_1990_);
v___x_1992_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_1993_ = lean_string_append(v___x_1991_, v___x_1992_);
lean_inc(v_src_1982_);
v___x_1994_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_src_1982_, v___x_1986_);
v___x_1995_ = lean_string_append(v___x_1993_, v___x_1994_);
lean_dec_ref(v___x_1994_);
v___x_1996_ = lean_string_append(v___x_1995_, v___y_1988_);
v___x_1997_ = ((size_t)1ULL);
v___x_1998_ = lean_usize_add(v_i_1977_, v___x_1997_);
v_i_1977_ = v___x_1998_;
v_b_1979_ = v___x_1996_;
goto _start;
}
v___jp_2000_:
{
lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v_toString_2004_; 
v___x_2002_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__1));
v___x_2003_ = lean_string_append(v_b_1979_, v___x_2002_);
v_toString_2004_ = lean_ctor_get(v_ver_1983_, 0);
lean_inc_ref(v_toString_2004_);
v___y_1988_ = v___y_2001_;
v___y_1989_ = v___x_2003_;
v___y_1990_ = v_toString_2004_;
goto v___jp_1987_;
}
}
else
{
return v_b_1979_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___boxed(lean_object* v___x_2007_, lean_object* v_as_2008_, lean_object* v_i_2009_, lean_object* v_stop_2010_, lean_object* v_b_2011_){
_start:
{
size_t v_i_boxed_2012_; size_t v_stop_boxed_2013_; lean_object* v_res_2014_; 
v_i_boxed_2012_ = lean_unbox_usize(v_i_2009_);
lean_dec(v_i_2009_);
v_stop_boxed_2013_ = lean_unbox_usize(v_stop_2010_);
lean_dec(v_stop_2010_);
v_res_2014_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(v___x_2007_, v_as_2008_, v_i_boxed_2012_, v_stop_boxed_2013_, v_b_2011_);
lean_dec_ref(v_as_2008_);
lean_dec(v___x_2007_);
return v_res_2014_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(lean_object* v___x_2015_, lean_object* v_as_2016_, size_t v_i_2017_, size_t v_stop_2018_, lean_object* v_b_2019_){
_start:
{
uint8_t v___x_2020_; 
v___x_2020_ = lean_usize_dec_eq(v_i_2017_, v_stop_2018_);
if (v___x_2020_ == 0)
{
lean_object* v___x_2021_; lean_object* v_src_2022_; lean_object* v_ver_2023_; uint8_t v_fixed_2024_; lean_object* v___x_2025_; uint8_t v___x_2026_; lean_object* v___y_2028_; lean_object* v___y_2029_; lean_object* v___y_2030_; lean_object* v___y_2041_; 
v___x_2021_ = lean_array_uget_borrowed(v_as_2016_, v_i_2017_);
v_src_2022_ = lean_ctor_get(v___x_2021_, 0);
v_ver_2023_ = lean_ctor_get(v___x_2021_, 1);
v_fixed_2024_ = lean_ctor_get_uint8(v___x_2021_, sizeof(void*)*2);
v___x_2025_ = lean_unsigned_to_nat(0u);
v___x_2026_ = lean_nat_dec_lt(v___x_2025_, v___x_2015_);
if (v_fixed_2024_ == 0)
{
lean_object* v___x_2045_; 
v___x_2045_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_2041_ = v___x_2045_;
goto v___jp_2040_;
}
else
{
lean_object* v___x_2046_; 
v___x_2046_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_2041_ = v___x_2046_;
goto v___jp_2040_;
}
v___jp_2027_:
{
lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; size_t v___x_2037_; size_t v___x_2038_; lean_object* v___x_2039_; 
v___x_2031_ = lean_string_append(v___y_2029_, v___y_2030_);
lean_dec_ref(v___y_2030_);
v___x_2032_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_2033_ = lean_string_append(v___x_2031_, v___x_2032_);
lean_inc(v_src_2022_);
v___x_2034_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_src_2022_, v___x_2026_);
v___x_2035_ = lean_string_append(v___x_2033_, v___x_2034_);
lean_dec_ref(v___x_2034_);
v___x_2036_ = lean_string_append(v___x_2035_, v___y_2028_);
v___x_2037_ = ((size_t)1ULL);
v___x_2038_ = lean_usize_add(v_i_2017_, v___x_2037_);
v___x_2039_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(v___x_2015_, v_as_2016_, v___x_2038_, v_stop_2018_, v___x_2036_);
return v___x_2039_;
}
v___jp_2040_:
{
lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v_toString_2044_; 
v___x_2042_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__1));
v___x_2043_ = lean_string_append(v_b_2019_, v___x_2042_);
v_toString_2044_ = lean_ctor_get(v_ver_2023_, 0);
lean_inc_ref(v_toString_2044_);
v___y_2028_ = v___y_2041_;
v___y_2029_ = v___x_2043_;
v___y_2030_ = v_toString_2044_;
goto v___jp_2027_;
}
}
else
{
return v_b_2019_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0___boxed(lean_object* v___x_2047_, lean_object* v_as_2048_, lean_object* v_i_2049_, lean_object* v_stop_2050_, lean_object* v_b_2051_){
_start:
{
size_t v_i_boxed_2052_; size_t v_stop_boxed_2053_; lean_object* v_res_2054_; 
v_i_boxed_2052_ = lean_unbox_usize(v_i_2049_);
lean_dec(v_i_2049_);
v_stop_boxed_2053_ = lean_unbox_usize(v_stop_2050_);
lean_dec(v_stop_2050_);
v_res_2054_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___x_2047_, v_as_2048_, v_i_boxed_2052_, v_stop_boxed_2053_, v_b_2051_);
lean_dec_ref(v_as_2048_);
lean_dec(v___x_2047_);
return v_res_2054_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(lean_object* v___x_2055_, lean_object* v_as_2056_, size_t v_i_2057_, size_t v_stop_2058_, lean_object* v_b_2059_, lean_object* v___y_2060_){
_start:
{
lean_object* v_a_2063_; uint8_t v___x_2067_; 
v___x_2067_ = lean_usize_dec_eq(v_i_2057_, v_stop_2058_);
if (v___x_2067_ == 0)
{
lean_object* v___x_2068_; lean_object* v_relPkgDir_2069_; lean_object* v_manifestEntry_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; 
v___x_2068_ = lean_array_uget_borrowed(v_as_2056_, v_i_2057_);
v_relPkgDir_2069_ = lean_ctor_get(v___x_2068_, 1);
v_manifestEntry_2070_ = lean_ctor_get(v___x_2068_, 4);
lean_inc_ref(v_relPkgDir_2069_);
lean_inc_ref(v___x_2055_);
v___x_2071_ = l_Lake_joinRelative(v___x_2055_, v_relPkgDir_2069_);
v___x_2072_ = l_Lake_toolchainFileName;
v___x_2073_ = l_System_FilePath_join(v___x_2071_, v___x_2072_);
v___x_2074_ = l_Lake_ToolchainVer_ofFile_x3f(v___x_2073_);
lean_dec_ref(v___x_2073_);
if (lean_obj_tag(v___x_2074_) == 0)
{
lean_object* v_a_2075_; 
v_a_2075_ = lean_ctor_get(v___x_2074_, 0);
lean_inc(v_a_2075_);
lean_dec_ref_known(v___x_2074_, 1);
if (lean_obj_tag(v_a_2075_) == 1)
{
lean_object* v_tc_x3f_2076_; 
v_tc_x3f_2076_ = lean_ctor_get(v_b_2059_, 1);
if (lean_obj_tag(v_tc_x3f_2076_) == 1)
{
lean_object* v_val_2077_; lean_object* v_src_2078_; lean_object* v_clashes_2079_; uint8_t v_fixed_2080_; lean_object* v_val_2081_; uint8_t v___x_2082_; 
v_val_2077_ = lean_ctor_get(v_a_2075_, 0);
v_src_2078_ = lean_ctor_get(v_b_2059_, 0);
v_clashes_2079_ = lean_ctor_get(v_b_2059_, 2);
v_fixed_2080_ = lean_ctor_get_uint8(v_b_2059_, sizeof(void*)*3);
v_val_2081_ = lean_ctor_get(v_tc_x3f_2076_, 0);
v___x_2082_ = l_Lake_MaterializedDep_fixedToolchain(v___x_2068_);
if (v___x_2082_ == 0)
{
uint8_t v___x_2088_; 
v___x_2088_ = l_Lake_ToolchainVer_ble(v_val_2077_, v_val_2081_);
if (v___x_2088_ == 0)
{
lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2097_; 
lean_inc_ref(v_clashes_2079_);
lean_inc(v_src_2078_);
lean_inc_ref(v_tc_x3f_2076_);
v_isSharedCheck_2097_ = !lean_is_exclusive(v_b_2059_);
if (v_isSharedCheck_2097_ == 0)
{
lean_object* v_unused_2098_; lean_object* v_unused_2099_; lean_object* v_unused_2100_; 
v_unused_2098_ = lean_ctor_get(v_b_2059_, 2);
lean_dec(v_unused_2098_);
v_unused_2099_ = lean_ctor_get(v_b_2059_, 1);
lean_dec(v_unused_2099_);
v_unused_2100_ = lean_ctor_get(v_b_2059_, 0);
lean_dec(v_unused_2100_);
v___x_2090_ = v_b_2059_;
v_isShared_2091_ = v_isSharedCheck_2097_;
goto v_resetjp_2089_;
}
else
{
lean_dec(v_b_2059_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2097_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
if (v_fixed_2080_ == 0)
{
uint8_t v___x_2092_; 
v___x_2092_ = l_Lake_ToolchainVer_blt(v_val_2081_, v_val_2077_);
if (v___x_2092_ == 0)
{
lean_inc(v_val_2077_);
lean_del_object(v___x_2090_);
lean_dec_ref_known(v_a_2075_, 1);
goto v___jp_2083_;
}
else
{
lean_object* v_name_2093_; lean_object* v___x_2095_; 
lean_dec(v_src_2078_);
lean_dec_ref_known(v_tc_x3f_2076_, 1);
v_name_2093_ = lean_ctor_get(v_manifestEntry_2070_, 0);
lean_inc(v_name_2093_);
if (v_isShared_2091_ == 0)
{
lean_ctor_set(v___x_2090_, 1, v_a_2075_);
lean_ctor_set(v___x_2090_, 0, v_name_2093_);
v___x_2095_ = v___x_2090_;
goto v_reusejp_2094_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v_name_2093_);
lean_ctor_set(v_reuseFailAlloc_2096_, 1, v_a_2075_);
lean_ctor_set(v_reuseFailAlloc_2096_, 2, v_clashes_2079_);
v___x_2095_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2094_;
}
v_reusejp_2094_:
{
lean_ctor_set_uint8(v___x_2095_, sizeof(void*)*3, v___x_2082_);
v_a_2063_ = v___x_2095_;
goto v___jp_2062_;
}
}
}
else
{
lean_inc(v_val_2077_);
lean_del_object(v___x_2090_);
lean_dec_ref_known(v_a_2075_, 1);
goto v___jp_2083_;
}
}
}
else
{
lean_dec_ref_known(v_a_2075_, 1);
v_a_2063_ = v_b_2059_;
goto v___jp_2062_;
}
}
else
{
if (v_fixed_2080_ == 0)
{
lean_object* v___x_2102_; uint8_t v_isShared_2103_; uint8_t v_isSharedCheck_2115_; 
lean_inc_ref(v_clashes_2079_);
lean_inc(v_src_2078_);
lean_inc_ref(v_tc_x3f_2076_);
v_isSharedCheck_2115_ = !lean_is_exclusive(v_b_2059_);
if (v_isSharedCheck_2115_ == 0)
{
lean_object* v_unused_2116_; lean_object* v_unused_2117_; lean_object* v_unused_2118_; 
v_unused_2116_ = lean_ctor_get(v_b_2059_, 2);
lean_dec(v_unused_2116_);
v_unused_2117_ = lean_ctor_get(v_b_2059_, 1);
lean_dec(v_unused_2117_);
v_unused_2118_ = lean_ctor_get(v_b_2059_, 0);
lean_dec(v_unused_2118_);
v___x_2102_ = v_b_2059_;
v_isShared_2103_ = v_isSharedCheck_2115_;
goto v_resetjp_2101_;
}
else
{
lean_dec(v_b_2059_);
v___x_2102_ = lean_box(0);
v_isShared_2103_ = v_isSharedCheck_2115_;
goto v_resetjp_2101_;
}
v_resetjp_2101_:
{
uint8_t v___x_2104_; 
v___x_2104_ = l_Lake_ToolchainVer_ble(v_val_2081_, v_val_2077_);
if (v___x_2104_ == 0)
{
lean_object* v_name_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2109_; 
lean_inc(v_val_2077_);
lean_dec_ref_known(v_a_2075_, 1);
v_name_2105_ = lean_ctor_get(v_manifestEntry_2070_, 0);
lean_inc(v_name_2105_);
v___x_2106_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2106_, 0, v_name_2105_);
lean_ctor_set(v___x_2106_, 1, v_val_2077_);
lean_ctor_set_uint8(v___x_2106_, sizeof(void*)*2, v___x_2082_);
v___x_2107_ = lean_array_push(v_clashes_2079_, v___x_2106_);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 2, v___x_2107_);
v___x_2109_ = v___x_2102_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2110_; 
v_reuseFailAlloc_2110_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2110_, 0, v_src_2078_);
lean_ctor_set(v_reuseFailAlloc_2110_, 1, v_tc_x3f_2076_);
lean_ctor_set(v_reuseFailAlloc_2110_, 2, v___x_2107_);
lean_ctor_set_uint8(v_reuseFailAlloc_2110_, sizeof(void*)*3, v_fixed_2080_);
v___x_2109_ = v_reuseFailAlloc_2110_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
v_a_2063_ = v___x_2109_;
goto v___jp_2062_;
}
}
else
{
lean_object* v_name_2111_; lean_object* v___x_2113_; 
lean_dec(v_src_2078_);
lean_dec_ref_known(v_tc_x3f_2076_, 1);
v_name_2111_ = lean_ctor_get(v_manifestEntry_2070_, 0);
lean_inc(v_name_2111_);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 1, v_a_2075_);
lean_ctor_set(v___x_2102_, 0, v_name_2111_);
v___x_2113_ = v___x_2102_;
goto v_reusejp_2112_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v_name_2111_);
lean_ctor_set(v_reuseFailAlloc_2114_, 1, v_a_2075_);
lean_ctor_set(v_reuseFailAlloc_2114_, 2, v_clashes_2079_);
v___x_2113_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2112_;
}
v_reusejp_2112_:
{
lean_ctor_set_uint8(v___x_2113_, sizeof(void*)*3, v___x_2082_);
v_a_2063_ = v___x_2113_;
goto v___jp_2062_;
}
}
}
}
else
{
uint8_t v___x_2119_; 
lean_inc_n(v_val_2077_, 2);
lean_dec_ref_known(v_a_2075_, 1);
lean_inc(v_val_2081_);
v___x_2119_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_2081_, v_val_2077_);
if (v___x_2119_ == 0)
{
lean_object* v___x_2121_; uint8_t v_isShared_2122_; uint8_t v_isSharedCheck_2129_; 
lean_inc_ref(v_clashes_2079_);
lean_inc(v_src_2078_);
lean_inc_ref(v_tc_x3f_2076_);
v_isSharedCheck_2129_ = !lean_is_exclusive(v_b_2059_);
if (v_isSharedCheck_2129_ == 0)
{
lean_object* v_unused_2130_; lean_object* v_unused_2131_; lean_object* v_unused_2132_; 
v_unused_2130_ = lean_ctor_get(v_b_2059_, 2);
lean_dec(v_unused_2130_);
v_unused_2131_ = lean_ctor_get(v_b_2059_, 1);
lean_dec(v_unused_2131_);
v_unused_2132_ = lean_ctor_get(v_b_2059_, 0);
lean_dec(v_unused_2132_);
v___x_2121_ = v_b_2059_;
v_isShared_2122_ = v_isSharedCheck_2129_;
goto v_resetjp_2120_;
}
else
{
lean_dec(v_b_2059_);
v___x_2121_ = lean_box(0);
v_isShared_2122_ = v_isSharedCheck_2129_;
goto v_resetjp_2120_;
}
v_resetjp_2120_:
{
lean_object* v_name_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2127_; 
v_name_2123_ = lean_ctor_get(v_manifestEntry_2070_, 0);
lean_inc(v_name_2123_);
v___x_2124_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2124_, 0, v_name_2123_);
lean_ctor_set(v___x_2124_, 1, v_val_2077_);
lean_ctor_set_uint8(v___x_2124_, sizeof(void*)*2, v___x_2082_);
v___x_2125_ = lean_array_push(v_clashes_2079_, v___x_2124_);
if (v_isShared_2122_ == 0)
{
lean_ctor_set(v___x_2121_, 2, v___x_2125_);
v___x_2127_ = v___x_2121_;
goto v_reusejp_2126_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v_src_2078_);
lean_ctor_set(v_reuseFailAlloc_2128_, 1, v_tc_x3f_2076_);
lean_ctor_set(v_reuseFailAlloc_2128_, 2, v___x_2125_);
lean_ctor_set_uint8(v_reuseFailAlloc_2128_, sizeof(void*)*3, v_fixed_2080_);
v___x_2127_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2126_;
}
v_reusejp_2126_:
{
v_a_2063_ = v___x_2127_;
goto v___jp_2062_;
}
}
}
else
{
lean_dec(v_val_2077_);
v_a_2063_ = v_b_2059_;
goto v___jp_2062_;
}
}
}
v___jp_2083_:
{
lean_object* v_name_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; 
v_name_2084_ = lean_ctor_get(v_manifestEntry_2070_, 0);
lean_inc(v_name_2084_);
v___x_2085_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2085_, 0, v_name_2084_);
lean_ctor_set(v___x_2085_, 1, v_val_2077_);
lean_ctor_set_uint8(v___x_2085_, sizeof(void*)*2, v___x_2082_);
v___x_2086_ = lean_array_push(v_clashes_2079_, v___x_2085_);
v___x_2087_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2087_, 0, v_src_2078_);
lean_ctor_set(v___x_2087_, 1, v_tc_x3f_2076_);
lean_ctor_set(v___x_2087_, 2, v___x_2086_);
lean_ctor_set_uint8(v___x_2087_, sizeof(void*)*3, v_fixed_2080_);
v_a_2063_ = v___x_2087_;
goto v___jp_2062_;
}
}
else
{
lean_object* v_clashes_2133_; lean_object* v___x_2135_; uint8_t v_isShared_2136_; uint8_t v_isSharedCheck_2142_; 
v_clashes_2133_ = lean_ctor_get(v_b_2059_, 2);
v_isSharedCheck_2142_ = !lean_is_exclusive(v_b_2059_);
if (v_isSharedCheck_2142_ == 0)
{
lean_object* v_unused_2143_; lean_object* v_unused_2144_; 
v_unused_2143_ = lean_ctor_get(v_b_2059_, 1);
lean_dec(v_unused_2143_);
v_unused_2144_ = lean_ctor_get(v_b_2059_, 0);
lean_dec(v_unused_2144_);
v___x_2135_ = v_b_2059_;
v_isShared_2136_ = v_isSharedCheck_2142_;
goto v_resetjp_2134_;
}
else
{
lean_inc(v_clashes_2133_);
lean_dec(v_b_2059_);
v___x_2135_ = lean_box(0);
v_isShared_2136_ = v_isSharedCheck_2142_;
goto v_resetjp_2134_;
}
v_resetjp_2134_:
{
lean_object* v_name_2137_; uint8_t v___x_2138_; lean_object* v___x_2140_; 
v_name_2137_ = lean_ctor_get(v_manifestEntry_2070_, 0);
v___x_2138_ = l_Lake_MaterializedDep_fixedToolchain(v___x_2068_);
lean_inc(v_name_2137_);
if (v_isShared_2136_ == 0)
{
lean_ctor_set(v___x_2135_, 1, v_a_2075_);
lean_ctor_set(v___x_2135_, 0, v_name_2137_);
v___x_2140_ = v___x_2135_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v_name_2137_);
lean_ctor_set(v_reuseFailAlloc_2141_, 1, v_a_2075_);
lean_ctor_set(v_reuseFailAlloc_2141_, 2, v_clashes_2133_);
v___x_2140_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
lean_ctor_set_uint8(v___x_2140_, sizeof(void*)*3, v___x_2138_);
v_a_2063_ = v___x_2140_;
goto v___jp_2062_;
}
}
}
}
else
{
lean_dec(v_a_2075_);
v_a_2063_ = v_b_2059_;
goto v___jp_2062_;
}
}
else
{
lean_object* v_a_2145_; lean_object* v___x_2147_; uint8_t v_isShared_2148_; uint8_t v_isSharedCheck_2157_; 
lean_dec_ref(v_b_2059_);
lean_dec_ref(v___x_2055_);
v_a_2145_ = lean_ctor_get(v___x_2074_, 0);
v_isSharedCheck_2157_ = !lean_is_exclusive(v___x_2074_);
if (v_isSharedCheck_2157_ == 0)
{
v___x_2147_ = v___x_2074_;
v_isShared_2148_ = v_isSharedCheck_2157_;
goto v_resetjp_2146_;
}
else
{
lean_inc(v_a_2145_);
lean_dec(v___x_2074_);
v___x_2147_ = lean_box(0);
v_isShared_2148_ = v_isSharedCheck_2157_;
goto v_resetjp_2146_;
}
v_resetjp_2146_:
{
lean_object* v___x_2149_; uint8_t v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2155_; 
v___x_2149_ = lean_io_error_to_string(v_a_2145_);
v___x_2150_ = 3;
v___x_2151_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2151_, 0, v___x_2149_);
lean_ctor_set_uint8(v___x_2151_, sizeof(void*)*1, v___x_2150_);
lean_inc_ref(v___y_2060_);
v___x_2152_ = lean_apply_2(v___y_2060_, v___x_2151_, lean_box(0));
v___x_2153_ = lean_box(0);
if (v_isShared_2148_ == 0)
{
lean_ctor_set(v___x_2147_, 0, v___x_2153_);
v___x_2155_ = v___x_2147_;
goto v_reusejp_2154_;
}
else
{
lean_object* v_reuseFailAlloc_2156_; 
v_reuseFailAlloc_2156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2156_, 0, v___x_2153_);
v___x_2155_ = v_reuseFailAlloc_2156_;
goto v_reusejp_2154_;
}
v_reusejp_2154_:
{
return v___x_2155_;
}
}
}
}
else
{
lean_object* v___x_2158_; 
lean_dec_ref(v___x_2055_);
v___x_2158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2158_, 0, v_b_2059_);
return v___x_2158_;
}
v___jp_2062_:
{
size_t v___x_2064_; size_t v___x_2065_; 
v___x_2064_ = ((size_t)1ULL);
v___x_2065_ = lean_usize_add(v_i_2057_, v___x_2064_);
v_i_2057_ = v___x_2065_;
v_b_2059_ = v_a_2063_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1___boxed(lean_object* v___x_2159_, lean_object* v_as_2160_, lean_object* v_i_2161_, lean_object* v_stop_2162_, lean_object* v_b_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_){
_start:
{
size_t v_i_boxed_2166_; size_t v_stop_boxed_2167_; lean_object* v_res_2168_; 
v_i_boxed_2166_ = lean_unbox_usize(v_i_2161_);
lean_dec(v_i_2161_);
v_stop_boxed_2167_ = lean_unbox_usize(v_stop_2162_);
lean_dec(v_stop_2162_);
v_res_2168_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v___x_2159_, v_as_2160_, v_i_boxed_2166_, v_stop_boxed_2167_, v_b_2163_, v___y_2164_);
lean_dec_ref(v___y_2164_);
lean_dec_ref(v_as_2160_);
return v_res_2168_;
}
}
static lean_object* _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7(void){
_start:
{
lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; 
v___x_2179_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__4));
v___x_2180_ = lean_unsigned_to_nat(4u);
v___x_2181_ = lean_mk_empty_array_with_capacity(v___x_2180_);
v___x_2182_ = lean_array_push(v___x_2181_, v___x_2179_);
return v___x_2182_;
}
}
static lean_object* _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8(void){
_start:
{
lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; 
v___x_2183_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__5));
v___x_2184_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7);
v___x_2185_ = lean_array_push(v___x_2184_, v___x_2183_);
return v___x_2185_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain(lean_object* v_ws_2206_, lean_object* v_rootDeps_2207_, lean_object* v_a_2208_){
_start:
{
lean_object* v___y_2211_; lean_object* v___y_2217_; lean_object* v___y_2218_; lean_object* v___y_2219_; lean_object* v___y_2224_; lean_object* v___y_2225_; lean_object* v___y_2226_; lean_object* v___y_2227_; uint8_t v___y_2228_; lean_object* v___y_2229_; lean_object* v___y_2230_; lean_object* v___y_2238_; lean_object* v___y_2239_; lean_object* v___y_2240_; lean_object* v___y_2241_; uint8_t v___y_2242_; lean_object* v___y_2243_; lean_object* v_lakeEnv_2246_; lean_object* v_lakeArgs_x3f_2247_; lean_object* v_packages_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v_baseName_2251_; lean_object* v_dir_2252_; lean_object* v_config_2253_; lean_object* v___x_2254_; lean_object* v_rootToolchainFile_2255_; lean_object* v___y_2257_; uint8_t v___y_2258_; uint8_t v___y_2259_; lean_object* v___y_2260_; lean_object* v___y_2401_; uint8_t v___y_2402_; lean_object* v___x_2406_; lean_object* v___x_2407_; 
v_lakeEnv_2246_ = lean_ctor_get(v_ws_2206_, 0);
lean_inc_ref(v_lakeEnv_2246_);
v_lakeArgs_x3f_2247_ = lean_ctor_get(v_ws_2206_, 3);
lean_inc(v_lakeArgs_x3f_2247_);
v_packages_2248_ = lean_ctor_get(v_ws_2206_, 4);
lean_inc_ref(v_packages_2248_);
lean_dec_ref(v_ws_2206_);
v___x_2249_ = lean_unsigned_to_nat(0u);
v___x_2250_ = lean_array_fget(v_packages_2248_, v___x_2249_);
lean_dec_ref(v_packages_2248_);
v_baseName_2251_ = lean_ctor_get(v___x_2250_, 1);
lean_inc(v_baseName_2251_);
v_dir_2252_ = lean_ctor_get(v___x_2250_, 4);
lean_inc_ref_n(v_dir_2252_, 3);
v_config_2253_ = lean_ctor_get(v___x_2250_, 6);
lean_inc_ref(v_config_2253_);
lean_dec(v___x_2250_);
v___x_2254_ = l_Lake_toolchainFileName;
v_rootToolchainFile_2255_ = l_Lake_joinRelative(v_dir_2252_, v___x_2254_);
v___x_2406_ = l_System_FilePath_join(v_dir_2252_, v___x_2254_);
v___x_2407_ = l_Lake_ToolchainVer_ofFile_x3f(v___x_2406_);
lean_dec_ref(v___x_2406_);
if (lean_obj_tag(v___x_2407_) == 0)
{
lean_object* v_a_2408_; lean_object* v___x_2410_; uint8_t v_isShared_2411_; uint8_t v_isSharedCheck_2460_; 
v_a_2408_ = lean_ctor_get(v___x_2407_, 0);
v_isSharedCheck_2460_ = !lean_is_exclusive(v___x_2407_);
if (v_isSharedCheck_2460_ == 0)
{
v___x_2410_ = v___x_2407_;
v_isShared_2411_ = v_isSharedCheck_2460_;
goto v_resetjp_2409_;
}
else
{
lean_inc(v_a_2408_);
lean_dec(v___x_2407_);
v___x_2410_ = lean_box(0);
v_isShared_2411_ = v_isSharedCheck_2460_;
goto v_resetjp_2409_;
}
v_resetjp_2409_:
{
lean_object* v_src_2413_; lean_object* v_tc_x3f_2414_; lean_object* v_clashes_2415_; uint8_t v_fixed_2416_; uint8_t v_fixedToolchain_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; uint8_t v___x_2442_; 
v_fixedToolchain_2439_ = lean_ctor_get_uint8(v_config_2253_, sizeof(void*)*29 + 6);
lean_dec_ref(v_config_2253_);
v___x_2440_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__19));
v___x_2441_ = lean_array_get_size(v_rootDeps_2207_);
v___x_2442_ = lean_nat_dec_lt(v___x_2249_, v___x_2441_);
if (v___x_2442_ == 0)
{
lean_dec_ref(v_dir_2252_);
lean_inc(v_a_2408_);
v_src_2413_ = v_baseName_2251_;
v_tc_x3f_2414_ = v_a_2408_;
v_clashes_2415_ = v___x_2440_;
v_fixed_2416_ = v_fixedToolchain_2439_;
goto v___jp_2412_;
}
else
{
lean_object* v___x_2443_; size_t v___x_2444_; size_t v___x_2445_; lean_object* v___x_2446_; 
lean_inc(v_a_2408_);
v___x_2443_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2443_, 0, v_baseName_2251_);
lean_ctor_set(v___x_2443_, 1, v_a_2408_);
lean_ctor_set(v___x_2443_, 2, v___x_2440_);
lean_ctor_set_uint8(v___x_2443_, sizeof(void*)*3, v_fixedToolchain_2439_);
v___x_2444_ = ((size_t)0ULL);
v___x_2445_ = lean_usize_of_nat(v___x_2441_);
v___x_2446_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v_dir_2252_, v_rootDeps_2207_, v___x_2444_, v___x_2445_, v___x_2443_, v_a_2208_);
if (lean_obj_tag(v___x_2446_) == 0)
{
lean_object* v_a_2447_; lean_object* v_src_2448_; lean_object* v_tc_x3f_2449_; lean_object* v_clashes_2450_; uint8_t v_fixed_2451_; 
v_a_2447_ = lean_ctor_get(v___x_2446_, 0);
lean_inc(v_a_2447_);
lean_dec_ref_known(v___x_2446_, 1);
v_src_2448_ = lean_ctor_get(v_a_2447_, 0);
lean_inc(v_src_2448_);
v_tc_x3f_2449_ = lean_ctor_get(v_a_2447_, 1);
lean_inc(v_tc_x3f_2449_);
v_clashes_2450_ = lean_ctor_get(v_a_2447_, 2);
lean_inc_ref(v_clashes_2450_);
v_fixed_2451_ = lean_ctor_get_uint8(v_a_2447_, sizeof(void*)*3);
lean_dec(v_a_2447_);
v_src_2413_ = v_src_2448_;
v_tc_x3f_2414_ = v_tc_x3f_2449_;
v_clashes_2415_ = v_clashes_2450_;
v_fixed_2416_ = v_fixed_2451_;
goto v___jp_2412_;
}
else
{
lean_object* v_a_2452_; lean_object* v___x_2454_; uint8_t v_isShared_2455_; uint8_t v_isSharedCheck_2459_; 
lean_del_object(v___x_2410_);
lean_dec(v_a_2408_);
lean_dec_ref(v_rootToolchainFile_2255_);
lean_dec(v_lakeArgs_x3f_2247_);
lean_dec_ref(v_lakeEnv_2246_);
v_a_2452_ = lean_ctor_get(v___x_2446_, 0);
v_isSharedCheck_2459_ = !lean_is_exclusive(v___x_2446_);
if (v_isSharedCheck_2459_ == 0)
{
v___x_2454_ = v___x_2446_;
v_isShared_2455_ = v_isSharedCheck_2459_;
goto v_resetjp_2453_;
}
else
{
lean_inc(v_a_2452_);
lean_dec(v___x_2446_);
v___x_2454_ = lean_box(0);
v_isShared_2455_ = v_isSharedCheck_2459_;
goto v_resetjp_2453_;
}
v_resetjp_2453_:
{
lean_object* v___x_2457_; 
if (v_isShared_2455_ == 0)
{
v___x_2457_ = v___x_2454_;
goto v_reusejp_2456_;
}
else
{
lean_object* v_reuseFailAlloc_2458_; 
v_reuseFailAlloc_2458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2458_, 0, v_a_2452_);
v___x_2457_ = v_reuseFailAlloc_2458_;
goto v_reusejp_2456_;
}
v_reusejp_2456_:
{
return v___x_2457_;
}
}
}
}
v___jp_2412_:
{
lean_object* v___x_2417_; uint8_t v___x_2418_; 
v___x_2417_ = lean_array_get_size(v_clashes_2415_);
v___x_2418_ = lean_nat_dec_lt(v___x_2249_, v___x_2417_);
if (v___x_2418_ == 0)
{
lean_dec_ref(v_clashes_2415_);
lean_dec(v_src_2413_);
if (lean_obj_tag(v_tc_x3f_2414_) == 1)
{
if (lean_obj_tag(v_a_2408_) == 0)
{
lean_object* v_val_2419_; 
lean_del_object(v___x_2410_);
v_val_2419_ = lean_ctor_get(v_tc_x3f_2414_, 0);
lean_inc(v_val_2419_);
lean_dec_ref_known(v_tc_x3f_2414_, 1);
v___y_2401_ = v_val_2419_;
v___y_2402_ = v___x_2418_;
goto v___jp_2400_;
}
else
{
lean_object* v_val_2420_; lean_object* v_val_2421_; uint8_t v___x_2422_; 
v_val_2420_ = lean_ctor_get(v_tc_x3f_2414_, 0);
lean_inc_n(v_val_2420_, 2);
lean_dec_ref_known(v_tc_x3f_2414_, 1);
v_val_2421_ = lean_ctor_get(v_a_2408_, 0);
lean_inc(v_val_2421_);
lean_dec_ref_known(v_a_2408_, 1);
v___x_2422_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_2421_, v_val_2420_);
if (v___x_2422_ == 0)
{
lean_del_object(v___x_2410_);
v___y_2401_ = v_val_2420_;
v___y_2402_ = v___x_2422_;
goto v___jp_2400_;
}
else
{
lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2427_; 
lean_dec(v_val_2420_);
lean_dec_ref(v_rootToolchainFile_2255_);
lean_dec(v_lakeArgs_x3f_2247_);
lean_dec_ref(v_lakeEnv_2246_);
v___x_2423_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15));
lean_inc_ref(v_a_2208_);
v___x_2424_ = lean_apply_2(v_a_2208_, v___x_2423_, lean_box(0));
v___x_2425_ = lean_box(0);
if (v_isShared_2411_ == 0)
{
lean_ctor_set(v___x_2410_, 0, v___x_2425_);
v___x_2427_ = v___x_2410_;
goto v_reusejp_2426_;
}
else
{
lean_object* v_reuseFailAlloc_2428_; 
v_reuseFailAlloc_2428_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2428_, 0, v___x_2425_);
v___x_2427_ = v_reuseFailAlloc_2428_;
goto v_reusejp_2426_;
}
v_reusejp_2426_:
{
return v___x_2427_;
}
}
}
}
else
{
lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2432_; 
lean_dec(v_tc_x3f_2414_);
lean_dec(v_a_2408_);
lean_dec_ref(v_rootToolchainFile_2255_);
lean_dec(v_lakeArgs_x3f_2247_);
lean_dec_ref(v_lakeEnv_2246_);
v___x_2429_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__17));
lean_inc_ref(v_a_2208_);
v___x_2430_ = lean_apply_2(v_a_2208_, v___x_2429_, lean_box(0));
if (v_isShared_2411_ == 0)
{
lean_ctor_set(v___x_2410_, 0, v___x_2430_);
v___x_2432_ = v___x_2410_;
goto v_reusejp_2431_;
}
else
{
lean_object* v_reuseFailAlloc_2433_; 
v_reuseFailAlloc_2433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2433_, 0, v___x_2430_);
v___x_2432_ = v_reuseFailAlloc_2433_;
goto v_reusejp_2431_;
}
v_reusejp_2431_:
{
return v___x_2432_;
}
}
}
else
{
lean_del_object(v___x_2410_);
lean_dec(v_a_2408_);
lean_dec_ref(v_rootToolchainFile_2255_);
lean_dec(v_lakeArgs_x3f_2247_);
lean_dec_ref(v_lakeEnv_2246_);
if (lean_obj_tag(v_tc_x3f_2414_) == 1)
{
if (v_fixed_2416_ == 0)
{
lean_object* v_val_2434_; lean_object* v___x_2435_; 
v_val_2434_ = lean_ctor_get(v_tc_x3f_2414_, 0);
lean_inc(v_val_2434_);
lean_dec_ref_known(v_tc_x3f_2414_, 1);
v___x_2435_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_2238_ = v_clashes_2415_;
v___y_2239_ = v___x_2417_;
v___y_2240_ = v_val_2434_;
v___y_2241_ = v_src_2413_;
v___y_2242_ = v___x_2418_;
v___y_2243_ = v___x_2435_;
goto v___jp_2237_;
}
else
{
lean_object* v_val_2436_; lean_object* v___x_2437_; 
v_val_2436_ = lean_ctor_get(v_tc_x3f_2414_, 0);
lean_inc(v_val_2436_);
lean_dec_ref_known(v_tc_x3f_2414_, 1);
v___x_2437_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_2238_ = v_clashes_2415_;
v___y_2239_ = v___x_2417_;
v___y_2240_ = v_val_2436_;
v___y_2241_ = v_src_2413_;
v___y_2242_ = v___x_2418_;
v___y_2243_ = v___x_2437_;
goto v___jp_2237_;
}
}
else
{
lean_object* v___x_2438_; 
lean_dec(v_tc_x3f_2414_);
lean_dec(v_src_2413_);
v___x_2438_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__18));
v___y_2217_ = v_clashes_2415_;
v___y_2218_ = v___x_2417_;
v___y_2219_ = v___x_2438_;
goto v___jp_2216_;
}
}
}
}
}
else
{
lean_object* v_a_2461_; lean_object* v___x_2463_; uint8_t v_isShared_2464_; uint8_t v_isSharedCheck_2473_; 
lean_dec_ref(v_rootToolchainFile_2255_);
lean_dec_ref(v_config_2253_);
lean_dec_ref(v_dir_2252_);
lean_dec(v_baseName_2251_);
lean_dec(v_lakeArgs_x3f_2247_);
lean_dec_ref(v_lakeEnv_2246_);
v_a_2461_ = lean_ctor_get(v___x_2407_, 0);
v_isSharedCheck_2473_ = !lean_is_exclusive(v___x_2407_);
if (v_isSharedCheck_2473_ == 0)
{
v___x_2463_ = v___x_2407_;
v_isShared_2464_ = v_isSharedCheck_2473_;
goto v_resetjp_2462_;
}
else
{
lean_inc(v_a_2461_);
lean_dec(v___x_2407_);
v___x_2463_ = lean_box(0);
v_isShared_2464_ = v_isSharedCheck_2473_;
goto v_resetjp_2462_;
}
v_resetjp_2462_:
{
lean_object* v___x_2465_; uint8_t v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2471_; 
v___x_2465_ = lean_io_error_to_string(v_a_2461_);
v___x_2466_ = 3;
v___x_2467_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2467_, 0, v___x_2465_);
lean_ctor_set_uint8(v___x_2467_, sizeof(void*)*1, v___x_2466_);
lean_inc_ref(v_a_2208_);
v___x_2468_ = lean_apply_2(v_a_2208_, v___x_2467_, lean_box(0));
v___x_2469_ = lean_box(0);
if (v_isShared_2464_ == 0)
{
lean_ctor_set(v___x_2463_, 0, v___x_2469_);
v___x_2471_ = v___x_2463_;
goto v_reusejp_2470_;
}
else
{
lean_object* v_reuseFailAlloc_2472_; 
v_reuseFailAlloc_2472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2472_, 0, v___x_2469_);
v___x_2471_ = v_reuseFailAlloc_2472_;
goto v_reusejp_2470_;
}
v_reusejp_2470_:
{
return v___x_2471_;
}
}
}
v___jp_2210_:
{
uint8_t v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2212_ = 2;
v___x_2213_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2213_, 0, v___y_2211_);
lean_ctor_set_uint8(v___x_2213_, sizeof(void*)*1, v___x_2212_);
lean_inc_ref(v_a_2208_);
v___x_2214_ = lean_apply_2(v_a_2208_, v___x_2213_, lean_box(0));
v___x_2215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2215_, 0, v___x_2214_);
return v___x_2215_;
}
v___jp_2216_:
{
size_t v___x_2220_; size_t v___x_2221_; lean_object* v___x_2222_; 
v___x_2220_ = ((size_t)0ULL);
v___x_2221_ = lean_usize_of_nat(v___y_2218_);
v___x_2222_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___y_2218_, v___y_2217_, v___x_2220_, v___x_2221_, v___y_2219_);
lean_dec_ref(v___y_2217_);
lean_dec(v___y_2218_);
v___y_2211_ = v___x_2222_;
goto v___jp_2210_;
}
v___jp_2223_:
{
lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
lean_inc_ref(v___y_2225_);
v___x_2231_ = lean_string_append(v___y_2225_, v___y_2230_);
lean_dec_ref(v___y_2230_);
v___x_2232_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_2233_ = lean_string_append(v___x_2231_, v___x_2232_);
v___x_2234_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_2229_, v___y_2228_);
v___x_2235_ = lean_string_append(v___x_2233_, v___x_2234_);
lean_dec_ref(v___x_2234_);
v___x_2236_ = lean_string_append(v___x_2235_, v___y_2224_);
if (v___y_2228_ == 0)
{
lean_dec(v___y_2227_);
lean_dec_ref(v___y_2226_);
v___y_2211_ = v___x_2236_;
goto v___jp_2210_;
}
else
{
v___y_2217_ = v___y_2226_;
v___y_2218_ = v___y_2227_;
v___y_2219_ = v___x_2236_;
goto v___jp_2216_;
}
}
v___jp_2237_:
{
lean_object* v___x_2244_; lean_object* v_toString_2245_; 
v___x_2244_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__0));
v_toString_2245_ = lean_ctor_get(v___y_2240_, 0);
lean_inc_ref(v_toString_2245_);
lean_dec_ref(v___y_2240_);
v___y_2224_ = v___y_2243_;
v___y_2225_ = v___x_2244_;
v___y_2226_ = v___y_2238_;
v___y_2227_ = v___y_2239_;
v___y_2228_ = v___y_2242_;
v___y_2229_ = v___y_2241_;
v___y_2230_ = v_toString_2245_;
goto v___jp_2223_;
}
v___jp_2256_:
{
lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; uint8_t v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; 
lean_inc_ref(v___y_2257_);
v___x_2261_ = lean_string_append(v___y_2257_, v___y_2260_);
v___x_2262_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_2263_ = lean_string_append(v___x_2261_, v___x_2262_);
v___x_2264_ = 1;
v___x_2265_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2265_, 0, v___x_2263_);
lean_ctor_set_uint8(v___x_2265_, sizeof(void*)*1, v___x_2264_);
lean_inc_ref(v_a_2208_);
v___x_2266_ = lean_apply_2(v_a_2208_, v___x_2265_, lean_box(0));
v___x_2267_ = l_IO_FS_writeFile(v_rootToolchainFile_2255_, v___y_2260_);
lean_dec_ref(v_rootToolchainFile_2255_);
if (lean_obj_tag(v___x_2267_) == 0)
{
lean_dec_ref_known(v___x_2267_, 1);
if (lean_obj_tag(v_lakeArgs_x3f_2247_) == 1)
{
lean_object* v_elan_x3f_2268_; 
v_elan_x3f_2268_ = lean_ctor_get(v_lakeEnv_2246_, 2);
if (lean_obj_tag(v_elan_x3f_2268_) == 1)
{
lean_object* v_val_2269_; lean_object* v_val_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v_elan_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; 
v_val_2269_ = lean_ctor_get(v_lakeArgs_x3f_2247_, 0);
lean_inc(v_val_2269_);
lean_dec_ref_known(v_lakeArgs_x3f_2247_, 1);
v_val_2270_ = lean_ctor_get(v_elan_x3f_2268_, 0);
v___x_2271_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2));
lean_inc_ref(v_a_2208_);
v___x_2272_ = lean_apply_2(v_a_2208_, v___x_2271_, lean_box(0));
v___x_2273_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3));
v_elan_2274_ = lean_ctor_get(v_val_2270_, 1);
lean_inc_ref(v_elan_2274_);
v___x_2275_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6));
v___x_2276_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8);
v___x_2277_ = lean_array_push(v___x_2276_, v___y_2260_);
v___x_2278_ = lean_array_push(v___x_2277_, v___x_2275_);
v___x_2279_ = l_Array_append___redArg(v___x_2278_, v_val_2269_);
lean_dec(v_val_2269_);
v___x_2280_ = lean_box(0);
v___x_2281_ = l_Lake_Env_noToolchainVars(v_lakeEnv_2246_);
v___x_2282_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_2282_, 0, v___x_2273_);
lean_ctor_set(v___x_2282_, 1, v_elan_2274_);
lean_ctor_set(v___x_2282_, 2, v___x_2279_);
lean_ctor_set(v___x_2282_, 3, v___x_2280_);
lean_ctor_set(v___x_2282_, 4, v___x_2281_);
lean_ctor_set_uint8(v___x_2282_, sizeof(void*)*5, v___y_2258_);
lean_ctor_set_uint8(v___x_2282_, sizeof(void*)*5 + 1, v___y_2259_);
v___x_2283_ = lean_io_process_spawn(v___x_2282_);
if (lean_obj_tag(v___x_2283_) == 0)
{
lean_object* v_a_2284_; lean_object* v___x_2285_; 
v_a_2284_ = lean_ctor_get(v___x_2283_, 0);
lean_inc(v_a_2284_);
lean_dec_ref_known(v___x_2283_, 1);
v___x_2285_ = lean_io_process_child_wait(v___x_2273_, v_a_2284_);
lean_dec(v_a_2284_);
if (lean_obj_tag(v___x_2285_) == 0)
{
lean_object* v_a_2286_; uint32_t v___x_2287_; uint8_t v___x_2288_; lean_object* v___x_2289_; 
v_a_2286_ = lean_ctor_get(v___x_2285_, 0);
lean_inc(v_a_2286_);
lean_dec_ref_known(v___x_2285_, 1);
v___x_2287_ = lean_unbox_uint32(v_a_2286_);
lean_dec(v_a_2286_);
v___x_2288_ = lean_uint32_to_uint8(v___x_2287_);
v___x_2289_ = lean_io_exit(v___x_2288_);
if (lean_obj_tag(v___x_2289_) == 0)
{
lean_object* v_a_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2297_; 
v_a_2290_ = lean_ctor_get(v___x_2289_, 0);
v_isSharedCheck_2297_ = !lean_is_exclusive(v___x_2289_);
if (v_isSharedCheck_2297_ == 0)
{
v___x_2292_ = v___x_2289_;
v_isShared_2293_ = v_isSharedCheck_2297_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_a_2290_);
lean_dec(v___x_2289_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2297_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
lean_object* v___x_2295_; 
if (v_isShared_2293_ == 0)
{
v___x_2295_ = v___x_2292_;
goto v_reusejp_2294_;
}
else
{
lean_object* v_reuseFailAlloc_2296_; 
v_reuseFailAlloc_2296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2296_, 0, v_a_2290_);
v___x_2295_ = v_reuseFailAlloc_2296_;
goto v_reusejp_2294_;
}
v_reusejp_2294_:
{
return v___x_2295_;
}
}
}
else
{
lean_object* v_a_2298_; lean_object* v___x_2300_; uint8_t v_isShared_2301_; uint8_t v_isSharedCheck_2310_; 
v_a_2298_ = lean_ctor_get(v___x_2289_, 0);
v_isSharedCheck_2310_ = !lean_is_exclusive(v___x_2289_);
if (v_isSharedCheck_2310_ == 0)
{
v___x_2300_ = v___x_2289_;
v_isShared_2301_ = v_isSharedCheck_2310_;
goto v_resetjp_2299_;
}
else
{
lean_inc(v_a_2298_);
lean_dec(v___x_2289_);
v___x_2300_ = lean_box(0);
v_isShared_2301_ = v_isSharedCheck_2310_;
goto v_resetjp_2299_;
}
v_resetjp_2299_:
{
lean_object* v___x_2302_; uint8_t v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2308_; 
v___x_2302_ = lean_io_error_to_string(v_a_2298_);
v___x_2303_ = 3;
v___x_2304_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2304_, 0, v___x_2302_);
lean_ctor_set_uint8(v___x_2304_, sizeof(void*)*1, v___x_2303_);
lean_inc_ref(v_a_2208_);
v___x_2305_ = lean_apply_2(v_a_2208_, v___x_2304_, lean_box(0));
v___x_2306_ = lean_box(0);
if (v_isShared_2301_ == 0)
{
lean_ctor_set(v___x_2300_, 0, v___x_2306_);
v___x_2308_ = v___x_2300_;
goto v_reusejp_2307_;
}
else
{
lean_object* v_reuseFailAlloc_2309_; 
v_reuseFailAlloc_2309_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2309_, 0, v___x_2306_);
v___x_2308_ = v_reuseFailAlloc_2309_;
goto v_reusejp_2307_;
}
v_reusejp_2307_:
{
return v___x_2308_;
}
}
}
}
else
{
lean_object* v_a_2311_; lean_object* v___x_2313_; uint8_t v_isShared_2314_; uint8_t v_isSharedCheck_2323_; 
v_a_2311_ = lean_ctor_get(v___x_2285_, 0);
v_isSharedCheck_2323_ = !lean_is_exclusive(v___x_2285_);
if (v_isSharedCheck_2323_ == 0)
{
v___x_2313_ = v___x_2285_;
v_isShared_2314_ = v_isSharedCheck_2323_;
goto v_resetjp_2312_;
}
else
{
lean_inc(v_a_2311_);
lean_dec(v___x_2285_);
v___x_2313_ = lean_box(0);
v_isShared_2314_ = v_isSharedCheck_2323_;
goto v_resetjp_2312_;
}
v_resetjp_2312_:
{
lean_object* v___x_2315_; uint8_t v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2321_; 
v___x_2315_ = lean_io_error_to_string(v_a_2311_);
v___x_2316_ = 3;
v___x_2317_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2317_, 0, v___x_2315_);
lean_ctor_set_uint8(v___x_2317_, sizeof(void*)*1, v___x_2316_);
lean_inc_ref(v_a_2208_);
v___x_2318_ = lean_apply_2(v_a_2208_, v___x_2317_, lean_box(0));
v___x_2319_ = lean_box(0);
if (v_isShared_2314_ == 0)
{
lean_ctor_set(v___x_2313_, 0, v___x_2319_);
v___x_2321_ = v___x_2313_;
goto v_reusejp_2320_;
}
else
{
lean_object* v_reuseFailAlloc_2322_; 
v_reuseFailAlloc_2322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2322_, 0, v___x_2319_);
v___x_2321_ = v_reuseFailAlloc_2322_;
goto v_reusejp_2320_;
}
v_reusejp_2320_:
{
return v___x_2321_;
}
}
}
}
else
{
lean_object* v_a_2324_; lean_object* v___x_2326_; uint8_t v_isShared_2327_; uint8_t v_isSharedCheck_2336_; 
v_a_2324_ = lean_ctor_get(v___x_2283_, 0);
v_isSharedCheck_2336_ = !lean_is_exclusive(v___x_2283_);
if (v_isSharedCheck_2336_ == 0)
{
v___x_2326_ = v___x_2283_;
v_isShared_2327_ = v_isSharedCheck_2336_;
goto v_resetjp_2325_;
}
else
{
lean_inc(v_a_2324_);
lean_dec(v___x_2283_);
v___x_2326_ = lean_box(0);
v_isShared_2327_ = v_isSharedCheck_2336_;
goto v_resetjp_2325_;
}
v_resetjp_2325_:
{
lean_object* v___x_2328_; uint8_t v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2334_; 
v___x_2328_ = lean_io_error_to_string(v_a_2324_);
v___x_2329_ = 3;
v___x_2330_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2330_, 0, v___x_2328_);
lean_ctor_set_uint8(v___x_2330_, sizeof(void*)*1, v___x_2329_);
lean_inc_ref(v_a_2208_);
v___x_2331_ = lean_apply_2(v_a_2208_, v___x_2330_, lean_box(0));
v___x_2332_ = lean_box(0);
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 0, v___x_2332_);
v___x_2334_ = v___x_2326_;
goto v_reusejp_2333_;
}
else
{
lean_object* v_reuseFailAlloc_2335_; 
v_reuseFailAlloc_2335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2335_, 0, v___x_2332_);
v___x_2334_ = v_reuseFailAlloc_2335_;
goto v_reusejp_2333_;
}
v_reusejp_2333_:
{
return v___x_2334_;
}
}
}
}
else
{
lean_object* v___x_2337_; lean_object* v___x_2338_; uint8_t v___x_2339_; lean_object* v___x_2340_; 
lean_dec_ref_known(v_lakeArgs_x3f_2247_, 1);
lean_dec_ref(v___y_2260_);
lean_dec_ref(v_lakeEnv_2246_);
v___x_2337_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10));
lean_inc_ref(v_a_2208_);
v___x_2338_ = lean_apply_2(v_a_2208_, v___x_2337_, lean_box(0));
v___x_2339_ = 4;
v___x_2340_ = lean_io_exit(v___x_2339_);
if (lean_obj_tag(v___x_2340_) == 0)
{
lean_object* v_a_2341_; lean_object* v___x_2343_; uint8_t v_isShared_2344_; uint8_t v_isSharedCheck_2348_; 
v_a_2341_ = lean_ctor_get(v___x_2340_, 0);
v_isSharedCheck_2348_ = !lean_is_exclusive(v___x_2340_);
if (v_isSharedCheck_2348_ == 0)
{
v___x_2343_ = v___x_2340_;
v_isShared_2344_ = v_isSharedCheck_2348_;
goto v_resetjp_2342_;
}
else
{
lean_inc(v_a_2341_);
lean_dec(v___x_2340_);
v___x_2343_ = lean_box(0);
v_isShared_2344_ = v_isSharedCheck_2348_;
goto v_resetjp_2342_;
}
v_resetjp_2342_:
{
lean_object* v___x_2346_; 
if (v_isShared_2344_ == 0)
{
v___x_2346_ = v___x_2343_;
goto v_reusejp_2345_;
}
else
{
lean_object* v_reuseFailAlloc_2347_; 
v_reuseFailAlloc_2347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2347_, 0, v_a_2341_);
v___x_2346_ = v_reuseFailAlloc_2347_;
goto v_reusejp_2345_;
}
v_reusejp_2345_:
{
return v___x_2346_;
}
}
}
else
{
lean_object* v_a_2349_; lean_object* v___x_2351_; uint8_t v_isShared_2352_; uint8_t v_isSharedCheck_2361_; 
v_a_2349_ = lean_ctor_get(v___x_2340_, 0);
v_isSharedCheck_2361_ = !lean_is_exclusive(v___x_2340_);
if (v_isSharedCheck_2361_ == 0)
{
v___x_2351_ = v___x_2340_;
v_isShared_2352_ = v_isSharedCheck_2361_;
goto v_resetjp_2350_;
}
else
{
lean_inc(v_a_2349_);
lean_dec(v___x_2340_);
v___x_2351_ = lean_box(0);
v_isShared_2352_ = v_isSharedCheck_2361_;
goto v_resetjp_2350_;
}
v_resetjp_2350_:
{
lean_object* v___x_2353_; uint8_t v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2359_; 
v___x_2353_ = lean_io_error_to_string(v_a_2349_);
v___x_2354_ = 3;
v___x_2355_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2355_, 0, v___x_2353_);
lean_ctor_set_uint8(v___x_2355_, sizeof(void*)*1, v___x_2354_);
lean_inc_ref(v_a_2208_);
v___x_2356_ = lean_apply_2(v_a_2208_, v___x_2355_, lean_box(0));
v___x_2357_ = lean_box(0);
if (v_isShared_2352_ == 0)
{
lean_ctor_set(v___x_2351_, 0, v___x_2357_);
v___x_2359_ = v___x_2351_;
goto v_reusejp_2358_;
}
else
{
lean_object* v_reuseFailAlloc_2360_; 
v_reuseFailAlloc_2360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2360_, 0, v___x_2357_);
v___x_2359_ = v_reuseFailAlloc_2360_;
goto v_reusejp_2358_;
}
v_reusejp_2358_:
{
return v___x_2359_;
}
}
}
}
}
else
{
lean_object* v___x_2362_; lean_object* v___x_2363_; uint8_t v___x_2364_; lean_object* v___x_2365_; 
lean_dec_ref(v___y_2260_);
lean_dec(v_lakeArgs_x3f_2247_);
lean_dec_ref(v_lakeEnv_2246_);
v___x_2362_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12));
lean_inc_ref(v_a_2208_);
v___x_2363_ = lean_apply_2(v_a_2208_, v___x_2362_, lean_box(0));
v___x_2364_ = 4;
v___x_2365_ = lean_io_exit(v___x_2364_);
if (lean_obj_tag(v___x_2365_) == 0)
{
lean_object* v_a_2366_; lean_object* v___x_2368_; uint8_t v_isShared_2369_; uint8_t v_isSharedCheck_2373_; 
v_a_2366_ = lean_ctor_get(v___x_2365_, 0);
v_isSharedCheck_2373_ = !lean_is_exclusive(v___x_2365_);
if (v_isSharedCheck_2373_ == 0)
{
v___x_2368_ = v___x_2365_;
v_isShared_2369_ = v_isSharedCheck_2373_;
goto v_resetjp_2367_;
}
else
{
lean_inc(v_a_2366_);
lean_dec(v___x_2365_);
v___x_2368_ = lean_box(0);
v_isShared_2369_ = v_isSharedCheck_2373_;
goto v_resetjp_2367_;
}
v_resetjp_2367_:
{
lean_object* v___x_2371_; 
if (v_isShared_2369_ == 0)
{
v___x_2371_ = v___x_2368_;
goto v_reusejp_2370_;
}
else
{
lean_object* v_reuseFailAlloc_2372_; 
v_reuseFailAlloc_2372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2372_, 0, v_a_2366_);
v___x_2371_ = v_reuseFailAlloc_2372_;
goto v_reusejp_2370_;
}
v_reusejp_2370_:
{
return v___x_2371_;
}
}
}
else
{
lean_object* v_a_2374_; lean_object* v___x_2376_; uint8_t v_isShared_2377_; uint8_t v_isSharedCheck_2386_; 
v_a_2374_ = lean_ctor_get(v___x_2365_, 0);
v_isSharedCheck_2386_ = !lean_is_exclusive(v___x_2365_);
if (v_isSharedCheck_2386_ == 0)
{
v___x_2376_ = v___x_2365_;
v_isShared_2377_ = v_isSharedCheck_2386_;
goto v_resetjp_2375_;
}
else
{
lean_inc(v_a_2374_);
lean_dec(v___x_2365_);
v___x_2376_ = lean_box(0);
v_isShared_2377_ = v_isSharedCheck_2386_;
goto v_resetjp_2375_;
}
v_resetjp_2375_:
{
lean_object* v___x_2378_; uint8_t v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2384_; 
v___x_2378_ = lean_io_error_to_string(v_a_2374_);
v___x_2379_ = 3;
v___x_2380_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2380_, 0, v___x_2378_);
lean_ctor_set_uint8(v___x_2380_, sizeof(void*)*1, v___x_2379_);
lean_inc_ref(v_a_2208_);
v___x_2381_ = lean_apply_2(v_a_2208_, v___x_2380_, lean_box(0));
v___x_2382_ = lean_box(0);
if (v_isShared_2377_ == 0)
{
lean_ctor_set(v___x_2376_, 0, v___x_2382_);
v___x_2384_ = v___x_2376_;
goto v_reusejp_2383_;
}
else
{
lean_object* v_reuseFailAlloc_2385_; 
v_reuseFailAlloc_2385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2385_, 0, v___x_2382_);
v___x_2384_ = v_reuseFailAlloc_2385_;
goto v_reusejp_2383_;
}
v_reusejp_2383_:
{
return v___x_2384_;
}
}
}
}
}
else
{
lean_object* v_a_2387_; lean_object* v___x_2389_; uint8_t v_isShared_2390_; uint8_t v_isSharedCheck_2399_; 
lean_dec_ref(v___y_2260_);
lean_dec(v_lakeArgs_x3f_2247_);
lean_dec_ref(v_lakeEnv_2246_);
v_a_2387_ = lean_ctor_get(v___x_2267_, 0);
v_isSharedCheck_2399_ = !lean_is_exclusive(v___x_2267_);
if (v_isSharedCheck_2399_ == 0)
{
v___x_2389_ = v___x_2267_;
v_isShared_2390_ = v_isSharedCheck_2399_;
goto v_resetjp_2388_;
}
else
{
lean_inc(v_a_2387_);
lean_dec(v___x_2267_);
v___x_2389_ = lean_box(0);
v_isShared_2390_ = v_isSharedCheck_2399_;
goto v_resetjp_2388_;
}
v_resetjp_2388_:
{
lean_object* v___x_2391_; uint8_t v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2397_; 
v___x_2391_ = lean_io_error_to_string(v_a_2387_);
v___x_2392_ = 3;
v___x_2393_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2393_, 0, v___x_2391_);
lean_ctor_set_uint8(v___x_2393_, sizeof(void*)*1, v___x_2392_);
lean_inc_ref(v_a_2208_);
v___x_2394_ = lean_apply_2(v_a_2208_, v___x_2393_, lean_box(0));
v___x_2395_ = lean_box(0);
if (v_isShared_2390_ == 0)
{
lean_ctor_set(v___x_2389_, 0, v___x_2395_);
v___x_2397_ = v___x_2389_;
goto v_reusejp_2396_;
}
else
{
lean_object* v_reuseFailAlloc_2398_; 
v_reuseFailAlloc_2398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2398_, 0, v___x_2395_);
v___x_2397_ = v_reuseFailAlloc_2398_;
goto v_reusejp_2396_;
}
v_reusejp_2396_:
{
return v___x_2397_;
}
}
}
}
v___jp_2400_:
{
uint8_t v___x_2403_; lean_object* v___x_2404_; lean_object* v_toString_2405_; 
v___x_2403_ = 1;
v___x_2404_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13));
v_toString_2405_ = lean_ctor_get(v___y_2401_, 0);
lean_inc_ref(v_toString_2405_);
lean_dec_ref(v___y_2401_);
v___y_2257_ = v___x_2404_;
v___y_2258_ = v___x_2403_;
v___y_2259_ = v___y_2402_;
v___y_2260_ = v_toString_2405_;
goto v___jp_2256_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___boxed(lean_object* v_ws_2474_, lean_object* v_rootDeps_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_){
_start:
{
lean_object* v_res_2478_; 
v_res_2478_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain(v_ws_2474_, v_rootDeps_2475_, v_a_2476_);
lean_dec_ref(v_a_2476_);
lean_dec_ref(v_rootDeps_2475_);
return v_res_2478_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep(lean_object* v_pkg_2479_, lean_object* v_dep_2480_, lean_object* v_ws_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_){
_start:
{
lean_object* v___x_2485_; 
v___x_2485_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_2481_, v_pkg_2479_, v_dep_2480_, v_a_2482_, v_a_2483_);
if (lean_obj_tag(v___x_2485_) == 0)
{
lean_object* v_a_2486_; lean_object* v_fst_2487_; lean_object* v_snd_2488_; lean_object* v___x_2489_; 
v_a_2486_ = lean_ctor_get(v___x_2485_, 0);
lean_inc(v_a_2486_);
lean_dec_ref_known(v___x_2485_, 1);
v_fst_2487_ = lean_ctor_get(v_a_2486_, 0);
lean_inc_n(v_fst_2487_, 2);
v_snd_2488_ = lean_ctor_get(v_a_2486_, 1);
lean_inc(v_snd_2488_);
lean_dec(v_a_2486_);
v___x_2489_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v_fst_2487_, v_snd_2488_, v_a_2483_);
if (lean_obj_tag(v___x_2489_) == 0)
{
lean_object* v_a_2490_; lean_object* v___x_2492_; uint8_t v_isShared_2493_; uint8_t v_isSharedCheck_2506_; 
v_a_2490_ = lean_ctor_get(v___x_2489_, 0);
v_isSharedCheck_2506_ = !lean_is_exclusive(v___x_2489_);
if (v_isSharedCheck_2506_ == 0)
{
v___x_2492_ = v___x_2489_;
v_isShared_2493_ = v_isSharedCheck_2506_;
goto v_resetjp_2491_;
}
else
{
lean_inc(v_a_2490_);
lean_dec(v___x_2489_);
v___x_2492_ = lean_box(0);
v_isShared_2493_ = v_isSharedCheck_2506_;
goto v_resetjp_2491_;
}
v_resetjp_2491_:
{
lean_object* v_snd_2494_; lean_object* v___x_2496_; uint8_t v_isShared_2497_; uint8_t v_isSharedCheck_2504_; 
v_snd_2494_ = lean_ctor_get(v_a_2490_, 1);
v_isSharedCheck_2504_ = !lean_is_exclusive(v_a_2490_);
if (v_isSharedCheck_2504_ == 0)
{
lean_object* v_unused_2505_; 
v_unused_2505_ = lean_ctor_get(v_a_2490_, 0);
lean_dec(v_unused_2505_);
v___x_2496_ = v_a_2490_;
v_isShared_2497_ = v_isSharedCheck_2504_;
goto v_resetjp_2495_;
}
else
{
lean_inc(v_snd_2494_);
lean_dec(v_a_2490_);
v___x_2496_ = lean_box(0);
v_isShared_2497_ = v_isSharedCheck_2504_;
goto v_resetjp_2495_;
}
v_resetjp_2495_:
{
lean_object* v___x_2499_; 
if (v_isShared_2497_ == 0)
{
lean_ctor_set(v___x_2496_, 0, v_fst_2487_);
v___x_2499_ = v___x_2496_;
goto v_reusejp_2498_;
}
else
{
lean_object* v_reuseFailAlloc_2503_; 
v_reuseFailAlloc_2503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2503_, 0, v_fst_2487_);
lean_ctor_set(v_reuseFailAlloc_2503_, 1, v_snd_2494_);
v___x_2499_ = v_reuseFailAlloc_2503_;
goto v_reusejp_2498_;
}
v_reusejp_2498_:
{
lean_object* v___x_2501_; 
if (v_isShared_2493_ == 0)
{
lean_ctor_set(v___x_2492_, 0, v___x_2499_);
v___x_2501_ = v___x_2492_;
goto v_reusejp_2500_;
}
else
{
lean_object* v_reuseFailAlloc_2502_; 
v_reuseFailAlloc_2502_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2502_, 0, v___x_2499_);
v___x_2501_ = v_reuseFailAlloc_2502_;
goto v_reusejp_2500_;
}
v_reusejp_2500_:
{
return v___x_2501_;
}
}
}
}
}
else
{
lean_object* v_a_2507_; lean_object* v___x_2509_; uint8_t v_isShared_2510_; uint8_t v_isSharedCheck_2514_; 
lean_dec(v_fst_2487_);
v_a_2507_ = lean_ctor_get(v___x_2489_, 0);
v_isSharedCheck_2514_ = !lean_is_exclusive(v___x_2489_);
if (v_isSharedCheck_2514_ == 0)
{
v___x_2509_ = v___x_2489_;
v_isShared_2510_ = v_isSharedCheck_2514_;
goto v_resetjp_2508_;
}
else
{
lean_inc(v_a_2507_);
lean_dec(v___x_2489_);
v___x_2509_ = lean_box(0);
v_isShared_2510_ = v_isSharedCheck_2514_;
goto v_resetjp_2508_;
}
v_resetjp_2508_:
{
lean_object* v___x_2512_; 
if (v_isShared_2510_ == 0)
{
v___x_2512_ = v___x_2509_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2513_; 
v_reuseFailAlloc_2513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2513_, 0, v_a_2507_);
v___x_2512_ = v_reuseFailAlloc_2513_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
return v___x_2512_;
}
}
}
}
else
{
return v___x_2485_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep___boxed(lean_object* v_pkg_2515_, lean_object* v_dep_2516_, lean_object* v_ws_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_){
_start:
{
lean_object* v_res_2521_; 
v_res_2521_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep(v_pkg_2515_, v_dep_2516_, v_ws_2517_, v_a_2518_, v_a_2519_);
lean_dec_ref(v_a_2519_);
return v_res_2521_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(lean_object* v___y_2522_, lean_object* v_ws_2523_, lean_object* v_pkg_2524_, lean_object* v_dep_2525_, lean_object* v_a_2526_){
_start:
{
uint8_t v___y_2529_; lean_object* v___y_2530_; lean_object* v_name_2560_; lean_object* v___x_2561_; 
v_name_2560_ = lean_ctor_get(v_dep_2525_, 0);
v___x_2561_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_2526_, v_name_2560_);
if (lean_obj_tag(v___x_2561_) == 1)
{
lean_object* v_val_2562_; lean_object* v_lakeEnv_2563_; lean_object* v_packages_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v_config_2567_; lean_object* v_dir_2568_; lean_object* v_toWorkspaceConfig_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; 
lean_dec_ref(v_dep_2525_);
lean_dec_ref(v_pkg_2524_);
v_val_2562_ = lean_ctor_get(v___x_2561_, 0);
lean_inc(v_val_2562_);
lean_dec_ref_known(v___x_2561_, 1);
v_lakeEnv_2563_ = lean_ctor_get(v_ws_2523_, 0);
lean_inc_ref(v_lakeEnv_2563_);
v_packages_2564_ = lean_ctor_get(v_ws_2523_, 4);
lean_inc_ref(v_packages_2564_);
lean_dec_ref(v_ws_2523_);
v___x_2565_ = lean_unsigned_to_nat(0u);
v___x_2566_ = lean_array_fget(v_packages_2564_, v___x_2565_);
lean_dec_ref(v_packages_2564_);
v_config_2567_ = lean_ctor_get(v___x_2566_, 6);
lean_inc_ref(v_config_2567_);
v_dir_2568_ = lean_ctor_get(v___x_2566_, 4);
lean_inc_ref(v_dir_2568_);
lean_dec(v___x_2566_);
v_toWorkspaceConfig_2569_ = lean_ctor_get(v_config_2567_, 0);
lean_inc_ref(v_toWorkspaceConfig_2569_);
lean_dec_ref(v_config_2567_);
v___x_2570_ = l_System_FilePath_normalize(v_toWorkspaceConfig_2569_);
v___x_2571_ = l_Lake_PackageEntry_materialize(v_val_2562_, v_lakeEnv_2563_, v_dir_2568_, v___x_2570_, v___y_2522_);
lean_dec_ref(v_lakeEnv_2563_);
if (lean_obj_tag(v___x_2571_) == 0)
{
lean_object* v_a_2572_; lean_object* v___x_2574_; uint8_t v_isShared_2575_; uint8_t v_isSharedCheck_2580_; 
v_a_2572_ = lean_ctor_get(v___x_2571_, 0);
v_isSharedCheck_2580_ = !lean_is_exclusive(v___x_2571_);
if (v_isSharedCheck_2580_ == 0)
{
v___x_2574_ = v___x_2571_;
v_isShared_2575_ = v_isSharedCheck_2580_;
goto v_resetjp_2573_;
}
else
{
lean_inc(v_a_2572_);
lean_dec(v___x_2571_);
v___x_2574_ = lean_box(0);
v_isShared_2575_ = v_isSharedCheck_2580_;
goto v_resetjp_2573_;
}
v_resetjp_2573_:
{
lean_object* v___x_2576_; lean_object* v___x_2578_; 
v___x_2576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2576_, 0, v_a_2572_);
lean_ctor_set(v___x_2576_, 1, v_a_2526_);
if (v_isShared_2575_ == 0)
{
lean_ctor_set(v___x_2574_, 0, v___x_2576_);
v___x_2578_ = v___x_2574_;
goto v_reusejp_2577_;
}
else
{
lean_object* v_reuseFailAlloc_2579_; 
v_reuseFailAlloc_2579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2579_, 0, v___x_2576_);
v___x_2578_ = v_reuseFailAlloc_2579_;
goto v_reusejp_2577_;
}
v_reusejp_2577_:
{
return v___x_2578_;
}
}
}
else
{
lean_object* v_a_2581_; lean_object* v___x_2583_; uint8_t v_isShared_2584_; uint8_t v_isSharedCheck_2588_; 
lean_dec(v_a_2526_);
v_a_2581_ = lean_ctor_get(v___x_2571_, 0);
v_isSharedCheck_2588_ = !lean_is_exclusive(v___x_2571_);
if (v_isSharedCheck_2588_ == 0)
{
v___x_2583_ = v___x_2571_;
v_isShared_2584_ = v_isSharedCheck_2588_;
goto v_resetjp_2582_;
}
else
{
lean_inc(v_a_2581_);
lean_dec(v___x_2571_);
v___x_2583_ = lean_box(0);
v_isShared_2584_ = v_isSharedCheck_2588_;
goto v_resetjp_2582_;
}
v_resetjp_2582_:
{
lean_object* v___x_2586_; 
if (v_isShared_2584_ == 0)
{
v___x_2586_ = v___x_2583_;
goto v_reusejp_2585_;
}
else
{
lean_object* v_reuseFailAlloc_2587_; 
v_reuseFailAlloc_2587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2587_, 0, v_a_2581_);
v___x_2586_ = v_reuseFailAlloc_2587_;
goto v_reusejp_2585_;
}
v_reusejp_2585_:
{
return v___x_2586_;
}
}
}
}
else
{
lean_object* v_wsIdx_2589_; lean_object* v_relDir_2590_; uint8_t v___y_2592_; lean_object* v___x_2596_; uint8_t v___x_2597_; 
lean_dec(v___x_2561_);
v_wsIdx_2589_ = lean_ctor_get(v_pkg_2524_, 0);
lean_inc(v_wsIdx_2589_);
v_relDir_2590_ = lean_ctor_get(v_pkg_2524_, 5);
lean_inc_ref(v_relDir_2590_);
lean_dec_ref(v_pkg_2524_);
v___x_2596_ = lean_unsigned_to_nat(0u);
v___x_2597_ = lean_nat_dec_eq(v_wsIdx_2589_, v___x_2596_);
lean_dec(v_wsIdx_2589_);
if (v___x_2597_ == 0)
{
uint8_t v___x_2598_; 
v___x_2598_ = 1;
v___y_2592_ = v___x_2598_;
goto v___jp_2591_;
}
else
{
uint8_t v___x_2599_; 
v___x_2599_ = 0;
v___y_2592_ = v___x_2599_;
goto v___jp_2591_;
}
v___jp_2591_:
{
lean_object* v___x_2593_; uint8_t v___x_2594_; 
v___x_2593_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0));
v___x_2594_ = lean_string_dec_eq(v_relDir_2590_, v___x_2593_);
if (v___x_2594_ == 0)
{
lean_object* v___x_2595_; 
v___x_2595_ = l_Lake_joinRelative(v_relDir_2590_, v___x_2593_);
v___y_2529_ = v___y_2592_;
v___y_2530_ = v___x_2595_;
goto v___jp_2528_;
}
else
{
v___y_2529_ = v___y_2592_;
v___y_2530_ = v_relDir_2590_;
goto v___jp_2528_;
}
}
}
v___jp_2528_:
{
lean_object* v_lakeEnv_2531_; lean_object* v_packages_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v_config_2535_; lean_object* v_dir_2536_; lean_object* v_toWorkspaceConfig_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; 
v_lakeEnv_2531_ = lean_ctor_get(v_ws_2523_, 0);
lean_inc_ref(v_lakeEnv_2531_);
v_packages_2532_ = lean_ctor_get(v_ws_2523_, 4);
lean_inc_ref(v_packages_2532_);
lean_dec_ref(v_ws_2523_);
v___x_2533_ = lean_unsigned_to_nat(0u);
v___x_2534_ = lean_array_fget(v_packages_2532_, v___x_2533_);
lean_dec_ref(v_packages_2532_);
v_config_2535_ = lean_ctor_get(v___x_2534_, 6);
lean_inc_ref(v_config_2535_);
v_dir_2536_ = lean_ctor_get(v___x_2534_, 4);
lean_inc_ref(v_dir_2536_);
lean_dec(v___x_2534_);
v_toWorkspaceConfig_2537_ = lean_ctor_get(v_config_2535_, 0);
lean_inc_ref(v_toWorkspaceConfig_2537_);
lean_dec_ref(v_config_2535_);
v___x_2538_ = l_System_FilePath_normalize(v_toWorkspaceConfig_2537_);
v___x_2539_ = l_Lake_Dependency_materialize(v_dep_2525_, v___y_2529_, v_lakeEnv_2531_, v_dir_2536_, v___x_2538_, v___y_2530_, v___y_2522_);
if (lean_obj_tag(v___x_2539_) == 0)
{
lean_object* v_a_2540_; lean_object* v___x_2542_; uint8_t v_isShared_2543_; uint8_t v_isSharedCheck_2551_; 
v_a_2540_ = lean_ctor_get(v___x_2539_, 0);
v_isSharedCheck_2551_ = !lean_is_exclusive(v___x_2539_);
if (v_isSharedCheck_2551_ == 0)
{
v___x_2542_ = v___x_2539_;
v_isShared_2543_ = v_isSharedCheck_2551_;
goto v_resetjp_2541_;
}
else
{
lean_inc(v_a_2540_);
lean_dec(v___x_2539_);
v___x_2542_ = lean_box(0);
v_isShared_2543_ = v_isSharedCheck_2551_;
goto v_resetjp_2541_;
}
v_resetjp_2541_:
{
lean_object* v_manifestEntry_2544_; lean_object* v_name_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2549_; 
v_manifestEntry_2544_ = lean_ctor_get(v_a_2540_, 4);
v_name_2545_ = lean_ctor_get(v_manifestEntry_2544_, 0);
lean_inc_ref(v_manifestEntry_2544_);
lean_inc(v_name_2545_);
v___x_2546_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_2545_, v_manifestEntry_2544_, v_a_2526_);
v___x_2547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2547_, 0, v_a_2540_);
lean_ctor_set(v___x_2547_, 1, v___x_2546_);
if (v_isShared_2543_ == 0)
{
lean_ctor_set(v___x_2542_, 0, v___x_2547_);
v___x_2549_ = v___x_2542_;
goto v_reusejp_2548_;
}
else
{
lean_object* v_reuseFailAlloc_2550_; 
v_reuseFailAlloc_2550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2550_, 0, v___x_2547_);
v___x_2549_ = v_reuseFailAlloc_2550_;
goto v_reusejp_2548_;
}
v_reusejp_2548_:
{
return v___x_2549_;
}
}
}
else
{
lean_object* v_a_2552_; lean_object* v___x_2554_; uint8_t v_isShared_2555_; uint8_t v_isSharedCheck_2559_; 
lean_dec(v_a_2526_);
v_a_2552_ = lean_ctor_get(v___x_2539_, 0);
v_isSharedCheck_2559_ = !lean_is_exclusive(v___x_2539_);
if (v_isSharedCheck_2559_ == 0)
{
v___x_2554_ = v___x_2539_;
v_isShared_2555_ = v_isSharedCheck_2559_;
goto v_resetjp_2553_;
}
else
{
lean_inc(v_a_2552_);
lean_dec(v___x_2539_);
v___x_2554_ = lean_box(0);
v_isShared_2555_ = v_isSharedCheck_2559_;
goto v_resetjp_2553_;
}
v_resetjp_2553_:
{
lean_object* v___x_2557_; 
if (v_isShared_2555_ == 0)
{
v___x_2557_ = v___x_2554_;
goto v_reusejp_2556_;
}
else
{
lean_object* v_reuseFailAlloc_2558_; 
v_reuseFailAlloc_2558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2558_, 0, v_a_2552_);
v___x_2557_ = v_reuseFailAlloc_2558_;
goto v_reusejp_2556_;
}
v_reusejp_2556_:
{
return v___x_2557_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0___boxed(lean_object* v___y_2600_, lean_object* v_ws_2601_, lean_object* v_pkg_2602_, lean_object* v_dep_2603_, lean_object* v_a_2604_, lean_object* v_a_2605_){
_start:
{
lean_object* v_res_2606_; 
v_res_2606_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(v___y_2600_, v_ws_2601_, v_pkg_2602_, v_dep_2603_, v_a_2604_);
lean_dec_ref(v___y_2600_);
return v_res_2606_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(lean_object* v___y_2607_, lean_object* v_dep_2608_, lean_object* v_a_2609_){
_start:
{
lean_object* v_manifestEntry_2611_; lean_object* v_pkgDir_2612_; lean_object* v_name_2613_; lean_object* v_manifestFile_x3f_2614_; lean_object* v___y_2616_; lean_object* v_fst_2617_; lean_object* v_snd_2618_; lean_object* v___y_2667_; lean_object* v___y_2668_; lean_object* v___y_2669_; lean_object* v_val_2670_; lean_object* v___y_2686_; 
v_manifestEntry_2611_ = lean_ctor_get(v_dep_2608_, 4);
v_pkgDir_2612_ = lean_ctor_get(v_dep_2608_, 0);
v_name_2613_ = lean_ctor_get(v_manifestEntry_2611_, 0);
v_manifestFile_x3f_2614_ = lean_ctor_get(v_manifestEntry_2611_, 3);
if (lean_obj_tag(v_manifestFile_x3f_2614_) == 0)
{
lean_object* v___x_2706_; lean_object* v___x_2707_; 
v___x_2706_ = l_Lake_defaultManifestFile;
lean_inc_ref(v_pkgDir_2612_);
v___x_2707_ = l_Lake_joinRelative(v_pkgDir_2612_, v___x_2706_);
v___y_2686_ = v___x_2707_;
goto v___jp_2685_;
}
else
{
lean_object* v_val_2708_; lean_object* v___x_2709_; 
v_val_2708_ = lean_ctor_get(v_manifestFile_x3f_2614_, 0);
lean_inc(v_val_2708_);
lean_inc_ref(v_pkgDir_2612_);
v___x_2709_ = l_Lake_joinRelative(v_pkgDir_2612_, v_val_2708_);
v___y_2686_ = v___x_2709_;
goto v___jp_2685_;
}
v___jp_2615_:
{
if (lean_obj_tag(v_fst_2617_) == 0)
{
lean_object* v_a_2619_; lean_object* v___x_2621_; uint8_t v_isShared_2622_; uint8_t v_isSharedCheck_2648_; 
lean_inc(v_name_2613_);
lean_dec_ref(v_dep_2608_);
v_a_2619_ = lean_ctor_get(v_fst_2617_, 0);
v_isSharedCheck_2648_ = !lean_is_exclusive(v_fst_2617_);
if (v_isSharedCheck_2648_ == 0)
{
v___x_2621_ = v_fst_2617_;
v_isShared_2622_ = v_isSharedCheck_2648_;
goto v_resetjp_2620_;
}
else
{
lean_inc(v_a_2619_);
lean_dec(v_fst_2617_);
v___x_2621_ = lean_box(0);
v_isShared_2622_ = v_isSharedCheck_2648_;
goto v_resetjp_2620_;
}
v_resetjp_2620_:
{
if (lean_obj_tag(v_a_2619_) == 11)
{
uint8_t v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; uint8_t v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2633_; 
lean_dec_ref_known(v_a_2619_, 2);
v___x_2623_ = 0;
v___x_2624_ = l_Lean_Name_toString(v_name_2613_, v___x_2623_);
v___x_2625_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0));
v___x_2626_ = lean_string_append(v___x_2624_, v___x_2625_);
v___x_2627_ = lean_string_append(v___x_2626_, v___y_2616_);
lean_dec_ref(v___y_2616_);
v___x_2628_ = 2;
v___x_2629_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2629_, 0, v___x_2627_);
lean_ctor_set_uint8(v___x_2629_, sizeof(void*)*1, v___x_2628_);
v___x_2630_ = lean_apply_2(v___y_2607_, v___x_2629_, lean_box(0));
v___x_2631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2631_, 0, v___x_2630_);
lean_ctor_set(v___x_2631_, 1, v_snd_2618_);
if (v_isShared_2622_ == 0)
{
lean_ctor_set(v___x_2621_, 0, v___x_2631_);
v___x_2633_ = v___x_2621_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2634_; 
v_reuseFailAlloc_2634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2634_, 0, v___x_2631_);
v___x_2633_ = v_reuseFailAlloc_2634_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
return v___x_2633_;
}
}
else
{
uint8_t v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; uint8_t v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2646_; 
lean_dec_ref(v___y_2616_);
v___x_2635_ = 0;
v___x_2636_ = l_Lean_Name_toString(v_name_2613_, v___x_2635_);
v___x_2637_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1));
v___x_2638_ = lean_string_append(v___x_2636_, v___x_2637_);
v___x_2639_ = lean_io_error_to_string(v_a_2619_);
v___x_2640_ = lean_string_append(v___x_2638_, v___x_2639_);
lean_dec_ref(v___x_2639_);
v___x_2641_ = 2;
v___x_2642_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2642_, 0, v___x_2640_);
lean_ctor_set_uint8(v___x_2642_, sizeof(void*)*1, v___x_2641_);
v___x_2643_ = lean_apply_2(v___y_2607_, v___x_2642_, lean_box(0));
v___x_2644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2644_, 0, v___x_2643_);
lean_ctor_set(v___x_2644_, 1, v_snd_2618_);
if (v_isShared_2622_ == 0)
{
lean_ctor_set(v___x_2621_, 0, v___x_2644_);
v___x_2646_ = v___x_2621_;
goto v_reusejp_2645_;
}
else
{
lean_object* v_reuseFailAlloc_2647_; 
v_reuseFailAlloc_2647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2647_, 0, v___x_2644_);
v___x_2646_ = v_reuseFailAlloc_2647_;
goto v_reusejp_2645_;
}
v_reusejp_2645_:
{
return v___x_2646_;
}
}
}
}
else
{
lean_object* v_a_2649_; lean_object* v___x_2651_; uint8_t v_isShared_2652_; uint8_t v_isSharedCheck_2665_; 
lean_dec_ref(v___y_2616_);
lean_dec_ref(v___y_2607_);
v_a_2649_ = lean_ctor_get(v_fst_2617_, 0);
v_isSharedCheck_2665_ = !lean_is_exclusive(v_fst_2617_);
if (v_isSharedCheck_2665_ == 0)
{
v___x_2651_ = v_fst_2617_;
v_isShared_2652_ = v_isSharedCheck_2665_;
goto v_resetjp_2650_;
}
else
{
lean_inc(v_a_2649_);
lean_dec(v_fst_2617_);
v___x_2651_ = lean_box(0);
v_isShared_2652_ = v_isSharedCheck_2665_;
goto v_resetjp_2650_;
}
v_resetjp_2650_:
{
lean_object* v_packages_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; uint8_t v___x_2657_; 
v_packages_2653_ = lean_ctor_get(v_a_2649_, 3);
lean_inc_ref(v_packages_2653_);
lean_dec(v_a_2649_);
v___x_2654_ = lean_unsigned_to_nat(0u);
v___x_2655_ = lean_array_get_size(v_packages_2653_);
v___x_2656_ = lean_box(0);
v___x_2657_ = lean_nat_dec_lt(v___x_2654_, v___x_2655_);
if (v___x_2657_ == 0)
{
lean_object* v___x_2658_; lean_object* v___x_2660_; 
lean_dec_ref(v_packages_2653_);
lean_dec_ref(v_dep_2608_);
v___x_2658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2658_, 0, v___x_2656_);
lean_ctor_set(v___x_2658_, 1, v_snd_2618_);
if (v_isShared_2652_ == 0)
{
lean_ctor_set_tag(v___x_2651_, 0);
lean_ctor_set(v___x_2651_, 0, v___x_2658_);
v___x_2660_ = v___x_2651_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2661_; 
v_reuseFailAlloc_2661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2661_, 0, v___x_2658_);
v___x_2660_ = v_reuseFailAlloc_2661_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
return v___x_2660_;
}
}
else
{
size_t v___x_2662_; size_t v___x_2663_; lean_object* v___x_2664_; 
lean_del_object(v___x_2651_);
v___x_2662_ = ((size_t)0ULL);
v___x_2663_ = lean_usize_of_nat(v___x_2655_);
v___x_2664_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_2608_, v_packages_2653_, v___x_2662_, v___x_2663_, v___x_2656_, v_snd_2618_);
lean_dec_ref(v_packages_2653_);
return v___x_2664_;
}
}
}
}
v___jp_2666_:
{
lean_object* v___x_2671_; uint8_t v___x_2672_; 
v___x_2671_ = lean_array_get_size(v___y_2669_);
v___x_2672_ = lean_nat_dec_lt(v___y_2668_, v___x_2671_);
if (v___x_2672_ == 0)
{
v___y_2616_ = v___y_2667_;
v_fst_2617_ = v_val_2670_;
v_snd_2618_ = v_a_2609_;
goto v___jp_2615_;
}
else
{
lean_object* v___x_2673_; size_t v___x_2674_; size_t v___x_2675_; lean_object* v___x_2676_; 
v___x_2673_ = lean_box(0);
v___x_2674_ = ((size_t)0ULL);
v___x_2675_ = lean_usize_of_nat(v___x_2671_);
v___x_2676_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_2669_, v___x_2674_, v___x_2675_, v___x_2673_, v___y_2607_);
if (lean_obj_tag(v___x_2676_) == 0)
{
lean_dec_ref_known(v___x_2676_, 1);
v___y_2616_ = v___y_2667_;
v_fst_2617_ = v_val_2670_;
v_snd_2618_ = v_a_2609_;
goto v___jp_2615_;
}
else
{
lean_object* v_a_2677_; lean_object* v___x_2679_; uint8_t v_isShared_2680_; uint8_t v_isSharedCheck_2684_; 
lean_dec_ref(v_val_2670_);
lean_dec_ref(v___y_2667_);
lean_dec(v_a_2609_);
lean_dec_ref(v_dep_2608_);
lean_dec_ref(v___y_2607_);
v_a_2677_ = lean_ctor_get(v___x_2676_, 0);
v_isSharedCheck_2684_ = !lean_is_exclusive(v___x_2676_);
if (v_isSharedCheck_2684_ == 0)
{
v___x_2679_ = v___x_2676_;
v_isShared_2680_ = v_isSharedCheck_2684_;
goto v_resetjp_2678_;
}
else
{
lean_inc(v_a_2677_);
lean_dec(v___x_2676_);
v___x_2679_ = lean_box(0);
v_isShared_2680_ = v_isSharedCheck_2684_;
goto v_resetjp_2678_;
}
v_resetjp_2678_:
{
lean_object* v___x_2682_; 
if (v_isShared_2680_ == 0)
{
v___x_2682_ = v___x_2679_;
goto v_reusejp_2681_;
}
else
{
lean_object* v_reuseFailAlloc_2683_; 
v_reuseFailAlloc_2683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2683_, 0, v_a_2677_);
v___x_2682_ = v_reuseFailAlloc_2683_;
goto v_reusejp_2681_;
}
v_reusejp_2681_:
{
return v___x_2682_;
}
}
}
}
}
v___jp_2685_:
{
lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; 
v___x_2687_ = lean_unsigned_to_nat(0u);
v___x_2688_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___y_2686_);
v___x_2689_ = l_Lake_Manifest_load(v___y_2686_);
if (lean_obj_tag(v___x_2689_) == 0)
{
lean_object* v_a_2690_; lean_object* v___x_2692_; uint8_t v_isShared_2693_; uint8_t v_isSharedCheck_2697_; 
v_a_2690_ = lean_ctor_get(v___x_2689_, 0);
v_isSharedCheck_2697_ = !lean_is_exclusive(v___x_2689_);
if (v_isSharedCheck_2697_ == 0)
{
v___x_2692_ = v___x_2689_;
v_isShared_2693_ = v_isSharedCheck_2697_;
goto v_resetjp_2691_;
}
else
{
lean_inc(v_a_2690_);
lean_dec(v___x_2689_);
v___x_2692_ = lean_box(0);
v_isShared_2693_ = v_isSharedCheck_2697_;
goto v_resetjp_2691_;
}
v_resetjp_2691_:
{
lean_object* v___x_2695_; 
if (v_isShared_2693_ == 0)
{
lean_ctor_set_tag(v___x_2692_, 1);
v___x_2695_ = v___x_2692_;
goto v_reusejp_2694_;
}
else
{
lean_object* v_reuseFailAlloc_2696_; 
v_reuseFailAlloc_2696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2696_, 0, v_a_2690_);
v___x_2695_ = v_reuseFailAlloc_2696_;
goto v_reusejp_2694_;
}
v_reusejp_2694_:
{
v___y_2667_ = v___y_2686_;
v___y_2668_ = v___x_2687_;
v___y_2669_ = v___x_2688_;
v_val_2670_ = v___x_2695_;
goto v___jp_2666_;
}
}
}
else
{
lean_object* v_a_2698_; lean_object* v___x_2700_; uint8_t v_isShared_2701_; uint8_t v_isSharedCheck_2705_; 
v_a_2698_ = lean_ctor_get(v___x_2689_, 0);
v_isSharedCheck_2705_ = !lean_is_exclusive(v___x_2689_);
if (v_isSharedCheck_2705_ == 0)
{
v___x_2700_ = v___x_2689_;
v_isShared_2701_ = v_isSharedCheck_2705_;
goto v_resetjp_2699_;
}
else
{
lean_inc(v_a_2698_);
lean_dec(v___x_2689_);
v___x_2700_ = lean_box(0);
v_isShared_2701_ = v_isSharedCheck_2705_;
goto v_resetjp_2699_;
}
v_resetjp_2699_:
{
lean_object* v___x_2703_; 
if (v_isShared_2701_ == 0)
{
lean_ctor_set_tag(v___x_2700_, 0);
v___x_2703_ = v___x_2700_;
goto v_reusejp_2702_;
}
else
{
lean_object* v_reuseFailAlloc_2704_; 
v_reuseFailAlloc_2704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2704_, 0, v_a_2698_);
v___x_2703_ = v_reuseFailAlloc_2704_;
goto v_reusejp_2702_;
}
v_reusejp_2702_:
{
v___y_2667_ = v___y_2686_;
v___y_2668_ = v___x_2687_;
v___y_2669_ = v___x_2688_;
v_val_2670_ = v___x_2703_;
goto v___jp_2666_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1___boxed(lean_object* v___y_2710_, lean_object* v_dep_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_){
_start:
{
lean_object* v_res_2714_; 
v_res_2714_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(v___y_2710_, v_dep_2711_, v_a_2712_);
return v_res_2714_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(lean_object* v___y_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_){
_start:
{
lean_object* v___x_2721_; 
v___x_2721_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(v___y_2719_, v___y_2717_, v___y_2715_, v___y_2716_, v___y_2718_);
if (lean_obj_tag(v___x_2721_) == 0)
{
lean_object* v_a_2722_; lean_object* v_fst_2723_; lean_object* v_snd_2724_; lean_object* v___x_2725_; 
v_a_2722_ = lean_ctor_get(v___x_2721_, 0);
lean_inc(v_a_2722_);
lean_dec_ref_known(v___x_2721_, 1);
v_fst_2723_ = lean_ctor_get(v_a_2722_, 0);
lean_inc_n(v_fst_2723_, 2);
v_snd_2724_ = lean_ctor_get(v_a_2722_, 1);
lean_inc(v_snd_2724_);
lean_dec(v_a_2722_);
v___x_2725_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(v___y_2719_, v_fst_2723_, v_snd_2724_);
if (lean_obj_tag(v___x_2725_) == 0)
{
lean_object* v_a_2726_; lean_object* v___x_2728_; uint8_t v_isShared_2729_; uint8_t v_isSharedCheck_2742_; 
v_a_2726_ = lean_ctor_get(v___x_2725_, 0);
v_isSharedCheck_2742_ = !lean_is_exclusive(v___x_2725_);
if (v_isSharedCheck_2742_ == 0)
{
v___x_2728_ = v___x_2725_;
v_isShared_2729_ = v_isSharedCheck_2742_;
goto v_resetjp_2727_;
}
else
{
lean_inc(v_a_2726_);
lean_dec(v___x_2725_);
v___x_2728_ = lean_box(0);
v_isShared_2729_ = v_isSharedCheck_2742_;
goto v_resetjp_2727_;
}
v_resetjp_2727_:
{
lean_object* v_snd_2730_; lean_object* v___x_2732_; uint8_t v_isShared_2733_; uint8_t v_isSharedCheck_2740_; 
v_snd_2730_ = lean_ctor_get(v_a_2726_, 1);
v_isSharedCheck_2740_ = !lean_is_exclusive(v_a_2726_);
if (v_isSharedCheck_2740_ == 0)
{
lean_object* v_unused_2741_; 
v_unused_2741_ = lean_ctor_get(v_a_2726_, 0);
lean_dec(v_unused_2741_);
v___x_2732_ = v_a_2726_;
v_isShared_2733_ = v_isSharedCheck_2740_;
goto v_resetjp_2731_;
}
else
{
lean_inc(v_snd_2730_);
lean_dec(v_a_2726_);
v___x_2732_ = lean_box(0);
v_isShared_2733_ = v_isSharedCheck_2740_;
goto v_resetjp_2731_;
}
v_resetjp_2731_:
{
lean_object* v___x_2735_; 
if (v_isShared_2733_ == 0)
{
lean_ctor_set(v___x_2732_, 0, v_fst_2723_);
v___x_2735_ = v___x_2732_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2739_; 
v_reuseFailAlloc_2739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2739_, 0, v_fst_2723_);
lean_ctor_set(v_reuseFailAlloc_2739_, 1, v_snd_2730_);
v___x_2735_ = v_reuseFailAlloc_2739_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
lean_object* v___x_2737_; 
if (v_isShared_2729_ == 0)
{
lean_ctor_set(v___x_2728_, 0, v___x_2735_);
v___x_2737_ = v___x_2728_;
goto v_reusejp_2736_;
}
else
{
lean_object* v_reuseFailAlloc_2738_; 
v_reuseFailAlloc_2738_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2738_, 0, v___x_2735_);
v___x_2737_ = v_reuseFailAlloc_2738_;
goto v_reusejp_2736_;
}
v_reusejp_2736_:
{
return v___x_2737_;
}
}
}
}
}
else
{
lean_object* v_a_2743_; lean_object* v___x_2745_; uint8_t v_isShared_2746_; uint8_t v_isSharedCheck_2750_; 
lean_dec(v_fst_2723_);
v_a_2743_ = lean_ctor_get(v___x_2725_, 0);
v_isSharedCheck_2750_ = !lean_is_exclusive(v___x_2725_);
if (v_isSharedCheck_2750_ == 0)
{
v___x_2745_ = v___x_2725_;
v_isShared_2746_ = v_isSharedCheck_2750_;
goto v_resetjp_2744_;
}
else
{
lean_inc(v_a_2743_);
lean_dec(v___x_2725_);
v___x_2745_ = lean_box(0);
v_isShared_2746_ = v_isSharedCheck_2750_;
goto v_resetjp_2744_;
}
v_resetjp_2744_:
{
lean_object* v___x_2748_; 
if (v_isShared_2746_ == 0)
{
v___x_2748_ = v___x_2745_;
goto v_reusejp_2747_;
}
else
{
lean_object* v_reuseFailAlloc_2749_; 
v_reuseFailAlloc_2749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2749_, 0, v_a_2743_);
v___x_2748_ = v_reuseFailAlloc_2749_;
goto v_reusejp_2747_;
}
v_reusejp_2747_:
{
return v___x_2748_;
}
}
}
}
else
{
lean_dec_ref(v___y_2719_);
return v___x_2721_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0___boxed(lean_object* v___y_2751_, lean_object* v___y_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_){
_start:
{
lean_object* v_res_2757_; 
v_res_2757_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(v___y_2751_, v___y_2752_, v___y_2753_, v___y_2754_, v___y_2755_);
return v_res_2757_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(lean_object* v_a_2758_, lean_object* v_ws_2759_, lean_object* v_toUpdate_2760_, lean_object* v_a_2761_){
_start:
{
lean_object* v___y_2764_; lean_object* v___y_2769_; lean_object* v_fst_2770_; lean_object* v_snd_2771_; lean_object* v_packages_2790_; lean_object* v___x_2791_; lean_object* v___y_2793_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v_val_2796_; lean_object* v___y_2812_; lean_object* v___y_2813_; lean_object* v___y_2814_; lean_object* v_a_2815_; lean_object* v___x_2817_; lean_object* v_baseName_2818_; lean_object* v_dir_2819_; lean_object* v_config_2820_; lean_object* v_relManifestFile_2821_; lean_object* v_depConfigs_2822_; lean_object* v___y_2824_; lean_object* v___y_2825_; lean_object* v___y_2826_; uint8_t v_fst_2827_; lean_object* v_snd_2828_; lean_object* v_packagesDir_x3f_2859_; lean_object* v___y_2860_; lean_object* v___y_2861_; uint8_t v___x_2882_; lean_object* v_rootName_2883_; lean_object* v_fst_2885_; lean_object* v_snd_2886_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v_val_2953_; lean_object* v___x_2967_; 
v_packages_2790_ = lean_ctor_get(v_ws_2759_, 4);
v___x_2791_ = lean_unsigned_to_nat(0u);
v___x_2817_ = lean_array_fget_borrowed(v_packages_2790_, v___x_2791_);
v_baseName_2818_ = lean_ctor_get(v___x_2817_, 1);
v_dir_2819_ = lean_ctor_get(v___x_2817_, 4);
v_config_2820_ = lean_ctor_get(v___x_2817_, 6);
v_relManifestFile_2821_ = lean_ctor_get(v___x_2817_, 9);
v_depConfigs_2822_ = lean_ctor_get(v___x_2817_, 12);
v___x_2882_ = 0;
lean_inc(v_baseName_2818_);
v_rootName_2883_ = l_Lean_Name_toString(v_baseName_2818_, v___x_2882_);
lean_inc_ref(v_relManifestFile_2821_);
lean_inc_ref(v_dir_2819_);
v___x_2950_ = l_Lake_joinRelative(v_dir_2819_, v_relManifestFile_2821_);
v___x_2951_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_2967_ = l_Lake_Manifest_load(v___x_2950_);
if (lean_obj_tag(v___x_2967_) == 0)
{
lean_object* v_a_2968_; lean_object* v___x_2970_; uint8_t v_isShared_2971_; uint8_t v_isSharedCheck_2975_; 
v_a_2968_ = lean_ctor_get(v___x_2967_, 0);
v_isSharedCheck_2975_ = !lean_is_exclusive(v___x_2967_);
if (v_isSharedCheck_2975_ == 0)
{
v___x_2970_ = v___x_2967_;
v_isShared_2971_ = v_isSharedCheck_2975_;
goto v_resetjp_2969_;
}
else
{
lean_inc(v_a_2968_);
lean_dec(v___x_2967_);
v___x_2970_ = lean_box(0);
v_isShared_2971_ = v_isSharedCheck_2975_;
goto v_resetjp_2969_;
}
v_resetjp_2969_:
{
lean_object* v___x_2973_; 
if (v_isShared_2971_ == 0)
{
lean_ctor_set_tag(v___x_2970_, 1);
v___x_2973_ = v___x_2970_;
goto v_reusejp_2972_;
}
else
{
lean_object* v_reuseFailAlloc_2974_; 
v_reuseFailAlloc_2974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2974_, 0, v_a_2968_);
v___x_2973_ = v_reuseFailAlloc_2974_;
goto v_reusejp_2972_;
}
v_reusejp_2972_:
{
v_val_2953_ = v___x_2973_;
goto v___jp_2952_;
}
}
}
else
{
lean_object* v_a_2976_; lean_object* v___x_2978_; uint8_t v_isShared_2979_; uint8_t v_isSharedCheck_2983_; 
v_a_2976_ = lean_ctor_get(v___x_2967_, 0);
v_isSharedCheck_2983_ = !lean_is_exclusive(v___x_2967_);
if (v_isSharedCheck_2983_ == 0)
{
v___x_2978_ = v___x_2967_;
v_isShared_2979_ = v_isSharedCheck_2983_;
goto v_resetjp_2977_;
}
else
{
lean_inc(v_a_2976_);
lean_dec(v___x_2967_);
v___x_2978_ = lean_box(0);
v_isShared_2979_ = v_isSharedCheck_2983_;
goto v_resetjp_2977_;
}
v_resetjp_2977_:
{
lean_object* v___x_2981_; 
if (v_isShared_2979_ == 0)
{
lean_ctor_set_tag(v___x_2978_, 0);
v___x_2981_ = v___x_2978_;
goto v_reusejp_2980_;
}
else
{
lean_object* v_reuseFailAlloc_2982_; 
v_reuseFailAlloc_2982_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2982_, 0, v_a_2976_);
v___x_2981_ = v_reuseFailAlloc_2982_;
goto v_reusejp_2980_;
}
v_reusejp_2980_:
{
v_val_2953_ = v___x_2981_;
goto v___jp_2952_;
}
}
}
v___jp_2763_:
{
lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; 
v___x_2765_ = lean_box(0);
v___x_2766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2766_, 0, v___x_2765_);
lean_ctor_set(v___x_2766_, 1, v___y_2764_);
v___x_2767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2767_, 0, v___x_2766_);
return v___x_2767_;
}
v___jp_2768_:
{
if (lean_obj_tag(v_fst_2770_) == 0)
{
lean_object* v_a_2772_; lean_object* v___x_2774_; uint8_t v_isShared_2775_; uint8_t v_isSharedCheck_2786_; 
lean_dec(v_snd_2771_);
v_a_2772_ = lean_ctor_get(v_fst_2770_, 0);
v_isSharedCheck_2786_ = !lean_is_exclusive(v_fst_2770_);
if (v_isSharedCheck_2786_ == 0)
{
v___x_2774_ = v_fst_2770_;
v_isShared_2775_ = v_isSharedCheck_2786_;
goto v_resetjp_2773_;
}
else
{
lean_inc(v_a_2772_);
lean_dec(v_fst_2770_);
v___x_2774_ = lean_box(0);
v_isShared_2775_ = v_isSharedCheck_2786_;
goto v_resetjp_2773_;
}
v_resetjp_2773_:
{
lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; uint8_t v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2784_; 
v___x_2776_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__0));
v___x_2777_ = lean_io_error_to_string(v_a_2772_);
v___x_2778_ = lean_string_append(v___x_2776_, v___x_2777_);
lean_dec_ref(v___x_2777_);
v___x_2779_ = 3;
v___x_2780_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2780_, 0, v___x_2778_);
lean_ctor_set_uint8(v___x_2780_, sizeof(void*)*1, v___x_2779_);
lean_inc_ref(v___y_2769_);
v___x_2781_ = lean_apply_2(v___y_2769_, v___x_2780_, lean_box(0));
v___x_2782_ = lean_box(0);
if (v_isShared_2775_ == 0)
{
lean_ctor_set_tag(v___x_2774_, 1);
lean_ctor_set(v___x_2774_, 0, v___x_2782_);
v___x_2784_ = v___x_2774_;
goto v_reusejp_2783_;
}
else
{
lean_object* v_reuseFailAlloc_2785_; 
v_reuseFailAlloc_2785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2785_, 0, v___x_2782_);
v___x_2784_ = v_reuseFailAlloc_2785_;
goto v_reusejp_2783_;
}
v_reusejp_2783_:
{
return v___x_2784_;
}
}
}
else
{
lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; 
lean_dec_ref(v_fst_2770_);
v___x_2787_ = lean_box(0);
v___x_2788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2788_, 0, v___x_2787_);
lean_ctor_set(v___x_2788_, 1, v_snd_2771_);
v___x_2789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2789_, 0, v___x_2788_);
return v___x_2789_;
}
}
v___jp_2792_:
{
lean_object* v___x_2797_; uint8_t v___x_2798_; 
v___x_2797_ = lean_array_get_size(v___y_2795_);
v___x_2798_ = lean_nat_dec_lt(v___x_2791_, v___x_2797_);
if (v___x_2798_ == 0)
{
v___y_2769_ = v___y_2793_;
v_fst_2770_ = v_val_2796_;
v_snd_2771_ = v___y_2794_;
goto v___jp_2768_;
}
else
{
lean_object* v___x_2799_; size_t v___x_2800_; size_t v___x_2801_; lean_object* v___x_2802_; 
v___x_2799_ = lean_box(0);
v___x_2800_ = ((size_t)0ULL);
v___x_2801_ = lean_usize_of_nat(v___x_2797_);
v___x_2802_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_2795_, v___x_2800_, v___x_2801_, v___x_2799_, v___y_2793_);
if (lean_obj_tag(v___x_2802_) == 0)
{
lean_dec_ref_known(v___x_2802_, 1);
v___y_2769_ = v___y_2793_;
v_fst_2770_ = v_val_2796_;
v_snd_2771_ = v___y_2794_;
goto v___jp_2768_;
}
else
{
lean_object* v_a_2803_; lean_object* v___x_2805_; uint8_t v_isShared_2806_; uint8_t v_isSharedCheck_2810_; 
lean_dec_ref(v_val_2796_);
lean_dec(v___y_2794_);
v_a_2803_ = lean_ctor_get(v___x_2802_, 0);
v_isSharedCheck_2810_ = !lean_is_exclusive(v___x_2802_);
if (v_isSharedCheck_2810_ == 0)
{
v___x_2805_ = v___x_2802_;
v_isShared_2806_ = v_isSharedCheck_2810_;
goto v_resetjp_2804_;
}
else
{
lean_inc(v_a_2803_);
lean_dec(v___x_2802_);
v___x_2805_ = lean_box(0);
v_isShared_2806_ = v_isSharedCheck_2810_;
goto v_resetjp_2804_;
}
v_resetjp_2804_:
{
lean_object* v___x_2808_; 
if (v_isShared_2806_ == 0)
{
v___x_2808_ = v___x_2805_;
goto v_reusejp_2807_;
}
else
{
lean_object* v_reuseFailAlloc_2809_; 
v_reuseFailAlloc_2809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2809_, 0, v_a_2803_);
v___x_2808_ = v_reuseFailAlloc_2809_;
goto v_reusejp_2807_;
}
v_reusejp_2807_:
{
return v___x_2808_;
}
}
}
}
}
v___jp_2811_:
{
lean_object* v___x_2816_; 
v___x_2816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2816_, 0, v_a_2815_);
v___y_2793_ = v___y_2813_;
v___y_2794_ = v___y_2812_;
v___y_2795_ = v___y_2814_;
v_val_2796_ = v___x_2816_;
goto v___jp_2792_;
}
v___jp_2823_:
{
lean_object* v_toWorkspaceConfig_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; uint8_t v___x_2833_; 
v_toWorkspaceConfig_2829_ = lean_ctor_get(v_config_2820_, 0);
v___x_2830_ = l_System_FilePath_normalize(v___y_2824_);
lean_inc_ref(v_toWorkspaceConfig_2829_);
v___x_2831_ = l_System_FilePath_normalize(v_toWorkspaceConfig_2829_);
lean_inc_ref(v___x_2831_);
v___x_2832_ = l_System_FilePath_normalize(v___x_2831_);
v___x_2833_ = lean_string_dec_eq(v___x_2830_, v___x_2832_);
lean_dec_ref(v___x_2832_);
lean_dec_ref(v___x_2830_);
if (v___x_2833_ == 0)
{
if (v_fst_2827_ == 0)
{
lean_dec_ref(v___x_2831_);
lean_dec_ref(v___y_2826_);
v___y_2764_ = v_snd_2828_;
goto v___jp_2763_;
}
else
{
lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; uint8_t v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; 
v___x_2834_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__1));
v___x_2835_ = lean_string_append(v___x_2834_, v___y_2826_);
v___x_2836_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__2));
v___x_2837_ = lean_string_append(v___x_2835_, v___x_2836_);
lean_inc_ref(v_dir_2819_);
v___x_2838_ = l_Lake_joinRelative(v_dir_2819_, v___x_2831_);
v___x_2839_ = lean_string_append(v___x_2837_, v___x_2838_);
v___x_2840_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_2841_ = lean_string_append(v___x_2839_, v___x_2840_);
v___x_2842_ = 1;
v___x_2843_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2843_, 0, v___x_2841_);
lean_ctor_set_uint8(v___x_2843_, sizeof(void*)*1, v___x_2842_);
lean_inc_ref(v___y_2825_);
v___x_2844_ = lean_apply_2(v___y_2825_, v___x_2843_, lean_box(0));
v___x_2845_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___x_2838_);
v___x_2846_ = l_Lake_createParentDirs(v___x_2838_);
if (lean_obj_tag(v___x_2846_) == 0)
{
lean_object* v___x_2847_; 
lean_dec_ref_known(v___x_2846_, 1);
v___x_2847_ = lean_io_rename(v___y_2826_, v___x_2838_);
lean_dec_ref(v___x_2838_);
lean_dec_ref(v___y_2826_);
if (lean_obj_tag(v___x_2847_) == 0)
{
lean_object* v_a_2848_; lean_object* v___x_2850_; uint8_t v_isShared_2851_; uint8_t v_isSharedCheck_2855_; 
v_a_2848_ = lean_ctor_get(v___x_2847_, 0);
v_isSharedCheck_2855_ = !lean_is_exclusive(v___x_2847_);
if (v_isSharedCheck_2855_ == 0)
{
v___x_2850_ = v___x_2847_;
v_isShared_2851_ = v_isSharedCheck_2855_;
goto v_resetjp_2849_;
}
else
{
lean_inc(v_a_2848_);
lean_dec(v___x_2847_);
v___x_2850_ = lean_box(0);
v_isShared_2851_ = v_isSharedCheck_2855_;
goto v_resetjp_2849_;
}
v_resetjp_2849_:
{
lean_object* v___x_2853_; 
if (v_isShared_2851_ == 0)
{
lean_ctor_set_tag(v___x_2850_, 1);
v___x_2853_ = v___x_2850_;
goto v_reusejp_2852_;
}
else
{
lean_object* v_reuseFailAlloc_2854_; 
v_reuseFailAlloc_2854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2854_, 0, v_a_2848_);
v___x_2853_ = v_reuseFailAlloc_2854_;
goto v_reusejp_2852_;
}
v_reusejp_2852_:
{
v___y_2793_ = v___y_2825_;
v___y_2794_ = v_snd_2828_;
v___y_2795_ = v___x_2845_;
v_val_2796_ = v___x_2853_;
goto v___jp_2792_;
}
}
}
else
{
lean_object* v_a_2856_; 
v_a_2856_ = lean_ctor_get(v___x_2847_, 0);
lean_inc(v_a_2856_);
lean_dec_ref_known(v___x_2847_, 1);
v___y_2812_ = v_snd_2828_;
v___y_2813_ = v___y_2825_;
v___y_2814_ = v___x_2845_;
v_a_2815_ = v_a_2856_;
goto v___jp_2811_;
}
}
else
{
lean_object* v_a_2857_; 
lean_dec_ref(v___x_2838_);
lean_dec_ref(v___y_2826_);
v_a_2857_ = lean_ctor_get(v___x_2846_, 0);
lean_inc(v_a_2857_);
lean_dec_ref_known(v___x_2846_, 1);
v___y_2812_ = v_snd_2828_;
v___y_2813_ = v___y_2825_;
v___y_2814_ = v___x_2845_;
v_a_2815_ = v_a_2857_;
goto v___jp_2811_;
}
}
}
else
{
lean_dec_ref(v___x_2831_);
lean_dec_ref(v___y_2826_);
v___y_2764_ = v_snd_2828_;
goto v___jp_2763_;
}
}
v___jp_2858_:
{
if (lean_obj_tag(v_packagesDir_x3f_2859_) == 1)
{
lean_object* v_val_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; uint8_t v___x_2865_; uint8_t v___x_2866_; 
v_val_2862_ = lean_ctor_get(v_packagesDir_x3f_2859_, 0);
lean_inc_n(v_val_2862_, 2);
lean_dec_ref_known(v_packagesDir_x3f_2859_, 1);
lean_inc_ref(v_dir_2819_);
v___x_2863_ = l_Lake_joinRelative(v_dir_2819_, v_val_2862_);
v___x_2864_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_2865_ = l_System_FilePath_pathExists(v___x_2863_);
v___x_2866_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_2866_ == 0)
{
v___y_2824_ = v_val_2862_;
v___y_2825_ = v___y_2861_;
v___y_2826_ = v___x_2863_;
v_fst_2827_ = v___x_2865_;
v_snd_2828_ = v___y_2860_;
goto v___jp_2823_;
}
else
{
lean_object* v___x_2867_; size_t v___x_2868_; size_t v___x_2869_; lean_object* v___x_2870_; 
v___x_2867_ = lean_box(0);
v___x_2868_ = ((size_t)0ULL);
v___x_2869_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_2870_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_2864_, v___x_2868_, v___x_2869_, v___x_2867_, v___y_2861_);
if (lean_obj_tag(v___x_2870_) == 0)
{
lean_dec_ref_known(v___x_2870_, 1);
v___y_2824_ = v_val_2862_;
v___y_2825_ = v___y_2861_;
v___y_2826_ = v___x_2863_;
v_fst_2827_ = v___x_2865_;
v_snd_2828_ = v___y_2860_;
goto v___jp_2823_;
}
else
{
lean_object* v_a_2871_; lean_object* v___x_2873_; uint8_t v_isShared_2874_; uint8_t v_isSharedCheck_2878_; 
lean_dec_ref(v___x_2863_);
lean_dec(v_val_2862_);
lean_dec(v___y_2860_);
v_a_2871_ = lean_ctor_get(v___x_2870_, 0);
v_isSharedCheck_2878_ = !lean_is_exclusive(v___x_2870_);
if (v_isSharedCheck_2878_ == 0)
{
v___x_2873_ = v___x_2870_;
v_isShared_2874_ = v_isSharedCheck_2878_;
goto v_resetjp_2872_;
}
else
{
lean_inc(v_a_2871_);
lean_dec(v___x_2870_);
v___x_2873_ = lean_box(0);
v_isShared_2874_ = v_isSharedCheck_2878_;
goto v_resetjp_2872_;
}
v_resetjp_2872_:
{
lean_object* v___x_2876_; 
if (v_isShared_2874_ == 0)
{
v___x_2876_ = v___x_2873_;
goto v_reusejp_2875_;
}
else
{
lean_object* v_reuseFailAlloc_2877_; 
v_reuseFailAlloc_2877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2877_, 0, v_a_2871_);
v___x_2876_ = v_reuseFailAlloc_2877_;
goto v_reusejp_2875_;
}
v_reusejp_2875_:
{
return v___x_2876_;
}
}
}
}
}
else
{
lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; 
lean_dec(v_packagesDir_x3f_2859_);
v___x_2879_ = lean_box(0);
v___x_2880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2880_, 0, v___x_2879_);
lean_ctor_set(v___x_2880_, 1, v___y_2860_);
v___x_2881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2881_, 0, v___x_2880_);
return v___x_2881_;
}
}
v___jp_2884_:
{
if (lean_obj_tag(v_fst_2885_) == 0)
{
lean_object* v_a_2887_; lean_object* v___x_2889_; uint8_t v_isShared_2890_; uint8_t v_isSharedCheck_2934_; 
v_a_2887_ = lean_ctor_get(v_fst_2885_, 0);
v_isSharedCheck_2934_ = !lean_is_exclusive(v_fst_2885_);
if (v_isSharedCheck_2934_ == 0)
{
v___x_2889_ = v_fst_2885_;
v_isShared_2890_ = v_isSharedCheck_2934_;
goto v_resetjp_2888_;
}
else
{
lean_inc(v_a_2887_);
lean_dec(v_fst_2885_);
v___x_2889_ = lean_box(0);
v_isShared_2890_ = v_isSharedCheck_2934_;
goto v_resetjp_2888_;
}
v_resetjp_2888_:
{
if (lean_obj_tag(v_a_2887_) == 11)
{
lean_object* v___x_2891_; lean_object* v___x_2892_; 
lean_dec_ref_known(v_a_2887_, 2);
lean_del_object(v___x_2889_);
v___x_2891_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_2892_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_2760_, v_depConfigs_2822_, v___x_2791_, v___x_2891_, v_snd_2886_, v_a_2758_);
if (lean_obj_tag(v___x_2892_) == 0)
{
lean_object* v_a_2893_; lean_object* v___x_2895_; uint8_t v_isShared_2896_; uint8_t v_isSharedCheck_2914_; 
v_a_2893_ = lean_ctor_get(v___x_2892_, 0);
v_isSharedCheck_2914_ = !lean_is_exclusive(v___x_2892_);
if (v_isSharedCheck_2914_ == 0)
{
v___x_2895_ = v___x_2892_;
v_isShared_2896_ = v_isSharedCheck_2914_;
goto v_resetjp_2894_;
}
else
{
lean_inc(v_a_2893_);
lean_dec(v___x_2892_);
v___x_2895_ = lean_box(0);
v_isShared_2896_ = v_isSharedCheck_2914_;
goto v_resetjp_2894_;
}
v_resetjp_2894_:
{
lean_object* v_snd_2897_; lean_object* v___x_2899_; uint8_t v_isShared_2900_; uint8_t v_isSharedCheck_2912_; 
v_snd_2897_ = lean_ctor_get(v_a_2893_, 1);
v_isSharedCheck_2912_ = !lean_is_exclusive(v_a_2893_);
if (v_isSharedCheck_2912_ == 0)
{
lean_object* v_unused_2913_; 
v_unused_2913_ = lean_ctor_get(v_a_2893_, 0);
lean_dec(v_unused_2913_);
v___x_2899_ = v_a_2893_;
v_isShared_2900_ = v_isSharedCheck_2912_;
goto v_resetjp_2898_;
}
else
{
lean_inc(v_snd_2897_);
lean_dec(v_a_2893_);
v___x_2899_ = lean_box(0);
v_isShared_2900_ = v_isSharedCheck_2912_;
goto v_resetjp_2898_;
}
v_resetjp_2898_:
{
lean_object* v___x_2901_; lean_object* v___x_2902_; uint8_t v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2907_; 
v___x_2901_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__8));
v___x_2902_ = lean_string_append(v_rootName_2883_, v___x_2901_);
v___x_2903_ = 1;
v___x_2904_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2904_, 0, v___x_2902_);
lean_ctor_set_uint8(v___x_2904_, sizeof(void*)*1, v___x_2903_);
lean_inc_ref(v_a_2758_);
v___x_2905_ = lean_apply_2(v_a_2758_, v___x_2904_, lean_box(0));
if (v_isShared_2900_ == 0)
{
lean_ctor_set(v___x_2899_, 0, v___x_2905_);
v___x_2907_ = v___x_2899_;
goto v_reusejp_2906_;
}
else
{
lean_object* v_reuseFailAlloc_2911_; 
v_reuseFailAlloc_2911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2911_, 0, v___x_2905_);
lean_ctor_set(v_reuseFailAlloc_2911_, 1, v_snd_2897_);
v___x_2907_ = v_reuseFailAlloc_2911_;
goto v_reusejp_2906_;
}
v_reusejp_2906_:
{
lean_object* v___x_2909_; 
if (v_isShared_2896_ == 0)
{
lean_ctor_set(v___x_2895_, 0, v___x_2907_);
v___x_2909_ = v___x_2895_;
goto v_reusejp_2908_;
}
else
{
lean_object* v_reuseFailAlloc_2910_; 
v_reuseFailAlloc_2910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2910_, 0, v___x_2907_);
v___x_2909_ = v_reuseFailAlloc_2910_;
goto v_reusejp_2908_;
}
v_reusejp_2908_:
{
return v___x_2909_;
}
}
}
}
}
else
{
lean_dec_ref(v_rootName_2883_);
return v___x_2892_;
}
}
else
{
if (lean_obj_tag(v_toUpdate_2760_) == 0)
{
lean_object* v___x_2915_; uint8_t v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2921_; 
lean_dec_ref_known(v_toUpdate_2760_, 5);
lean_dec(v_snd_2886_);
lean_dec_ref(v_rootName_2883_);
v___x_2915_ = lean_io_error_to_string(v_a_2887_);
v___x_2916_ = 3;
v___x_2917_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2917_, 0, v___x_2915_);
lean_ctor_set_uint8(v___x_2917_, sizeof(void*)*1, v___x_2916_);
lean_inc_ref(v_a_2758_);
v___x_2918_ = lean_apply_2(v_a_2758_, v___x_2917_, lean_box(0));
v___x_2919_ = lean_box(0);
if (v_isShared_2890_ == 0)
{
lean_ctor_set_tag(v___x_2889_, 1);
lean_ctor_set(v___x_2889_, 0, v___x_2919_);
v___x_2921_ = v___x_2889_;
goto v_reusejp_2920_;
}
else
{
lean_object* v_reuseFailAlloc_2922_; 
v_reuseFailAlloc_2922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2922_, 0, v___x_2919_);
v___x_2921_ = v_reuseFailAlloc_2922_;
goto v_reusejp_2920_;
}
v_reusejp_2920_:
{
return v___x_2921_;
}
}
else
{
lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; uint8_t v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2932_; 
v___x_2923_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__9));
v___x_2924_ = lean_string_append(v_rootName_2883_, v___x_2923_);
v___x_2925_ = lean_io_error_to_string(v_a_2887_);
v___x_2926_ = lean_string_append(v___x_2924_, v___x_2925_);
lean_dec_ref(v___x_2925_);
v___x_2927_ = 2;
v___x_2928_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2928_, 0, v___x_2926_);
lean_ctor_set_uint8(v___x_2928_, sizeof(void*)*1, v___x_2927_);
lean_inc_ref(v_a_2758_);
v___x_2929_ = lean_apply_2(v_a_2758_, v___x_2928_, lean_box(0));
v___x_2930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2930_, 0, v___x_2929_);
lean_ctor_set(v___x_2930_, 1, v_snd_2886_);
if (v_isShared_2890_ == 0)
{
lean_ctor_set(v___x_2889_, 0, v___x_2930_);
v___x_2932_ = v___x_2889_;
goto v_reusejp_2931_;
}
else
{
lean_object* v_reuseFailAlloc_2933_; 
v_reuseFailAlloc_2933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2933_, 0, v___x_2930_);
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
}
else
{
lean_object* v_a_2935_; lean_object* v_packagesDir_x3f_2936_; lean_object* v_packages_2937_; lean_object* v___x_2938_; 
lean_dec_ref(v_rootName_2883_);
v_a_2935_ = lean_ctor_get(v_fst_2885_, 0);
lean_inc(v_a_2935_);
lean_dec_ref_known(v_fst_2885_, 1);
v_packagesDir_x3f_2936_ = lean_ctor_get(v_a_2935_, 2);
lean_inc(v_packagesDir_x3f_2936_);
v_packages_2937_ = lean_ctor_get(v_a_2935_, 3);
lean_inc_ref(v_packages_2937_);
lean_dec(v_a_2935_);
lean_inc(v_toUpdate_2760_);
v___x_2938_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_2760_, v_depConfigs_2822_, v___x_2791_, v_packages_2937_, v_snd_2886_, v_a_2758_);
if (lean_obj_tag(v___x_2938_) == 0)
{
lean_object* v_a_2939_; 
v_a_2939_ = lean_ctor_get(v___x_2938_, 0);
lean_inc(v_a_2939_);
lean_dec_ref_known(v___x_2938_, 1);
if (lean_obj_tag(v_toUpdate_2760_) == 0)
{
lean_object* v_snd_2940_; lean_object* v___x_2941_; uint8_t v___x_2942_; 
v_snd_2940_ = lean_ctor_get(v_a_2939_, 1);
lean_inc(v_snd_2940_);
lean_dec(v_a_2939_);
v___x_2941_ = lean_array_get_size(v_packages_2937_);
v___x_2942_ = lean_nat_dec_lt(v___x_2791_, v___x_2941_);
if (v___x_2942_ == 0)
{
lean_dec_ref_known(v_toUpdate_2760_, 5);
lean_dec_ref(v_packages_2937_);
v_packagesDir_x3f_2859_ = v_packagesDir_x3f_2936_;
v___y_2860_ = v_snd_2940_;
v___y_2861_ = v_a_2758_;
goto v___jp_2858_;
}
else
{
lean_object* v___x_2943_; size_t v___x_2944_; size_t v___x_2945_; lean_object* v___x_2946_; 
v___x_2943_ = lean_box(0);
v___x_2944_ = ((size_t)0ULL);
v___x_2945_ = lean_usize_of_nat(v___x_2941_);
v___x_2946_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_2760_, v_packages_2937_, v___x_2944_, v___x_2945_, v___x_2943_, v_snd_2940_);
lean_dec_ref(v_packages_2937_);
lean_dec_ref_known(v_toUpdate_2760_, 5);
if (lean_obj_tag(v___x_2946_) == 0)
{
lean_object* v_a_2947_; lean_object* v_snd_2948_; 
v_a_2947_ = lean_ctor_get(v___x_2946_, 0);
lean_inc(v_a_2947_);
lean_dec_ref_known(v___x_2946_, 1);
v_snd_2948_ = lean_ctor_get(v_a_2947_, 1);
lean_inc(v_snd_2948_);
lean_dec(v_a_2947_);
v_packagesDir_x3f_2859_ = v_packagesDir_x3f_2936_;
v___y_2860_ = v_snd_2948_;
v___y_2861_ = v_a_2758_;
goto v___jp_2858_;
}
else
{
lean_dec(v_packagesDir_x3f_2936_);
return v___x_2946_;
}
}
}
else
{
lean_object* v_snd_2949_; 
lean_dec_ref(v_packages_2937_);
v_snd_2949_ = lean_ctor_get(v_a_2939_, 1);
lean_inc(v_snd_2949_);
lean_dec(v_a_2939_);
v_packagesDir_x3f_2859_ = v_packagesDir_x3f_2936_;
v___y_2860_ = v_snd_2949_;
v___y_2861_ = v_a_2758_;
goto v___jp_2858_;
}
}
else
{
lean_dec_ref(v_packages_2937_);
lean_dec(v_packagesDir_x3f_2936_);
lean_dec(v_toUpdate_2760_);
return v___x_2938_;
}
}
}
v___jp_2952_:
{
uint8_t v___x_2954_; 
v___x_2954_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_2954_ == 0)
{
v_fst_2885_ = v_val_2953_;
v_snd_2886_ = v_a_2761_;
goto v___jp_2884_;
}
else
{
lean_object* v___x_2955_; size_t v___x_2956_; size_t v___x_2957_; lean_object* v___x_2958_; 
v___x_2955_ = lean_box(0);
v___x_2956_ = ((size_t)0ULL);
v___x_2957_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_2958_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_2951_, v___x_2956_, v___x_2957_, v___x_2955_, v_a_2758_);
if (lean_obj_tag(v___x_2958_) == 0)
{
lean_dec_ref_known(v___x_2958_, 1);
v_fst_2885_ = v_val_2953_;
v_snd_2886_ = v_a_2761_;
goto v___jp_2884_;
}
else
{
lean_object* v_a_2959_; lean_object* v___x_2961_; uint8_t v_isShared_2962_; uint8_t v_isSharedCheck_2966_; 
lean_dec_ref(v_val_2953_);
lean_dec_ref(v_rootName_2883_);
lean_dec(v_a_2761_);
lean_dec(v_toUpdate_2760_);
v_a_2959_ = lean_ctor_get(v___x_2958_, 0);
v_isSharedCheck_2966_ = !lean_is_exclusive(v___x_2958_);
if (v_isSharedCheck_2966_ == 0)
{
v___x_2961_ = v___x_2958_;
v_isShared_2962_ = v_isSharedCheck_2966_;
goto v_resetjp_2960_;
}
else
{
lean_inc(v_a_2959_);
lean_dec(v___x_2958_);
v___x_2961_ = lean_box(0);
v_isShared_2962_ = v_isSharedCheck_2966_;
goto v_resetjp_2960_;
}
v_resetjp_2960_:
{
lean_object* v___x_2964_; 
if (v_isShared_2962_ == 0)
{
v___x_2964_ = v___x_2961_;
goto v_reusejp_2963_;
}
else
{
lean_object* v_reuseFailAlloc_2965_; 
v_reuseFailAlloc_2965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2965_, 0, v_a_2959_);
v___x_2964_ = v_reuseFailAlloc_2965_;
goto v_reusejp_2963_;
}
v_reusejp_2963_:
{
return v___x_2964_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3___boxed(lean_object* v_a_2984_, lean_object* v_ws_2985_, lean_object* v_toUpdate_2986_, lean_object* v_a_2987_, lean_object* v_a_2988_){
_start:
{
lean_object* v_res_2989_; 
v_res_2989_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_2984_, v_ws_2985_, v_toUpdate_2986_, v_a_2987_);
lean_dec_ref(v_ws_2985_);
lean_dec_ref(v_a_2984_);
return v_res_2989_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(lean_object* v_a_2990_, lean_object* v_ws_2991_, lean_object* v_rootDeps_2992_){
_start:
{
lean_object* v___y_2995_; lean_object* v___y_3001_; lean_object* v___y_3002_; lean_object* v___y_3003_; uint8_t v___y_3008_; lean_object* v___y_3009_; lean_object* v___y_3010_; lean_object* v___y_3011_; lean_object* v___y_3012_; lean_object* v___y_3013_; lean_object* v___y_3014_; uint8_t v___y_3022_; lean_object* v___y_3023_; lean_object* v___y_3024_; lean_object* v___y_3025_; lean_object* v___y_3026_; lean_object* v___y_3027_; lean_object* v_lakeEnv_3030_; lean_object* v_lakeArgs_x3f_3031_; lean_object* v_packages_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v_baseName_3035_; lean_object* v_dir_3036_; lean_object* v_config_3037_; lean_object* v___x_3038_; lean_object* v_rootToolchainFile_3039_; uint8_t v___y_3041_; lean_object* v___y_3042_; uint8_t v___y_3043_; lean_object* v___y_3044_; lean_object* v___y_3187_; uint8_t v___y_3188_; lean_object* v___x_3192_; lean_object* v___x_3193_; 
v_lakeEnv_3030_ = lean_ctor_get(v_ws_2991_, 0);
lean_inc_ref(v_lakeEnv_3030_);
v_lakeArgs_x3f_3031_ = lean_ctor_get(v_ws_2991_, 3);
lean_inc(v_lakeArgs_x3f_3031_);
v_packages_3032_ = lean_ctor_get(v_ws_2991_, 4);
lean_inc_ref(v_packages_3032_);
lean_dec_ref(v_ws_2991_);
v___x_3033_ = lean_unsigned_to_nat(0u);
v___x_3034_ = lean_array_fget(v_packages_3032_, v___x_3033_);
lean_dec_ref(v_packages_3032_);
v_baseName_3035_ = lean_ctor_get(v___x_3034_, 1);
lean_inc(v_baseName_3035_);
v_dir_3036_ = lean_ctor_get(v___x_3034_, 4);
lean_inc_ref_n(v_dir_3036_, 3);
v_config_3037_ = lean_ctor_get(v___x_3034_, 6);
lean_inc_ref(v_config_3037_);
lean_dec(v___x_3034_);
v___x_3038_ = l_Lake_toolchainFileName;
v_rootToolchainFile_3039_ = l_Lake_joinRelative(v_dir_3036_, v___x_3038_);
v___x_3192_ = l_System_FilePath_join(v_dir_3036_, v___x_3038_);
v___x_3193_ = l_Lake_ToolchainVer_ofFile_x3f(v___x_3192_);
lean_dec_ref(v___x_3192_);
if (lean_obj_tag(v___x_3193_) == 0)
{
lean_object* v_a_3194_; lean_object* v___x_3196_; uint8_t v_isShared_3197_; uint8_t v_isSharedCheck_3246_; 
v_a_3194_ = lean_ctor_get(v___x_3193_, 0);
v_isSharedCheck_3246_ = !lean_is_exclusive(v___x_3193_);
if (v_isSharedCheck_3246_ == 0)
{
v___x_3196_ = v___x_3193_;
v_isShared_3197_ = v_isSharedCheck_3246_;
goto v_resetjp_3195_;
}
else
{
lean_inc(v_a_3194_);
lean_dec(v___x_3193_);
v___x_3196_ = lean_box(0);
v_isShared_3197_ = v_isSharedCheck_3246_;
goto v_resetjp_3195_;
}
v_resetjp_3195_:
{
lean_object* v_src_3199_; lean_object* v_tc_x3f_3200_; lean_object* v_clashes_3201_; uint8_t v_fixed_3202_; uint8_t v_fixedToolchain_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; uint8_t v___x_3228_; 
v_fixedToolchain_3225_ = lean_ctor_get_uint8(v_config_3037_, sizeof(void*)*29 + 6);
lean_dec_ref(v_config_3037_);
v___x_3226_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__19));
v___x_3227_ = lean_array_get_size(v_rootDeps_2992_);
v___x_3228_ = lean_nat_dec_lt(v___x_3033_, v___x_3227_);
if (v___x_3228_ == 0)
{
lean_dec_ref(v_dir_3036_);
lean_inc(v_a_3194_);
v_src_3199_ = v_baseName_3035_;
v_tc_x3f_3200_ = v_a_3194_;
v_clashes_3201_ = v___x_3226_;
v_fixed_3202_ = v_fixedToolchain_3225_;
goto v___jp_3198_;
}
else
{
lean_object* v___x_3229_; size_t v___x_3230_; size_t v___x_3231_; lean_object* v___x_3232_; 
lean_inc(v_a_3194_);
v___x_3229_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3229_, 0, v_baseName_3035_);
lean_ctor_set(v___x_3229_, 1, v_a_3194_);
lean_ctor_set(v___x_3229_, 2, v___x_3226_);
lean_ctor_set_uint8(v___x_3229_, sizeof(void*)*3, v_fixedToolchain_3225_);
v___x_3230_ = ((size_t)0ULL);
v___x_3231_ = lean_usize_of_nat(v___x_3227_);
v___x_3232_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v_dir_3036_, v_rootDeps_2992_, v___x_3230_, v___x_3231_, v___x_3229_, v_a_2990_);
if (lean_obj_tag(v___x_3232_) == 0)
{
lean_object* v_a_3233_; lean_object* v_src_3234_; lean_object* v_tc_x3f_3235_; lean_object* v_clashes_3236_; uint8_t v_fixed_3237_; 
v_a_3233_ = lean_ctor_get(v___x_3232_, 0);
lean_inc(v_a_3233_);
lean_dec_ref_known(v___x_3232_, 1);
v_src_3234_ = lean_ctor_get(v_a_3233_, 0);
lean_inc(v_src_3234_);
v_tc_x3f_3235_ = lean_ctor_get(v_a_3233_, 1);
lean_inc(v_tc_x3f_3235_);
v_clashes_3236_ = lean_ctor_get(v_a_3233_, 2);
lean_inc_ref(v_clashes_3236_);
v_fixed_3237_ = lean_ctor_get_uint8(v_a_3233_, sizeof(void*)*3);
lean_dec(v_a_3233_);
v_src_3199_ = v_src_3234_;
v_tc_x3f_3200_ = v_tc_x3f_3235_;
v_clashes_3201_ = v_clashes_3236_;
v_fixed_3202_ = v_fixed_3237_;
goto v___jp_3198_;
}
else
{
lean_object* v_a_3238_; lean_object* v___x_3240_; uint8_t v_isShared_3241_; uint8_t v_isSharedCheck_3245_; 
lean_del_object(v___x_3196_);
lean_dec(v_a_3194_);
lean_dec_ref(v_rootToolchainFile_3039_);
lean_dec(v_lakeArgs_x3f_3031_);
lean_dec_ref(v_lakeEnv_3030_);
v_a_3238_ = lean_ctor_get(v___x_3232_, 0);
v_isSharedCheck_3245_ = !lean_is_exclusive(v___x_3232_);
if (v_isSharedCheck_3245_ == 0)
{
v___x_3240_ = v___x_3232_;
v_isShared_3241_ = v_isSharedCheck_3245_;
goto v_resetjp_3239_;
}
else
{
lean_inc(v_a_3238_);
lean_dec(v___x_3232_);
v___x_3240_ = lean_box(0);
v_isShared_3241_ = v_isSharedCheck_3245_;
goto v_resetjp_3239_;
}
v_resetjp_3239_:
{
lean_object* v___x_3243_; 
if (v_isShared_3241_ == 0)
{
v___x_3243_ = v___x_3240_;
goto v_reusejp_3242_;
}
else
{
lean_object* v_reuseFailAlloc_3244_; 
v_reuseFailAlloc_3244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3244_, 0, v_a_3238_);
v___x_3243_ = v_reuseFailAlloc_3244_;
goto v_reusejp_3242_;
}
v_reusejp_3242_:
{
return v___x_3243_;
}
}
}
}
v___jp_3198_:
{
lean_object* v___x_3203_; uint8_t v___x_3204_; 
v___x_3203_ = lean_array_get_size(v_clashes_3201_);
v___x_3204_ = lean_nat_dec_lt(v___x_3033_, v___x_3203_);
if (v___x_3204_ == 0)
{
lean_dec_ref(v_clashes_3201_);
lean_dec(v_src_3199_);
if (lean_obj_tag(v_tc_x3f_3200_) == 1)
{
if (lean_obj_tag(v_a_3194_) == 0)
{
lean_object* v_val_3205_; 
lean_del_object(v___x_3196_);
v_val_3205_ = lean_ctor_get(v_tc_x3f_3200_, 0);
lean_inc(v_val_3205_);
lean_dec_ref_known(v_tc_x3f_3200_, 1);
v___y_3187_ = v_val_3205_;
v___y_3188_ = v___x_3204_;
goto v___jp_3186_;
}
else
{
lean_object* v_val_3206_; lean_object* v_val_3207_; uint8_t v___x_3208_; 
v_val_3206_ = lean_ctor_get(v_tc_x3f_3200_, 0);
lean_inc_n(v_val_3206_, 2);
lean_dec_ref_known(v_tc_x3f_3200_, 1);
v_val_3207_ = lean_ctor_get(v_a_3194_, 0);
lean_inc(v_val_3207_);
lean_dec_ref_known(v_a_3194_, 1);
v___x_3208_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_3207_, v_val_3206_);
if (v___x_3208_ == 0)
{
lean_del_object(v___x_3196_);
v___y_3187_ = v_val_3206_;
v___y_3188_ = v___x_3208_;
goto v___jp_3186_;
}
else
{
lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3213_; 
lean_dec(v_val_3206_);
lean_dec_ref(v_rootToolchainFile_3039_);
lean_dec(v_lakeArgs_x3f_3031_);
lean_dec_ref(v_lakeEnv_3030_);
v___x_3209_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15));
lean_inc_ref(v_a_2990_);
v___x_3210_ = lean_apply_2(v_a_2990_, v___x_3209_, lean_box(0));
v___x_3211_ = lean_box(0);
if (v_isShared_3197_ == 0)
{
lean_ctor_set(v___x_3196_, 0, v___x_3211_);
v___x_3213_ = v___x_3196_;
goto v_reusejp_3212_;
}
else
{
lean_object* v_reuseFailAlloc_3214_; 
v_reuseFailAlloc_3214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3214_, 0, v___x_3211_);
v___x_3213_ = v_reuseFailAlloc_3214_;
goto v_reusejp_3212_;
}
v_reusejp_3212_:
{
return v___x_3213_;
}
}
}
}
else
{
lean_object* v___x_3215_; lean_object* v___x_3216_; lean_object* v___x_3218_; 
lean_dec(v_tc_x3f_3200_);
lean_dec(v_a_3194_);
lean_dec_ref(v_rootToolchainFile_3039_);
lean_dec(v_lakeArgs_x3f_3031_);
lean_dec_ref(v_lakeEnv_3030_);
v___x_3215_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__17));
lean_inc_ref(v_a_2990_);
v___x_3216_ = lean_apply_2(v_a_2990_, v___x_3215_, lean_box(0));
if (v_isShared_3197_ == 0)
{
lean_ctor_set(v___x_3196_, 0, v___x_3216_);
v___x_3218_ = v___x_3196_;
goto v_reusejp_3217_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3219_, 0, v___x_3216_);
v___x_3218_ = v_reuseFailAlloc_3219_;
goto v_reusejp_3217_;
}
v_reusejp_3217_:
{
return v___x_3218_;
}
}
}
else
{
lean_del_object(v___x_3196_);
lean_dec(v_a_3194_);
lean_dec_ref(v_rootToolchainFile_3039_);
lean_dec(v_lakeArgs_x3f_3031_);
lean_dec_ref(v_lakeEnv_3030_);
if (lean_obj_tag(v_tc_x3f_3200_) == 1)
{
if (v_fixed_3202_ == 0)
{
lean_object* v_val_3220_; lean_object* v___x_3221_; 
v_val_3220_ = lean_ctor_get(v_tc_x3f_3200_, 0);
lean_inc(v_val_3220_);
lean_dec_ref_known(v_tc_x3f_3200_, 1);
v___x_3221_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_3022_ = v___x_3204_;
v___y_3023_ = v___x_3203_;
v___y_3024_ = v_clashes_3201_;
v___y_3025_ = v_val_3220_;
v___y_3026_ = v_src_3199_;
v___y_3027_ = v___x_3221_;
goto v___jp_3021_;
}
else
{
lean_object* v_val_3222_; lean_object* v___x_3223_; 
v_val_3222_ = lean_ctor_get(v_tc_x3f_3200_, 0);
lean_inc(v_val_3222_);
lean_dec_ref_known(v_tc_x3f_3200_, 1);
v___x_3223_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_3022_ = v___x_3204_;
v___y_3023_ = v___x_3203_;
v___y_3024_ = v_clashes_3201_;
v___y_3025_ = v_val_3222_;
v___y_3026_ = v_src_3199_;
v___y_3027_ = v___x_3223_;
goto v___jp_3021_;
}
}
else
{
lean_object* v___x_3224_; 
lean_dec(v_tc_x3f_3200_);
lean_dec(v_src_3199_);
v___x_3224_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__18));
v___y_3001_ = v___x_3203_;
v___y_3002_ = v_clashes_3201_;
v___y_3003_ = v___x_3224_;
goto v___jp_3000_;
}
}
}
}
}
else
{
lean_object* v_a_3247_; lean_object* v___x_3249_; uint8_t v_isShared_3250_; uint8_t v_isSharedCheck_3259_; 
lean_dec_ref(v_rootToolchainFile_3039_);
lean_dec_ref(v_config_3037_);
lean_dec_ref(v_dir_3036_);
lean_dec(v_baseName_3035_);
lean_dec(v_lakeArgs_x3f_3031_);
lean_dec_ref(v_lakeEnv_3030_);
v_a_3247_ = lean_ctor_get(v___x_3193_, 0);
v_isSharedCheck_3259_ = !lean_is_exclusive(v___x_3193_);
if (v_isSharedCheck_3259_ == 0)
{
v___x_3249_ = v___x_3193_;
v_isShared_3250_ = v_isSharedCheck_3259_;
goto v_resetjp_3248_;
}
else
{
lean_inc(v_a_3247_);
lean_dec(v___x_3193_);
v___x_3249_ = lean_box(0);
v_isShared_3250_ = v_isSharedCheck_3259_;
goto v_resetjp_3248_;
}
v_resetjp_3248_:
{
lean_object* v___x_3251_; uint8_t v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3257_; 
v___x_3251_ = lean_io_error_to_string(v_a_3247_);
v___x_3252_ = 3;
v___x_3253_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3253_, 0, v___x_3251_);
lean_ctor_set_uint8(v___x_3253_, sizeof(void*)*1, v___x_3252_);
lean_inc_ref(v_a_2990_);
v___x_3254_ = lean_apply_2(v_a_2990_, v___x_3253_, lean_box(0));
v___x_3255_ = lean_box(0);
if (v_isShared_3250_ == 0)
{
lean_ctor_set(v___x_3249_, 0, v___x_3255_);
v___x_3257_ = v___x_3249_;
goto v_reusejp_3256_;
}
else
{
lean_object* v_reuseFailAlloc_3258_; 
v_reuseFailAlloc_3258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3258_, 0, v___x_3255_);
v___x_3257_ = v_reuseFailAlloc_3258_;
goto v_reusejp_3256_;
}
v_reusejp_3256_:
{
return v___x_3257_;
}
}
}
v___jp_2994_:
{
uint8_t v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; 
v___x_2996_ = 2;
v___x_2997_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2997_, 0, v___y_2995_);
lean_ctor_set_uint8(v___x_2997_, sizeof(void*)*1, v___x_2996_);
lean_inc_ref(v_a_2990_);
v___x_2998_ = lean_apply_2(v_a_2990_, v___x_2997_, lean_box(0));
v___x_2999_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2999_, 0, v___x_2998_);
return v___x_2999_;
}
v___jp_3000_:
{
size_t v___x_3004_; size_t v___x_3005_; lean_object* v___x_3006_; 
v___x_3004_ = ((size_t)0ULL);
v___x_3005_ = lean_usize_of_nat(v___y_3001_);
v___x_3006_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___y_3001_, v___y_3002_, v___x_3004_, v___x_3005_, v___y_3003_);
lean_dec_ref(v___y_3002_);
lean_dec(v___y_3001_);
v___y_2995_ = v___x_3006_;
goto v___jp_2994_;
}
v___jp_3007_:
{
lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; 
lean_inc_ref(v___y_3011_);
v___x_3015_ = lean_string_append(v___y_3011_, v___y_3014_);
lean_dec_ref(v___y_3014_);
v___x_3016_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_3017_ = lean_string_append(v___x_3015_, v___x_3016_);
v___x_3018_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_3013_, v___y_3008_);
v___x_3019_ = lean_string_append(v___x_3017_, v___x_3018_);
lean_dec_ref(v___x_3018_);
v___x_3020_ = lean_string_append(v___x_3019_, v___y_3012_);
if (v___y_3008_ == 0)
{
lean_dec_ref(v___y_3010_);
lean_dec(v___y_3009_);
v___y_2995_ = v___x_3020_;
goto v___jp_2994_;
}
else
{
v___y_3001_ = v___y_3009_;
v___y_3002_ = v___y_3010_;
v___y_3003_ = v___x_3020_;
goto v___jp_3000_;
}
}
v___jp_3021_:
{
lean_object* v___x_3028_; lean_object* v_toString_3029_; 
v___x_3028_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__0));
v_toString_3029_ = lean_ctor_get(v___y_3025_, 0);
lean_inc_ref(v_toString_3029_);
lean_dec_ref(v___y_3025_);
v___y_3008_ = v___y_3022_;
v___y_3009_ = v___y_3023_;
v___y_3010_ = v___y_3024_;
v___y_3011_ = v___x_3028_;
v___y_3012_ = v___y_3027_;
v___y_3013_ = v___y_3026_;
v___y_3014_ = v_toString_3029_;
goto v___jp_3007_;
}
v___jp_3040_:
{
lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; uint8_t v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; 
lean_inc_ref(v___y_3042_);
v___x_3045_ = lean_string_append(v___y_3042_, v___y_3044_);
v___x_3046_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_3047_ = lean_string_append(v___x_3045_, v___x_3046_);
v___x_3048_ = 1;
v___x_3049_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3049_, 0, v___x_3047_);
lean_ctor_set_uint8(v___x_3049_, sizeof(void*)*1, v___x_3048_);
lean_inc_ref(v_a_2990_);
v___x_3050_ = lean_apply_2(v_a_2990_, v___x_3049_, lean_box(0));
v___x_3051_ = l_IO_FS_writeFile(v_rootToolchainFile_3039_, v___y_3044_);
lean_dec_ref(v_rootToolchainFile_3039_);
if (lean_obj_tag(v___x_3051_) == 0)
{
lean_dec_ref_known(v___x_3051_, 1);
if (lean_obj_tag(v_lakeArgs_x3f_3031_) == 1)
{
lean_object* v_elan_x3f_3052_; 
v_elan_x3f_3052_ = lean_ctor_get(v_lakeEnv_3030_, 2);
if (lean_obj_tag(v_elan_x3f_3052_) == 1)
{
lean_object* v_val_3053_; lean_object* v_val_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v_elan_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; 
v_val_3053_ = lean_ctor_get(v_lakeArgs_x3f_3031_, 0);
lean_inc(v_val_3053_);
lean_dec_ref_known(v_lakeArgs_x3f_3031_, 1);
v_val_3054_ = lean_ctor_get(v_elan_x3f_3052_, 0);
v___x_3055_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2));
lean_inc_ref(v_a_2990_);
v___x_3056_ = lean_apply_2(v_a_2990_, v___x_3055_, lean_box(0));
v___x_3057_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3));
v_elan_3058_ = lean_ctor_get(v_val_3054_, 1);
lean_inc_ref(v_elan_3058_);
v___x_3059_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6));
v___x_3060_ = lean_unsigned_to_nat(4u);
v___x_3061_ = lean_mk_empty_array_with_capacity(v___x_3060_);
lean_dec_ref(v___x_3061_);
v___x_3062_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8);
v___x_3063_ = lean_array_push(v___x_3062_, v___y_3044_);
v___x_3064_ = lean_array_push(v___x_3063_, v___x_3059_);
v___x_3065_ = l_Array_append___redArg(v___x_3064_, v_val_3053_);
lean_dec(v_val_3053_);
v___x_3066_ = lean_box(0);
v___x_3067_ = l_Lake_Env_noToolchainVars(v_lakeEnv_3030_);
v___x_3068_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_3068_, 0, v___x_3057_);
lean_ctor_set(v___x_3068_, 1, v_elan_3058_);
lean_ctor_set(v___x_3068_, 2, v___x_3065_);
lean_ctor_set(v___x_3068_, 3, v___x_3066_);
lean_ctor_set(v___x_3068_, 4, v___x_3067_);
lean_ctor_set_uint8(v___x_3068_, sizeof(void*)*5, v___y_3043_);
lean_ctor_set_uint8(v___x_3068_, sizeof(void*)*5 + 1, v___y_3041_);
v___x_3069_ = lean_io_process_spawn(v___x_3068_);
if (lean_obj_tag(v___x_3069_) == 0)
{
lean_object* v_a_3070_; lean_object* v___x_3071_; 
v_a_3070_ = lean_ctor_get(v___x_3069_, 0);
lean_inc(v_a_3070_);
lean_dec_ref_known(v___x_3069_, 1);
v___x_3071_ = lean_io_process_child_wait(v___x_3057_, v_a_3070_);
lean_dec(v_a_3070_);
if (lean_obj_tag(v___x_3071_) == 0)
{
lean_object* v_a_3072_; uint32_t v___x_3073_; uint8_t v___x_3074_; lean_object* v___x_3075_; 
v_a_3072_ = lean_ctor_get(v___x_3071_, 0);
lean_inc(v_a_3072_);
lean_dec_ref_known(v___x_3071_, 1);
v___x_3073_ = lean_unbox_uint32(v_a_3072_);
lean_dec(v_a_3072_);
v___x_3074_ = lean_uint32_to_uint8(v___x_3073_);
v___x_3075_ = lean_io_exit(v___x_3074_);
if (lean_obj_tag(v___x_3075_) == 0)
{
lean_object* v_a_3076_; lean_object* v___x_3078_; uint8_t v_isShared_3079_; uint8_t v_isSharedCheck_3083_; 
v_a_3076_ = lean_ctor_get(v___x_3075_, 0);
v_isSharedCheck_3083_ = !lean_is_exclusive(v___x_3075_);
if (v_isSharedCheck_3083_ == 0)
{
v___x_3078_ = v___x_3075_;
v_isShared_3079_ = v_isSharedCheck_3083_;
goto v_resetjp_3077_;
}
else
{
lean_inc(v_a_3076_);
lean_dec(v___x_3075_);
v___x_3078_ = lean_box(0);
v_isShared_3079_ = v_isSharedCheck_3083_;
goto v_resetjp_3077_;
}
v_resetjp_3077_:
{
lean_object* v___x_3081_; 
if (v_isShared_3079_ == 0)
{
v___x_3081_ = v___x_3078_;
goto v_reusejp_3080_;
}
else
{
lean_object* v_reuseFailAlloc_3082_; 
v_reuseFailAlloc_3082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3082_, 0, v_a_3076_);
v___x_3081_ = v_reuseFailAlloc_3082_;
goto v_reusejp_3080_;
}
v_reusejp_3080_:
{
return v___x_3081_;
}
}
}
else
{
lean_object* v_a_3084_; lean_object* v___x_3086_; uint8_t v_isShared_3087_; uint8_t v_isSharedCheck_3096_; 
v_a_3084_ = lean_ctor_get(v___x_3075_, 0);
v_isSharedCheck_3096_ = !lean_is_exclusive(v___x_3075_);
if (v_isSharedCheck_3096_ == 0)
{
v___x_3086_ = v___x_3075_;
v_isShared_3087_ = v_isSharedCheck_3096_;
goto v_resetjp_3085_;
}
else
{
lean_inc(v_a_3084_);
lean_dec(v___x_3075_);
v___x_3086_ = lean_box(0);
v_isShared_3087_ = v_isSharedCheck_3096_;
goto v_resetjp_3085_;
}
v_resetjp_3085_:
{
lean_object* v___x_3088_; uint8_t v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3094_; 
v___x_3088_ = lean_io_error_to_string(v_a_3084_);
v___x_3089_ = 3;
v___x_3090_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3090_, 0, v___x_3088_);
lean_ctor_set_uint8(v___x_3090_, sizeof(void*)*1, v___x_3089_);
lean_inc_ref(v_a_2990_);
v___x_3091_ = lean_apply_2(v_a_2990_, v___x_3090_, lean_box(0));
v___x_3092_ = lean_box(0);
if (v_isShared_3087_ == 0)
{
lean_ctor_set(v___x_3086_, 0, v___x_3092_);
v___x_3094_ = v___x_3086_;
goto v_reusejp_3093_;
}
else
{
lean_object* v_reuseFailAlloc_3095_; 
v_reuseFailAlloc_3095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3095_, 0, v___x_3092_);
v___x_3094_ = v_reuseFailAlloc_3095_;
goto v_reusejp_3093_;
}
v_reusejp_3093_:
{
return v___x_3094_;
}
}
}
}
else
{
lean_object* v_a_3097_; lean_object* v___x_3099_; uint8_t v_isShared_3100_; uint8_t v_isSharedCheck_3109_; 
v_a_3097_ = lean_ctor_get(v___x_3071_, 0);
v_isSharedCheck_3109_ = !lean_is_exclusive(v___x_3071_);
if (v_isSharedCheck_3109_ == 0)
{
v___x_3099_ = v___x_3071_;
v_isShared_3100_ = v_isSharedCheck_3109_;
goto v_resetjp_3098_;
}
else
{
lean_inc(v_a_3097_);
lean_dec(v___x_3071_);
v___x_3099_ = lean_box(0);
v_isShared_3100_ = v_isSharedCheck_3109_;
goto v_resetjp_3098_;
}
v_resetjp_3098_:
{
lean_object* v___x_3101_; uint8_t v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3107_; 
v___x_3101_ = lean_io_error_to_string(v_a_3097_);
v___x_3102_ = 3;
v___x_3103_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3103_, 0, v___x_3101_);
lean_ctor_set_uint8(v___x_3103_, sizeof(void*)*1, v___x_3102_);
lean_inc_ref(v_a_2990_);
v___x_3104_ = lean_apply_2(v_a_2990_, v___x_3103_, lean_box(0));
v___x_3105_ = lean_box(0);
if (v_isShared_3100_ == 0)
{
lean_ctor_set(v___x_3099_, 0, v___x_3105_);
v___x_3107_ = v___x_3099_;
goto v_reusejp_3106_;
}
else
{
lean_object* v_reuseFailAlloc_3108_; 
v_reuseFailAlloc_3108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3108_, 0, v___x_3105_);
v___x_3107_ = v_reuseFailAlloc_3108_;
goto v_reusejp_3106_;
}
v_reusejp_3106_:
{
return v___x_3107_;
}
}
}
}
else
{
lean_object* v_a_3110_; lean_object* v___x_3112_; uint8_t v_isShared_3113_; uint8_t v_isSharedCheck_3122_; 
v_a_3110_ = lean_ctor_get(v___x_3069_, 0);
v_isSharedCheck_3122_ = !lean_is_exclusive(v___x_3069_);
if (v_isSharedCheck_3122_ == 0)
{
v___x_3112_ = v___x_3069_;
v_isShared_3113_ = v_isSharedCheck_3122_;
goto v_resetjp_3111_;
}
else
{
lean_inc(v_a_3110_);
lean_dec(v___x_3069_);
v___x_3112_ = lean_box(0);
v_isShared_3113_ = v_isSharedCheck_3122_;
goto v_resetjp_3111_;
}
v_resetjp_3111_:
{
lean_object* v___x_3114_; uint8_t v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v___x_3120_; 
v___x_3114_ = lean_io_error_to_string(v_a_3110_);
v___x_3115_ = 3;
v___x_3116_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3116_, 0, v___x_3114_);
lean_ctor_set_uint8(v___x_3116_, sizeof(void*)*1, v___x_3115_);
lean_inc_ref(v_a_2990_);
v___x_3117_ = lean_apply_2(v_a_2990_, v___x_3116_, lean_box(0));
v___x_3118_ = lean_box(0);
if (v_isShared_3113_ == 0)
{
lean_ctor_set(v___x_3112_, 0, v___x_3118_);
v___x_3120_ = v___x_3112_;
goto v_reusejp_3119_;
}
else
{
lean_object* v_reuseFailAlloc_3121_; 
v_reuseFailAlloc_3121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3121_, 0, v___x_3118_);
v___x_3120_ = v_reuseFailAlloc_3121_;
goto v_reusejp_3119_;
}
v_reusejp_3119_:
{
return v___x_3120_;
}
}
}
}
else
{
lean_object* v___x_3123_; lean_object* v___x_3124_; uint8_t v___x_3125_; lean_object* v___x_3126_; 
lean_dec_ref_known(v_lakeArgs_x3f_3031_, 1);
lean_dec_ref(v___y_3044_);
lean_dec_ref(v_lakeEnv_3030_);
v___x_3123_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10));
lean_inc_ref(v_a_2990_);
v___x_3124_ = lean_apply_2(v_a_2990_, v___x_3123_, lean_box(0));
v___x_3125_ = 4;
v___x_3126_ = lean_io_exit(v___x_3125_);
if (lean_obj_tag(v___x_3126_) == 0)
{
lean_object* v_a_3127_; lean_object* v___x_3129_; uint8_t v_isShared_3130_; uint8_t v_isSharedCheck_3134_; 
v_a_3127_ = lean_ctor_get(v___x_3126_, 0);
v_isSharedCheck_3134_ = !lean_is_exclusive(v___x_3126_);
if (v_isSharedCheck_3134_ == 0)
{
v___x_3129_ = v___x_3126_;
v_isShared_3130_ = v_isSharedCheck_3134_;
goto v_resetjp_3128_;
}
else
{
lean_inc(v_a_3127_);
lean_dec(v___x_3126_);
v___x_3129_ = lean_box(0);
v_isShared_3130_ = v_isSharedCheck_3134_;
goto v_resetjp_3128_;
}
v_resetjp_3128_:
{
lean_object* v___x_3132_; 
if (v_isShared_3130_ == 0)
{
v___x_3132_ = v___x_3129_;
goto v_reusejp_3131_;
}
else
{
lean_object* v_reuseFailAlloc_3133_; 
v_reuseFailAlloc_3133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3133_, 0, v_a_3127_);
v___x_3132_ = v_reuseFailAlloc_3133_;
goto v_reusejp_3131_;
}
v_reusejp_3131_:
{
return v___x_3132_;
}
}
}
else
{
lean_object* v_a_3135_; lean_object* v___x_3137_; uint8_t v_isShared_3138_; uint8_t v_isSharedCheck_3147_; 
v_a_3135_ = lean_ctor_get(v___x_3126_, 0);
v_isSharedCheck_3147_ = !lean_is_exclusive(v___x_3126_);
if (v_isSharedCheck_3147_ == 0)
{
v___x_3137_ = v___x_3126_;
v_isShared_3138_ = v_isSharedCheck_3147_;
goto v_resetjp_3136_;
}
else
{
lean_inc(v_a_3135_);
lean_dec(v___x_3126_);
v___x_3137_ = lean_box(0);
v_isShared_3138_ = v_isSharedCheck_3147_;
goto v_resetjp_3136_;
}
v_resetjp_3136_:
{
lean_object* v___x_3139_; uint8_t v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3145_; 
v___x_3139_ = lean_io_error_to_string(v_a_3135_);
v___x_3140_ = 3;
v___x_3141_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3141_, 0, v___x_3139_);
lean_ctor_set_uint8(v___x_3141_, sizeof(void*)*1, v___x_3140_);
lean_inc_ref(v_a_2990_);
v___x_3142_ = lean_apply_2(v_a_2990_, v___x_3141_, lean_box(0));
v___x_3143_ = lean_box(0);
if (v_isShared_3138_ == 0)
{
lean_ctor_set(v___x_3137_, 0, v___x_3143_);
v___x_3145_ = v___x_3137_;
goto v_reusejp_3144_;
}
else
{
lean_object* v_reuseFailAlloc_3146_; 
v_reuseFailAlloc_3146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3146_, 0, v___x_3143_);
v___x_3145_ = v_reuseFailAlloc_3146_;
goto v_reusejp_3144_;
}
v_reusejp_3144_:
{
return v___x_3145_;
}
}
}
}
}
else
{
lean_object* v___x_3148_; lean_object* v___x_3149_; uint8_t v___x_3150_; lean_object* v___x_3151_; 
lean_dec_ref(v___y_3044_);
lean_dec(v_lakeArgs_x3f_3031_);
lean_dec_ref(v_lakeEnv_3030_);
v___x_3148_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12));
lean_inc_ref(v_a_2990_);
v___x_3149_ = lean_apply_2(v_a_2990_, v___x_3148_, lean_box(0));
v___x_3150_ = 4;
v___x_3151_ = lean_io_exit(v___x_3150_);
if (lean_obj_tag(v___x_3151_) == 0)
{
lean_object* v_a_3152_; lean_object* v___x_3154_; uint8_t v_isShared_3155_; uint8_t v_isSharedCheck_3159_; 
v_a_3152_ = lean_ctor_get(v___x_3151_, 0);
v_isSharedCheck_3159_ = !lean_is_exclusive(v___x_3151_);
if (v_isSharedCheck_3159_ == 0)
{
v___x_3154_ = v___x_3151_;
v_isShared_3155_ = v_isSharedCheck_3159_;
goto v_resetjp_3153_;
}
else
{
lean_inc(v_a_3152_);
lean_dec(v___x_3151_);
v___x_3154_ = lean_box(0);
v_isShared_3155_ = v_isSharedCheck_3159_;
goto v_resetjp_3153_;
}
v_resetjp_3153_:
{
lean_object* v___x_3157_; 
if (v_isShared_3155_ == 0)
{
v___x_3157_ = v___x_3154_;
goto v_reusejp_3156_;
}
else
{
lean_object* v_reuseFailAlloc_3158_; 
v_reuseFailAlloc_3158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3158_, 0, v_a_3152_);
v___x_3157_ = v_reuseFailAlloc_3158_;
goto v_reusejp_3156_;
}
v_reusejp_3156_:
{
return v___x_3157_;
}
}
}
else
{
lean_object* v_a_3160_; lean_object* v___x_3162_; uint8_t v_isShared_3163_; uint8_t v_isSharedCheck_3172_; 
v_a_3160_ = lean_ctor_get(v___x_3151_, 0);
v_isSharedCheck_3172_ = !lean_is_exclusive(v___x_3151_);
if (v_isSharedCheck_3172_ == 0)
{
v___x_3162_ = v___x_3151_;
v_isShared_3163_ = v_isSharedCheck_3172_;
goto v_resetjp_3161_;
}
else
{
lean_inc(v_a_3160_);
lean_dec(v___x_3151_);
v___x_3162_ = lean_box(0);
v_isShared_3163_ = v_isSharedCheck_3172_;
goto v_resetjp_3161_;
}
v_resetjp_3161_:
{
lean_object* v___x_3164_; uint8_t v___x_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3170_; 
v___x_3164_ = lean_io_error_to_string(v_a_3160_);
v___x_3165_ = 3;
v___x_3166_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3166_, 0, v___x_3164_);
lean_ctor_set_uint8(v___x_3166_, sizeof(void*)*1, v___x_3165_);
lean_inc_ref(v_a_2990_);
v___x_3167_ = lean_apply_2(v_a_2990_, v___x_3166_, lean_box(0));
v___x_3168_ = lean_box(0);
if (v_isShared_3163_ == 0)
{
lean_ctor_set(v___x_3162_, 0, v___x_3168_);
v___x_3170_ = v___x_3162_;
goto v_reusejp_3169_;
}
else
{
lean_object* v_reuseFailAlloc_3171_; 
v_reuseFailAlloc_3171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3171_, 0, v___x_3168_);
v___x_3170_ = v_reuseFailAlloc_3171_;
goto v_reusejp_3169_;
}
v_reusejp_3169_:
{
return v___x_3170_;
}
}
}
}
}
else
{
lean_object* v_a_3173_; lean_object* v___x_3175_; uint8_t v_isShared_3176_; uint8_t v_isSharedCheck_3185_; 
lean_dec_ref(v___y_3044_);
lean_dec(v_lakeArgs_x3f_3031_);
lean_dec_ref(v_lakeEnv_3030_);
v_a_3173_ = lean_ctor_get(v___x_3051_, 0);
v_isSharedCheck_3185_ = !lean_is_exclusive(v___x_3051_);
if (v_isSharedCheck_3185_ == 0)
{
v___x_3175_ = v___x_3051_;
v_isShared_3176_ = v_isSharedCheck_3185_;
goto v_resetjp_3174_;
}
else
{
lean_inc(v_a_3173_);
lean_dec(v___x_3051_);
v___x_3175_ = lean_box(0);
v_isShared_3176_ = v_isSharedCheck_3185_;
goto v_resetjp_3174_;
}
v_resetjp_3174_:
{
lean_object* v___x_3177_; uint8_t v___x_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3183_; 
v___x_3177_ = lean_io_error_to_string(v_a_3173_);
v___x_3178_ = 3;
v___x_3179_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3179_, 0, v___x_3177_);
lean_ctor_set_uint8(v___x_3179_, sizeof(void*)*1, v___x_3178_);
lean_inc_ref(v_a_2990_);
v___x_3180_ = lean_apply_2(v_a_2990_, v___x_3179_, lean_box(0));
v___x_3181_ = lean_box(0);
if (v_isShared_3176_ == 0)
{
lean_ctor_set(v___x_3175_, 0, v___x_3181_);
v___x_3183_ = v___x_3175_;
goto v_reusejp_3182_;
}
else
{
lean_object* v_reuseFailAlloc_3184_; 
v_reuseFailAlloc_3184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3184_, 0, v___x_3181_);
v___x_3183_ = v_reuseFailAlloc_3184_;
goto v_reusejp_3182_;
}
v_reusejp_3182_:
{
return v___x_3183_;
}
}
}
}
v___jp_3186_:
{
uint8_t v___x_3189_; lean_object* v___x_3190_; lean_object* v_toString_3191_; 
v___x_3189_ = 1;
v___x_3190_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13));
v_toString_3191_ = lean_ctor_get(v___y_3187_, 0);
lean_inc_ref(v_toString_3191_);
lean_dec_ref(v___y_3187_);
v___y_3041_ = v___y_3188_;
v___y_3042_ = v___x_3190_;
v___y_3043_ = v___x_3189_;
v___y_3044_ = v_toString_3191_;
goto v___jp_3040_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9___boxed(lean_object* v_a_3260_, lean_object* v_ws_3261_, lean_object* v_rootDeps_3262_, lean_object* v_a_3263_){
_start:
{
lean_object* v_res_3264_; 
v_res_3264_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_3260_, v_ws_3261_, v_rootDeps_3262_);
lean_dec_ref(v_rootDeps_3262_);
lean_dec_ref(v_a_3260_);
return v_res_3264_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(lean_object* v_msg_3265_){
_start:
{
lean_object* v___x_3266_; lean_object* v___x_3267_; 
v___x_3266_ = lean_box(1);
v___x_3267_ = lean_panic_fn_borrowed(v___x_3266_, v_msg_3265_);
return v___x_3267_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; 
v___x_3271_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__2));
v___x_3272_ = lean_unsigned_to_nat(35u);
v___x_3273_ = lean_unsigned_to_nat(182u);
v___x_3274_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__1));
v___x_3275_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3276_ = l_mkPanicMessageWithDecl(v___x_3275_, v___x_3274_, v___x_3273_, v___x_3272_, v___x_3271_);
return v___x_3276_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4(void){
_start:
{
lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; 
v___x_3277_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__2));
v___x_3278_ = lean_unsigned_to_nat(21u);
v___x_3279_ = lean_unsigned_to_nat(183u);
v___x_3280_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__1));
v___x_3281_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3282_ = l_mkPanicMessageWithDecl(v___x_3281_, v___x_3280_, v___x_3279_, v___x_3278_, v___x_3277_);
return v___x_3282_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7(void){
_start:
{
lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; lean_object* v___x_3290_; 
v___x_3285_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__6));
v___x_3286_ = lean_unsigned_to_nat(35u);
v___x_3287_ = lean_unsigned_to_nat(276u);
v___x_3288_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__5));
v___x_3289_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3290_ = l_mkPanicMessageWithDecl(v___x_3289_, v___x_3288_, v___x_3287_, v___x_3286_, v___x_3285_);
return v___x_3290_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8(void){
_start:
{
lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; 
v___x_3291_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__6));
v___x_3292_ = lean_unsigned_to_nat(21u);
v___x_3293_ = lean_unsigned_to_nat(277u);
v___x_3294_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__5));
v___x_3295_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3296_ = l_mkPanicMessageWithDecl(v___x_3295_, v___x_3294_, v___x_3293_, v___x_3292_, v___x_3291_);
return v___x_3296_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(lean_object* v_k_3297_, lean_object* v_v_3298_, lean_object* v_t_3299_){
_start:
{
if (lean_obj_tag(v_t_3299_) == 0)
{
lean_object* v_size_3300_; lean_object* v_k_3301_; lean_object* v_v_3302_; lean_object* v_l_3303_; lean_object* v_r_3304_; lean_object* v___x_3306_; uint8_t v_isShared_3307_; uint8_t v_isSharedCheck_3660_; 
v_size_3300_ = lean_ctor_get(v_t_3299_, 0);
v_k_3301_ = lean_ctor_get(v_t_3299_, 1);
v_v_3302_ = lean_ctor_get(v_t_3299_, 2);
v_l_3303_ = lean_ctor_get(v_t_3299_, 3);
v_r_3304_ = lean_ctor_get(v_t_3299_, 4);
v_isSharedCheck_3660_ = !lean_is_exclusive(v_t_3299_);
if (v_isSharedCheck_3660_ == 0)
{
v___x_3306_ = v_t_3299_;
v_isShared_3307_ = v_isSharedCheck_3660_;
goto v_resetjp_3305_;
}
else
{
lean_inc(v_r_3304_);
lean_inc(v_l_3303_);
lean_inc(v_v_3302_);
lean_inc(v_k_3301_);
lean_inc(v_size_3300_);
lean_dec(v_t_3299_);
v___x_3306_ = lean_box(0);
v_isShared_3307_ = v_isSharedCheck_3660_;
goto v_resetjp_3305_;
}
v_resetjp_3305_:
{
uint8_t v___x_3308_; 
v___x_3308_ = lean_string_compare(v_k_3297_, v_k_3301_);
switch(v___x_3308_)
{
case 0:
{
lean_object* v___x_3309_; 
lean_dec(v_size_3300_);
v___x_3309_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_3297_, v_v_3298_, v_l_3303_);
if (lean_obj_tag(v_r_3304_) == 0)
{
if (lean_obj_tag(v___x_3309_) == 0)
{
lean_object* v_size_3310_; lean_object* v_size_3311_; lean_object* v_k_3312_; lean_object* v_v_3313_; lean_object* v_l_3314_; lean_object* v_r_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; uint8_t v___x_3318_; 
v_size_3310_ = lean_ctor_get(v_r_3304_, 0);
v_size_3311_ = lean_ctor_get(v___x_3309_, 0);
v_k_3312_ = lean_ctor_get(v___x_3309_, 1);
v_v_3313_ = lean_ctor_get(v___x_3309_, 2);
v_l_3314_ = lean_ctor_get(v___x_3309_, 3);
v_r_3315_ = lean_ctor_get(v___x_3309_, 4);
lean_inc(v_r_3315_);
v___x_3316_ = lean_unsigned_to_nat(3u);
v___x_3317_ = lean_nat_mul(v___x_3316_, v_size_3310_);
v___x_3318_ = lean_nat_dec_lt(v___x_3317_, v_size_3311_);
lean_dec(v___x_3317_);
if (v___x_3318_ == 0)
{
lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3323_; 
lean_dec(v_r_3315_);
v___x_3319_ = lean_unsigned_to_nat(1u);
v___x_3320_ = lean_nat_add(v___x_3319_, v_size_3311_);
v___x_3321_ = lean_nat_add(v___x_3320_, v_size_3310_);
lean_dec(v___x_3320_);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 3, v___x_3309_);
lean_ctor_set(v___x_3306_, 0, v___x_3321_);
v___x_3323_ = v___x_3306_;
goto v_reusejp_3322_;
}
else
{
lean_object* v_reuseFailAlloc_3324_; 
v_reuseFailAlloc_3324_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3324_, 0, v___x_3321_);
lean_ctor_set(v_reuseFailAlloc_3324_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3324_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3324_, 3, v___x_3309_);
lean_ctor_set(v_reuseFailAlloc_3324_, 4, v_r_3304_);
v___x_3323_ = v_reuseFailAlloc_3324_;
goto v_reusejp_3322_;
}
v_reusejp_3322_:
{
return v___x_3323_;
}
}
else
{
lean_object* v___x_3326_; uint8_t v_isShared_3327_; uint8_t v_isSharedCheck_3396_; 
lean_inc(v_l_3314_);
lean_inc(v_v_3313_);
lean_inc(v_k_3312_);
lean_inc(v_size_3311_);
v_isSharedCheck_3396_ = !lean_is_exclusive(v___x_3309_);
if (v_isSharedCheck_3396_ == 0)
{
lean_object* v_unused_3397_; lean_object* v_unused_3398_; lean_object* v_unused_3399_; lean_object* v_unused_3400_; lean_object* v_unused_3401_; 
v_unused_3397_ = lean_ctor_get(v___x_3309_, 4);
lean_dec(v_unused_3397_);
v_unused_3398_ = lean_ctor_get(v___x_3309_, 3);
lean_dec(v_unused_3398_);
v_unused_3399_ = lean_ctor_get(v___x_3309_, 2);
lean_dec(v_unused_3399_);
v_unused_3400_ = lean_ctor_get(v___x_3309_, 1);
lean_dec(v_unused_3400_);
v_unused_3401_ = lean_ctor_get(v___x_3309_, 0);
lean_dec(v_unused_3401_);
v___x_3326_ = v___x_3309_;
v_isShared_3327_ = v_isSharedCheck_3396_;
goto v_resetjp_3325_;
}
else
{
lean_dec(v___x_3309_);
v___x_3326_ = lean_box(0);
v_isShared_3327_ = v_isSharedCheck_3396_;
goto v_resetjp_3325_;
}
v_resetjp_3325_:
{
if (lean_obj_tag(v_l_3314_) == 0)
{
if (lean_obj_tag(v_r_3315_) == 0)
{
lean_object* v_size_3328_; lean_object* v_size_3329_; lean_object* v_k_3330_; lean_object* v_v_3331_; lean_object* v_l_3332_; lean_object* v_r_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; uint8_t v___x_3336_; 
v_size_3328_ = lean_ctor_get(v_l_3314_, 0);
v_size_3329_ = lean_ctor_get(v_r_3315_, 0);
v_k_3330_ = lean_ctor_get(v_r_3315_, 1);
v_v_3331_ = lean_ctor_get(v_r_3315_, 2);
v_l_3332_ = lean_ctor_get(v_r_3315_, 3);
v_r_3333_ = lean_ctor_get(v_r_3315_, 4);
v___x_3334_ = lean_unsigned_to_nat(2u);
v___x_3335_ = lean_nat_mul(v___x_3334_, v_size_3328_);
v___x_3336_ = lean_nat_dec_lt(v_size_3329_, v___x_3335_);
lean_dec(v___x_3335_);
if (v___x_3336_ == 0)
{
lean_object* v___x_3338_; uint8_t v_isShared_3339_; uint8_t v_isSharedCheck_3366_; 
lean_inc(v_r_3333_);
lean_inc(v_l_3332_);
lean_inc(v_v_3331_);
lean_inc(v_k_3330_);
v_isSharedCheck_3366_ = !lean_is_exclusive(v_r_3315_);
if (v_isSharedCheck_3366_ == 0)
{
lean_object* v_unused_3367_; lean_object* v_unused_3368_; lean_object* v_unused_3369_; lean_object* v_unused_3370_; lean_object* v_unused_3371_; 
v_unused_3367_ = lean_ctor_get(v_r_3315_, 4);
lean_dec(v_unused_3367_);
v_unused_3368_ = lean_ctor_get(v_r_3315_, 3);
lean_dec(v_unused_3368_);
v_unused_3369_ = lean_ctor_get(v_r_3315_, 2);
lean_dec(v_unused_3369_);
v_unused_3370_ = lean_ctor_get(v_r_3315_, 1);
lean_dec(v_unused_3370_);
v_unused_3371_ = lean_ctor_get(v_r_3315_, 0);
lean_dec(v_unused_3371_);
v___x_3338_ = v_r_3315_;
v_isShared_3339_ = v_isSharedCheck_3366_;
goto v_resetjp_3337_;
}
else
{
lean_dec(v_r_3315_);
v___x_3338_ = lean_box(0);
v_isShared_3339_ = v_isSharedCheck_3366_;
goto v_resetjp_3337_;
}
v_resetjp_3337_:
{
lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___y_3344_; lean_object* v___y_3345_; lean_object* v___y_3346_; lean_object* v___x_3354_; lean_object* v___y_3356_; 
v___x_3340_ = lean_unsigned_to_nat(1u);
v___x_3341_ = lean_nat_add(v___x_3340_, v_size_3311_);
lean_dec(v_size_3311_);
v___x_3342_ = lean_nat_add(v___x_3341_, v_size_3310_);
lean_dec(v___x_3341_);
v___x_3354_ = lean_nat_add(v___x_3340_, v_size_3328_);
if (lean_obj_tag(v_l_3332_) == 0)
{
lean_object* v_size_3364_; 
v_size_3364_ = lean_ctor_get(v_l_3332_, 0);
lean_inc(v_size_3364_);
v___y_3356_ = v_size_3364_;
goto v___jp_3355_;
}
else
{
lean_object* v___x_3365_; 
v___x_3365_ = lean_unsigned_to_nat(0u);
v___y_3356_ = v___x_3365_;
goto v___jp_3355_;
}
v___jp_3343_:
{
lean_object* v___x_3347_; lean_object* v___x_3349_; 
v___x_3347_ = lean_nat_add(v___y_3344_, v___y_3346_);
lean_dec(v___y_3346_);
lean_dec(v___y_3344_);
if (v_isShared_3339_ == 0)
{
lean_ctor_set(v___x_3338_, 4, v_r_3304_);
lean_ctor_set(v___x_3338_, 3, v_r_3333_);
lean_ctor_set(v___x_3338_, 2, v_v_3302_);
lean_ctor_set(v___x_3338_, 1, v_k_3301_);
lean_ctor_set(v___x_3338_, 0, v___x_3347_);
v___x_3349_ = v___x_3338_;
goto v_reusejp_3348_;
}
else
{
lean_object* v_reuseFailAlloc_3353_; 
v_reuseFailAlloc_3353_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3353_, 0, v___x_3347_);
lean_ctor_set(v_reuseFailAlloc_3353_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3353_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3353_, 3, v_r_3333_);
lean_ctor_set(v_reuseFailAlloc_3353_, 4, v_r_3304_);
v___x_3349_ = v_reuseFailAlloc_3353_;
goto v_reusejp_3348_;
}
v_reusejp_3348_:
{
lean_object* v___x_3351_; 
if (v_isShared_3327_ == 0)
{
lean_ctor_set(v___x_3326_, 4, v___x_3349_);
lean_ctor_set(v___x_3326_, 3, v___y_3345_);
lean_ctor_set(v___x_3326_, 2, v_v_3331_);
lean_ctor_set(v___x_3326_, 1, v_k_3330_);
lean_ctor_set(v___x_3326_, 0, v___x_3342_);
v___x_3351_ = v___x_3326_;
goto v_reusejp_3350_;
}
else
{
lean_object* v_reuseFailAlloc_3352_; 
v_reuseFailAlloc_3352_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3352_, 0, v___x_3342_);
lean_ctor_set(v_reuseFailAlloc_3352_, 1, v_k_3330_);
lean_ctor_set(v_reuseFailAlloc_3352_, 2, v_v_3331_);
lean_ctor_set(v_reuseFailAlloc_3352_, 3, v___y_3345_);
lean_ctor_set(v_reuseFailAlloc_3352_, 4, v___x_3349_);
v___x_3351_ = v_reuseFailAlloc_3352_;
goto v_reusejp_3350_;
}
v_reusejp_3350_:
{
return v___x_3351_;
}
}
}
v___jp_3355_:
{
lean_object* v___x_3357_; lean_object* v___x_3359_; 
v___x_3357_ = lean_nat_add(v___x_3354_, v___y_3356_);
lean_dec(v___y_3356_);
lean_dec(v___x_3354_);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 4, v_l_3332_);
lean_ctor_set(v___x_3306_, 3, v_l_3314_);
lean_ctor_set(v___x_3306_, 2, v_v_3313_);
lean_ctor_set(v___x_3306_, 1, v_k_3312_);
lean_ctor_set(v___x_3306_, 0, v___x_3357_);
v___x_3359_ = v___x_3306_;
goto v_reusejp_3358_;
}
else
{
lean_object* v_reuseFailAlloc_3363_; 
v_reuseFailAlloc_3363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3363_, 0, v___x_3357_);
lean_ctor_set(v_reuseFailAlloc_3363_, 1, v_k_3312_);
lean_ctor_set(v_reuseFailAlloc_3363_, 2, v_v_3313_);
lean_ctor_set(v_reuseFailAlloc_3363_, 3, v_l_3314_);
lean_ctor_set(v_reuseFailAlloc_3363_, 4, v_l_3332_);
v___x_3359_ = v_reuseFailAlloc_3363_;
goto v_reusejp_3358_;
}
v_reusejp_3358_:
{
lean_object* v___x_3360_; 
v___x_3360_ = lean_nat_add(v___x_3340_, v_size_3310_);
if (lean_obj_tag(v_r_3333_) == 0)
{
lean_object* v_size_3361_; 
v_size_3361_ = lean_ctor_get(v_r_3333_, 0);
lean_inc(v_size_3361_);
v___y_3344_ = v___x_3360_;
v___y_3345_ = v___x_3359_;
v___y_3346_ = v_size_3361_;
goto v___jp_3343_;
}
else
{
lean_object* v___x_3362_; 
v___x_3362_ = lean_unsigned_to_nat(0u);
v___y_3344_ = v___x_3360_;
v___y_3345_ = v___x_3359_;
v___y_3346_ = v___x_3362_;
goto v___jp_3343_;
}
}
}
}
}
else
{
lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3378_; 
lean_del_object(v___x_3306_);
v___x_3372_ = lean_unsigned_to_nat(1u);
v___x_3373_ = lean_nat_add(v___x_3372_, v_size_3311_);
lean_dec(v_size_3311_);
v___x_3374_ = lean_nat_add(v___x_3373_, v_size_3310_);
lean_dec(v___x_3373_);
v___x_3375_ = lean_nat_add(v___x_3372_, v_size_3310_);
v___x_3376_ = lean_nat_add(v___x_3375_, v_size_3329_);
lean_dec(v___x_3375_);
lean_inc_ref(v_r_3304_);
if (v_isShared_3327_ == 0)
{
lean_ctor_set(v___x_3326_, 4, v_r_3304_);
lean_ctor_set(v___x_3326_, 3, v_r_3315_);
lean_ctor_set(v___x_3326_, 2, v_v_3302_);
lean_ctor_set(v___x_3326_, 1, v_k_3301_);
lean_ctor_set(v___x_3326_, 0, v___x_3376_);
v___x_3378_ = v___x_3326_;
goto v_reusejp_3377_;
}
else
{
lean_object* v_reuseFailAlloc_3391_; 
v_reuseFailAlloc_3391_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3391_, 0, v___x_3376_);
lean_ctor_set(v_reuseFailAlloc_3391_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3391_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3391_, 3, v_r_3315_);
lean_ctor_set(v_reuseFailAlloc_3391_, 4, v_r_3304_);
v___x_3378_ = v_reuseFailAlloc_3391_;
goto v_reusejp_3377_;
}
v_reusejp_3377_:
{
lean_object* v___x_3380_; uint8_t v_isShared_3381_; uint8_t v_isSharedCheck_3385_; 
v_isSharedCheck_3385_ = !lean_is_exclusive(v_r_3304_);
if (v_isSharedCheck_3385_ == 0)
{
lean_object* v_unused_3386_; lean_object* v_unused_3387_; lean_object* v_unused_3388_; lean_object* v_unused_3389_; lean_object* v_unused_3390_; 
v_unused_3386_ = lean_ctor_get(v_r_3304_, 4);
lean_dec(v_unused_3386_);
v_unused_3387_ = lean_ctor_get(v_r_3304_, 3);
lean_dec(v_unused_3387_);
v_unused_3388_ = lean_ctor_get(v_r_3304_, 2);
lean_dec(v_unused_3388_);
v_unused_3389_ = lean_ctor_get(v_r_3304_, 1);
lean_dec(v_unused_3389_);
v_unused_3390_ = lean_ctor_get(v_r_3304_, 0);
lean_dec(v_unused_3390_);
v___x_3380_ = v_r_3304_;
v_isShared_3381_ = v_isSharedCheck_3385_;
goto v_resetjp_3379_;
}
else
{
lean_dec(v_r_3304_);
v___x_3380_ = lean_box(0);
v_isShared_3381_ = v_isSharedCheck_3385_;
goto v_resetjp_3379_;
}
v_resetjp_3379_:
{
lean_object* v___x_3383_; 
if (v_isShared_3381_ == 0)
{
lean_ctor_set(v___x_3380_, 4, v___x_3378_);
lean_ctor_set(v___x_3380_, 3, v_l_3314_);
lean_ctor_set(v___x_3380_, 2, v_v_3313_);
lean_ctor_set(v___x_3380_, 1, v_k_3312_);
lean_ctor_set(v___x_3380_, 0, v___x_3374_);
v___x_3383_ = v___x_3380_;
goto v_reusejp_3382_;
}
else
{
lean_object* v_reuseFailAlloc_3384_; 
v_reuseFailAlloc_3384_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3384_, 0, v___x_3374_);
lean_ctor_set(v_reuseFailAlloc_3384_, 1, v_k_3312_);
lean_ctor_set(v_reuseFailAlloc_3384_, 2, v_v_3313_);
lean_ctor_set(v_reuseFailAlloc_3384_, 3, v_l_3314_);
lean_ctor_set(v_reuseFailAlloc_3384_, 4, v___x_3378_);
v___x_3383_ = v_reuseFailAlloc_3384_;
goto v_reusejp_3382_;
}
v_reusejp_3382_:
{
return v___x_3383_;
}
}
}
}
}
else
{
lean_object* v___x_3392_; lean_object* v___x_3393_; 
lean_dec_ref_known(v_l_3314_, 5);
lean_del_object(v___x_3326_);
lean_dec(v_v_3313_);
lean_dec(v_k_3312_);
lean_dec(v_size_3311_);
lean_dec_ref_known(v_r_3304_, 5);
lean_del_object(v___x_3306_);
lean_dec(v_v_3302_);
lean_dec(v_k_3301_);
v___x_3392_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3);
v___x_3393_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3392_);
return v___x_3393_;
}
}
else
{
lean_object* v___x_3394_; lean_object* v___x_3395_; 
lean_del_object(v___x_3326_);
lean_dec(v_r_3315_);
lean_dec(v_v_3313_);
lean_dec(v_k_3312_);
lean_dec(v_size_3311_);
lean_dec_ref_known(v_r_3304_, 5);
lean_del_object(v___x_3306_);
lean_dec(v_v_3302_);
lean_dec(v_k_3301_);
v___x_3394_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4);
v___x_3395_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3394_);
return v___x_3395_;
}
}
}
}
else
{
lean_object* v_size_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3406_; 
v_size_3402_ = lean_ctor_get(v_r_3304_, 0);
v___x_3403_ = lean_unsigned_to_nat(1u);
v___x_3404_ = lean_nat_add(v___x_3403_, v_size_3402_);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 3, v___x_3309_);
lean_ctor_set(v___x_3306_, 0, v___x_3404_);
v___x_3406_ = v___x_3306_;
goto v_reusejp_3405_;
}
else
{
lean_object* v_reuseFailAlloc_3407_; 
v_reuseFailAlloc_3407_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3407_, 0, v___x_3404_);
lean_ctor_set(v_reuseFailAlloc_3407_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3407_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3407_, 3, v___x_3309_);
lean_ctor_set(v_reuseFailAlloc_3407_, 4, v_r_3304_);
v___x_3406_ = v_reuseFailAlloc_3407_;
goto v_reusejp_3405_;
}
v_reusejp_3405_:
{
return v___x_3406_;
}
}
}
else
{
if (lean_obj_tag(v___x_3309_) == 0)
{
lean_object* v_l_3408_; 
v_l_3408_ = lean_ctor_get(v___x_3309_, 3);
if (lean_obj_tag(v_l_3408_) == 0)
{
lean_object* v_r_3409_; 
lean_inc_ref(v_l_3408_);
v_r_3409_ = lean_ctor_get(v___x_3309_, 4);
lean_inc(v_r_3409_);
if (lean_obj_tag(v_r_3409_) == 0)
{
lean_object* v_size_3410_; lean_object* v_k_3411_; lean_object* v_v_3412_; lean_object* v___x_3414_; uint8_t v_isShared_3415_; uint8_t v_isSharedCheck_3426_; 
v_size_3410_ = lean_ctor_get(v___x_3309_, 0);
v_k_3411_ = lean_ctor_get(v___x_3309_, 1);
v_v_3412_ = lean_ctor_get(v___x_3309_, 2);
v_isSharedCheck_3426_ = !lean_is_exclusive(v___x_3309_);
if (v_isSharedCheck_3426_ == 0)
{
lean_object* v_unused_3427_; lean_object* v_unused_3428_; 
v_unused_3427_ = lean_ctor_get(v___x_3309_, 4);
lean_dec(v_unused_3427_);
v_unused_3428_ = lean_ctor_get(v___x_3309_, 3);
lean_dec(v_unused_3428_);
v___x_3414_ = v___x_3309_;
v_isShared_3415_ = v_isSharedCheck_3426_;
goto v_resetjp_3413_;
}
else
{
lean_inc(v_v_3412_);
lean_inc(v_k_3411_);
lean_inc(v_size_3410_);
lean_dec(v___x_3309_);
v___x_3414_ = lean_box(0);
v_isShared_3415_ = v_isSharedCheck_3426_;
goto v_resetjp_3413_;
}
v_resetjp_3413_:
{
lean_object* v_size_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3421_; 
v_size_3416_ = lean_ctor_get(v_r_3409_, 0);
v___x_3417_ = lean_unsigned_to_nat(1u);
v___x_3418_ = lean_nat_add(v___x_3417_, v_size_3410_);
lean_dec(v_size_3410_);
v___x_3419_ = lean_nat_add(v___x_3417_, v_size_3416_);
if (v_isShared_3415_ == 0)
{
lean_ctor_set(v___x_3414_, 4, v_r_3304_);
lean_ctor_set(v___x_3414_, 3, v_r_3409_);
lean_ctor_set(v___x_3414_, 2, v_v_3302_);
lean_ctor_set(v___x_3414_, 1, v_k_3301_);
lean_ctor_set(v___x_3414_, 0, v___x_3419_);
v___x_3421_ = v___x_3414_;
goto v_reusejp_3420_;
}
else
{
lean_object* v_reuseFailAlloc_3425_; 
v_reuseFailAlloc_3425_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3425_, 0, v___x_3419_);
lean_ctor_set(v_reuseFailAlloc_3425_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3425_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3425_, 3, v_r_3409_);
lean_ctor_set(v_reuseFailAlloc_3425_, 4, v_r_3304_);
v___x_3421_ = v_reuseFailAlloc_3425_;
goto v_reusejp_3420_;
}
v_reusejp_3420_:
{
lean_object* v___x_3423_; 
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 4, v___x_3421_);
lean_ctor_set(v___x_3306_, 3, v_l_3408_);
lean_ctor_set(v___x_3306_, 2, v_v_3412_);
lean_ctor_set(v___x_3306_, 1, v_k_3411_);
lean_ctor_set(v___x_3306_, 0, v___x_3418_);
v___x_3423_ = v___x_3306_;
goto v_reusejp_3422_;
}
else
{
lean_object* v_reuseFailAlloc_3424_; 
v_reuseFailAlloc_3424_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3424_, 0, v___x_3418_);
lean_ctor_set(v_reuseFailAlloc_3424_, 1, v_k_3411_);
lean_ctor_set(v_reuseFailAlloc_3424_, 2, v_v_3412_);
lean_ctor_set(v_reuseFailAlloc_3424_, 3, v_l_3408_);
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
else
{
lean_object* v_k_3429_; lean_object* v_v_3430_; lean_object* v___x_3432_; uint8_t v_isShared_3433_; uint8_t v_isSharedCheck_3442_; 
v_k_3429_ = lean_ctor_get(v___x_3309_, 1);
v_v_3430_ = lean_ctor_get(v___x_3309_, 2);
v_isSharedCheck_3442_ = !lean_is_exclusive(v___x_3309_);
if (v_isSharedCheck_3442_ == 0)
{
lean_object* v_unused_3443_; lean_object* v_unused_3444_; lean_object* v_unused_3445_; 
v_unused_3443_ = lean_ctor_get(v___x_3309_, 4);
lean_dec(v_unused_3443_);
v_unused_3444_ = lean_ctor_get(v___x_3309_, 3);
lean_dec(v_unused_3444_);
v_unused_3445_ = lean_ctor_get(v___x_3309_, 0);
lean_dec(v_unused_3445_);
v___x_3432_ = v___x_3309_;
v_isShared_3433_ = v_isSharedCheck_3442_;
goto v_resetjp_3431_;
}
else
{
lean_inc(v_v_3430_);
lean_inc(v_k_3429_);
lean_dec(v___x_3309_);
v___x_3432_ = lean_box(0);
v_isShared_3433_ = v_isSharedCheck_3442_;
goto v_resetjp_3431_;
}
v_resetjp_3431_:
{
lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v___x_3437_; 
v___x_3434_ = lean_unsigned_to_nat(3u);
v___x_3435_ = lean_unsigned_to_nat(1u);
if (v_isShared_3433_ == 0)
{
lean_ctor_set(v___x_3432_, 3, v_r_3409_);
lean_ctor_set(v___x_3432_, 2, v_v_3302_);
lean_ctor_set(v___x_3432_, 1, v_k_3301_);
lean_ctor_set(v___x_3432_, 0, v___x_3435_);
v___x_3437_ = v___x_3432_;
goto v_reusejp_3436_;
}
else
{
lean_object* v_reuseFailAlloc_3441_; 
v_reuseFailAlloc_3441_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3441_, 0, v___x_3435_);
lean_ctor_set(v_reuseFailAlloc_3441_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3441_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3441_, 3, v_r_3409_);
lean_ctor_set(v_reuseFailAlloc_3441_, 4, v_r_3409_);
v___x_3437_ = v_reuseFailAlloc_3441_;
goto v_reusejp_3436_;
}
v_reusejp_3436_:
{
lean_object* v___x_3439_; 
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 4, v___x_3437_);
lean_ctor_set(v___x_3306_, 3, v_l_3408_);
lean_ctor_set(v___x_3306_, 2, v_v_3430_);
lean_ctor_set(v___x_3306_, 1, v_k_3429_);
lean_ctor_set(v___x_3306_, 0, v___x_3434_);
v___x_3439_ = v___x_3306_;
goto v_reusejp_3438_;
}
else
{
lean_object* v_reuseFailAlloc_3440_; 
v_reuseFailAlloc_3440_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3440_, 0, v___x_3434_);
lean_ctor_set(v_reuseFailAlloc_3440_, 1, v_k_3429_);
lean_ctor_set(v_reuseFailAlloc_3440_, 2, v_v_3430_);
lean_ctor_set(v_reuseFailAlloc_3440_, 3, v_l_3408_);
lean_ctor_set(v_reuseFailAlloc_3440_, 4, v___x_3437_);
v___x_3439_ = v_reuseFailAlloc_3440_;
goto v_reusejp_3438_;
}
v_reusejp_3438_:
{
return v___x_3439_;
}
}
}
}
}
else
{
lean_object* v_r_3446_; 
v_r_3446_ = lean_ctor_get(v___x_3309_, 4);
lean_inc(v_r_3446_);
if (lean_obj_tag(v_r_3446_) == 0)
{
lean_object* v_k_3447_; lean_object* v_v_3448_; lean_object* v___x_3450_; uint8_t v_isShared_3451_; uint8_t v_isSharedCheck_3472_; 
lean_inc(v_l_3408_);
v_k_3447_ = lean_ctor_get(v___x_3309_, 1);
v_v_3448_ = lean_ctor_get(v___x_3309_, 2);
v_isSharedCheck_3472_ = !lean_is_exclusive(v___x_3309_);
if (v_isSharedCheck_3472_ == 0)
{
lean_object* v_unused_3473_; lean_object* v_unused_3474_; lean_object* v_unused_3475_; 
v_unused_3473_ = lean_ctor_get(v___x_3309_, 4);
lean_dec(v_unused_3473_);
v_unused_3474_ = lean_ctor_get(v___x_3309_, 3);
lean_dec(v_unused_3474_);
v_unused_3475_ = lean_ctor_get(v___x_3309_, 0);
lean_dec(v_unused_3475_);
v___x_3450_ = v___x_3309_;
v_isShared_3451_ = v_isSharedCheck_3472_;
goto v_resetjp_3449_;
}
else
{
lean_inc(v_v_3448_);
lean_inc(v_k_3447_);
lean_dec(v___x_3309_);
v___x_3450_ = lean_box(0);
v_isShared_3451_ = v_isSharedCheck_3472_;
goto v_resetjp_3449_;
}
v_resetjp_3449_:
{
lean_object* v_k_3452_; lean_object* v_v_3453_; lean_object* v___x_3455_; uint8_t v_isShared_3456_; uint8_t v_isSharedCheck_3468_; 
v_k_3452_ = lean_ctor_get(v_r_3446_, 1);
v_v_3453_ = lean_ctor_get(v_r_3446_, 2);
v_isSharedCheck_3468_ = !lean_is_exclusive(v_r_3446_);
if (v_isSharedCheck_3468_ == 0)
{
lean_object* v_unused_3469_; lean_object* v_unused_3470_; lean_object* v_unused_3471_; 
v_unused_3469_ = lean_ctor_get(v_r_3446_, 4);
lean_dec(v_unused_3469_);
v_unused_3470_ = lean_ctor_get(v_r_3446_, 3);
lean_dec(v_unused_3470_);
v_unused_3471_ = lean_ctor_get(v_r_3446_, 0);
lean_dec(v_unused_3471_);
v___x_3455_ = v_r_3446_;
v_isShared_3456_ = v_isSharedCheck_3468_;
goto v_resetjp_3454_;
}
else
{
lean_inc(v_v_3453_);
lean_inc(v_k_3452_);
lean_dec(v_r_3446_);
v___x_3455_ = lean_box(0);
v_isShared_3456_ = v_isSharedCheck_3468_;
goto v_resetjp_3454_;
}
v_resetjp_3454_:
{
lean_object* v___x_3457_; lean_object* v___x_3458_; lean_object* v___x_3460_; 
v___x_3457_ = lean_unsigned_to_nat(3u);
v___x_3458_ = lean_unsigned_to_nat(1u);
if (v_isShared_3456_ == 0)
{
lean_ctor_set(v___x_3455_, 4, v_l_3408_);
lean_ctor_set(v___x_3455_, 3, v_l_3408_);
lean_ctor_set(v___x_3455_, 2, v_v_3448_);
lean_ctor_set(v___x_3455_, 1, v_k_3447_);
lean_ctor_set(v___x_3455_, 0, v___x_3458_);
v___x_3460_ = v___x_3455_;
goto v_reusejp_3459_;
}
else
{
lean_object* v_reuseFailAlloc_3467_; 
v_reuseFailAlloc_3467_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3467_, 0, v___x_3458_);
lean_ctor_set(v_reuseFailAlloc_3467_, 1, v_k_3447_);
lean_ctor_set(v_reuseFailAlloc_3467_, 2, v_v_3448_);
lean_ctor_set(v_reuseFailAlloc_3467_, 3, v_l_3408_);
lean_ctor_set(v_reuseFailAlloc_3467_, 4, v_l_3408_);
v___x_3460_ = v_reuseFailAlloc_3467_;
goto v_reusejp_3459_;
}
v_reusejp_3459_:
{
lean_object* v___x_3462_; 
if (v_isShared_3451_ == 0)
{
lean_ctor_set(v___x_3450_, 4, v_l_3408_);
lean_ctor_set(v___x_3450_, 2, v_v_3302_);
lean_ctor_set(v___x_3450_, 1, v_k_3301_);
lean_ctor_set(v___x_3450_, 0, v___x_3458_);
v___x_3462_ = v___x_3450_;
goto v_reusejp_3461_;
}
else
{
lean_object* v_reuseFailAlloc_3466_; 
v_reuseFailAlloc_3466_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3466_, 0, v___x_3458_);
lean_ctor_set(v_reuseFailAlloc_3466_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3466_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3466_, 3, v_l_3408_);
lean_ctor_set(v_reuseFailAlloc_3466_, 4, v_l_3408_);
v___x_3462_ = v_reuseFailAlloc_3466_;
goto v_reusejp_3461_;
}
v_reusejp_3461_:
{
lean_object* v___x_3464_; 
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 4, v___x_3462_);
lean_ctor_set(v___x_3306_, 3, v___x_3460_);
lean_ctor_set(v___x_3306_, 2, v_v_3453_);
lean_ctor_set(v___x_3306_, 1, v_k_3452_);
lean_ctor_set(v___x_3306_, 0, v___x_3457_);
v___x_3464_ = v___x_3306_;
goto v_reusejp_3463_;
}
else
{
lean_object* v_reuseFailAlloc_3465_; 
v_reuseFailAlloc_3465_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3465_, 0, v___x_3457_);
lean_ctor_set(v_reuseFailAlloc_3465_, 1, v_k_3452_);
lean_ctor_set(v_reuseFailAlloc_3465_, 2, v_v_3453_);
lean_ctor_set(v_reuseFailAlloc_3465_, 3, v___x_3460_);
lean_ctor_set(v_reuseFailAlloc_3465_, 4, v___x_3462_);
v___x_3464_ = v_reuseFailAlloc_3465_;
goto v_reusejp_3463_;
}
v_reusejp_3463_:
{
return v___x_3464_;
}
}
}
}
}
}
else
{
lean_object* v___x_3476_; lean_object* v___x_3478_; 
v___x_3476_ = lean_unsigned_to_nat(2u);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 4, v_r_3446_);
lean_ctor_set(v___x_3306_, 3, v___x_3309_);
lean_ctor_set(v___x_3306_, 0, v___x_3476_);
v___x_3478_ = v___x_3306_;
goto v_reusejp_3477_;
}
else
{
lean_object* v_reuseFailAlloc_3479_; 
v_reuseFailAlloc_3479_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3479_, 0, v___x_3476_);
lean_ctor_set(v_reuseFailAlloc_3479_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3479_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3479_, 3, v___x_3309_);
lean_ctor_set(v_reuseFailAlloc_3479_, 4, v_r_3446_);
v___x_3478_ = v_reuseFailAlloc_3479_;
goto v_reusejp_3477_;
}
v_reusejp_3477_:
{
return v___x_3478_;
}
}
}
}
else
{
lean_object* v___x_3480_; lean_object* v___x_3482_; 
v___x_3480_ = lean_unsigned_to_nat(1u);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 4, v___x_3309_);
lean_ctor_set(v___x_3306_, 3, v___x_3309_);
lean_ctor_set(v___x_3306_, 0, v___x_3480_);
v___x_3482_ = v___x_3306_;
goto v_reusejp_3481_;
}
else
{
lean_object* v_reuseFailAlloc_3483_; 
v_reuseFailAlloc_3483_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3483_, 0, v___x_3480_);
lean_ctor_set(v_reuseFailAlloc_3483_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3483_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3483_, 3, v___x_3309_);
lean_ctor_set(v_reuseFailAlloc_3483_, 4, v___x_3309_);
v___x_3482_ = v_reuseFailAlloc_3483_;
goto v_reusejp_3481_;
}
v_reusejp_3481_:
{
return v___x_3482_;
}
}
}
}
case 1:
{
lean_object* v___x_3485_; 
lean_dec(v_v_3302_);
lean_dec(v_k_3301_);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 2, v_v_3298_);
lean_ctor_set(v___x_3306_, 1, v_k_3297_);
v___x_3485_ = v___x_3306_;
goto v_reusejp_3484_;
}
else
{
lean_object* v_reuseFailAlloc_3486_; 
v_reuseFailAlloc_3486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3486_, 0, v_size_3300_);
lean_ctor_set(v_reuseFailAlloc_3486_, 1, v_k_3297_);
lean_ctor_set(v_reuseFailAlloc_3486_, 2, v_v_3298_);
lean_ctor_set(v_reuseFailAlloc_3486_, 3, v_l_3303_);
lean_ctor_set(v_reuseFailAlloc_3486_, 4, v_r_3304_);
v___x_3485_ = v_reuseFailAlloc_3486_;
goto v_reusejp_3484_;
}
v_reusejp_3484_:
{
return v___x_3485_;
}
}
default: 
{
lean_object* v___x_3487_; 
lean_dec(v_size_3300_);
v___x_3487_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_3297_, v_v_3298_, v_r_3304_);
if (lean_obj_tag(v_l_3303_) == 0)
{
if (lean_obj_tag(v___x_3487_) == 0)
{
lean_object* v_size_3488_; lean_object* v_size_3489_; lean_object* v_k_3490_; lean_object* v_v_3491_; lean_object* v_l_3492_; lean_object* v_r_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; uint8_t v___x_3496_; 
v_size_3488_ = lean_ctor_get(v_l_3303_, 0);
v_size_3489_ = lean_ctor_get(v___x_3487_, 0);
v_k_3490_ = lean_ctor_get(v___x_3487_, 1);
v_v_3491_ = lean_ctor_get(v___x_3487_, 2);
v_l_3492_ = lean_ctor_get(v___x_3487_, 3);
lean_inc(v_l_3492_);
v_r_3493_ = lean_ctor_get(v___x_3487_, 4);
v___x_3494_ = lean_unsigned_to_nat(3u);
v___x_3495_ = lean_nat_mul(v___x_3494_, v_size_3488_);
v___x_3496_ = lean_nat_dec_lt(v___x_3495_, v_size_3489_);
lean_dec(v___x_3495_);
if (v___x_3496_ == 0)
{
lean_object* v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3501_; 
lean_dec(v_l_3492_);
v___x_3497_ = lean_unsigned_to_nat(1u);
v___x_3498_ = lean_nat_add(v___x_3497_, v_size_3488_);
v___x_3499_ = lean_nat_add(v___x_3498_, v_size_3489_);
lean_dec(v___x_3498_);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 4, v___x_3487_);
lean_ctor_set(v___x_3306_, 0, v___x_3499_);
v___x_3501_ = v___x_3306_;
goto v_reusejp_3500_;
}
else
{
lean_object* v_reuseFailAlloc_3502_; 
v_reuseFailAlloc_3502_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3502_, 0, v___x_3499_);
lean_ctor_set(v_reuseFailAlloc_3502_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3502_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3502_, 3, v_l_3303_);
lean_ctor_set(v_reuseFailAlloc_3502_, 4, v___x_3487_);
v___x_3501_ = v_reuseFailAlloc_3502_;
goto v_reusejp_3500_;
}
v_reusejp_3500_:
{
return v___x_3501_;
}
}
else
{
lean_object* v___x_3504_; uint8_t v_isShared_3505_; uint8_t v_isSharedCheck_3572_; 
lean_inc(v_r_3493_);
lean_inc(v_v_3491_);
lean_inc(v_k_3490_);
lean_inc(v_size_3489_);
v_isSharedCheck_3572_ = !lean_is_exclusive(v___x_3487_);
if (v_isSharedCheck_3572_ == 0)
{
lean_object* v_unused_3573_; lean_object* v_unused_3574_; lean_object* v_unused_3575_; lean_object* v_unused_3576_; lean_object* v_unused_3577_; 
v_unused_3573_ = lean_ctor_get(v___x_3487_, 4);
lean_dec(v_unused_3573_);
v_unused_3574_ = lean_ctor_get(v___x_3487_, 3);
lean_dec(v_unused_3574_);
v_unused_3575_ = lean_ctor_get(v___x_3487_, 2);
lean_dec(v_unused_3575_);
v_unused_3576_ = lean_ctor_get(v___x_3487_, 1);
lean_dec(v_unused_3576_);
v_unused_3577_ = lean_ctor_get(v___x_3487_, 0);
lean_dec(v_unused_3577_);
v___x_3504_ = v___x_3487_;
v_isShared_3505_ = v_isSharedCheck_3572_;
goto v_resetjp_3503_;
}
else
{
lean_dec(v___x_3487_);
v___x_3504_ = lean_box(0);
v_isShared_3505_ = v_isSharedCheck_3572_;
goto v_resetjp_3503_;
}
v_resetjp_3503_:
{
if (lean_obj_tag(v_l_3492_) == 0)
{
if (lean_obj_tag(v_r_3493_) == 0)
{
lean_object* v_size_3506_; lean_object* v_k_3507_; lean_object* v_v_3508_; lean_object* v_l_3509_; lean_object* v_r_3510_; lean_object* v_size_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; uint8_t v___x_3514_; 
v_size_3506_ = lean_ctor_get(v_l_3492_, 0);
v_k_3507_ = lean_ctor_get(v_l_3492_, 1);
v_v_3508_ = lean_ctor_get(v_l_3492_, 2);
v_l_3509_ = lean_ctor_get(v_l_3492_, 3);
v_r_3510_ = lean_ctor_get(v_l_3492_, 4);
v_size_3511_ = lean_ctor_get(v_r_3493_, 0);
v___x_3512_ = lean_unsigned_to_nat(2u);
v___x_3513_ = lean_nat_mul(v___x_3512_, v_size_3511_);
v___x_3514_ = lean_nat_dec_lt(v_size_3506_, v___x_3513_);
lean_dec(v___x_3513_);
if (v___x_3514_ == 0)
{
lean_object* v___x_3516_; uint8_t v_isShared_3517_; uint8_t v_isSharedCheck_3543_; 
lean_inc(v_r_3510_);
lean_inc(v_l_3509_);
lean_inc(v_v_3508_);
lean_inc(v_k_3507_);
v_isSharedCheck_3543_ = !lean_is_exclusive(v_l_3492_);
if (v_isSharedCheck_3543_ == 0)
{
lean_object* v_unused_3544_; lean_object* v_unused_3545_; lean_object* v_unused_3546_; lean_object* v_unused_3547_; lean_object* v_unused_3548_; 
v_unused_3544_ = lean_ctor_get(v_l_3492_, 4);
lean_dec(v_unused_3544_);
v_unused_3545_ = lean_ctor_get(v_l_3492_, 3);
lean_dec(v_unused_3545_);
v_unused_3546_ = lean_ctor_get(v_l_3492_, 2);
lean_dec(v_unused_3546_);
v_unused_3547_ = lean_ctor_get(v_l_3492_, 1);
lean_dec(v_unused_3547_);
v_unused_3548_ = lean_ctor_get(v_l_3492_, 0);
lean_dec(v_unused_3548_);
v___x_3516_ = v_l_3492_;
v_isShared_3517_ = v_isSharedCheck_3543_;
goto v_resetjp_3515_;
}
else
{
lean_dec(v_l_3492_);
v___x_3516_ = lean_box(0);
v_isShared_3517_ = v_isSharedCheck_3543_;
goto v_resetjp_3515_;
}
v_resetjp_3515_:
{
lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___y_3522_; lean_object* v___y_3523_; lean_object* v___y_3524_; lean_object* v___y_3533_; 
v___x_3518_ = lean_unsigned_to_nat(1u);
v___x_3519_ = lean_nat_add(v___x_3518_, v_size_3488_);
v___x_3520_ = lean_nat_add(v___x_3519_, v_size_3489_);
lean_dec(v_size_3489_);
if (lean_obj_tag(v_l_3509_) == 0)
{
lean_object* v_size_3541_; 
v_size_3541_ = lean_ctor_get(v_l_3509_, 0);
lean_inc(v_size_3541_);
v___y_3533_ = v_size_3541_;
goto v___jp_3532_;
}
else
{
lean_object* v___x_3542_; 
v___x_3542_ = lean_unsigned_to_nat(0u);
v___y_3533_ = v___x_3542_;
goto v___jp_3532_;
}
v___jp_3521_:
{
lean_object* v___x_3525_; lean_object* v___x_3527_; 
v___x_3525_ = lean_nat_add(v___y_3522_, v___y_3524_);
lean_dec(v___y_3524_);
lean_dec(v___y_3522_);
if (v_isShared_3517_ == 0)
{
lean_ctor_set(v___x_3516_, 4, v_r_3493_);
lean_ctor_set(v___x_3516_, 3, v_r_3510_);
lean_ctor_set(v___x_3516_, 2, v_v_3491_);
lean_ctor_set(v___x_3516_, 1, v_k_3490_);
lean_ctor_set(v___x_3516_, 0, v___x_3525_);
v___x_3527_ = v___x_3516_;
goto v_reusejp_3526_;
}
else
{
lean_object* v_reuseFailAlloc_3531_; 
v_reuseFailAlloc_3531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3531_, 0, v___x_3525_);
lean_ctor_set(v_reuseFailAlloc_3531_, 1, v_k_3490_);
lean_ctor_set(v_reuseFailAlloc_3531_, 2, v_v_3491_);
lean_ctor_set(v_reuseFailAlloc_3531_, 3, v_r_3510_);
lean_ctor_set(v_reuseFailAlloc_3531_, 4, v_r_3493_);
v___x_3527_ = v_reuseFailAlloc_3531_;
goto v_reusejp_3526_;
}
v_reusejp_3526_:
{
lean_object* v___x_3529_; 
if (v_isShared_3505_ == 0)
{
lean_ctor_set(v___x_3504_, 4, v___x_3527_);
lean_ctor_set(v___x_3504_, 3, v___y_3523_);
lean_ctor_set(v___x_3504_, 2, v_v_3508_);
lean_ctor_set(v___x_3504_, 1, v_k_3507_);
lean_ctor_set(v___x_3504_, 0, v___x_3520_);
v___x_3529_ = v___x_3504_;
goto v_reusejp_3528_;
}
else
{
lean_object* v_reuseFailAlloc_3530_; 
v_reuseFailAlloc_3530_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3530_, 0, v___x_3520_);
lean_ctor_set(v_reuseFailAlloc_3530_, 1, v_k_3507_);
lean_ctor_set(v_reuseFailAlloc_3530_, 2, v_v_3508_);
lean_ctor_set(v_reuseFailAlloc_3530_, 3, v___y_3523_);
lean_ctor_set(v_reuseFailAlloc_3530_, 4, v___x_3527_);
v___x_3529_ = v_reuseFailAlloc_3530_;
goto v_reusejp_3528_;
}
v_reusejp_3528_:
{
return v___x_3529_;
}
}
}
v___jp_3532_:
{
lean_object* v___x_3534_; lean_object* v___x_3536_; 
v___x_3534_ = lean_nat_add(v___x_3519_, v___y_3533_);
lean_dec(v___y_3533_);
lean_dec(v___x_3519_);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 4, v_l_3509_);
lean_ctor_set(v___x_3306_, 0, v___x_3534_);
v___x_3536_ = v___x_3306_;
goto v_reusejp_3535_;
}
else
{
lean_object* v_reuseFailAlloc_3540_; 
v_reuseFailAlloc_3540_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3540_, 0, v___x_3534_);
lean_ctor_set(v_reuseFailAlloc_3540_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3540_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3540_, 3, v_l_3303_);
lean_ctor_set(v_reuseFailAlloc_3540_, 4, v_l_3509_);
v___x_3536_ = v_reuseFailAlloc_3540_;
goto v_reusejp_3535_;
}
v_reusejp_3535_:
{
lean_object* v___x_3537_; 
v___x_3537_ = lean_nat_add(v___x_3518_, v_size_3511_);
if (lean_obj_tag(v_r_3510_) == 0)
{
lean_object* v_size_3538_; 
v_size_3538_ = lean_ctor_get(v_r_3510_, 0);
lean_inc(v_size_3538_);
v___y_3522_ = v___x_3537_;
v___y_3523_ = v___x_3536_;
v___y_3524_ = v_size_3538_;
goto v___jp_3521_;
}
else
{
lean_object* v___x_3539_; 
v___x_3539_ = lean_unsigned_to_nat(0u);
v___y_3522_ = v___x_3537_;
v___y_3523_ = v___x_3536_;
v___y_3524_ = v___x_3539_;
goto v___jp_3521_;
}
}
}
}
}
else
{
lean_object* v___x_3549_; lean_object* v___x_3550_; lean_object* v___x_3551_; lean_object* v___x_3552_; lean_object* v___x_3554_; 
lean_del_object(v___x_3306_);
v___x_3549_ = lean_unsigned_to_nat(1u);
v___x_3550_ = lean_nat_add(v___x_3549_, v_size_3488_);
v___x_3551_ = lean_nat_add(v___x_3550_, v_size_3489_);
lean_dec(v_size_3489_);
v___x_3552_ = lean_nat_add(v___x_3550_, v_size_3506_);
lean_dec(v___x_3550_);
lean_inc_ref(v_l_3303_);
if (v_isShared_3505_ == 0)
{
lean_ctor_set(v___x_3504_, 4, v_l_3492_);
lean_ctor_set(v___x_3504_, 3, v_l_3303_);
lean_ctor_set(v___x_3504_, 2, v_v_3302_);
lean_ctor_set(v___x_3504_, 1, v_k_3301_);
lean_ctor_set(v___x_3504_, 0, v___x_3552_);
v___x_3554_ = v___x_3504_;
goto v_reusejp_3553_;
}
else
{
lean_object* v_reuseFailAlloc_3567_; 
v_reuseFailAlloc_3567_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3567_, 0, v___x_3552_);
lean_ctor_set(v_reuseFailAlloc_3567_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3567_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3567_, 3, v_l_3303_);
lean_ctor_set(v_reuseFailAlloc_3567_, 4, v_l_3492_);
v___x_3554_ = v_reuseFailAlloc_3567_;
goto v_reusejp_3553_;
}
v_reusejp_3553_:
{
lean_object* v___x_3556_; uint8_t v_isShared_3557_; uint8_t v_isSharedCheck_3561_; 
v_isSharedCheck_3561_ = !lean_is_exclusive(v_l_3303_);
if (v_isSharedCheck_3561_ == 0)
{
lean_object* v_unused_3562_; lean_object* v_unused_3563_; lean_object* v_unused_3564_; lean_object* v_unused_3565_; lean_object* v_unused_3566_; 
v_unused_3562_ = lean_ctor_get(v_l_3303_, 4);
lean_dec(v_unused_3562_);
v_unused_3563_ = lean_ctor_get(v_l_3303_, 3);
lean_dec(v_unused_3563_);
v_unused_3564_ = lean_ctor_get(v_l_3303_, 2);
lean_dec(v_unused_3564_);
v_unused_3565_ = lean_ctor_get(v_l_3303_, 1);
lean_dec(v_unused_3565_);
v_unused_3566_ = lean_ctor_get(v_l_3303_, 0);
lean_dec(v_unused_3566_);
v___x_3556_ = v_l_3303_;
v_isShared_3557_ = v_isSharedCheck_3561_;
goto v_resetjp_3555_;
}
else
{
lean_dec(v_l_3303_);
v___x_3556_ = lean_box(0);
v_isShared_3557_ = v_isSharedCheck_3561_;
goto v_resetjp_3555_;
}
v_resetjp_3555_:
{
lean_object* v___x_3559_; 
if (v_isShared_3557_ == 0)
{
lean_ctor_set(v___x_3556_, 4, v_r_3493_);
lean_ctor_set(v___x_3556_, 3, v___x_3554_);
lean_ctor_set(v___x_3556_, 2, v_v_3491_);
lean_ctor_set(v___x_3556_, 1, v_k_3490_);
lean_ctor_set(v___x_3556_, 0, v___x_3551_);
v___x_3559_ = v___x_3556_;
goto v_reusejp_3558_;
}
else
{
lean_object* v_reuseFailAlloc_3560_; 
v_reuseFailAlloc_3560_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3560_, 0, v___x_3551_);
lean_ctor_set(v_reuseFailAlloc_3560_, 1, v_k_3490_);
lean_ctor_set(v_reuseFailAlloc_3560_, 2, v_v_3491_);
lean_ctor_set(v_reuseFailAlloc_3560_, 3, v___x_3554_);
lean_ctor_set(v_reuseFailAlloc_3560_, 4, v_r_3493_);
v___x_3559_ = v_reuseFailAlloc_3560_;
goto v_reusejp_3558_;
}
v_reusejp_3558_:
{
return v___x_3559_;
}
}
}
}
}
else
{
lean_object* v___x_3568_; lean_object* v___x_3569_; 
lean_dec_ref_known(v_l_3492_, 5);
lean_del_object(v___x_3504_);
lean_dec(v_v_3491_);
lean_dec(v_k_3490_);
lean_dec(v_size_3489_);
lean_dec_ref_known(v_l_3303_, 5);
lean_del_object(v___x_3306_);
lean_dec(v_v_3302_);
lean_dec(v_k_3301_);
v___x_3568_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7);
v___x_3569_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3568_);
return v___x_3569_;
}
}
else
{
lean_object* v___x_3570_; lean_object* v___x_3571_; 
lean_del_object(v___x_3504_);
lean_dec(v_r_3493_);
lean_dec(v_v_3491_);
lean_dec(v_k_3490_);
lean_dec(v_size_3489_);
lean_dec_ref_known(v_l_3303_, 5);
lean_del_object(v___x_3306_);
lean_dec(v_v_3302_);
lean_dec(v_k_3301_);
v___x_3570_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8);
v___x_3571_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3570_);
return v___x_3571_;
}
}
}
}
else
{
lean_object* v_size_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3582_; 
v_size_3578_ = lean_ctor_get(v_l_3303_, 0);
v___x_3579_ = lean_unsigned_to_nat(1u);
v___x_3580_ = lean_nat_add(v___x_3579_, v_size_3578_);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 4, v___x_3487_);
lean_ctor_set(v___x_3306_, 0, v___x_3580_);
v___x_3582_ = v___x_3306_;
goto v_reusejp_3581_;
}
else
{
lean_object* v_reuseFailAlloc_3583_; 
v_reuseFailAlloc_3583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3583_, 0, v___x_3580_);
lean_ctor_set(v_reuseFailAlloc_3583_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3583_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3583_, 3, v_l_3303_);
lean_ctor_set(v_reuseFailAlloc_3583_, 4, v___x_3487_);
v___x_3582_ = v_reuseFailAlloc_3583_;
goto v_reusejp_3581_;
}
v_reusejp_3581_:
{
return v___x_3582_;
}
}
}
else
{
if (lean_obj_tag(v___x_3487_) == 0)
{
lean_object* v_l_3584_; 
v_l_3584_ = lean_ctor_get(v___x_3487_, 3);
lean_inc(v_l_3584_);
if (lean_obj_tag(v_l_3584_) == 0)
{
lean_object* v_r_3585_; 
v_r_3585_ = lean_ctor_get(v___x_3487_, 4);
lean_inc(v_r_3585_);
if (lean_obj_tag(v_r_3585_) == 0)
{
lean_object* v_size_3586_; lean_object* v_k_3587_; lean_object* v_v_3588_; lean_object* v___x_3590_; uint8_t v_isShared_3591_; uint8_t v_isSharedCheck_3602_; 
v_size_3586_ = lean_ctor_get(v___x_3487_, 0);
v_k_3587_ = lean_ctor_get(v___x_3487_, 1);
v_v_3588_ = lean_ctor_get(v___x_3487_, 2);
v_isSharedCheck_3602_ = !lean_is_exclusive(v___x_3487_);
if (v_isSharedCheck_3602_ == 0)
{
lean_object* v_unused_3603_; lean_object* v_unused_3604_; 
v_unused_3603_ = lean_ctor_get(v___x_3487_, 4);
lean_dec(v_unused_3603_);
v_unused_3604_ = lean_ctor_get(v___x_3487_, 3);
lean_dec(v_unused_3604_);
v___x_3590_ = v___x_3487_;
v_isShared_3591_ = v_isSharedCheck_3602_;
goto v_resetjp_3589_;
}
else
{
lean_inc(v_v_3588_);
lean_inc(v_k_3587_);
lean_inc(v_size_3586_);
lean_dec(v___x_3487_);
v___x_3590_ = lean_box(0);
v_isShared_3591_ = v_isSharedCheck_3602_;
goto v_resetjp_3589_;
}
v_resetjp_3589_:
{
lean_object* v_size_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3597_; 
v_size_3592_ = lean_ctor_get(v_l_3584_, 0);
v___x_3593_ = lean_unsigned_to_nat(1u);
v___x_3594_ = lean_nat_add(v___x_3593_, v_size_3586_);
lean_dec(v_size_3586_);
v___x_3595_ = lean_nat_add(v___x_3593_, v_size_3592_);
if (v_isShared_3591_ == 0)
{
lean_ctor_set(v___x_3590_, 4, v_l_3584_);
lean_ctor_set(v___x_3590_, 3, v_l_3303_);
lean_ctor_set(v___x_3590_, 2, v_v_3302_);
lean_ctor_set(v___x_3590_, 1, v_k_3301_);
lean_ctor_set(v___x_3590_, 0, v___x_3595_);
v___x_3597_ = v___x_3590_;
goto v_reusejp_3596_;
}
else
{
lean_object* v_reuseFailAlloc_3601_; 
v_reuseFailAlloc_3601_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3601_, 0, v___x_3595_);
lean_ctor_set(v_reuseFailAlloc_3601_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3601_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3601_, 3, v_l_3303_);
lean_ctor_set(v_reuseFailAlloc_3601_, 4, v_l_3584_);
v___x_3597_ = v_reuseFailAlloc_3601_;
goto v_reusejp_3596_;
}
v_reusejp_3596_:
{
lean_object* v___x_3599_; 
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 4, v_r_3585_);
lean_ctor_set(v___x_3306_, 3, v___x_3597_);
lean_ctor_set(v___x_3306_, 2, v_v_3588_);
lean_ctor_set(v___x_3306_, 1, v_k_3587_);
lean_ctor_set(v___x_3306_, 0, v___x_3594_);
v___x_3599_ = v___x_3306_;
goto v_reusejp_3598_;
}
else
{
lean_object* v_reuseFailAlloc_3600_; 
v_reuseFailAlloc_3600_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3600_, 0, v___x_3594_);
lean_ctor_set(v_reuseFailAlloc_3600_, 1, v_k_3587_);
lean_ctor_set(v_reuseFailAlloc_3600_, 2, v_v_3588_);
lean_ctor_set(v_reuseFailAlloc_3600_, 3, v___x_3597_);
lean_ctor_set(v_reuseFailAlloc_3600_, 4, v_r_3585_);
v___x_3599_ = v_reuseFailAlloc_3600_;
goto v_reusejp_3598_;
}
v_reusejp_3598_:
{
return v___x_3599_;
}
}
}
}
else
{
lean_object* v_k_3605_; lean_object* v_v_3606_; lean_object* v___x_3608_; uint8_t v_isShared_3609_; uint8_t v_isSharedCheck_3630_; 
v_k_3605_ = lean_ctor_get(v___x_3487_, 1);
v_v_3606_ = lean_ctor_get(v___x_3487_, 2);
v_isSharedCheck_3630_ = !lean_is_exclusive(v___x_3487_);
if (v_isSharedCheck_3630_ == 0)
{
lean_object* v_unused_3631_; lean_object* v_unused_3632_; lean_object* v_unused_3633_; 
v_unused_3631_ = lean_ctor_get(v___x_3487_, 4);
lean_dec(v_unused_3631_);
v_unused_3632_ = lean_ctor_get(v___x_3487_, 3);
lean_dec(v_unused_3632_);
v_unused_3633_ = lean_ctor_get(v___x_3487_, 0);
lean_dec(v_unused_3633_);
v___x_3608_ = v___x_3487_;
v_isShared_3609_ = v_isSharedCheck_3630_;
goto v_resetjp_3607_;
}
else
{
lean_inc(v_v_3606_);
lean_inc(v_k_3605_);
lean_dec(v___x_3487_);
v___x_3608_ = lean_box(0);
v_isShared_3609_ = v_isSharedCheck_3630_;
goto v_resetjp_3607_;
}
v_resetjp_3607_:
{
lean_object* v_k_3610_; lean_object* v_v_3611_; lean_object* v___x_3613_; uint8_t v_isShared_3614_; uint8_t v_isSharedCheck_3626_; 
v_k_3610_ = lean_ctor_get(v_l_3584_, 1);
v_v_3611_ = lean_ctor_get(v_l_3584_, 2);
v_isSharedCheck_3626_ = !lean_is_exclusive(v_l_3584_);
if (v_isSharedCheck_3626_ == 0)
{
lean_object* v_unused_3627_; lean_object* v_unused_3628_; lean_object* v_unused_3629_; 
v_unused_3627_ = lean_ctor_get(v_l_3584_, 4);
lean_dec(v_unused_3627_);
v_unused_3628_ = lean_ctor_get(v_l_3584_, 3);
lean_dec(v_unused_3628_);
v_unused_3629_ = lean_ctor_get(v_l_3584_, 0);
lean_dec(v_unused_3629_);
v___x_3613_ = v_l_3584_;
v_isShared_3614_ = v_isSharedCheck_3626_;
goto v_resetjp_3612_;
}
else
{
lean_inc(v_v_3611_);
lean_inc(v_k_3610_);
lean_dec(v_l_3584_);
v___x_3613_ = lean_box(0);
v_isShared_3614_ = v_isSharedCheck_3626_;
goto v_resetjp_3612_;
}
v_resetjp_3612_:
{
lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3618_; 
v___x_3615_ = lean_unsigned_to_nat(3u);
v___x_3616_ = lean_unsigned_to_nat(1u);
if (v_isShared_3614_ == 0)
{
lean_ctor_set(v___x_3613_, 4, v_r_3585_);
lean_ctor_set(v___x_3613_, 3, v_r_3585_);
lean_ctor_set(v___x_3613_, 2, v_v_3302_);
lean_ctor_set(v___x_3613_, 1, v_k_3301_);
lean_ctor_set(v___x_3613_, 0, v___x_3616_);
v___x_3618_ = v___x_3613_;
goto v_reusejp_3617_;
}
else
{
lean_object* v_reuseFailAlloc_3625_; 
v_reuseFailAlloc_3625_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3625_, 0, v___x_3616_);
lean_ctor_set(v_reuseFailAlloc_3625_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3625_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3625_, 3, v_r_3585_);
lean_ctor_set(v_reuseFailAlloc_3625_, 4, v_r_3585_);
v___x_3618_ = v_reuseFailAlloc_3625_;
goto v_reusejp_3617_;
}
v_reusejp_3617_:
{
lean_object* v___x_3620_; 
if (v_isShared_3609_ == 0)
{
lean_ctor_set(v___x_3608_, 3, v_r_3585_);
lean_ctor_set(v___x_3608_, 0, v___x_3616_);
v___x_3620_ = v___x_3608_;
goto v_reusejp_3619_;
}
else
{
lean_object* v_reuseFailAlloc_3624_; 
v_reuseFailAlloc_3624_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3624_, 0, v___x_3616_);
lean_ctor_set(v_reuseFailAlloc_3624_, 1, v_k_3605_);
lean_ctor_set(v_reuseFailAlloc_3624_, 2, v_v_3606_);
lean_ctor_set(v_reuseFailAlloc_3624_, 3, v_r_3585_);
lean_ctor_set(v_reuseFailAlloc_3624_, 4, v_r_3585_);
v___x_3620_ = v_reuseFailAlloc_3624_;
goto v_reusejp_3619_;
}
v_reusejp_3619_:
{
lean_object* v___x_3622_; 
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 4, v___x_3620_);
lean_ctor_set(v___x_3306_, 3, v___x_3618_);
lean_ctor_set(v___x_3306_, 2, v_v_3611_);
lean_ctor_set(v___x_3306_, 1, v_k_3610_);
lean_ctor_set(v___x_3306_, 0, v___x_3615_);
v___x_3622_ = v___x_3306_;
goto v_reusejp_3621_;
}
else
{
lean_object* v_reuseFailAlloc_3623_; 
v_reuseFailAlloc_3623_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3623_, 0, v___x_3615_);
lean_ctor_set(v_reuseFailAlloc_3623_, 1, v_k_3610_);
lean_ctor_set(v_reuseFailAlloc_3623_, 2, v_v_3611_);
lean_ctor_set(v_reuseFailAlloc_3623_, 3, v___x_3618_);
lean_ctor_set(v_reuseFailAlloc_3623_, 4, v___x_3620_);
v___x_3622_ = v_reuseFailAlloc_3623_;
goto v_reusejp_3621_;
}
v_reusejp_3621_:
{
return v___x_3622_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_3634_; 
v_r_3634_ = lean_ctor_get(v___x_3487_, 4);
lean_inc(v_r_3634_);
if (lean_obj_tag(v_r_3634_) == 0)
{
lean_object* v_k_3635_; lean_object* v_v_3636_; lean_object* v___x_3638_; uint8_t v_isShared_3639_; uint8_t v_isSharedCheck_3648_; 
v_k_3635_ = lean_ctor_get(v___x_3487_, 1);
v_v_3636_ = lean_ctor_get(v___x_3487_, 2);
v_isSharedCheck_3648_ = !lean_is_exclusive(v___x_3487_);
if (v_isSharedCheck_3648_ == 0)
{
lean_object* v_unused_3649_; lean_object* v_unused_3650_; lean_object* v_unused_3651_; 
v_unused_3649_ = lean_ctor_get(v___x_3487_, 4);
lean_dec(v_unused_3649_);
v_unused_3650_ = lean_ctor_get(v___x_3487_, 3);
lean_dec(v_unused_3650_);
v_unused_3651_ = lean_ctor_get(v___x_3487_, 0);
lean_dec(v_unused_3651_);
v___x_3638_ = v___x_3487_;
v_isShared_3639_ = v_isSharedCheck_3648_;
goto v_resetjp_3637_;
}
else
{
lean_inc(v_v_3636_);
lean_inc(v_k_3635_);
lean_dec(v___x_3487_);
v___x_3638_ = lean_box(0);
v_isShared_3639_ = v_isSharedCheck_3648_;
goto v_resetjp_3637_;
}
v_resetjp_3637_:
{
lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3643_; 
v___x_3640_ = lean_unsigned_to_nat(3u);
v___x_3641_ = lean_unsigned_to_nat(1u);
if (v_isShared_3639_ == 0)
{
lean_ctor_set(v___x_3638_, 4, v_l_3584_);
lean_ctor_set(v___x_3638_, 2, v_v_3302_);
lean_ctor_set(v___x_3638_, 1, v_k_3301_);
lean_ctor_set(v___x_3638_, 0, v___x_3641_);
v___x_3643_ = v___x_3638_;
goto v_reusejp_3642_;
}
else
{
lean_object* v_reuseFailAlloc_3647_; 
v_reuseFailAlloc_3647_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3647_, 0, v___x_3641_);
lean_ctor_set(v_reuseFailAlloc_3647_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3647_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3647_, 3, v_l_3584_);
lean_ctor_set(v_reuseFailAlloc_3647_, 4, v_l_3584_);
v___x_3643_ = v_reuseFailAlloc_3647_;
goto v_reusejp_3642_;
}
v_reusejp_3642_:
{
lean_object* v___x_3645_; 
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 4, v_r_3634_);
lean_ctor_set(v___x_3306_, 3, v___x_3643_);
lean_ctor_set(v___x_3306_, 2, v_v_3636_);
lean_ctor_set(v___x_3306_, 1, v_k_3635_);
lean_ctor_set(v___x_3306_, 0, v___x_3640_);
v___x_3645_ = v___x_3306_;
goto v_reusejp_3644_;
}
else
{
lean_object* v_reuseFailAlloc_3646_; 
v_reuseFailAlloc_3646_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3646_, 0, v___x_3640_);
lean_ctor_set(v_reuseFailAlloc_3646_, 1, v_k_3635_);
lean_ctor_set(v_reuseFailAlloc_3646_, 2, v_v_3636_);
lean_ctor_set(v_reuseFailAlloc_3646_, 3, v___x_3643_);
lean_ctor_set(v_reuseFailAlloc_3646_, 4, v_r_3634_);
v___x_3645_ = v_reuseFailAlloc_3646_;
goto v_reusejp_3644_;
}
v_reusejp_3644_:
{
return v___x_3645_;
}
}
}
}
else
{
lean_object* v___x_3652_; lean_object* v___x_3654_; 
v___x_3652_ = lean_unsigned_to_nat(2u);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 4, v___x_3487_);
lean_ctor_set(v___x_3306_, 3, v_r_3634_);
lean_ctor_set(v___x_3306_, 0, v___x_3652_);
v___x_3654_ = v___x_3306_;
goto v_reusejp_3653_;
}
else
{
lean_object* v_reuseFailAlloc_3655_; 
v_reuseFailAlloc_3655_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3655_, 0, v___x_3652_);
lean_ctor_set(v_reuseFailAlloc_3655_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3655_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3655_, 3, v_r_3634_);
lean_ctor_set(v_reuseFailAlloc_3655_, 4, v___x_3487_);
v___x_3654_ = v_reuseFailAlloc_3655_;
goto v_reusejp_3653_;
}
v_reusejp_3653_:
{
return v___x_3654_;
}
}
}
}
else
{
lean_object* v___x_3656_; lean_object* v___x_3658_; 
v___x_3656_ = lean_unsigned_to_nat(1u);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 4, v___x_3487_);
lean_ctor_set(v___x_3306_, 3, v___x_3487_);
lean_ctor_set(v___x_3306_, 0, v___x_3656_);
v___x_3658_ = v___x_3306_;
goto v_reusejp_3657_;
}
else
{
lean_object* v_reuseFailAlloc_3659_; 
v_reuseFailAlloc_3659_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3659_, 0, v___x_3656_);
lean_ctor_set(v_reuseFailAlloc_3659_, 1, v_k_3301_);
lean_ctor_set(v_reuseFailAlloc_3659_, 2, v_v_3302_);
lean_ctor_set(v_reuseFailAlloc_3659_, 3, v___x_3487_);
lean_ctor_set(v_reuseFailAlloc_3659_, 4, v___x_3487_);
v___x_3658_ = v_reuseFailAlloc_3659_;
goto v_reusejp_3657_;
}
v_reusejp_3657_:
{
return v___x_3658_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_3661_; lean_object* v___x_3662_; 
v___x_3661_ = lean_unsigned_to_nat(1u);
v___x_3662_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3662_, 0, v___x_3661_);
lean_ctor_set(v___x_3662_, 1, v_k_3297_);
lean_ctor_set(v___x_3662_, 2, v_v_3298_);
lean_ctor_set(v___x_3662_, 3, v_t_3299_);
lean_ctor_set(v___x_3662_, 4, v_t_3299_);
return v___x_3662_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(lean_object* v_init_3663_, lean_object* v_x_3664_){
_start:
{
if (lean_obj_tag(v_x_3664_) == 0)
{
lean_object* v_k_3665_; lean_object* v_v_3666_; lean_object* v_l_3667_; lean_object* v_r_3668_; lean_object* v___x_3669_; uint8_t v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; 
v_k_3665_ = lean_ctor_get(v_x_3664_, 1);
lean_inc(v_k_3665_);
v_v_3666_ = lean_ctor_get(v_x_3664_, 2);
lean_inc(v_v_3666_);
v_l_3667_ = lean_ctor_get(v_x_3664_, 3);
lean_inc(v_l_3667_);
v_r_3668_ = lean_ctor_get(v_x_3664_, 4);
lean_inc(v_r_3668_);
lean_dec_ref_known(v_x_3664_, 5);
v___x_3669_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v_init_3663_, v_l_3667_);
v___x_3670_ = 1;
v___x_3671_ = l_Lean_Name_toString(v_k_3665_, v___x_3670_);
v___x_3672_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3672_, 0, v_v_3666_);
v___x_3673_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v___x_3671_, v___x_3672_, v___x_3669_);
v_init_3663_ = v___x_3673_;
v_x_3664_ = v_r_3668_;
goto _start;
}
else
{
return v_init_3663_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4(lean_object* v_m_3675_){
_start:
{
lean_object* v___x_3676_; lean_object* v___x_3677_; lean_object* v___x_3678_; 
v___x_3676_ = lean_box(1);
v___x_3677_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v___x_3676_, v_m_3675_);
v___x_3678_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_3678_, 0, v___x_3677_);
return v___x_3678_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0(lean_object* v_baseName_3681_, lean_object* v_ws_3682_, lean_object* v___x_3683_, lean_object* v_dep_3684_, lean_object* v___y_3685_, lean_object* v___y_3686_){
_start:
{
lean_object* v_name_3688_; lean_object* v_opts_3689_; uint8_t v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; uint8_t v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; uint8_t v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3706_; 
v_name_3688_ = lean_ctor_get(v_dep_3684_, 0);
v_opts_3689_ = lean_ctor_get(v_dep_3684_, 4);
v___x_3690_ = 0;
v___x_3691_ = l_Lean_Name_toString(v_baseName_3681_, v___x_3690_);
v___x_3692_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__0));
v___x_3693_ = lean_string_append(v___x_3691_, v___x_3692_);
v___x_3694_ = 1;
lean_inc(v_name_3688_);
v___x_3695_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3688_, v___x_3694_);
v___x_3696_ = lean_string_append(v___x_3693_, v___x_3695_);
lean_dec_ref(v___x_3695_);
v___x_3697_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__1));
v___x_3698_ = lean_string_append(v___x_3696_, v___x_3697_);
lean_inc(v_opts_3689_);
v___x_3699_ = l_Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4(v_opts_3689_);
v___x_3700_ = lean_unsigned_to_nat(80u);
v___x_3701_ = l_Lean_Json_pretty(v___x_3699_, v___x_3700_);
v___x_3702_ = lean_string_append(v___x_3698_, v___x_3701_);
lean_dec_ref(v___x_3701_);
v___x_3703_ = 0;
v___x_3704_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3704_, 0, v___x_3702_);
lean_ctor_set_uint8(v___x_3704_, sizeof(void*)*1, v___x_3703_);
lean_inc_ref(v___y_3686_);
v___x_3705_ = lean_apply_2(v___y_3686_, v___x_3704_, lean_box(0));
v___x_3706_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_3682_, v___x_3683_, v_dep_3684_, v___y_3685_, v___y_3686_);
return v___x_3706_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed(lean_object* v_baseName_3707_, lean_object* v_ws_3708_, lean_object* v___x_3709_, lean_object* v_dep_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_, lean_object* v___y_3713_){
_start:
{
lean_object* v_res_3714_; 
v_res_3714_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0(v_baseName_3707_, v_ws_3708_, v___x_3709_, v_dep_3710_, v___y_3711_, v___y_3712_);
lean_dec_ref(v___y_3712_);
return v_res_3714_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0(lean_object* v___x_3715_, lean_object* v_x_3716_){
_start:
{
lean_object* v_baseName_3717_; lean_object* v_name_3718_; uint8_t v___x_3719_; 
v_baseName_3717_ = lean_ctor_get(v_x_3716_, 1);
v_name_3718_ = lean_ctor_get(v___x_3715_, 0);
v___x_3719_ = lean_name_eq(v_baseName_3717_, v_name_3718_);
return v___x_3719_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed(lean_object* v___x_3720_, lean_object* v_x_3721_){
_start:
{
uint8_t v_res_3722_; lean_object* v_r_3723_; 
v_res_3722_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0(v___x_3720_, v_x_3721_);
lean_dec_ref(v_x_3721_);
lean_dec_ref(v___x_3720_);
v_r_3723_ = lean_box(v_res_3722_);
return v_r_3723_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(lean_object* v_pkg_3724_, lean_object* v_leanOpts_3725_, uint8_t v_reconfigure_3726_, lean_object* v_as_3727_, size_t v_i_3728_, size_t v_stop_3729_, lean_object* v_b_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_){
_start:
{
uint8_t v___x_3734_; 
v___x_3734_ = lean_usize_dec_eq(v_i_3728_, v_stop_3729_);
if (v___x_3734_ == 0)
{
lean_object* v_ws_3735_; lean_object* v_depIdxs_3736_; lean_object* v___x_3738_; uint8_t v_isShared_3739_; uint8_t v_isSharedCheck_3833_; 
v_ws_3735_ = lean_ctor_get(v_b_3730_, 0);
v_depIdxs_3736_ = lean_ctor_get(v_b_3730_, 1);
v_isSharedCheck_3833_ = !lean_is_exclusive(v_b_3730_);
if (v_isSharedCheck_3833_ == 0)
{
v___x_3738_ = v_b_3730_;
v_isShared_3739_ = v_isSharedCheck_3833_;
goto v_resetjp_3737_;
}
else
{
lean_inc(v_depIdxs_3736_);
lean_inc(v_ws_3735_);
lean_dec(v_b_3730_);
v___x_3738_ = lean_box(0);
v_isShared_3739_ = v_isSharedCheck_3833_;
goto v_resetjp_3737_;
}
v_resetjp_3737_:
{
lean_object* v_packages_3740_; size_t v___x_3741_; size_t v___x_3742_; lean_object* v___x_3743_; lean_object* v___f_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; 
v_packages_3740_ = lean_ctor_get(v_ws_3735_, 4);
v___x_3741_ = ((size_t)1ULL);
v___x_3742_ = lean_usize_sub(v_i_3728_, v___x_3741_);
v___x_3743_ = lean_array_uget_borrowed(v_as_3727_, v___x_3742_);
lean_inc(v___x_3743_);
v___f_3744_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3744_, 0, v___x_3743_);
v___x_3745_ = lean_unsigned_to_nat(0u);
v___x_3746_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_3744_, v_packages_3740_, v___x_3745_);
if (lean_obj_tag(v___x_3746_) == 1)
{
lean_object* v_val_3747_; lean_object* v___x_3748_; lean_object* v___x_3750_; 
v_val_3747_ = lean_ctor_get(v___x_3746_, 0);
lean_inc(v_val_3747_);
lean_dec_ref_known(v___x_3746_, 1);
v___x_3748_ = lean_array_push(v_depIdxs_3736_, v_val_3747_);
if (v_isShared_3739_ == 0)
{
lean_ctor_set(v___x_3738_, 1, v___x_3748_);
v___x_3750_ = v___x_3738_;
goto v_reusejp_3749_;
}
else
{
lean_object* v_reuseFailAlloc_3752_; 
v_reuseFailAlloc_3752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3752_, 0, v_ws_3735_);
lean_ctor_set(v_reuseFailAlloc_3752_, 1, v___x_3748_);
v___x_3750_ = v_reuseFailAlloc_3752_;
goto v_reusejp_3749_;
}
v_reusejp_3749_:
{
v_i_3728_ = v___x_3742_;
v_b_3730_ = v___x_3750_;
goto _start;
}
}
else
{
lean_object* v_baseName_3753_; lean_object* v_name_3754_; lean_object* v_opts_3755_; uint8_t v___x_3756_; 
lean_dec(v___x_3746_);
v_baseName_3753_ = lean_ctor_get(v_pkg_3724_, 1);
v_name_3754_ = lean_ctor_get(v___x_3743_, 0);
v_opts_3755_ = lean_ctor_get(v___x_3743_, 4);
v___x_3756_ = lean_name_eq(v_baseName_3753_, v_name_3754_);
if (v___x_3756_ == 0)
{
lean_object* v___x_3757_; 
lean_inc_ref(v___y_3732_);
lean_inc_ref(v_ws_3735_);
lean_inc(v___x_3743_);
lean_inc_ref(v_pkg_3724_);
v___x_3757_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(v_pkg_3724_, v___x_3743_, v_ws_3735_, v___y_3731_, v___y_3732_);
if (lean_obj_tag(v___x_3757_) == 0)
{
lean_object* v_a_3758_; lean_object* v___x_3760_; uint8_t v_isShared_3761_; uint8_t v_isSharedCheck_3816_; 
v_a_3758_ = lean_ctor_get(v___x_3757_, 0);
v_isSharedCheck_3816_ = !lean_is_exclusive(v___x_3757_);
if (v_isSharedCheck_3816_ == 0)
{
v___x_3760_ = v___x_3757_;
v_isShared_3761_ = v_isSharedCheck_3816_;
goto v_resetjp_3759_;
}
else
{
lean_inc(v_a_3758_);
lean_dec(v___x_3757_);
v___x_3760_ = lean_box(0);
v_isShared_3761_ = v_isSharedCheck_3816_;
goto v_resetjp_3759_;
}
v_resetjp_3759_:
{
lean_object* v_fst_3762_; lean_object* v_snd_3763_; lean_object* v___x_3764_; lean_object* v_wsIdx_3765_; lean_object* v___x_3766_; 
v_fst_3762_ = lean_ctor_get(v_a_3758_, 0);
lean_inc(v_fst_3762_);
v_snd_3763_ = lean_ctor_get(v_a_3758_, 1);
lean_inc(v_snd_3763_);
lean_dec(v_a_3758_);
v___x_3764_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_3765_ = lean_array_get_size(v_packages_3740_);
lean_inc_ref(v_leanOpts_3725_);
lean_inc(v_opts_3755_);
v___x_3766_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_3735_, v_fst_3762_, v_opts_3755_, v_leanOpts_3725_, v_reconfigure_3726_, v___x_3764_);
if (lean_obj_tag(v___x_3766_) == 0)
{
lean_object* v_a_3767_; lean_object* v_a_3768_; lean_object* v___x_3769_; lean_object* v___x_3771_; 
lean_del_object(v___x_3760_);
v_a_3767_ = lean_ctor_get(v___x_3766_, 0);
lean_inc(v_a_3767_);
v_a_3768_ = lean_ctor_get(v___x_3766_, 1);
lean_inc(v_a_3768_);
lean_dec_ref_known(v___x_3766_, 2);
v___x_3769_ = lean_array_push(v_depIdxs_3736_, v_wsIdx_3765_);
if (v_isShared_3739_ == 0)
{
lean_ctor_set(v___x_3738_, 1, v___x_3769_);
lean_ctor_set(v___x_3738_, 0, v_a_3767_);
v___x_3771_ = v___x_3738_;
goto v_reusejp_3770_;
}
else
{
lean_object* v_reuseFailAlloc_3788_; 
v_reuseFailAlloc_3788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3788_, 0, v_a_3767_);
lean_ctor_set(v_reuseFailAlloc_3788_, 1, v___x_3769_);
v___x_3771_ = v_reuseFailAlloc_3788_;
goto v_reusejp_3770_;
}
v_reusejp_3770_:
{
lean_object* v___x_3772_; uint8_t v___x_3773_; 
v___x_3772_ = lean_array_get_size(v_a_3768_);
v___x_3773_ = lean_nat_dec_lt(v___x_3745_, v___x_3772_);
if (v___x_3773_ == 0)
{
lean_dec(v_a_3768_);
v_i_3728_ = v___x_3742_;
v_b_3730_ = v___x_3771_;
v___y_3731_ = v_snd_3763_;
goto _start;
}
else
{
lean_object* v___x_3775_; size_t v___x_3776_; size_t v___x_3777_; lean_object* v___x_3778_; 
v___x_3775_ = lean_box(0);
v___x_3776_ = ((size_t)0ULL);
v___x_3777_ = lean_usize_of_nat(v___x_3772_);
v___x_3778_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3768_, v___x_3776_, v___x_3777_, v___x_3775_, v___y_3732_);
lean_dec(v_a_3768_);
if (lean_obj_tag(v___x_3778_) == 0)
{
lean_dec_ref_known(v___x_3778_, 1);
v_i_3728_ = v___x_3742_;
v_b_3730_ = v___x_3771_;
v___y_3731_ = v_snd_3763_;
goto _start;
}
else
{
lean_object* v_a_3780_; lean_object* v___x_3782_; uint8_t v_isShared_3783_; uint8_t v_isSharedCheck_3787_; 
lean_dec_ref(v___x_3771_);
lean_dec(v_snd_3763_);
lean_dec_ref(v_leanOpts_3725_);
lean_dec_ref(v_pkg_3724_);
v_a_3780_ = lean_ctor_get(v___x_3778_, 0);
v_isSharedCheck_3787_ = !lean_is_exclusive(v___x_3778_);
if (v_isSharedCheck_3787_ == 0)
{
v___x_3782_ = v___x_3778_;
v_isShared_3783_ = v_isSharedCheck_3787_;
goto v_resetjp_3781_;
}
else
{
lean_inc(v_a_3780_);
lean_dec(v___x_3778_);
v___x_3782_ = lean_box(0);
v_isShared_3783_ = v_isSharedCheck_3787_;
goto v_resetjp_3781_;
}
v_resetjp_3781_:
{
lean_object* v___x_3785_; 
if (v_isShared_3783_ == 0)
{
v___x_3785_ = v___x_3782_;
goto v_reusejp_3784_;
}
else
{
lean_object* v_reuseFailAlloc_3786_; 
v_reuseFailAlloc_3786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3786_, 0, v_a_3780_);
v___x_3785_ = v_reuseFailAlloc_3786_;
goto v_reusejp_3784_;
}
v_reusejp_3784_:
{
return v___x_3785_;
}
}
}
}
}
}
else
{
lean_object* v_a_3789_; lean_object* v___x_3790_; uint8_t v___x_3791_; 
lean_dec(v_snd_3763_);
lean_del_object(v___x_3738_);
lean_dec_ref(v_depIdxs_3736_);
lean_dec_ref(v_leanOpts_3725_);
lean_dec_ref(v_pkg_3724_);
v_a_3789_ = lean_ctor_get(v___x_3766_, 1);
lean_inc(v_a_3789_);
lean_dec_ref_known(v___x_3766_, 2);
v___x_3790_ = lean_array_get_size(v_a_3789_);
v___x_3791_ = lean_nat_dec_lt(v___x_3745_, v___x_3790_);
if (v___x_3791_ == 0)
{
lean_object* v___x_3792_; lean_object* v___x_3794_; 
lean_dec(v_a_3789_);
v___x_3792_ = lean_box(0);
if (v_isShared_3761_ == 0)
{
lean_ctor_set_tag(v___x_3760_, 1);
lean_ctor_set(v___x_3760_, 0, v___x_3792_);
v___x_3794_ = v___x_3760_;
goto v_reusejp_3793_;
}
else
{
lean_object* v_reuseFailAlloc_3795_; 
v_reuseFailAlloc_3795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3795_, 0, v___x_3792_);
v___x_3794_ = v_reuseFailAlloc_3795_;
goto v_reusejp_3793_;
}
v_reusejp_3793_:
{
return v___x_3794_;
}
}
else
{
lean_object* v___x_3796_; size_t v___x_3797_; size_t v___x_3798_; lean_object* v___x_3799_; 
lean_del_object(v___x_3760_);
v___x_3796_ = lean_box(0);
v___x_3797_ = ((size_t)0ULL);
v___x_3798_ = lean_usize_of_nat(v___x_3790_);
v___x_3799_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3789_, v___x_3797_, v___x_3798_, v___x_3796_, v___y_3732_);
lean_dec(v_a_3789_);
if (lean_obj_tag(v___x_3799_) == 0)
{
lean_object* v___x_3801_; uint8_t v_isShared_3802_; uint8_t v_isSharedCheck_3806_; 
v_isSharedCheck_3806_ = !lean_is_exclusive(v___x_3799_);
if (v_isSharedCheck_3806_ == 0)
{
lean_object* v_unused_3807_; 
v_unused_3807_ = lean_ctor_get(v___x_3799_, 0);
lean_dec(v_unused_3807_);
v___x_3801_ = v___x_3799_;
v_isShared_3802_ = v_isSharedCheck_3806_;
goto v_resetjp_3800_;
}
else
{
lean_dec(v___x_3799_);
v___x_3801_ = lean_box(0);
v_isShared_3802_ = v_isSharedCheck_3806_;
goto v_resetjp_3800_;
}
v_resetjp_3800_:
{
lean_object* v___x_3804_; 
if (v_isShared_3802_ == 0)
{
lean_ctor_set_tag(v___x_3801_, 1);
lean_ctor_set(v___x_3801_, 0, v___x_3796_);
v___x_3804_ = v___x_3801_;
goto v_reusejp_3803_;
}
else
{
lean_object* v_reuseFailAlloc_3805_; 
v_reuseFailAlloc_3805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3805_, 0, v___x_3796_);
v___x_3804_ = v_reuseFailAlloc_3805_;
goto v_reusejp_3803_;
}
v_reusejp_3803_:
{
return v___x_3804_;
}
}
}
else
{
lean_object* v_a_3808_; lean_object* v___x_3810_; uint8_t v_isShared_3811_; uint8_t v_isSharedCheck_3815_; 
v_a_3808_ = lean_ctor_get(v___x_3799_, 0);
v_isSharedCheck_3815_ = !lean_is_exclusive(v___x_3799_);
if (v_isSharedCheck_3815_ == 0)
{
v___x_3810_ = v___x_3799_;
v_isShared_3811_ = v_isSharedCheck_3815_;
goto v_resetjp_3809_;
}
else
{
lean_inc(v_a_3808_);
lean_dec(v___x_3799_);
v___x_3810_ = lean_box(0);
v_isShared_3811_ = v_isSharedCheck_3815_;
goto v_resetjp_3809_;
}
v_resetjp_3809_:
{
lean_object* v___x_3813_; 
if (v_isShared_3811_ == 0)
{
v___x_3813_ = v___x_3810_;
goto v_reusejp_3812_;
}
else
{
lean_object* v_reuseFailAlloc_3814_; 
v_reuseFailAlloc_3814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3814_, 0, v_a_3808_);
v___x_3813_ = v_reuseFailAlloc_3814_;
goto v_reusejp_3812_;
}
v_reusejp_3812_:
{
return v___x_3813_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3817_; lean_object* v___x_3819_; uint8_t v_isShared_3820_; uint8_t v_isSharedCheck_3824_; 
lean_del_object(v___x_3738_);
lean_dec_ref(v_depIdxs_3736_);
lean_dec_ref(v_ws_3735_);
lean_dec_ref(v_leanOpts_3725_);
lean_dec_ref(v_pkg_3724_);
v_a_3817_ = lean_ctor_get(v___x_3757_, 0);
v_isSharedCheck_3824_ = !lean_is_exclusive(v___x_3757_);
if (v_isSharedCheck_3824_ == 0)
{
v___x_3819_ = v___x_3757_;
v_isShared_3820_ = v_isSharedCheck_3824_;
goto v_resetjp_3818_;
}
else
{
lean_inc(v_a_3817_);
lean_dec(v___x_3757_);
v___x_3819_ = lean_box(0);
v_isShared_3820_ = v_isSharedCheck_3824_;
goto v_resetjp_3818_;
}
v_resetjp_3818_:
{
lean_object* v___x_3822_; 
if (v_isShared_3820_ == 0)
{
v___x_3822_ = v___x_3819_;
goto v_reusejp_3821_;
}
else
{
lean_object* v_reuseFailAlloc_3823_; 
v_reuseFailAlloc_3823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3823_, 0, v_a_3817_);
v___x_3822_ = v_reuseFailAlloc_3823_;
goto v_reusejp_3821_;
}
v_reusejp_3821_:
{
return v___x_3822_;
}
}
}
}
else
{
lean_object* v___x_3825_; lean_object* v___x_3826_; lean_object* v___x_3827_; uint8_t v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; 
lean_inc(v_baseName_3753_);
lean_del_object(v___x_3738_);
lean_dec_ref(v_depIdxs_3736_);
lean_dec_ref(v_ws_3735_);
lean_dec(v___y_3731_);
lean_dec_ref(v_leanOpts_3725_);
lean_dec_ref(v_pkg_3724_);
v___x_3825_ = l_Lean_Name_toString(v_baseName_3753_, v___x_3734_);
v___x_3826_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_3827_ = lean_string_append(v___x_3825_, v___x_3826_);
v___x_3828_ = 3;
v___x_3829_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3829_, 0, v___x_3827_);
lean_ctor_set_uint8(v___x_3829_, sizeof(void*)*1, v___x_3828_);
lean_inc_ref(v___y_3732_);
v___x_3830_ = lean_apply_2(v___y_3732_, v___x_3829_, lean_box(0));
v___x_3831_ = lean_box(0);
v___x_3832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3832_, 0, v___x_3831_);
return v___x_3832_;
}
}
}
}
else
{
lean_object* v___x_3834_; lean_object* v___x_3835_; 
lean_dec_ref(v_leanOpts_3725_);
lean_dec_ref(v_pkg_3724_);
v___x_3834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3834_, 0, v_b_3730_);
lean_ctor_set(v___x_3834_, 1, v___y_3731_);
v___x_3835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3835_, 0, v___x_3834_);
return v___x_3835_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___boxed(lean_object* v_pkg_3836_, lean_object* v_leanOpts_3837_, lean_object* v_reconfigure_3838_, lean_object* v_as_3839_, lean_object* v_i_3840_, lean_object* v_stop_3841_, lean_object* v_b_3842_, lean_object* v___y_3843_, lean_object* v___y_3844_, lean_object* v___y_3845_){
_start:
{
uint8_t v_reconfigure_boxed_3846_; size_t v_i_boxed_3847_; size_t v_stop_boxed_3848_; lean_object* v_res_3849_; 
v_reconfigure_boxed_3846_ = lean_unbox(v_reconfigure_3838_);
v_i_boxed_3847_ = lean_unbox_usize(v_i_3840_);
lean_dec(v_i_3840_);
v_stop_boxed_3848_ = lean_unbox_usize(v_stop_3841_);
lean_dec(v_stop_3841_);
v_res_3849_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3836_, v_leanOpts_3837_, v_reconfigure_boxed_3846_, v_as_3839_, v_i_boxed_3847_, v_stop_boxed_3848_, v_b_3842_, v___y_3843_, v___y_3844_);
lean_dec_ref(v___y_3844_);
lean_dec_ref(v_as_3839_);
return v_res_3849_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(lean_object* v_leanOpts_3850_, uint8_t v_reconfigure_3851_, lean_object* v_ws_3852_, lean_object* v_i_3853_, lean_object* v_next_3854_, lean_object* v___y_3855_, lean_object* v___y_3856_){
_start:
{
lean_object* v_packages_3858_; lean_object* v_pkg_3859_; lean_object* v_ws_3861_; lean_object* v_depIdxs_3862_; lean_object* v___y_3863_; lean_object* v___y_3864_; lean_object* v_____x_3875_; lean_object* v___y_3876_; lean_object* v___y_3877_; lean_object* v_depConfigs_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v_s_3883_; lean_object* v___x_3884_; uint8_t v___x_3885_; 
v_packages_3858_ = lean_ctor_get(v_ws_3852_, 4);
v_pkg_3859_ = lean_array_fget(v_packages_3858_, v_i_3853_);
lean_dec(v_i_3853_);
v_depConfigs_3880_ = lean_ctor_get(v_pkg_3859_, 12);
v___x_3881_ = lean_array_get_size(v_depConfigs_3880_);
v___x_3882_ = lean_mk_empty_array_with_capacity(v___x_3881_);
lean_inc_ref(v___x_3882_);
lean_inc_ref(v_ws_3852_);
v_s_3883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_3883_, 0, v_ws_3852_);
lean_ctor_set(v_s_3883_, 1, v___x_3882_);
v___x_3884_ = lean_unsigned_to_nat(0u);
v___x_3885_ = lean_nat_dec_le(v___x_3881_, v___x_3881_);
if (v___x_3885_ == 0)
{
uint8_t v___x_3886_; 
v___x_3886_ = lean_nat_dec_lt(v___x_3884_, v___x_3881_);
if (v___x_3886_ == 0)
{
lean_object* v_ws_3887_; lean_object* v_packages_3888_; lean_object* v___x_3889_; uint8_t v___x_3890_; 
lean_dec_ref_known(v_s_3883_, 2);
v_ws_3887_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_3852_, v_pkg_3859_, v___x_3882_);
v_packages_3888_ = lean_ctor_get(v_ws_3887_, 4);
v___x_3889_ = lean_array_get_size(v_packages_3888_);
v___x_3890_ = lean_nat_dec_lt(v_next_3854_, v___x_3889_);
if (v___x_3890_ == 0)
{
lean_object* v___x_3891_; lean_object* v___x_3892_; 
lean_dec(v_next_3854_);
lean_dec_ref(v_leanOpts_3850_);
v___x_3891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3891_, 0, v_ws_3887_);
lean_ctor_set(v___x_3891_, 1, v___y_3855_);
v___x_3892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3892_, 0, v___x_3891_);
return v___x_3892_;
}
else
{
lean_object* v___x_3893_; lean_object* v___x_3894_; 
v___x_3893_ = lean_unsigned_to_nat(1u);
v___x_3894_ = lean_nat_add(v_next_3854_, v___x_3893_);
v_ws_3852_ = v_ws_3887_;
v_i_3853_ = v_next_3854_;
v_next_3854_ = v___x_3894_;
goto _start;
}
}
else
{
size_t v___x_3896_; size_t v___x_3897_; lean_object* v___x_3898_; 
lean_dec_ref(v___x_3882_);
lean_dec_ref(v_ws_3852_);
v___x_3896_ = lean_usize_of_nat(v___x_3881_);
v___x_3897_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_3850_);
lean_inc(v_pkg_3859_);
v___x_3898_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3859_, v_leanOpts_3850_, v_reconfigure_3851_, v_depConfigs_3880_, v___x_3896_, v___x_3897_, v_s_3883_, v___y_3855_, v___y_3856_);
if (lean_obj_tag(v___x_3898_) == 0)
{
lean_object* v_a_3899_; lean_object* v_fst_3900_; lean_object* v_snd_3901_; 
v_a_3899_ = lean_ctor_get(v___x_3898_, 0);
lean_inc(v_a_3899_);
lean_dec_ref_known(v___x_3898_, 1);
v_fst_3900_ = lean_ctor_get(v_a_3899_, 0);
lean_inc(v_fst_3900_);
v_snd_3901_ = lean_ctor_get(v_a_3899_, 1);
lean_inc(v_snd_3901_);
lean_dec(v_a_3899_);
v_____x_3875_ = v_fst_3900_;
v___y_3876_ = v_snd_3901_;
v___y_3877_ = v___y_3856_;
goto v___jp_3874_;
}
else
{
lean_object* v_a_3902_; lean_object* v___x_3904_; uint8_t v_isShared_3905_; uint8_t v_isSharedCheck_3909_; 
lean_dec(v_pkg_3859_);
lean_dec(v_next_3854_);
lean_dec_ref(v_leanOpts_3850_);
v_a_3902_ = lean_ctor_get(v___x_3898_, 0);
v_isSharedCheck_3909_ = !lean_is_exclusive(v___x_3898_);
if (v_isSharedCheck_3909_ == 0)
{
v___x_3904_ = v___x_3898_;
v_isShared_3905_ = v_isSharedCheck_3909_;
goto v_resetjp_3903_;
}
else
{
lean_inc(v_a_3902_);
lean_dec(v___x_3898_);
v___x_3904_ = lean_box(0);
v_isShared_3905_ = v_isSharedCheck_3909_;
goto v_resetjp_3903_;
}
v_resetjp_3903_:
{
lean_object* v___x_3907_; 
if (v_isShared_3905_ == 0)
{
v___x_3907_ = v___x_3904_;
goto v_reusejp_3906_;
}
else
{
lean_object* v_reuseFailAlloc_3908_; 
v_reuseFailAlloc_3908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3908_, 0, v_a_3902_);
v___x_3907_ = v_reuseFailAlloc_3908_;
goto v_reusejp_3906_;
}
v_reusejp_3906_:
{
return v___x_3907_;
}
}
}
}
}
else
{
uint8_t v___x_3910_; 
v___x_3910_ = lean_nat_dec_lt(v___x_3884_, v___x_3881_);
if (v___x_3910_ == 0)
{
lean_dec_ref_known(v_s_3883_, 2);
v_ws_3861_ = v_ws_3852_;
v_depIdxs_3862_ = v___x_3882_;
v___y_3863_ = v___y_3855_;
v___y_3864_ = v___y_3856_;
goto v___jp_3860_;
}
else
{
size_t v___x_3911_; size_t v___x_3912_; lean_object* v___x_3913_; 
lean_dec_ref(v___x_3882_);
lean_dec_ref(v_ws_3852_);
v___x_3911_ = lean_usize_of_nat(v___x_3881_);
v___x_3912_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_3850_);
lean_inc(v_pkg_3859_);
v___x_3913_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3859_, v_leanOpts_3850_, v_reconfigure_3851_, v_depConfigs_3880_, v___x_3911_, v___x_3912_, v_s_3883_, v___y_3855_, v___y_3856_);
if (lean_obj_tag(v___x_3913_) == 0)
{
lean_object* v_a_3914_; lean_object* v_fst_3915_; lean_object* v_snd_3916_; 
v_a_3914_ = lean_ctor_get(v___x_3913_, 0);
lean_inc(v_a_3914_);
lean_dec_ref_known(v___x_3913_, 1);
v_fst_3915_ = lean_ctor_get(v_a_3914_, 0);
lean_inc(v_fst_3915_);
v_snd_3916_ = lean_ctor_get(v_a_3914_, 1);
lean_inc(v_snd_3916_);
lean_dec(v_a_3914_);
v_____x_3875_ = v_fst_3915_;
v___y_3876_ = v_snd_3916_;
v___y_3877_ = v___y_3856_;
goto v___jp_3874_;
}
else
{
lean_object* v_a_3917_; lean_object* v___x_3919_; uint8_t v_isShared_3920_; uint8_t v_isSharedCheck_3924_; 
lean_dec(v_pkg_3859_);
lean_dec(v_next_3854_);
lean_dec_ref(v_leanOpts_3850_);
v_a_3917_ = lean_ctor_get(v___x_3913_, 0);
v_isSharedCheck_3924_ = !lean_is_exclusive(v___x_3913_);
if (v_isSharedCheck_3924_ == 0)
{
v___x_3919_ = v___x_3913_;
v_isShared_3920_ = v_isSharedCheck_3924_;
goto v_resetjp_3918_;
}
else
{
lean_inc(v_a_3917_);
lean_dec(v___x_3913_);
v___x_3919_ = lean_box(0);
v_isShared_3920_ = v_isSharedCheck_3924_;
goto v_resetjp_3918_;
}
v_resetjp_3918_:
{
lean_object* v___x_3922_; 
if (v_isShared_3920_ == 0)
{
v___x_3922_ = v___x_3919_;
goto v_reusejp_3921_;
}
else
{
lean_object* v_reuseFailAlloc_3923_; 
v_reuseFailAlloc_3923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3923_, 0, v_a_3917_);
v___x_3922_ = v_reuseFailAlloc_3923_;
goto v_reusejp_3921_;
}
v_reusejp_3921_:
{
return v___x_3922_;
}
}
}
}
}
v___jp_3860_:
{
lean_object* v_ws_3865_; lean_object* v_packages_3866_; lean_object* v___x_3867_; uint8_t v___x_3868_; 
v_ws_3865_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_3861_, v_pkg_3859_, v_depIdxs_3862_);
v_packages_3866_ = lean_ctor_get(v_ws_3865_, 4);
v___x_3867_ = lean_array_get_size(v_packages_3866_);
v___x_3868_ = lean_nat_dec_lt(v_next_3854_, v___x_3867_);
if (v___x_3868_ == 0)
{
lean_object* v___x_3869_; lean_object* v___x_3870_; 
lean_dec(v_next_3854_);
lean_dec_ref(v_leanOpts_3850_);
v___x_3869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3869_, 0, v_ws_3865_);
lean_ctor_set(v___x_3869_, 1, v___y_3863_);
v___x_3870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3870_, 0, v___x_3869_);
return v___x_3870_;
}
else
{
lean_object* v___x_3871_; lean_object* v___x_3872_; 
v___x_3871_ = lean_unsigned_to_nat(1u);
v___x_3872_ = lean_nat_add(v_next_3854_, v___x_3871_);
v_ws_3852_ = v_ws_3865_;
v_i_3853_ = v_next_3854_;
v_next_3854_ = v___x_3872_;
v___y_3855_ = v___y_3863_;
v___y_3856_ = v___y_3864_;
goto _start;
}
}
v___jp_3874_:
{
lean_object* v_ws_3878_; lean_object* v_depIdxs_3879_; 
v_ws_3878_ = lean_ctor_get(v_____x_3875_, 0);
lean_inc_ref(v_ws_3878_);
v_depIdxs_3879_ = lean_ctor_get(v_____x_3875_, 1);
lean_inc_ref(v_depIdxs_3879_);
lean_dec_ref(v_____x_3875_);
v_ws_3861_ = v_ws_3878_;
v_depIdxs_3862_ = v_depIdxs_3879_;
v___y_3863_ = v___y_3876_;
v___y_3864_ = v___y_3877_;
goto v___jp_3860_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg___boxed(lean_object* v_leanOpts_3925_, lean_object* v_reconfigure_3926_, lean_object* v_ws_3927_, lean_object* v_i_3928_, lean_object* v_next_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_, lean_object* v___y_3932_){
_start:
{
uint8_t v_reconfigure_boxed_3933_; lean_object* v_res_3934_; 
v_reconfigure_boxed_3933_ = lean_unbox(v_reconfigure_3926_);
v_res_3934_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_3925_, v_reconfigure_boxed_3933_, v_ws_3927_, v_i_3928_, v_next_3929_, v___y_3930_, v___y_3931_);
lean_dec_ref(v___y_3931_);
return v_res_3934_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(lean_object* v_n_3935_, lean_object* v_f_3936_, lean_object* v_xs_3937_, lean_object* v_k_3938_, lean_object* v_acc_3939_, lean_object* v___y_3940_, lean_object* v___y_3941_){
_start:
{
uint8_t v___x_3943_; 
v___x_3943_ = lean_nat_dec_lt(v_k_3938_, v_n_3935_);
if (v___x_3943_ == 0)
{
lean_object* v___x_3944_; lean_object* v___x_3945_; 
lean_dec(v_k_3938_);
lean_dec_ref(v_f_3936_);
v___x_3944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3944_, 0, v_acc_3939_);
lean_ctor_set(v___x_3944_, 1, v___y_3940_);
v___x_3945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3945_, 0, v___x_3944_);
return v___x_3945_;
}
else
{
lean_object* v___x_3946_; lean_object* v___x_3947_; 
v___x_3946_ = lean_array_fget_borrowed(v_xs_3937_, v_k_3938_);
lean_inc_ref(v_f_3936_);
lean_inc_ref(v___y_3941_);
lean_inc(v___x_3946_);
v___x_3947_ = lean_apply_4(v_f_3936_, v___x_3946_, v___y_3940_, v___y_3941_, lean_box(0));
if (lean_obj_tag(v___x_3947_) == 0)
{
lean_object* v_a_3948_; lean_object* v_fst_3949_; lean_object* v_snd_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; 
v_a_3948_ = lean_ctor_get(v___x_3947_, 0);
lean_inc(v_a_3948_);
lean_dec_ref_known(v___x_3947_, 1);
v_fst_3949_ = lean_ctor_get(v_a_3948_, 0);
lean_inc(v_fst_3949_);
v_snd_3950_ = lean_ctor_get(v_a_3948_, 1);
lean_inc(v_snd_3950_);
lean_dec(v_a_3948_);
v___x_3951_ = lean_unsigned_to_nat(1u);
v___x_3952_ = lean_nat_add(v_k_3938_, v___x_3951_);
lean_dec(v_k_3938_);
v___x_3953_ = lean_array_push(v_acc_3939_, v_fst_3949_);
v_k_3938_ = v___x_3952_;
v_acc_3939_ = v___x_3953_;
v___y_3940_ = v_snd_3950_;
goto _start;
}
else
{
lean_object* v_a_3955_; lean_object* v___x_3957_; uint8_t v_isShared_3958_; uint8_t v_isSharedCheck_3962_; 
lean_dec_ref(v_acc_3939_);
lean_dec(v_k_3938_);
lean_dec_ref(v_f_3936_);
v_a_3955_ = lean_ctor_get(v___x_3947_, 0);
v_isSharedCheck_3962_ = !lean_is_exclusive(v___x_3947_);
if (v_isSharedCheck_3962_ == 0)
{
v___x_3957_ = v___x_3947_;
v_isShared_3958_ = v_isSharedCheck_3962_;
goto v_resetjp_3956_;
}
else
{
lean_inc(v_a_3955_);
lean_dec(v___x_3947_);
v___x_3957_ = lean_box(0);
v_isShared_3958_ = v_isSharedCheck_3962_;
goto v_resetjp_3956_;
}
v_resetjp_3956_:
{
lean_object* v___x_3960_; 
if (v_isShared_3958_ == 0)
{
v___x_3960_ = v___x_3957_;
goto v_reusejp_3959_;
}
else
{
lean_object* v_reuseFailAlloc_3961_; 
v_reuseFailAlloc_3961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3961_, 0, v_a_3955_);
v___x_3960_ = v_reuseFailAlloc_3961_;
goto v_reusejp_3959_;
}
v_reusejp_3959_:
{
return v___x_3960_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg___boxed(lean_object* v_n_3963_, lean_object* v_f_3964_, lean_object* v_xs_3965_, lean_object* v_k_3966_, lean_object* v_acc_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_){
_start:
{
lean_object* v_res_3971_; 
v_res_3971_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v_n_3963_, v_f_3964_, v_xs_3965_, v_k_3966_, v_acc_3967_, v___y_3968_, v___y_3969_);
lean_dec_ref(v___y_3969_);
lean_dec_ref(v_xs_3965_);
lean_dec(v_n_3963_);
return v_res_3971_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(lean_object* v_upperBound_3972_, lean_object* v_fst_3973_, lean_object* v___x_3974_, lean_object* v_leanOpts_3975_, lean_object* v_a_3976_, lean_object* v_b_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_){
_start:
{
lean_object* v_fst_3982_; lean_object* v_snd_3983_; uint8_t v___x_3987_; 
v___x_3987_ = lean_nat_dec_lt(v_a_3976_, v_upperBound_3972_);
if (v___x_3987_ == 0)
{
lean_object* v___x_3988_; lean_object* v___x_3989_; 
lean_dec(v_a_3976_);
lean_dec_ref(v_leanOpts_3975_);
v___x_3988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3988_, 0, v_b_3977_);
lean_ctor_set(v___x_3988_, 1, v___y_3978_);
v___x_3989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3989_, 0, v___x_3988_);
return v___x_3989_;
}
else
{
lean_object* v___x_3990_; lean_object* v___x_3991_; 
v___x_3990_ = lean_array_fget_borrowed(v_fst_3973_, v_a_3976_);
lean_inc(v___x_3990_);
v___x_3991_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v___x_3990_, v___y_3978_, v___y_3979_);
if (lean_obj_tag(v___x_3991_) == 0)
{
lean_object* v_a_3992_; lean_object* v___x_3994_; uint8_t v_isShared_3995_; uint8_t v_isSharedCheck_4045_; 
v_a_3992_ = lean_ctor_get(v___x_3991_, 0);
v_isSharedCheck_4045_ = !lean_is_exclusive(v___x_3991_);
if (v_isSharedCheck_4045_ == 0)
{
v___x_3994_ = v___x_3991_;
v_isShared_3995_ = v_isSharedCheck_4045_;
goto v_resetjp_3993_;
}
else
{
lean_inc(v_a_3992_);
lean_dec(v___x_3991_);
v___x_3994_ = lean_box(0);
v_isShared_3995_ = v_isSharedCheck_4045_;
goto v_resetjp_3993_;
}
v_resetjp_3993_:
{
lean_object* v_snd_3996_; lean_object* v___x_3997_; lean_object* v_opts_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; 
v_snd_3996_ = lean_ctor_get(v_a_3992_, 1);
lean_inc(v_snd_3996_);
lean_dec(v_a_3992_);
v___x_3997_ = lean_array_fget_borrowed(v___x_3974_, v_a_3976_);
v_opts_3998_ = lean_ctor_get(v___x_3997_, 4);
v___x_3999_ = lean_unsigned_to_nat(0u);
v___x_4000_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v_leanOpts_3975_);
lean_inc(v_opts_3998_);
lean_inc(v___x_3990_);
v___x_4001_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_b_3977_, v___x_3990_, v_opts_3998_, v_leanOpts_3975_, v___x_3987_, v___x_4000_);
if (lean_obj_tag(v___x_4001_) == 0)
{
lean_object* v_a_4002_; lean_object* v_a_4003_; lean_object* v___x_4004_; uint8_t v___x_4005_; 
lean_del_object(v___x_3994_);
v_a_4002_ = lean_ctor_get(v___x_4001_, 0);
lean_inc(v_a_4002_);
v_a_4003_ = lean_ctor_get(v___x_4001_, 1);
lean_inc(v_a_4003_);
lean_dec_ref_known(v___x_4001_, 2);
v___x_4004_ = lean_array_get_size(v_a_4003_);
v___x_4005_ = lean_nat_dec_lt(v___x_3999_, v___x_4004_);
if (v___x_4005_ == 0)
{
lean_dec(v_a_4003_);
v_fst_3982_ = v_a_4002_;
v_snd_3983_ = v_snd_3996_;
goto v___jp_3981_;
}
else
{
lean_object* v___x_4006_; size_t v___x_4007_; size_t v___x_4008_; lean_object* v___x_4009_; 
v___x_4006_ = lean_box(0);
v___x_4007_ = ((size_t)0ULL);
v___x_4008_ = lean_usize_of_nat(v___x_4004_);
v___x_4009_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4003_, v___x_4007_, v___x_4008_, v___x_4006_, v___y_3979_);
lean_dec(v_a_4003_);
if (lean_obj_tag(v___x_4009_) == 0)
{
lean_dec_ref_known(v___x_4009_, 1);
v_fst_3982_ = v_a_4002_;
v_snd_3983_ = v_snd_3996_;
goto v___jp_3981_;
}
else
{
lean_object* v_a_4010_; lean_object* v___x_4012_; uint8_t v_isShared_4013_; uint8_t v_isSharedCheck_4017_; 
lean_dec(v_a_4002_);
lean_dec(v_snd_3996_);
lean_dec(v_a_3976_);
lean_dec_ref(v_leanOpts_3975_);
v_a_4010_ = lean_ctor_get(v___x_4009_, 0);
v_isSharedCheck_4017_ = !lean_is_exclusive(v___x_4009_);
if (v_isSharedCheck_4017_ == 0)
{
v___x_4012_ = v___x_4009_;
v_isShared_4013_ = v_isSharedCheck_4017_;
goto v_resetjp_4011_;
}
else
{
lean_inc(v_a_4010_);
lean_dec(v___x_4009_);
v___x_4012_ = lean_box(0);
v_isShared_4013_ = v_isSharedCheck_4017_;
goto v_resetjp_4011_;
}
v_resetjp_4011_:
{
lean_object* v___x_4015_; 
if (v_isShared_4013_ == 0)
{
v___x_4015_ = v___x_4012_;
goto v_reusejp_4014_;
}
else
{
lean_object* v_reuseFailAlloc_4016_; 
v_reuseFailAlloc_4016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4016_, 0, v_a_4010_);
v___x_4015_ = v_reuseFailAlloc_4016_;
goto v_reusejp_4014_;
}
v_reusejp_4014_:
{
return v___x_4015_;
}
}
}
}
}
else
{
lean_object* v_a_4018_; lean_object* v___x_4019_; uint8_t v___x_4020_; 
lean_dec(v_snd_3996_);
lean_dec(v_a_3976_);
lean_dec_ref(v_leanOpts_3975_);
v_a_4018_ = lean_ctor_get(v___x_4001_, 1);
lean_inc(v_a_4018_);
lean_dec_ref_known(v___x_4001_, 2);
v___x_4019_ = lean_array_get_size(v_a_4018_);
v___x_4020_ = lean_nat_dec_lt(v___x_3999_, v___x_4019_);
if (v___x_4020_ == 0)
{
lean_object* v___x_4021_; lean_object* v___x_4023_; 
lean_dec(v_a_4018_);
v___x_4021_ = lean_box(0);
if (v_isShared_3995_ == 0)
{
lean_ctor_set_tag(v___x_3994_, 1);
lean_ctor_set(v___x_3994_, 0, v___x_4021_);
v___x_4023_ = v___x_3994_;
goto v_reusejp_4022_;
}
else
{
lean_object* v_reuseFailAlloc_4024_; 
v_reuseFailAlloc_4024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4024_, 0, v___x_4021_);
v___x_4023_ = v_reuseFailAlloc_4024_;
goto v_reusejp_4022_;
}
v_reusejp_4022_:
{
return v___x_4023_;
}
}
else
{
lean_object* v___x_4025_; size_t v___x_4026_; size_t v___x_4027_; lean_object* v___x_4028_; 
lean_del_object(v___x_3994_);
v___x_4025_ = lean_box(0);
v___x_4026_ = ((size_t)0ULL);
v___x_4027_ = lean_usize_of_nat(v___x_4019_);
v___x_4028_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4018_, v___x_4026_, v___x_4027_, v___x_4025_, v___y_3979_);
lean_dec(v_a_4018_);
if (lean_obj_tag(v___x_4028_) == 0)
{
lean_object* v___x_4030_; uint8_t v_isShared_4031_; uint8_t v_isSharedCheck_4035_; 
v_isSharedCheck_4035_ = !lean_is_exclusive(v___x_4028_);
if (v_isSharedCheck_4035_ == 0)
{
lean_object* v_unused_4036_; 
v_unused_4036_ = lean_ctor_get(v___x_4028_, 0);
lean_dec(v_unused_4036_);
v___x_4030_ = v___x_4028_;
v_isShared_4031_ = v_isSharedCheck_4035_;
goto v_resetjp_4029_;
}
else
{
lean_dec(v___x_4028_);
v___x_4030_ = lean_box(0);
v_isShared_4031_ = v_isSharedCheck_4035_;
goto v_resetjp_4029_;
}
v_resetjp_4029_:
{
lean_object* v___x_4033_; 
if (v_isShared_4031_ == 0)
{
lean_ctor_set_tag(v___x_4030_, 1);
lean_ctor_set(v___x_4030_, 0, v___x_4025_);
v___x_4033_ = v___x_4030_;
goto v_reusejp_4032_;
}
else
{
lean_object* v_reuseFailAlloc_4034_; 
v_reuseFailAlloc_4034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4034_, 0, v___x_4025_);
v___x_4033_ = v_reuseFailAlloc_4034_;
goto v_reusejp_4032_;
}
v_reusejp_4032_:
{
return v___x_4033_;
}
}
}
else
{
lean_object* v_a_4037_; lean_object* v___x_4039_; uint8_t v_isShared_4040_; uint8_t v_isSharedCheck_4044_; 
v_a_4037_ = lean_ctor_get(v___x_4028_, 0);
v_isSharedCheck_4044_ = !lean_is_exclusive(v___x_4028_);
if (v_isSharedCheck_4044_ == 0)
{
v___x_4039_ = v___x_4028_;
v_isShared_4040_ = v_isSharedCheck_4044_;
goto v_resetjp_4038_;
}
else
{
lean_inc(v_a_4037_);
lean_dec(v___x_4028_);
v___x_4039_ = lean_box(0);
v_isShared_4040_ = v_isSharedCheck_4044_;
goto v_resetjp_4038_;
}
v_resetjp_4038_:
{
lean_object* v___x_4042_; 
if (v_isShared_4040_ == 0)
{
v___x_4042_ = v___x_4039_;
goto v_reusejp_4041_;
}
else
{
lean_object* v_reuseFailAlloc_4043_; 
v_reuseFailAlloc_4043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4043_, 0, v_a_4037_);
v___x_4042_ = v_reuseFailAlloc_4043_;
goto v_reusejp_4041_;
}
v_reusejp_4041_:
{
return v___x_4042_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4046_; lean_object* v___x_4048_; uint8_t v_isShared_4049_; uint8_t v_isSharedCheck_4053_; 
lean_dec_ref(v_b_3977_);
lean_dec(v_a_3976_);
lean_dec_ref(v_leanOpts_3975_);
v_a_4046_ = lean_ctor_get(v___x_3991_, 0);
v_isSharedCheck_4053_ = !lean_is_exclusive(v___x_3991_);
if (v_isSharedCheck_4053_ == 0)
{
v___x_4048_ = v___x_3991_;
v_isShared_4049_ = v_isSharedCheck_4053_;
goto v_resetjp_4047_;
}
else
{
lean_inc(v_a_4046_);
lean_dec(v___x_3991_);
v___x_4048_ = lean_box(0);
v_isShared_4049_ = v_isSharedCheck_4053_;
goto v_resetjp_4047_;
}
v_resetjp_4047_:
{
lean_object* v___x_4051_; 
if (v_isShared_4049_ == 0)
{
v___x_4051_ = v___x_4048_;
goto v_reusejp_4050_;
}
else
{
lean_object* v_reuseFailAlloc_4052_; 
v_reuseFailAlloc_4052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4052_, 0, v_a_4046_);
v___x_4051_ = v_reuseFailAlloc_4052_;
goto v_reusejp_4050_;
}
v_reusejp_4050_:
{
return v___x_4051_;
}
}
}
}
v___jp_3981_:
{
lean_object* v___x_3984_; lean_object* v___x_3985_; 
v___x_3984_ = lean_unsigned_to_nat(1u);
v___x_3985_ = lean_nat_add(v_a_3976_, v___x_3984_);
lean_dec(v_a_3976_);
v_a_3976_ = v___x_3985_;
v_b_3977_ = v_fst_3982_;
v___y_3978_ = v_snd_3983_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg___boxed(lean_object* v_upperBound_4054_, lean_object* v_fst_4055_, lean_object* v___x_4056_, lean_object* v_leanOpts_4057_, lean_object* v_a_4058_, lean_object* v_b_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_, lean_object* v___y_4062_){
_start:
{
lean_object* v_res_4063_; 
v_res_4063_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v_upperBound_4054_, v_fst_4055_, v___x_4056_, v_leanOpts_4057_, v_a_4058_, v_b_4059_, v___y_4060_, v___y_4061_);
lean_dec_ref(v___y_4061_);
lean_dec_ref(v___x_4056_);
lean_dec_ref(v_fst_4055_);
lean_dec(v_upperBound_4054_);
return v_res_4063_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(lean_object* v_a_4064_, lean_object* v_b_4065_){
_start:
{
lean_object* v_next_4066_; 
v_next_4066_ = lean_ctor_get(v_a_4064_, 0);
lean_inc(v_next_4066_);
if (lean_obj_tag(v_next_4066_) == 0)
{
lean_dec_ref(v_a_4064_);
return v_b_4065_;
}
else
{
lean_object* v_upperBound_4067_; lean_object* v___x_4069_; uint8_t v_isShared_4070_; uint8_t v_isSharedCheck_4087_; 
v_upperBound_4067_ = lean_ctor_get(v_a_4064_, 1);
v_isSharedCheck_4087_ = !lean_is_exclusive(v_a_4064_);
if (v_isSharedCheck_4087_ == 0)
{
lean_object* v_unused_4088_; 
v_unused_4088_ = lean_ctor_get(v_a_4064_, 0);
lean_dec(v_unused_4088_);
v___x_4069_ = v_a_4064_;
v_isShared_4070_ = v_isSharedCheck_4087_;
goto v_resetjp_4068_;
}
else
{
lean_inc(v_upperBound_4067_);
lean_dec(v_a_4064_);
v___x_4069_ = lean_box(0);
v_isShared_4070_ = v_isSharedCheck_4087_;
goto v_resetjp_4068_;
}
v_resetjp_4068_:
{
lean_object* v_val_4071_; lean_object* v___x_4073_; uint8_t v_isShared_4074_; uint8_t v_isSharedCheck_4086_; 
v_val_4071_ = lean_ctor_get(v_next_4066_, 0);
v_isSharedCheck_4086_ = !lean_is_exclusive(v_next_4066_);
if (v_isSharedCheck_4086_ == 0)
{
v___x_4073_ = v_next_4066_;
v_isShared_4074_ = v_isSharedCheck_4086_;
goto v_resetjp_4072_;
}
else
{
lean_inc(v_val_4071_);
lean_dec(v_next_4066_);
v___x_4073_ = lean_box(0);
v_isShared_4074_ = v_isSharedCheck_4086_;
goto v_resetjp_4072_;
}
v_resetjp_4072_:
{
uint8_t v___x_4075_; 
v___x_4075_ = lean_nat_dec_lt(v_val_4071_, v_upperBound_4067_);
if (v___x_4075_ == 0)
{
lean_del_object(v___x_4073_);
lean_dec(v_val_4071_);
lean_del_object(v___x_4069_);
lean_dec(v_upperBound_4067_);
return v_b_4065_;
}
else
{
lean_object* v___x_4076_; lean_object* v___x_4077_; lean_object* v___x_4079_; 
v___x_4076_ = lean_unsigned_to_nat(1u);
v___x_4077_ = lean_nat_add(v_val_4071_, v___x_4076_);
if (v_isShared_4074_ == 0)
{
lean_ctor_set(v___x_4073_, 0, v___x_4077_);
v___x_4079_ = v___x_4073_;
goto v_reusejp_4078_;
}
else
{
lean_object* v_reuseFailAlloc_4085_; 
v_reuseFailAlloc_4085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4085_, 0, v___x_4077_);
v___x_4079_ = v_reuseFailAlloc_4085_;
goto v_reusejp_4078_;
}
v_reusejp_4078_:
{
lean_object* v___x_4081_; 
if (v_isShared_4070_ == 0)
{
lean_ctor_set(v___x_4069_, 0, v___x_4079_);
v___x_4081_ = v___x_4069_;
goto v_reusejp_4080_;
}
else
{
lean_object* v_reuseFailAlloc_4084_; 
v_reuseFailAlloc_4084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4084_, 0, v___x_4079_);
lean_ctor_set(v_reuseFailAlloc_4084_, 1, v_upperBound_4067_);
v___x_4081_ = v_reuseFailAlloc_4084_;
goto v_reusejp_4080_;
}
v_reusejp_4080_:
{
lean_object* v___x_4082_; 
v___x_4082_ = lean_array_push(v_b_4065_, v_val_4071_);
v_a_4064_ = v___x_4081_;
v_b_4065_ = v___x_4082_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore(lean_object* v_ws_4091_, lean_object* v_toUpdate_4092_, lean_object* v_leanOpts_4093_, uint8_t v_updateToolchain_4094_, lean_object* v_a_4095_){
_start:
{
lean_object* v___x_4097_; lean_object* v___x_4098_; 
v___x_4097_ = lean_box(1);
v___x_4098_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_4095_, v_ws_4091_, v_toUpdate_4092_, v___x_4097_);
if (lean_obj_tag(v___x_4098_) == 0)
{
lean_object* v_a_4099_; lean_object* v_snd_4100_; lean_object* v_packages_4101_; lean_object* v___x_4102_; lean_object* v___x_4103_; lean_object* v_baseName_4104_; lean_object* v_depConfigs_4105_; lean_object* v___f_4106_; lean_object* v___x_4107_; lean_object* v___x_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; 
v_a_4099_ = lean_ctor_get(v___x_4098_, 0);
lean_inc(v_a_4099_);
lean_dec_ref_known(v___x_4098_, 1);
v_snd_4100_ = lean_ctor_get(v_a_4099_, 1);
lean_inc(v_snd_4100_);
lean_dec(v_a_4099_);
v_packages_4101_ = lean_ctor_get(v_ws_4091_, 4);
v___x_4102_ = lean_unsigned_to_nat(0u);
v___x_4103_ = lean_array_fget_borrowed(v_packages_4101_, v___x_4102_);
v_baseName_4104_ = lean_ctor_get(v___x_4103_, 1);
v_depConfigs_4105_ = lean_ctor_get(v___x_4103_, 12);
lean_inc(v___x_4103_);
lean_inc_ref(v_ws_4091_);
lean_inc(v_baseName_4104_);
v___f_4106_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed), 7, 3);
lean_closure_set(v___f_4106_, 0, v_baseName_4104_);
lean_closure_set(v___f_4106_, 1, v_ws_4091_);
lean_closure_set(v___f_4106_, 2, v___x_4103_);
v___x_4107_ = lean_array_get_size(v_depConfigs_4105_);
lean_inc_ref(v_depConfigs_4105_);
v___x_4108_ = l_Array_reverse___redArg(v_depConfigs_4105_);
v___x_4109_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0));
v___x_4110_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v___x_4107_, v___f_4106_, v___x_4108_, v___x_4102_, v___x_4109_, v_snd_4100_, v_a_4095_);
if (lean_obj_tag(v___x_4110_) == 0)
{
lean_object* v_a_4111_; lean_object* v_fst_4112_; lean_object* v_snd_4113_; lean_object* v___x_4115_; uint8_t v_isShared_4116_; uint8_t v_isSharedCheck_4188_; 
v_a_4111_ = lean_ctor_get(v___x_4110_, 0);
lean_inc(v_a_4111_);
lean_dec_ref_known(v___x_4110_, 1);
v_fst_4112_ = lean_ctor_get(v_a_4111_, 0);
v_snd_4113_ = lean_ctor_get(v_a_4111_, 1);
v_isSharedCheck_4188_ = !lean_is_exclusive(v_a_4111_);
if (v_isSharedCheck_4188_ == 0)
{
v___x_4115_ = v_a_4111_;
v_isShared_4116_ = v_isSharedCheck_4188_;
goto v_resetjp_4114_;
}
else
{
lean_inc(v_snd_4113_);
lean_inc(v_fst_4112_);
lean_dec(v_a_4111_);
v___x_4115_ = lean_box(0);
v_isShared_4116_ = v_isSharedCheck_4188_;
goto v_resetjp_4114_;
}
v_resetjp_4114_:
{
lean_object* v___y_4118_; 
if (v_updateToolchain_4094_ == 0)
{
v___y_4118_ = v_a_4095_;
goto v___jp_4117_;
}
else
{
lean_object* v___x_4179_; 
lean_inc_ref(v_ws_4091_);
v___x_4179_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_4095_, v_ws_4091_, v_fst_4112_);
if (lean_obj_tag(v___x_4179_) == 0)
{
lean_dec_ref_known(v___x_4179_, 1);
v___y_4118_ = v_a_4095_;
goto v___jp_4117_;
}
else
{
lean_object* v_a_4180_; lean_object* v___x_4182_; uint8_t v_isShared_4183_; uint8_t v_isSharedCheck_4187_; 
lean_del_object(v___x_4115_);
lean_dec(v_snd_4113_);
lean_dec(v_fst_4112_);
lean_dec_ref(v___x_4108_);
lean_dec_ref(v_leanOpts_4093_);
lean_dec_ref(v_ws_4091_);
v_a_4180_ = lean_ctor_get(v___x_4179_, 0);
v_isSharedCheck_4187_ = !lean_is_exclusive(v___x_4179_);
if (v_isSharedCheck_4187_ == 0)
{
v___x_4182_ = v___x_4179_;
v_isShared_4183_ = v_isSharedCheck_4187_;
goto v_resetjp_4181_;
}
else
{
lean_inc(v_a_4180_);
lean_dec(v___x_4179_);
v___x_4182_ = lean_box(0);
v_isShared_4183_ = v_isSharedCheck_4187_;
goto v_resetjp_4181_;
}
v_resetjp_4181_:
{
lean_object* v___x_4185_; 
if (v_isShared_4183_ == 0)
{
v___x_4185_ = v___x_4182_;
goto v_reusejp_4184_;
}
else
{
lean_object* v_reuseFailAlloc_4186_; 
v_reuseFailAlloc_4186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4186_, 0, v_a_4180_);
v___x_4185_ = v_reuseFailAlloc_4186_;
goto v_reusejp_4184_;
}
v_reusejp_4184_:
{
return v___x_4185_;
}
}
}
}
v___jp_4117_:
{
lean_object* v___x_4119_; lean_object* v___x_4120_; 
v___x_4119_ = lean_array_get_size(v_packages_4101_);
lean_inc_ref(v_leanOpts_4093_);
v___x_4120_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v___x_4107_, v_fst_4112_, v___x_4108_, v_leanOpts_4093_, v___x_4102_, v_ws_4091_, v_snd_4113_, v___y_4118_);
lean_dec_ref(v___x_4108_);
lean_dec(v_fst_4112_);
if (lean_obj_tag(v___x_4120_) == 0)
{
lean_object* v_a_4121_; lean_object* v___x_4123_; uint8_t v_isShared_4124_; uint8_t v_isSharedCheck_4170_; 
v_a_4121_ = lean_ctor_get(v___x_4120_, 0);
v_isSharedCheck_4170_ = !lean_is_exclusive(v___x_4120_);
if (v_isSharedCheck_4170_ == 0)
{
v___x_4123_ = v___x_4120_;
v_isShared_4124_ = v_isSharedCheck_4170_;
goto v_resetjp_4122_;
}
else
{
lean_inc(v_a_4121_);
lean_dec(v___x_4120_);
v___x_4123_ = lean_box(0);
v_isShared_4124_ = v_isSharedCheck_4170_;
goto v_resetjp_4122_;
}
v_resetjp_4122_:
{
lean_object* v_fst_4125_; lean_object* v_snd_4126_; lean_object* v___x_4128_; uint8_t v_isShared_4129_; uint8_t v_isSharedCheck_4169_; 
v_fst_4125_ = lean_ctor_get(v_a_4121_, 0);
v_snd_4126_ = lean_ctor_get(v_a_4121_, 1);
v_isSharedCheck_4169_ = !lean_is_exclusive(v_a_4121_);
if (v_isSharedCheck_4169_ == 0)
{
v___x_4128_ = v_a_4121_;
v_isShared_4129_ = v_isSharedCheck_4169_;
goto v_resetjp_4127_;
}
else
{
lean_inc(v_snd_4126_);
lean_inc(v_fst_4125_);
lean_dec(v_a_4121_);
v___x_4128_ = lean_box(0);
v_isShared_4129_ = v_isSharedCheck_4169_;
goto v_resetjp_4127_;
}
v_resetjp_4127_:
{
lean_object* v_packages_4130_; lean_object* v___x_4131_; lean_object* v___x_4132_; lean_object* v___x_4133_; lean_object* v___x_4135_; 
v_packages_4130_ = lean_ctor_get(v_fst_4125_, 4);
v___x_4131_ = lean_array_get_size(v_packages_4130_);
v___x_4132_ = lean_array_fget(v_packages_4130_, v___x_4102_);
v___x_4133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4133_, 0, v___x_4119_);
if (v_isShared_4116_ == 0)
{
lean_ctor_set(v___x_4115_, 1, v___x_4131_);
lean_ctor_set(v___x_4115_, 0, v___x_4133_);
v___x_4135_ = v___x_4115_;
goto v_reusejp_4134_;
}
else
{
lean_object* v_reuseFailAlloc_4168_; 
v_reuseFailAlloc_4168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4168_, 0, v___x_4133_);
lean_ctor_set(v_reuseFailAlloc_4168_, 1, v___x_4131_);
v___x_4135_ = v_reuseFailAlloc_4168_;
goto v_reusejp_4134_;
}
v_reusejp_4134_:
{
lean_object* v___x_4136_; lean_object* v___x_4137_; uint8_t v___x_4138_; 
v___x_4136_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v___x_4135_, v___x_4109_);
v___x_4137_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_fst_4125_, v___x_4132_, v___x_4136_);
v___x_4138_ = lean_nat_dec_eq(v___x_4119_, v___x_4131_);
if (v___x_4138_ == 0)
{
uint8_t v___x_4139_; lean_object* v___x_4140_; lean_object* v___x_4141_; lean_object* v___x_4142_; 
lean_del_object(v___x_4128_);
lean_del_object(v___x_4123_);
v___x_4139_ = 1;
v___x_4140_ = lean_unsigned_to_nat(1u);
v___x_4141_ = lean_nat_add(v___x_4119_, v___x_4140_);
v___x_4142_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_4093_, v___x_4139_, v___x_4137_, v___x_4119_, v___x_4141_, v_snd_4126_, v___y_4118_);
if (lean_obj_tag(v___x_4142_) == 0)
{
lean_object* v_a_4143_; lean_object* v___x_4145_; uint8_t v_isShared_4146_; uint8_t v_isSharedCheck_4160_; 
v_a_4143_ = lean_ctor_get(v___x_4142_, 0);
v_isSharedCheck_4160_ = !lean_is_exclusive(v___x_4142_);
if (v_isSharedCheck_4160_ == 0)
{
v___x_4145_ = v___x_4142_;
v_isShared_4146_ = v_isSharedCheck_4160_;
goto v_resetjp_4144_;
}
else
{
lean_inc(v_a_4143_);
lean_dec(v___x_4142_);
v___x_4145_ = lean_box(0);
v_isShared_4146_ = v_isSharedCheck_4160_;
goto v_resetjp_4144_;
}
v_resetjp_4144_:
{
lean_object* v_fst_4147_; lean_object* v_snd_4148_; lean_object* v___x_4150_; uint8_t v_isShared_4151_; uint8_t v_isSharedCheck_4159_; 
v_fst_4147_ = lean_ctor_get(v_a_4143_, 0);
v_snd_4148_ = lean_ctor_get(v_a_4143_, 1);
v_isSharedCheck_4159_ = !lean_is_exclusive(v_a_4143_);
if (v_isSharedCheck_4159_ == 0)
{
v___x_4150_ = v_a_4143_;
v_isShared_4151_ = v_isSharedCheck_4159_;
goto v_resetjp_4149_;
}
else
{
lean_inc(v_snd_4148_);
lean_inc(v_fst_4147_);
lean_dec(v_a_4143_);
v___x_4150_ = lean_box(0);
v_isShared_4151_ = v_isSharedCheck_4159_;
goto v_resetjp_4149_;
}
v_resetjp_4149_:
{
lean_object* v___x_4152_; lean_object* v___x_4154_; 
v___x_4152_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v_fst_4147_);
if (v_isShared_4151_ == 0)
{
lean_ctor_set(v___x_4150_, 0, v___x_4152_);
v___x_4154_ = v___x_4150_;
goto v_reusejp_4153_;
}
else
{
lean_object* v_reuseFailAlloc_4158_; 
v_reuseFailAlloc_4158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4158_, 0, v___x_4152_);
lean_ctor_set(v_reuseFailAlloc_4158_, 1, v_snd_4148_);
v___x_4154_ = v_reuseFailAlloc_4158_;
goto v_reusejp_4153_;
}
v_reusejp_4153_:
{
lean_object* v___x_4156_; 
if (v_isShared_4146_ == 0)
{
lean_ctor_set(v___x_4145_, 0, v___x_4154_);
v___x_4156_ = v___x_4145_;
goto v_reusejp_4155_;
}
else
{
lean_object* v_reuseFailAlloc_4157_; 
v_reuseFailAlloc_4157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4157_, 0, v___x_4154_);
v___x_4156_ = v_reuseFailAlloc_4157_;
goto v_reusejp_4155_;
}
v_reusejp_4155_:
{
return v___x_4156_;
}
}
}
}
}
else
{
return v___x_4142_;
}
}
else
{
lean_object* v___x_4161_; lean_object* v___x_4163_; 
lean_dec_ref(v_leanOpts_4093_);
v___x_4161_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v___x_4137_);
if (v_isShared_4129_ == 0)
{
lean_ctor_set(v___x_4128_, 0, v___x_4161_);
v___x_4163_ = v___x_4128_;
goto v_reusejp_4162_;
}
else
{
lean_object* v_reuseFailAlloc_4167_; 
v_reuseFailAlloc_4167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4167_, 0, v___x_4161_);
lean_ctor_set(v_reuseFailAlloc_4167_, 1, v_snd_4126_);
v___x_4163_ = v_reuseFailAlloc_4167_;
goto v_reusejp_4162_;
}
v_reusejp_4162_:
{
lean_object* v___x_4165_; 
if (v_isShared_4124_ == 0)
{
lean_ctor_set(v___x_4123_, 0, v___x_4163_);
v___x_4165_ = v___x_4123_;
goto v_reusejp_4164_;
}
else
{
lean_object* v_reuseFailAlloc_4166_; 
v_reuseFailAlloc_4166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4166_, 0, v___x_4163_);
v___x_4165_ = v_reuseFailAlloc_4166_;
goto v_reusejp_4164_;
}
v_reusejp_4164_:
{
return v___x_4165_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4171_; lean_object* v___x_4173_; uint8_t v_isShared_4174_; uint8_t v_isSharedCheck_4178_; 
lean_del_object(v___x_4115_);
lean_dec_ref(v_leanOpts_4093_);
v_a_4171_ = lean_ctor_get(v___x_4120_, 0);
v_isSharedCheck_4178_ = !lean_is_exclusive(v___x_4120_);
if (v_isSharedCheck_4178_ == 0)
{
v___x_4173_ = v___x_4120_;
v_isShared_4174_ = v_isSharedCheck_4178_;
goto v_resetjp_4172_;
}
else
{
lean_inc(v_a_4171_);
lean_dec(v___x_4120_);
v___x_4173_ = lean_box(0);
v_isShared_4174_ = v_isSharedCheck_4178_;
goto v_resetjp_4172_;
}
v_resetjp_4172_:
{
lean_object* v___x_4176_; 
if (v_isShared_4174_ == 0)
{
v___x_4176_ = v___x_4173_;
goto v_reusejp_4175_;
}
else
{
lean_object* v_reuseFailAlloc_4177_; 
v_reuseFailAlloc_4177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4177_, 0, v_a_4171_);
v___x_4176_ = v_reuseFailAlloc_4177_;
goto v_reusejp_4175_;
}
v_reusejp_4175_:
{
return v___x_4176_;
}
}
}
}
}
}
else
{
lean_object* v_a_4189_; lean_object* v___x_4191_; uint8_t v_isShared_4192_; uint8_t v_isSharedCheck_4196_; 
lean_dec_ref(v___x_4108_);
lean_dec_ref(v_leanOpts_4093_);
lean_dec_ref(v_ws_4091_);
v_a_4189_ = lean_ctor_get(v___x_4110_, 0);
v_isSharedCheck_4196_ = !lean_is_exclusive(v___x_4110_);
if (v_isSharedCheck_4196_ == 0)
{
v___x_4191_ = v___x_4110_;
v_isShared_4192_ = v_isSharedCheck_4196_;
goto v_resetjp_4190_;
}
else
{
lean_inc(v_a_4189_);
lean_dec(v___x_4110_);
v___x_4191_ = lean_box(0);
v_isShared_4192_ = v_isSharedCheck_4196_;
goto v_resetjp_4190_;
}
v_resetjp_4190_:
{
lean_object* v___x_4194_; 
if (v_isShared_4192_ == 0)
{
v___x_4194_ = v___x_4191_;
goto v_reusejp_4193_;
}
else
{
lean_object* v_reuseFailAlloc_4195_; 
v_reuseFailAlloc_4195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4195_, 0, v_a_4189_);
v___x_4194_ = v_reuseFailAlloc_4195_;
goto v_reusejp_4193_;
}
v_reusejp_4193_:
{
return v___x_4194_;
}
}
}
}
else
{
lean_object* v_a_4197_; lean_object* v___x_4199_; uint8_t v_isShared_4200_; uint8_t v_isSharedCheck_4204_; 
lean_dec_ref(v_leanOpts_4093_);
lean_dec_ref(v_ws_4091_);
v_a_4197_ = lean_ctor_get(v___x_4098_, 0);
v_isSharedCheck_4204_ = !lean_is_exclusive(v___x_4098_);
if (v_isSharedCheck_4204_ == 0)
{
v___x_4199_ = v___x_4098_;
v_isShared_4200_ = v_isSharedCheck_4204_;
goto v_resetjp_4198_;
}
else
{
lean_inc(v_a_4197_);
lean_dec(v___x_4098_);
v___x_4199_ = lean_box(0);
v_isShared_4200_ = v_isSharedCheck_4204_;
goto v_resetjp_4198_;
}
v_resetjp_4198_:
{
lean_object* v___x_4202_; 
if (v_isShared_4200_ == 0)
{
v___x_4202_ = v___x_4199_;
goto v_reusejp_4201_;
}
else
{
lean_object* v_reuseFailAlloc_4203_; 
v_reuseFailAlloc_4203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4203_, 0, v_a_4197_);
v___x_4202_ = v_reuseFailAlloc_4203_;
goto v_reusejp_4201_;
}
v_reusejp_4201_:
{
return v___x_4202_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___boxed(lean_object* v_ws_4205_, lean_object* v_toUpdate_4206_, lean_object* v_leanOpts_4207_, lean_object* v_updateToolchain_4208_, lean_object* v_a_4209_, lean_object* v_a_4210_){
_start:
{
uint8_t v_updateToolchain_boxed_4211_; lean_object* v_res_4212_; 
v_updateToolchain_boxed_4211_ = lean_unbox(v_updateToolchain_4208_);
v_res_4212_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore(v_ws_4205_, v_toUpdate_4206_, v_leanOpts_4207_, v_updateToolchain_boxed_4211_, v_a_4209_);
lean_dec_ref(v_a_4209_);
return v_res_4212_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5(lean_object* v_00_u03b1_4213_, lean_object* v_00_u03b2_4214_, lean_object* v_n_4215_, lean_object* v_f_4216_, lean_object* v_xs_4217_, lean_object* v_k_4218_, lean_object* v_h_4219_, lean_object* v_acc_4220_, lean_object* v___y_4221_, lean_object* v___y_4222_){
_start:
{
lean_object* v___x_4224_; 
v___x_4224_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v_n_4215_, v_f_4216_, v_xs_4217_, v_k_4218_, v_acc_4220_, v___y_4221_, v___y_4222_);
return v___x_4224_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___boxed(lean_object* v_00_u03b1_4225_, lean_object* v_00_u03b2_4226_, lean_object* v_n_4227_, lean_object* v_f_4228_, lean_object* v_xs_4229_, lean_object* v_k_4230_, lean_object* v_h_4231_, lean_object* v_acc_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_){
_start:
{
lean_object* v_res_4236_; 
v_res_4236_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5(v_00_u03b1_4225_, v_00_u03b2_4226_, v_n_4227_, v_f_4228_, v_xs_4229_, v_k_4230_, v_h_4231_, v_acc_4232_, v___y_4233_, v___y_4234_);
lean_dec_ref(v___y_4234_);
lean_dec_ref(v_xs_4229_);
lean_dec(v_n_4227_);
return v_res_4236_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6(lean_object* v_inst_4237_, lean_object* v_R_4238_, lean_object* v_a_4239_, lean_object* v_b_4240_){
_start:
{
lean_object* v___x_4241_; 
v___x_4241_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v_a_4239_, v_b_4240_);
return v___x_4241_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7(lean_object* v_leanOpts_4242_, uint8_t v_reconfigure_4243_, lean_object* v_ws_4244_, lean_object* v_i_4245_, lean_object* v_i__lt_4246_, lean_object* v_next_4247_, lean_object* v_lt__next_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_){
_start:
{
lean_object* v___x_4252_; 
v___x_4252_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_4242_, v_reconfigure_4243_, v_ws_4244_, v_i_4245_, v_next_4247_, v___y_4249_, v___y_4250_);
return v___x_4252_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___boxed(lean_object* v_leanOpts_4253_, lean_object* v_reconfigure_4254_, lean_object* v_ws_4255_, lean_object* v_i_4256_, lean_object* v_i__lt_4257_, lean_object* v_next_4258_, lean_object* v_lt__next_4259_, lean_object* v___y_4260_, lean_object* v___y_4261_, lean_object* v___y_4262_){
_start:
{
uint8_t v_reconfigure_boxed_4263_; lean_object* v_res_4264_; 
v_reconfigure_boxed_4263_ = lean_unbox(v_reconfigure_4254_);
v_res_4264_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7(v_leanOpts_4253_, v_reconfigure_boxed_4263_, v_ws_4255_, v_i_4256_, v_i__lt_4257_, v_next_4258_, v_lt__next_4259_, v___y_4260_, v___y_4261_);
lean_dec_ref(v___y_4261_);
return v_res_4264_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8(lean_object* v_upperBound_4265_, lean_object* v_fst_4266_, lean_object* v___x_4267_, lean_object* v_leanOpts_4268_, lean_object* v_inst_4269_, lean_object* v_R_4270_, lean_object* v_a_4271_, lean_object* v_b_4272_, lean_object* v_c_4273_, lean_object* v___y_4274_, lean_object* v___y_4275_){
_start:
{
lean_object* v___x_4277_; 
v___x_4277_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v_upperBound_4265_, v_fst_4266_, v___x_4267_, v_leanOpts_4268_, v_a_4271_, v_b_4272_, v___y_4274_, v___y_4275_);
return v___x_4277_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___boxed(lean_object* v_upperBound_4278_, lean_object* v_fst_4279_, lean_object* v___x_4280_, lean_object* v_leanOpts_4281_, lean_object* v_inst_4282_, lean_object* v_R_4283_, lean_object* v_a_4284_, lean_object* v_b_4285_, lean_object* v_c_4286_, lean_object* v___y_4287_, lean_object* v___y_4288_, lean_object* v___y_4289_){
_start:
{
lean_object* v_res_4290_; 
v_res_4290_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8(v_upperBound_4278_, v_fst_4279_, v___x_4280_, v_leanOpts_4281_, v_inst_4282_, v_R_4283_, v_a_4284_, v_b_4285_, v_c_4286_, v___y_4287_, v___y_4288_);
lean_dec_ref(v___y_4288_);
lean_dec_ref(v___x_4280_);
lean_dec_ref(v_fst_4279_);
lean_dec(v_upperBound_4278_);
return v_res_4290_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6(lean_object* v_00_u03b2_4291_, lean_object* v_msg_4292_){
_start:
{
lean_object* v___x_4293_; 
v___x_4293_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v_msg_4292_);
return v___x_4293_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4(lean_object* v_00_u03b2_4294_, lean_object* v_k_4295_, lean_object* v_v_4296_, lean_object* v_t_4297_){
_start:
{
lean_object* v___x_4298_; 
v___x_4298_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_4295_, v_v_4296_, v_t_4297_);
return v___x_4298_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5(lean_object* v_init_4299_, lean_object* v_t_4300_){
_start:
{
lean_object* v___x_4301_; 
v___x_4301_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v_init_4299_, v_t_4300_);
return v___x_4301_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9(lean_object* v_start_4302_, lean_object* v_pkg_4303_, lean_object* v_leanOpts_4304_, uint8_t v_reconfigure_4305_, lean_object* v_as_4306_, size_t v_i_4307_, size_t v_stop_4308_, lean_object* v_b_4309_, lean_object* v___y_4310_, lean_object* v___y_4311_){
_start:
{
lean_object* v___x_4313_; 
v___x_4313_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_4303_, v_leanOpts_4304_, v_reconfigure_4305_, v_as_4306_, v_i_4307_, v_stop_4308_, v_b_4309_, v___y_4310_, v___y_4311_);
return v___x_4313_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___boxed(lean_object* v_start_4314_, lean_object* v_pkg_4315_, lean_object* v_leanOpts_4316_, lean_object* v_reconfigure_4317_, lean_object* v_as_4318_, lean_object* v_i_4319_, lean_object* v_stop_4320_, lean_object* v_b_4321_, lean_object* v___y_4322_, lean_object* v___y_4323_, lean_object* v___y_4324_){
_start:
{
uint8_t v_reconfigure_boxed_4325_; size_t v_i_boxed_4326_; size_t v_stop_boxed_4327_; lean_object* v_res_4328_; 
v_reconfigure_boxed_4325_ = lean_unbox(v_reconfigure_4317_);
v_i_boxed_4326_ = lean_unbox_usize(v_i_4319_);
lean_dec(v_i_4319_);
v_stop_boxed_4327_ = lean_unbox_usize(v_stop_4320_);
lean_dec(v_stop_4320_);
v_res_4328_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9(v_start_4314_, v_pkg_4315_, v_leanOpts_4316_, v_reconfigure_boxed_4325_, v_as_4318_, v_i_boxed_4326_, v_stop_boxed_4327_, v_b_4321_, v___y_4322_, v___y_4323_);
lean_dec_ref(v___y_4323_);
lean_dec_ref(v_as_4318_);
lean_dec(v_start_4314_);
return v_res_4328_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(lean_object* v_entries_4329_, lean_object* v_as_4330_, size_t v_i_4331_, size_t v_stop_4332_, lean_object* v_b_4333_){
_start:
{
lean_object* v___y_4335_; uint8_t v___x_4339_; 
v___x_4339_ = lean_usize_dec_eq(v_i_4331_, v_stop_4332_);
if (v___x_4339_ == 0)
{
lean_object* v___x_4340_; lean_object* v_baseName_4341_; lean_object* v_relConfigFile_4342_; lean_object* v_relManifestFile_4343_; lean_object* v___x_4344_; 
v___x_4340_ = lean_array_uget_borrowed(v_as_4330_, v_i_4331_);
v_baseName_4341_ = lean_ctor_get(v___x_4340_, 1);
v_relConfigFile_4342_ = lean_ctor_get(v___x_4340_, 8);
v_relManifestFile_4343_ = lean_ctor_get(v___x_4340_, 9);
v___x_4344_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_entries_4329_, v_baseName_4341_);
if (lean_obj_tag(v___x_4344_) == 0)
{
v___y_4335_ = v_b_4333_;
goto v___jp_4334_;
}
else
{
lean_object* v_val_4345_; lean_object* v___x_4347_; uint8_t v_isShared_4348_; uint8_t v_isSharedCheck_4366_; 
v_val_4345_ = lean_ctor_get(v___x_4344_, 0);
v_isSharedCheck_4366_ = !lean_is_exclusive(v___x_4344_);
if (v_isSharedCheck_4366_ == 0)
{
v___x_4347_ = v___x_4344_;
v_isShared_4348_ = v_isSharedCheck_4366_;
goto v_resetjp_4346_;
}
else
{
lean_inc(v_val_4345_);
lean_dec(v___x_4344_);
v___x_4347_ = lean_box(0);
v_isShared_4348_ = v_isSharedCheck_4366_;
goto v_resetjp_4346_;
}
v_resetjp_4346_:
{
lean_object* v_name_4349_; lean_object* v_scope_4350_; uint8_t v_inherited_4351_; lean_object* v_src_4352_; lean_object* v___x_4354_; uint8_t v_isShared_4355_; uint8_t v_isSharedCheck_4363_; 
v_name_4349_ = lean_ctor_get(v_val_4345_, 0);
v_scope_4350_ = lean_ctor_get(v_val_4345_, 1);
v_inherited_4351_ = lean_ctor_get_uint8(v_val_4345_, sizeof(void*)*5);
v_src_4352_ = lean_ctor_get(v_val_4345_, 4);
v_isSharedCheck_4363_ = !lean_is_exclusive(v_val_4345_);
if (v_isSharedCheck_4363_ == 0)
{
lean_object* v_unused_4364_; lean_object* v_unused_4365_; 
v_unused_4364_ = lean_ctor_get(v_val_4345_, 3);
lean_dec(v_unused_4364_);
v_unused_4365_ = lean_ctor_get(v_val_4345_, 2);
lean_dec(v_unused_4365_);
v___x_4354_ = v_val_4345_;
v_isShared_4355_ = v_isSharedCheck_4363_;
goto v_resetjp_4353_;
}
else
{
lean_inc(v_src_4352_);
lean_inc(v_scope_4350_);
lean_inc(v_name_4349_);
lean_dec(v_val_4345_);
v___x_4354_ = lean_box(0);
v_isShared_4355_ = v_isSharedCheck_4363_;
goto v_resetjp_4353_;
}
v_resetjp_4353_:
{
lean_object* v___x_4357_; 
lean_inc_ref(v_relManifestFile_4343_);
if (v_isShared_4348_ == 0)
{
lean_ctor_set(v___x_4347_, 0, v_relManifestFile_4343_);
v___x_4357_ = v___x_4347_;
goto v_reusejp_4356_;
}
else
{
lean_object* v_reuseFailAlloc_4362_; 
v_reuseFailAlloc_4362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4362_, 0, v_relManifestFile_4343_);
v___x_4357_ = v_reuseFailAlloc_4362_;
goto v_reusejp_4356_;
}
v_reusejp_4356_:
{
lean_object* v___x_4359_; 
lean_inc_ref(v_relConfigFile_4342_);
if (v_isShared_4355_ == 0)
{
lean_ctor_set(v___x_4354_, 3, v___x_4357_);
lean_ctor_set(v___x_4354_, 2, v_relConfigFile_4342_);
v___x_4359_ = v___x_4354_;
goto v_reusejp_4358_;
}
else
{
lean_object* v_reuseFailAlloc_4361_; 
v_reuseFailAlloc_4361_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4361_, 0, v_name_4349_);
lean_ctor_set(v_reuseFailAlloc_4361_, 1, v_scope_4350_);
lean_ctor_set(v_reuseFailAlloc_4361_, 2, v_relConfigFile_4342_);
lean_ctor_set(v_reuseFailAlloc_4361_, 3, v___x_4357_);
lean_ctor_set(v_reuseFailAlloc_4361_, 4, v_src_4352_);
lean_ctor_set_uint8(v_reuseFailAlloc_4361_, sizeof(void*)*5, v_inherited_4351_);
v___x_4359_ = v_reuseFailAlloc_4361_;
goto v_reusejp_4358_;
}
v_reusejp_4358_:
{
lean_object* v___x_4360_; 
v___x_4360_ = lean_array_push(v_b_4333_, v___x_4359_);
v___y_4335_ = v___x_4360_;
goto v___jp_4334_;
}
}
}
}
}
}
else
{
return v_b_4333_;
}
v___jp_4334_:
{
size_t v___x_4336_; size_t v___x_4337_; 
v___x_4336_ = ((size_t)1ULL);
v___x_4337_ = lean_usize_add(v_i_4331_, v___x_4336_);
v_i_4331_ = v___x_4337_;
v_b_4333_ = v___y_4335_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0___boxed(lean_object* v_entries_4367_, lean_object* v_as_4368_, lean_object* v_i_4369_, lean_object* v_stop_4370_, lean_object* v_b_4371_){
_start:
{
size_t v_i_boxed_4372_; size_t v_stop_boxed_4373_; lean_object* v_res_4374_; 
v_i_boxed_4372_ = lean_unbox_usize(v_i_4369_);
lean_dec(v_i_4369_);
v_stop_boxed_4373_ = lean_unbox_usize(v_stop_4370_);
lean_dec(v_stop_4370_);
v_res_4374_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(v_entries_4367_, v_as_4368_, v_i_boxed_4372_, v_stop_boxed_4373_, v_b_4371_);
lean_dec_ref(v_as_4368_);
lean_dec(v_entries_4367_);
return v_res_4374_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(lean_object* v_ws_4375_, lean_object* v_entries_4376_){
_start:
{
lean_object* v_packages_4378_; lean_object* v___y_4380_; lean_object* v___x_4395_; lean_object* v___x_4396_; lean_object* v___x_4397_; uint8_t v___x_4398_; 
v_packages_4378_ = lean_ctor_get(v_ws_4375_, 4);
v___x_4395_ = lean_unsigned_to_nat(0u);
v___x_4396_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_4397_ = lean_array_get_size(v_packages_4378_);
v___x_4398_ = lean_nat_dec_lt(v___x_4395_, v___x_4397_);
if (v___x_4398_ == 0)
{
v___y_4380_ = v___x_4396_;
goto v___jp_4379_;
}
else
{
size_t v___x_4399_; size_t v___x_4400_; lean_object* v___x_4401_; 
v___x_4399_ = ((size_t)0ULL);
v___x_4400_ = lean_usize_of_nat(v___x_4397_);
v___x_4401_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(v_entries_4376_, v_packages_4378_, v___x_4399_, v___x_4400_, v___x_4396_);
v___y_4380_ = v___x_4401_;
goto v___jp_4379_;
}
v___jp_4379_:
{
lean_object* v___x_4381_; lean_object* v___x_4382_; lean_object* v_config_4383_; lean_object* v_baseName_4384_; lean_object* v_dir_4385_; lean_object* v_relManifestFile_4386_; lean_object* v_toWorkspaceConfig_4387_; uint8_t v_fixedToolchain_4388_; lean_object* v___x_4389_; lean_object* v___x_4390_; lean_object* v___x_4391_; lean_object* v_manifest_4392_; lean_object* v___x_4393_; lean_object* v___x_4394_; 
v___x_4381_ = lean_unsigned_to_nat(0u);
v___x_4382_ = lean_array_fget_borrowed(v_packages_4378_, v___x_4381_);
v_config_4383_ = lean_ctor_get(v___x_4382_, 6);
v_baseName_4384_ = lean_ctor_get(v___x_4382_, 1);
v_dir_4385_ = lean_ctor_get(v___x_4382_, 4);
v_relManifestFile_4386_ = lean_ctor_get(v___x_4382_, 9);
v_toWorkspaceConfig_4387_ = lean_ctor_get(v_config_4383_, 0);
v_fixedToolchain_4388_ = lean_ctor_get_uint8(v_config_4383_, sizeof(void*)*29 + 6);
v___x_4389_ = l_Lake_defaultLakeDir;
lean_inc_ref(v_toWorkspaceConfig_4387_);
v___x_4390_ = l_System_FilePath_normalize(v_toWorkspaceConfig_4387_);
v___x_4391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4391_, 0, v___x_4390_);
lean_inc(v_baseName_4384_);
v_manifest_4392_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_manifest_4392_, 0, v_baseName_4384_);
lean_ctor_set(v_manifest_4392_, 1, v___x_4389_);
lean_ctor_set(v_manifest_4392_, 2, v___x_4391_);
lean_ctor_set(v_manifest_4392_, 3, v___y_4380_);
lean_ctor_set_uint8(v_manifest_4392_, sizeof(void*)*4, v_fixedToolchain_4388_);
lean_inc_ref(v_relManifestFile_4386_);
lean_inc_ref(v_dir_4385_);
v___x_4393_ = l_Lake_joinRelative(v_dir_4385_, v_relManifestFile_4386_);
v___x_4394_ = l_Lake_Manifest_save(v_manifest_4392_, v___x_4393_);
lean_dec_ref(v___x_4393_);
return v___x_4394_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest___boxed(lean_object* v_ws_4402_, lean_object* v_entries_4403_, lean_object* v_a_4404_){
_start:
{
lean_object* v_res_4405_; 
v_res_4405_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(v_ws_4402_, v_entries_4403_);
lean_dec(v_entries_4403_);
lean_dec_ref(v_ws_4402_);
return v_res_4405_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(lean_object* v_pkg_4406_, lean_object* v_as_4407_, size_t v_i_4408_, size_t v_stop_4409_, lean_object* v_b_4410_, lean_object* v___y_4411_, lean_object* v___y_4412_){
_start:
{
lean_object* v_a_4415_; uint8_t v___x_4419_; 
v___x_4419_ = lean_usize_dec_eq(v_i_4408_, v_stop_4409_);
if (v___x_4419_ == 0)
{
lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_6568__overap_4422_; lean_object* v___x_4423_; 
v___x_4420_ = lean_unsigned_to_nat(0u);
v___x_4421_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_6568__overap_4422_ = lean_array_uget_borrowed(v_as_4407_, v_i_4408_);
lean_inc(v___x_6568__overap_4422_);
lean_inc(v___y_4411_);
lean_inc_ref(v_pkg_4406_);
v___x_4423_ = lean_apply_4(v___x_6568__overap_4422_, v_pkg_4406_, v___y_4411_, v___x_4421_, lean_box(0));
if (lean_obj_tag(v___x_4423_) == 0)
{
lean_object* v_a_4424_; lean_object* v_a_4425_; lean_object* v___x_4426_; uint8_t v___x_4427_; 
v_a_4424_ = lean_ctor_get(v___x_4423_, 0);
lean_inc(v_a_4424_);
v_a_4425_ = lean_ctor_get(v___x_4423_, 1);
lean_inc(v_a_4425_);
lean_dec_ref_known(v___x_4423_, 2);
v___x_4426_ = lean_array_get_size(v_a_4425_);
v___x_4427_ = lean_nat_dec_lt(v___x_4420_, v___x_4426_);
if (v___x_4427_ == 0)
{
lean_dec(v_a_4425_);
v_a_4415_ = v_a_4424_;
goto v___jp_4414_;
}
else
{
lean_object* v___x_4428_; size_t v___x_4429_; size_t v___x_4430_; lean_object* v___x_4431_; 
v___x_4428_ = lean_box(0);
v___x_4429_ = ((size_t)0ULL);
v___x_4430_ = lean_usize_of_nat(v___x_4426_);
v___x_4431_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4425_, v___x_4429_, v___x_4430_, v___x_4428_, v___y_4412_);
lean_dec(v_a_4425_);
if (lean_obj_tag(v___x_4431_) == 0)
{
lean_dec_ref_known(v___x_4431_, 1);
v_a_4415_ = v_a_4424_;
goto v___jp_4414_;
}
else
{
lean_dec(v_a_4424_);
lean_dec_ref(v_pkg_4406_);
return v___x_4431_;
}
}
}
else
{
lean_object* v_a_4432_; lean_object* v___x_4433_; uint8_t v___x_4434_; 
lean_dec_ref(v_pkg_4406_);
v_a_4432_ = lean_ctor_get(v___x_4423_, 1);
lean_inc(v_a_4432_);
lean_dec_ref_known(v___x_4423_, 2);
v___x_4433_ = lean_array_get_size(v_a_4432_);
v___x_4434_ = lean_nat_dec_lt(v___x_4420_, v___x_4433_);
if (v___x_4434_ == 0)
{
lean_object* v___x_4435_; lean_object* v___x_4436_; 
lean_dec(v_a_4432_);
v___x_4435_ = lean_box(0);
v___x_4436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4436_, 0, v___x_4435_);
return v___x_4436_;
}
else
{
lean_object* v___x_4437_; size_t v___x_4438_; size_t v___x_4439_; lean_object* v___x_4440_; 
v___x_4437_ = lean_box(0);
v___x_4438_ = ((size_t)0ULL);
v___x_4439_ = lean_usize_of_nat(v___x_4433_);
v___x_4440_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4432_, v___x_4438_, v___x_4439_, v___x_4437_, v___y_4412_);
lean_dec(v_a_4432_);
if (lean_obj_tag(v___x_4440_) == 0)
{
lean_object* v___x_4442_; uint8_t v_isShared_4443_; uint8_t v_isSharedCheck_4447_; 
v_isSharedCheck_4447_ = !lean_is_exclusive(v___x_4440_);
if (v_isSharedCheck_4447_ == 0)
{
lean_object* v_unused_4448_; 
v_unused_4448_ = lean_ctor_get(v___x_4440_, 0);
lean_dec(v_unused_4448_);
v___x_4442_ = v___x_4440_;
v_isShared_4443_ = v_isSharedCheck_4447_;
goto v_resetjp_4441_;
}
else
{
lean_dec(v___x_4440_);
v___x_4442_ = lean_box(0);
v_isShared_4443_ = v_isSharedCheck_4447_;
goto v_resetjp_4441_;
}
v_resetjp_4441_:
{
lean_object* v___x_4445_; 
if (v_isShared_4443_ == 0)
{
lean_ctor_set_tag(v___x_4442_, 1);
lean_ctor_set(v___x_4442_, 0, v___x_4437_);
v___x_4445_ = v___x_4442_;
goto v_reusejp_4444_;
}
else
{
lean_object* v_reuseFailAlloc_4446_; 
v_reuseFailAlloc_4446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4446_, 0, v___x_4437_);
v___x_4445_ = v_reuseFailAlloc_4446_;
goto v_reusejp_4444_;
}
v_reusejp_4444_:
{
return v___x_4445_;
}
}
}
else
{
return v___x_4440_;
}
}
}
}
else
{
lean_object* v___x_4449_; 
lean_dec_ref(v_pkg_4406_);
v___x_4449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4449_, 0, v_b_4410_);
return v___x_4449_;
}
v___jp_4414_:
{
size_t v___x_4416_; size_t v___x_4417_; 
v___x_4416_ = ((size_t)1ULL);
v___x_4417_ = lean_usize_add(v_i_4408_, v___x_4416_);
v_i_4408_ = v___x_4417_;
v_b_4410_ = v_a_4415_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0___boxed(lean_object* v_pkg_4450_, lean_object* v_as_4451_, lean_object* v_i_4452_, lean_object* v_stop_4453_, lean_object* v_b_4454_, lean_object* v___y_4455_, lean_object* v___y_4456_, lean_object* v___y_4457_){
_start:
{
size_t v_i_boxed_4458_; size_t v_stop_boxed_4459_; lean_object* v_res_4460_; 
v_i_boxed_4458_ = lean_unbox_usize(v_i_4452_);
lean_dec(v_i_4452_);
v_stop_boxed_4459_ = lean_unbox_usize(v_stop_4453_);
lean_dec(v_stop_4453_);
v_res_4460_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(v_pkg_4450_, v_as_4451_, v_i_boxed_4458_, v_stop_boxed_4459_, v_b_4454_, v___y_4455_, v___y_4456_);
lean_dec_ref(v___y_4456_);
lean_dec(v___y_4455_);
lean_dec_ref(v_as_4451_);
return v_res_4460_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(lean_object* v_pkg_4462_, lean_object* v_a_4463_, lean_object* v_a_4464_){
_start:
{
lean_object* v_baseName_4466_; lean_object* v_postUpdateHooks_4467_; lean_object* v___x_4468_; lean_object* v___x_4469_; uint8_t v___x_4470_; 
v_baseName_4466_ = lean_ctor_get(v_pkg_4462_, 1);
v_postUpdateHooks_4467_ = lean_ctor_get(v_pkg_4462_, 21);
lean_inc_ref(v_postUpdateHooks_4467_);
v___x_4468_ = lean_array_get_size(v_postUpdateHooks_4467_);
v___x_4469_ = lean_unsigned_to_nat(0u);
v___x_4470_ = lean_nat_dec_eq(v___x_4468_, v___x_4469_);
if (v___x_4470_ == 0)
{
lean_object* v___x_4471_; lean_object* v___x_4472_; lean_object* v___x_4473_; uint8_t v___x_4474_; lean_object* v___x_4475_; lean_object* v___x_4476_; lean_object* v___x_4477_; uint8_t v___x_4478_; 
lean_inc(v_baseName_4466_);
v___x_4471_ = l_Lean_Name_toString(v_baseName_4466_, v___x_4470_);
v___x_4472_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___closed__0));
v___x_4473_ = lean_string_append(v___x_4471_, v___x_4472_);
v___x_4474_ = 1;
v___x_4475_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4475_, 0, v___x_4473_);
lean_ctor_set_uint8(v___x_4475_, sizeof(void*)*1, v___x_4474_);
lean_inc_ref(v_a_4464_);
v___x_4476_ = lean_apply_2(v_a_4464_, v___x_4475_, lean_box(0));
v___x_4477_ = lean_box(0);
v___x_4478_ = lean_nat_dec_lt(v___x_4469_, v___x_4468_);
if (v___x_4478_ == 0)
{
lean_object* v___x_4479_; 
lean_dec_ref(v_postUpdateHooks_4467_);
lean_dec_ref(v_pkg_4462_);
v___x_4479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4479_, 0, v___x_4477_);
return v___x_4479_;
}
else
{
size_t v___x_4480_; size_t v___x_4481_; lean_object* v___x_4482_; 
v___x_4480_ = ((size_t)0ULL);
v___x_4481_ = lean_usize_of_nat(v___x_4468_);
v___x_4482_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(v_pkg_4462_, v_postUpdateHooks_4467_, v___x_4480_, v___x_4481_, v___x_4477_, v_a_4463_, v_a_4464_);
lean_dec_ref(v_postUpdateHooks_4467_);
return v___x_4482_;
}
}
else
{
lean_object* v___x_4483_; lean_object* v___x_4484_; 
lean_dec_ref(v_postUpdateHooks_4467_);
lean_dec_ref(v_pkg_4462_);
v___x_4483_ = lean_box(0);
v___x_4484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4484_, 0, v___x_4483_);
return v___x_4484_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___boxed(lean_object* v_pkg_4485_, lean_object* v_a_4486_, lean_object* v_a_4487_, lean_object* v_a_4488_){
_start:
{
lean_object* v_res_4489_; 
v_res_4489_ = l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(v_pkg_4485_, v_a_4486_, v_a_4487_);
lean_dec_ref(v_a_4487_);
lean_dec(v_a_4486_);
return v_res_4489_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(lean_object* v_a_4490_, lean_object* v_ws_4491_, lean_object* v_toUpdate_4492_, lean_object* v_leanOpts_4493_, uint8_t v_updateToolchain_4494_){
_start:
{
lean_object* v___x_4496_; lean_object* v___x_4497_; 
v___x_4496_ = lean_box(1);
v___x_4497_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_4490_, v_ws_4491_, v_toUpdate_4492_, v___x_4496_);
if (lean_obj_tag(v___x_4497_) == 0)
{
lean_object* v_a_4498_; lean_object* v_snd_4499_; lean_object* v_packages_4500_; lean_object* v___x_4501_; lean_object* v___x_4502_; lean_object* v_baseName_4503_; lean_object* v_depConfigs_4504_; lean_object* v___f_4505_; lean_object* v___x_4506_; lean_object* v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; 
v_a_4498_ = lean_ctor_get(v___x_4497_, 0);
lean_inc(v_a_4498_);
lean_dec_ref_known(v___x_4497_, 1);
v_snd_4499_ = lean_ctor_get(v_a_4498_, 1);
lean_inc(v_snd_4499_);
lean_dec(v_a_4498_);
v_packages_4500_ = lean_ctor_get(v_ws_4491_, 4);
v___x_4501_ = lean_unsigned_to_nat(0u);
v___x_4502_ = lean_array_fget_borrowed(v_packages_4500_, v___x_4501_);
v_baseName_4503_ = lean_ctor_get(v___x_4502_, 1);
v_depConfigs_4504_ = lean_ctor_get(v___x_4502_, 12);
lean_inc(v___x_4502_);
lean_inc_ref(v_ws_4491_);
lean_inc(v_baseName_4503_);
v___f_4505_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed), 7, 3);
lean_closure_set(v___f_4505_, 0, v_baseName_4503_);
lean_closure_set(v___f_4505_, 1, v_ws_4491_);
lean_closure_set(v___f_4505_, 2, v___x_4502_);
v___x_4506_ = lean_array_get_size(v_depConfigs_4504_);
lean_inc_ref(v_depConfigs_4504_);
v___x_4507_ = l_Array_reverse___redArg(v_depConfigs_4504_);
v___x_4508_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0));
v___x_4509_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v___x_4506_, v___f_4505_, v___x_4507_, v___x_4501_, v___x_4508_, v_snd_4499_, v_a_4490_);
if (lean_obj_tag(v___x_4509_) == 0)
{
lean_object* v_a_4510_; lean_object* v_fst_4511_; lean_object* v_snd_4512_; lean_object* v___x_4514_; uint8_t v_isShared_4515_; uint8_t v_isSharedCheck_4587_; 
v_a_4510_ = lean_ctor_get(v___x_4509_, 0);
lean_inc(v_a_4510_);
lean_dec_ref_known(v___x_4509_, 1);
v_fst_4511_ = lean_ctor_get(v_a_4510_, 0);
v_snd_4512_ = lean_ctor_get(v_a_4510_, 1);
v_isSharedCheck_4587_ = !lean_is_exclusive(v_a_4510_);
if (v_isSharedCheck_4587_ == 0)
{
v___x_4514_ = v_a_4510_;
v_isShared_4515_ = v_isSharedCheck_4587_;
goto v_resetjp_4513_;
}
else
{
lean_inc(v_snd_4512_);
lean_inc(v_fst_4511_);
lean_dec(v_a_4510_);
v___x_4514_ = lean_box(0);
v_isShared_4515_ = v_isSharedCheck_4587_;
goto v_resetjp_4513_;
}
v_resetjp_4513_:
{
lean_object* v___y_4517_; 
if (v_updateToolchain_4494_ == 0)
{
v___y_4517_ = v_a_4490_;
goto v___jp_4516_;
}
else
{
lean_object* v___x_4578_; 
lean_inc_ref(v_ws_4491_);
v___x_4578_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_4490_, v_ws_4491_, v_fst_4511_);
if (lean_obj_tag(v___x_4578_) == 0)
{
lean_dec_ref_known(v___x_4578_, 1);
v___y_4517_ = v_a_4490_;
goto v___jp_4516_;
}
else
{
lean_object* v_a_4579_; lean_object* v___x_4581_; uint8_t v_isShared_4582_; uint8_t v_isSharedCheck_4586_; 
lean_del_object(v___x_4514_);
lean_dec(v_snd_4512_);
lean_dec(v_fst_4511_);
lean_dec_ref(v___x_4507_);
lean_dec_ref(v_leanOpts_4493_);
lean_dec_ref(v_ws_4491_);
v_a_4579_ = lean_ctor_get(v___x_4578_, 0);
v_isSharedCheck_4586_ = !lean_is_exclusive(v___x_4578_);
if (v_isSharedCheck_4586_ == 0)
{
v___x_4581_ = v___x_4578_;
v_isShared_4582_ = v_isSharedCheck_4586_;
goto v_resetjp_4580_;
}
else
{
lean_inc(v_a_4579_);
lean_dec(v___x_4578_);
v___x_4581_ = lean_box(0);
v_isShared_4582_ = v_isSharedCheck_4586_;
goto v_resetjp_4580_;
}
v_resetjp_4580_:
{
lean_object* v___x_4584_; 
if (v_isShared_4582_ == 0)
{
v___x_4584_ = v___x_4581_;
goto v_reusejp_4583_;
}
else
{
lean_object* v_reuseFailAlloc_4585_; 
v_reuseFailAlloc_4585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4585_, 0, v_a_4579_);
v___x_4584_ = v_reuseFailAlloc_4585_;
goto v_reusejp_4583_;
}
v_reusejp_4583_:
{
return v___x_4584_;
}
}
}
}
v___jp_4516_:
{
lean_object* v___x_4518_; lean_object* v___x_4519_; 
v___x_4518_ = lean_array_get_size(v_packages_4500_);
lean_inc_ref(v_leanOpts_4493_);
v___x_4519_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v___x_4506_, v_fst_4511_, v___x_4507_, v_leanOpts_4493_, v___x_4501_, v_ws_4491_, v_snd_4512_, v___y_4517_);
lean_dec_ref(v___x_4507_);
lean_dec(v_fst_4511_);
if (lean_obj_tag(v___x_4519_) == 0)
{
lean_object* v_a_4520_; lean_object* v___x_4522_; uint8_t v_isShared_4523_; uint8_t v_isSharedCheck_4569_; 
v_a_4520_ = lean_ctor_get(v___x_4519_, 0);
v_isSharedCheck_4569_ = !lean_is_exclusive(v___x_4519_);
if (v_isSharedCheck_4569_ == 0)
{
v___x_4522_ = v___x_4519_;
v_isShared_4523_ = v_isSharedCheck_4569_;
goto v_resetjp_4521_;
}
else
{
lean_inc(v_a_4520_);
lean_dec(v___x_4519_);
v___x_4522_ = lean_box(0);
v_isShared_4523_ = v_isSharedCheck_4569_;
goto v_resetjp_4521_;
}
v_resetjp_4521_:
{
lean_object* v_fst_4524_; lean_object* v_snd_4525_; lean_object* v___x_4527_; uint8_t v_isShared_4528_; uint8_t v_isSharedCheck_4568_; 
v_fst_4524_ = lean_ctor_get(v_a_4520_, 0);
v_snd_4525_ = lean_ctor_get(v_a_4520_, 1);
v_isSharedCheck_4568_ = !lean_is_exclusive(v_a_4520_);
if (v_isSharedCheck_4568_ == 0)
{
v___x_4527_ = v_a_4520_;
v_isShared_4528_ = v_isSharedCheck_4568_;
goto v_resetjp_4526_;
}
else
{
lean_inc(v_snd_4525_);
lean_inc(v_fst_4524_);
lean_dec(v_a_4520_);
v___x_4527_ = lean_box(0);
v_isShared_4528_ = v_isSharedCheck_4568_;
goto v_resetjp_4526_;
}
v_resetjp_4526_:
{
lean_object* v_packages_4529_; lean_object* v___x_4530_; lean_object* v___x_4531_; lean_object* v___x_4532_; lean_object* v___x_4534_; 
v_packages_4529_ = lean_ctor_get(v_fst_4524_, 4);
v___x_4530_ = lean_array_get_size(v_packages_4529_);
v___x_4531_ = lean_array_fget(v_packages_4529_, v___x_4501_);
v___x_4532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4532_, 0, v___x_4518_);
if (v_isShared_4515_ == 0)
{
lean_ctor_set(v___x_4514_, 1, v___x_4530_);
lean_ctor_set(v___x_4514_, 0, v___x_4532_);
v___x_4534_ = v___x_4514_;
goto v_reusejp_4533_;
}
else
{
lean_object* v_reuseFailAlloc_4567_; 
v_reuseFailAlloc_4567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4567_, 0, v___x_4532_);
lean_ctor_set(v_reuseFailAlloc_4567_, 1, v___x_4530_);
v___x_4534_ = v_reuseFailAlloc_4567_;
goto v_reusejp_4533_;
}
v_reusejp_4533_:
{
lean_object* v___x_4535_; lean_object* v___x_4536_; uint8_t v___x_4537_; 
v___x_4535_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v___x_4534_, v___x_4508_);
v___x_4536_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_fst_4524_, v___x_4531_, v___x_4535_);
v___x_4537_ = lean_nat_dec_eq(v___x_4518_, v___x_4530_);
if (v___x_4537_ == 0)
{
uint8_t v___x_4538_; lean_object* v___x_4539_; lean_object* v___x_4540_; lean_object* v___x_4541_; 
lean_del_object(v___x_4527_);
lean_del_object(v___x_4522_);
v___x_4538_ = 1;
v___x_4539_ = lean_unsigned_to_nat(1u);
v___x_4540_ = lean_nat_add(v___x_4518_, v___x_4539_);
v___x_4541_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_4493_, v___x_4538_, v___x_4536_, v___x_4518_, v___x_4540_, v_snd_4525_, v___y_4517_);
if (lean_obj_tag(v___x_4541_) == 0)
{
lean_object* v_a_4542_; lean_object* v___x_4544_; uint8_t v_isShared_4545_; uint8_t v_isSharedCheck_4559_; 
v_a_4542_ = lean_ctor_get(v___x_4541_, 0);
v_isSharedCheck_4559_ = !lean_is_exclusive(v___x_4541_);
if (v_isSharedCheck_4559_ == 0)
{
v___x_4544_ = v___x_4541_;
v_isShared_4545_ = v_isSharedCheck_4559_;
goto v_resetjp_4543_;
}
else
{
lean_inc(v_a_4542_);
lean_dec(v___x_4541_);
v___x_4544_ = lean_box(0);
v_isShared_4545_ = v_isSharedCheck_4559_;
goto v_resetjp_4543_;
}
v_resetjp_4543_:
{
lean_object* v_fst_4546_; lean_object* v_snd_4547_; lean_object* v___x_4549_; uint8_t v_isShared_4550_; uint8_t v_isSharedCheck_4558_; 
v_fst_4546_ = lean_ctor_get(v_a_4542_, 0);
v_snd_4547_ = lean_ctor_get(v_a_4542_, 1);
v_isSharedCheck_4558_ = !lean_is_exclusive(v_a_4542_);
if (v_isSharedCheck_4558_ == 0)
{
v___x_4549_ = v_a_4542_;
v_isShared_4550_ = v_isSharedCheck_4558_;
goto v_resetjp_4548_;
}
else
{
lean_inc(v_snd_4547_);
lean_inc(v_fst_4546_);
lean_dec(v_a_4542_);
v___x_4549_ = lean_box(0);
v_isShared_4550_ = v_isSharedCheck_4558_;
goto v_resetjp_4548_;
}
v_resetjp_4548_:
{
lean_object* v___x_4551_; lean_object* v___x_4553_; 
v___x_4551_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v_fst_4546_);
if (v_isShared_4550_ == 0)
{
lean_ctor_set(v___x_4549_, 0, v___x_4551_);
v___x_4553_ = v___x_4549_;
goto v_reusejp_4552_;
}
else
{
lean_object* v_reuseFailAlloc_4557_; 
v_reuseFailAlloc_4557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4557_, 0, v___x_4551_);
lean_ctor_set(v_reuseFailAlloc_4557_, 1, v_snd_4547_);
v___x_4553_ = v_reuseFailAlloc_4557_;
goto v_reusejp_4552_;
}
v_reusejp_4552_:
{
lean_object* v___x_4555_; 
if (v_isShared_4545_ == 0)
{
lean_ctor_set(v___x_4544_, 0, v___x_4553_);
v___x_4555_ = v___x_4544_;
goto v_reusejp_4554_;
}
else
{
lean_object* v_reuseFailAlloc_4556_; 
v_reuseFailAlloc_4556_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4556_, 0, v___x_4553_);
v___x_4555_ = v_reuseFailAlloc_4556_;
goto v_reusejp_4554_;
}
v_reusejp_4554_:
{
return v___x_4555_;
}
}
}
}
}
else
{
return v___x_4541_;
}
}
else
{
lean_object* v___x_4560_; lean_object* v___x_4562_; 
lean_dec_ref(v_leanOpts_4493_);
v___x_4560_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v___x_4536_);
if (v_isShared_4528_ == 0)
{
lean_ctor_set(v___x_4527_, 0, v___x_4560_);
v___x_4562_ = v___x_4527_;
goto v_reusejp_4561_;
}
else
{
lean_object* v_reuseFailAlloc_4566_; 
v_reuseFailAlloc_4566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4566_, 0, v___x_4560_);
lean_ctor_set(v_reuseFailAlloc_4566_, 1, v_snd_4525_);
v___x_4562_ = v_reuseFailAlloc_4566_;
goto v_reusejp_4561_;
}
v_reusejp_4561_:
{
lean_object* v___x_4564_; 
if (v_isShared_4523_ == 0)
{
lean_ctor_set(v___x_4522_, 0, v___x_4562_);
v___x_4564_ = v___x_4522_;
goto v_reusejp_4563_;
}
else
{
lean_object* v_reuseFailAlloc_4565_; 
v_reuseFailAlloc_4565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4565_, 0, v___x_4562_);
v___x_4564_ = v_reuseFailAlloc_4565_;
goto v_reusejp_4563_;
}
v_reusejp_4563_:
{
return v___x_4564_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4570_; lean_object* v___x_4572_; uint8_t v_isShared_4573_; uint8_t v_isSharedCheck_4577_; 
lean_del_object(v___x_4514_);
lean_dec_ref(v_leanOpts_4493_);
v_a_4570_ = lean_ctor_get(v___x_4519_, 0);
v_isSharedCheck_4577_ = !lean_is_exclusive(v___x_4519_);
if (v_isSharedCheck_4577_ == 0)
{
v___x_4572_ = v___x_4519_;
v_isShared_4573_ = v_isSharedCheck_4577_;
goto v_resetjp_4571_;
}
else
{
lean_inc(v_a_4570_);
lean_dec(v___x_4519_);
v___x_4572_ = lean_box(0);
v_isShared_4573_ = v_isSharedCheck_4577_;
goto v_resetjp_4571_;
}
v_resetjp_4571_:
{
lean_object* v___x_4575_; 
if (v_isShared_4573_ == 0)
{
v___x_4575_ = v___x_4572_;
goto v_reusejp_4574_;
}
else
{
lean_object* v_reuseFailAlloc_4576_; 
v_reuseFailAlloc_4576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4576_, 0, v_a_4570_);
v___x_4575_ = v_reuseFailAlloc_4576_;
goto v_reusejp_4574_;
}
v_reusejp_4574_:
{
return v___x_4575_;
}
}
}
}
}
}
else
{
lean_object* v_a_4588_; lean_object* v___x_4590_; uint8_t v_isShared_4591_; uint8_t v_isSharedCheck_4595_; 
lean_dec_ref(v___x_4507_);
lean_dec_ref(v_leanOpts_4493_);
lean_dec_ref(v_ws_4491_);
v_a_4588_ = lean_ctor_get(v___x_4509_, 0);
v_isSharedCheck_4595_ = !lean_is_exclusive(v___x_4509_);
if (v_isSharedCheck_4595_ == 0)
{
v___x_4590_ = v___x_4509_;
v_isShared_4591_ = v_isSharedCheck_4595_;
goto v_resetjp_4589_;
}
else
{
lean_inc(v_a_4588_);
lean_dec(v___x_4509_);
v___x_4590_ = lean_box(0);
v_isShared_4591_ = v_isSharedCheck_4595_;
goto v_resetjp_4589_;
}
v_resetjp_4589_:
{
lean_object* v___x_4593_; 
if (v_isShared_4591_ == 0)
{
v___x_4593_ = v___x_4590_;
goto v_reusejp_4592_;
}
else
{
lean_object* v_reuseFailAlloc_4594_; 
v_reuseFailAlloc_4594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4594_, 0, v_a_4588_);
v___x_4593_ = v_reuseFailAlloc_4594_;
goto v_reusejp_4592_;
}
v_reusejp_4592_:
{
return v___x_4593_;
}
}
}
}
else
{
lean_object* v_a_4596_; lean_object* v___x_4598_; uint8_t v_isShared_4599_; uint8_t v_isSharedCheck_4603_; 
lean_dec_ref(v_leanOpts_4493_);
lean_dec_ref(v_ws_4491_);
v_a_4596_ = lean_ctor_get(v___x_4497_, 0);
v_isSharedCheck_4603_ = !lean_is_exclusive(v___x_4497_);
if (v_isSharedCheck_4603_ == 0)
{
v___x_4598_ = v___x_4497_;
v_isShared_4599_ = v_isSharedCheck_4603_;
goto v_resetjp_4597_;
}
else
{
lean_inc(v_a_4596_);
lean_dec(v___x_4497_);
v___x_4598_ = lean_box(0);
v_isShared_4599_ = v_isSharedCheck_4603_;
goto v_resetjp_4597_;
}
v_resetjp_4597_:
{
lean_object* v___x_4601_; 
if (v_isShared_4599_ == 0)
{
v___x_4601_ = v___x_4598_;
goto v_reusejp_4600_;
}
else
{
lean_object* v_reuseFailAlloc_4602_; 
v_reuseFailAlloc_4602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4602_, 0, v_a_4596_);
v___x_4601_ = v_reuseFailAlloc_4602_;
goto v_reusejp_4600_;
}
v_reusejp_4600_:
{
return v___x_4601_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0___boxed(lean_object* v_a_4604_, lean_object* v_ws_4605_, lean_object* v_toUpdate_4606_, lean_object* v_leanOpts_4607_, lean_object* v_updateToolchain_4608_, lean_object* v_a_4609_){
_start:
{
uint8_t v_updateToolchain_boxed_4610_; lean_object* v_res_4611_; 
v_updateToolchain_boxed_4610_ = lean_unbox(v_updateToolchain_4608_);
v_res_4611_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(v_a_4604_, v_ws_4605_, v_toUpdate_4606_, v_leanOpts_4607_, v_updateToolchain_boxed_4610_);
lean_dec_ref(v_a_4604_);
return v_res_4611_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(lean_object* v_as_4612_, size_t v_i_4613_, size_t v_stop_4614_, lean_object* v_b_4615_, lean_object* v___y_4616_, lean_object* v___y_4617_){
_start:
{
uint8_t v___x_4619_; 
v___x_4619_ = lean_usize_dec_eq(v_i_4613_, v_stop_4614_);
if (v___x_4619_ == 0)
{
lean_object* v___x_4620_; lean_object* v___x_4621_; 
v___x_4620_ = lean_array_uget_borrowed(v_as_4612_, v_i_4613_);
lean_inc(v___x_4620_);
v___x_4621_ = l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(v___x_4620_, v___y_4616_, v___y_4617_);
if (lean_obj_tag(v___x_4621_) == 0)
{
lean_object* v_a_4622_; size_t v___x_4623_; size_t v___x_4624_; 
v_a_4622_ = lean_ctor_get(v___x_4621_, 0);
lean_inc(v_a_4622_);
lean_dec_ref_known(v___x_4621_, 1);
v___x_4623_ = ((size_t)1ULL);
v___x_4624_ = lean_usize_add(v_i_4613_, v___x_4623_);
v_i_4613_ = v___x_4624_;
v_b_4615_ = v_a_4622_;
goto _start;
}
else
{
return v___x_4621_;
}
}
else
{
lean_object* v___x_4626_; 
v___x_4626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4626_, 0, v_b_4615_);
return v___x_4626_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1___boxed(lean_object* v_as_4627_, lean_object* v_i_4628_, lean_object* v_stop_4629_, lean_object* v_b_4630_, lean_object* v___y_4631_, lean_object* v___y_4632_, lean_object* v___y_4633_){
_start:
{
size_t v_i_boxed_4634_; size_t v_stop_boxed_4635_; lean_object* v_res_4636_; 
v_i_boxed_4634_ = lean_unbox_usize(v_i_4628_);
lean_dec(v_i_4628_);
v_stop_boxed_4635_ = lean_unbox_usize(v_stop_4629_);
lean_dec(v_stop_4629_);
v_res_4636_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(v_as_4627_, v_i_boxed_4634_, v_stop_boxed_4635_, v_b_4630_, v___y_4631_, v___y_4632_);
lean_dec_ref(v___y_4632_);
lean_dec(v___y_4631_);
lean_dec_ref(v_as_4627_);
return v_res_4636_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_updateAndMaterialize(lean_object* v_ws_4637_, lean_object* v_toUpdate_4638_, lean_object* v_leanOpts_4639_, uint8_t v_updateToolchain_4640_, lean_object* v_a_4641_){
_start:
{
lean_object* v___x_4643_; 
v___x_4643_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(v_a_4641_, v_ws_4637_, v_toUpdate_4638_, v_leanOpts_4639_, v_updateToolchain_4640_);
if (lean_obj_tag(v___x_4643_) == 0)
{
lean_object* v_a_4644_; lean_object* v_fst_4645_; lean_object* v_snd_4646_; lean_object* v___x_4647_; 
v_a_4644_ = lean_ctor_get(v___x_4643_, 0);
lean_inc(v_a_4644_);
lean_dec_ref_known(v___x_4643_, 1);
v_fst_4645_ = lean_ctor_get(v_a_4644_, 0);
lean_inc(v_fst_4645_);
v_snd_4646_ = lean_ctor_get(v_a_4644_, 1);
lean_inc(v_snd_4646_);
lean_dec(v_a_4644_);
v___x_4647_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(v_fst_4645_, v_snd_4646_);
lean_dec(v_snd_4646_);
if (lean_obj_tag(v___x_4647_) == 0)
{
lean_object* v___x_4649_; uint8_t v_isShared_4650_; uint8_t v_isSharedCheck_4678_; 
v_isSharedCheck_4678_ = !lean_is_exclusive(v___x_4647_);
if (v_isSharedCheck_4678_ == 0)
{
lean_object* v_unused_4679_; 
v_unused_4679_ = lean_ctor_get(v___x_4647_, 0);
lean_dec(v_unused_4679_);
v___x_4649_ = v___x_4647_;
v_isShared_4650_ = v_isSharedCheck_4678_;
goto v_resetjp_4648_;
}
else
{
lean_dec(v___x_4647_);
v___x_4649_ = lean_box(0);
v_isShared_4650_ = v_isSharedCheck_4678_;
goto v_resetjp_4648_;
}
v_resetjp_4648_:
{
lean_object* v_packages_4651_; lean_object* v___x_4652_; lean_object* v___x_4653_; uint8_t v___x_4654_; 
v_packages_4651_ = lean_ctor_get(v_fst_4645_, 4);
v___x_4652_ = lean_unsigned_to_nat(0u);
v___x_4653_ = lean_array_get_size(v_packages_4651_);
v___x_4654_ = lean_nat_dec_lt(v___x_4652_, v___x_4653_);
if (v___x_4654_ == 0)
{
lean_object* v___x_4656_; 
if (v_isShared_4650_ == 0)
{
lean_ctor_set(v___x_4649_, 0, v_fst_4645_);
v___x_4656_ = v___x_4649_;
goto v_reusejp_4655_;
}
else
{
lean_object* v_reuseFailAlloc_4657_; 
v_reuseFailAlloc_4657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4657_, 0, v_fst_4645_);
v___x_4656_ = v_reuseFailAlloc_4657_;
goto v_reusejp_4655_;
}
v_reusejp_4655_:
{
return v___x_4656_;
}
}
else
{
lean_object* v___x_4658_; size_t v___x_4659_; size_t v___x_4660_; lean_object* v___x_4661_; 
lean_del_object(v___x_4649_);
v___x_4658_ = lean_box(0);
v___x_4659_ = ((size_t)0ULL);
v___x_4660_ = lean_usize_of_nat(v___x_4653_);
v___x_4661_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(v_packages_4651_, v___x_4659_, v___x_4660_, v___x_4658_, v_fst_4645_, v_a_4641_);
if (lean_obj_tag(v___x_4661_) == 0)
{
lean_object* v___x_4663_; uint8_t v_isShared_4664_; uint8_t v_isSharedCheck_4668_; 
v_isSharedCheck_4668_ = !lean_is_exclusive(v___x_4661_);
if (v_isSharedCheck_4668_ == 0)
{
lean_object* v_unused_4669_; 
v_unused_4669_ = lean_ctor_get(v___x_4661_, 0);
lean_dec(v_unused_4669_);
v___x_4663_ = v___x_4661_;
v_isShared_4664_ = v_isSharedCheck_4668_;
goto v_resetjp_4662_;
}
else
{
lean_dec(v___x_4661_);
v___x_4663_ = lean_box(0);
v_isShared_4664_ = v_isSharedCheck_4668_;
goto v_resetjp_4662_;
}
v_resetjp_4662_:
{
lean_object* v___x_4666_; 
if (v_isShared_4664_ == 0)
{
lean_ctor_set(v___x_4663_, 0, v_fst_4645_);
v___x_4666_ = v___x_4663_;
goto v_reusejp_4665_;
}
else
{
lean_object* v_reuseFailAlloc_4667_; 
v_reuseFailAlloc_4667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4667_, 0, v_fst_4645_);
v___x_4666_ = v_reuseFailAlloc_4667_;
goto v_reusejp_4665_;
}
v_reusejp_4665_:
{
return v___x_4666_;
}
}
}
else
{
lean_object* v_a_4670_; lean_object* v___x_4672_; uint8_t v_isShared_4673_; uint8_t v_isSharedCheck_4677_; 
lean_dec(v_fst_4645_);
v_a_4670_ = lean_ctor_get(v___x_4661_, 0);
v_isSharedCheck_4677_ = !lean_is_exclusive(v___x_4661_);
if (v_isSharedCheck_4677_ == 0)
{
v___x_4672_ = v___x_4661_;
v_isShared_4673_ = v_isSharedCheck_4677_;
goto v_resetjp_4671_;
}
else
{
lean_inc(v_a_4670_);
lean_dec(v___x_4661_);
v___x_4672_ = lean_box(0);
v_isShared_4673_ = v_isSharedCheck_4677_;
goto v_resetjp_4671_;
}
v_resetjp_4671_:
{
lean_object* v___x_4675_; 
if (v_isShared_4673_ == 0)
{
v___x_4675_ = v___x_4672_;
goto v_reusejp_4674_;
}
else
{
lean_object* v_reuseFailAlloc_4676_; 
v_reuseFailAlloc_4676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4676_, 0, v_a_4670_);
v___x_4675_ = v_reuseFailAlloc_4676_;
goto v_reusejp_4674_;
}
v_reusejp_4674_:
{
return v___x_4675_;
}
}
}
}
}
}
else
{
lean_object* v_a_4680_; lean_object* v___x_4682_; uint8_t v_isShared_4683_; uint8_t v_isSharedCheck_4692_; 
lean_dec(v_fst_4645_);
v_a_4680_ = lean_ctor_get(v___x_4647_, 0);
v_isSharedCheck_4692_ = !lean_is_exclusive(v___x_4647_);
if (v_isSharedCheck_4692_ == 0)
{
v___x_4682_ = v___x_4647_;
v_isShared_4683_ = v_isSharedCheck_4692_;
goto v_resetjp_4681_;
}
else
{
lean_inc(v_a_4680_);
lean_dec(v___x_4647_);
v___x_4682_ = lean_box(0);
v_isShared_4683_ = v_isSharedCheck_4692_;
goto v_resetjp_4681_;
}
v_resetjp_4681_:
{
lean_object* v___x_4684_; uint8_t v___x_4685_; lean_object* v___x_4686_; lean_object* v___x_4687_; lean_object* v___x_4688_; lean_object* v___x_4690_; 
v___x_4684_ = lean_io_error_to_string(v_a_4680_);
v___x_4685_ = 3;
v___x_4686_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4686_, 0, v___x_4684_);
lean_ctor_set_uint8(v___x_4686_, sizeof(void*)*1, v___x_4685_);
lean_inc_ref(v_a_4641_);
v___x_4687_ = lean_apply_2(v_a_4641_, v___x_4686_, lean_box(0));
v___x_4688_ = lean_box(0);
if (v_isShared_4683_ == 0)
{
lean_ctor_set(v___x_4682_, 0, v___x_4688_);
v___x_4690_ = v___x_4682_;
goto v_reusejp_4689_;
}
else
{
lean_object* v_reuseFailAlloc_4691_; 
v_reuseFailAlloc_4691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4691_, 0, v___x_4688_);
v___x_4690_ = v_reuseFailAlloc_4691_;
goto v_reusejp_4689_;
}
v_reusejp_4689_:
{
return v___x_4690_;
}
}
}
}
else
{
lean_object* v_a_4693_; lean_object* v___x_4695_; uint8_t v_isShared_4696_; uint8_t v_isSharedCheck_4700_; 
v_a_4693_ = lean_ctor_get(v___x_4643_, 0);
v_isSharedCheck_4700_ = !lean_is_exclusive(v___x_4643_);
if (v_isSharedCheck_4700_ == 0)
{
v___x_4695_ = v___x_4643_;
v_isShared_4696_ = v_isSharedCheck_4700_;
goto v_resetjp_4694_;
}
else
{
lean_inc(v_a_4693_);
lean_dec(v___x_4643_);
v___x_4695_ = lean_box(0);
v_isShared_4696_ = v_isSharedCheck_4700_;
goto v_resetjp_4694_;
}
v_resetjp_4694_:
{
lean_object* v___x_4698_; 
if (v_isShared_4696_ == 0)
{
v___x_4698_ = v___x_4695_;
goto v_reusejp_4697_;
}
else
{
lean_object* v_reuseFailAlloc_4699_; 
v_reuseFailAlloc_4699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4699_, 0, v_a_4693_);
v___x_4698_ = v_reuseFailAlloc_4699_;
goto v_reusejp_4697_;
}
v_reusejp_4697_:
{
return v___x_4698_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_updateAndMaterialize___boxed(lean_object* v_ws_4701_, lean_object* v_toUpdate_4702_, lean_object* v_leanOpts_4703_, lean_object* v_updateToolchain_4704_, lean_object* v_a_4705_, lean_object* v_a_4706_){
_start:
{
uint8_t v_updateToolchain_boxed_4707_; lean_object* v_res_4708_; 
v_updateToolchain_boxed_4707_ = lean_unbox(v_updateToolchain_4704_);
v_res_4708_ = l_Lake_Workspace_updateAndMaterialize(v_ws_4701_, v_toUpdate_4702_, v_leanOpts_4703_, v_updateToolchain_boxed_4707_, v_a_4705_);
lean_dec_ref(v_a_4705_);
return v_res_4708_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(lean_object* v_name_4713_, lean_object* v_what_4714_, lean_object* v___y_4715_){
_start:
{
lean_object* v___x_4717_; lean_object* v___x_4718_; lean_object* v___x_4719_; lean_object* v___x_4720_; uint8_t v___x_4721_; lean_object* v___x_4722_; lean_object* v___x_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; lean_object* v___x_4726_; lean_object* v___x_4727_; lean_object* v___x_4728_; uint8_t v___x_4729_; lean_object* v___x_4730_; lean_object* v___x_4731_; lean_object* v___x_4732_; 
v___x_4717_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__0));
v___x_4718_ = lean_string_append(v___x_4717_, v_what_4714_);
v___x_4719_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__1));
v___x_4720_ = lean_string_append(v___x_4718_, v___x_4719_);
v___x_4721_ = 1;
v___x_4722_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4713_, v___x_4721_);
v___x_4723_ = lean_string_append(v___x_4720_, v___x_4722_);
v___x_4724_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__2));
v___x_4725_ = lean_string_append(v___x_4723_, v___x_4724_);
v___x_4726_ = lean_string_append(v___x_4725_, v___x_4722_);
lean_dec_ref(v___x_4722_);
v___x_4727_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__3));
v___x_4728_ = lean_string_append(v___x_4726_, v___x_4727_);
v___x_4729_ = 2;
v___x_4730_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4730_, 0, v___x_4728_);
lean_ctor_set_uint8(v___x_4730_, sizeof(void*)*1, v___x_4729_);
lean_inc_ref(v___y_4715_);
v___x_4731_ = lean_apply_2(v___y_4715_, v___x_4730_, lean_box(0));
v___x_4732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4732_, 0, v___x_4731_);
return v___x_4732_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___boxed(lean_object* v_name_4733_, lean_object* v_what_4734_, lean_object* v___y_4735_, lean_object* v___y_4736_){
_start:
{
lean_object* v_res_4737_; 
v_res_4737_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4733_, v_what_4734_, v___y_4735_);
lean_dec_ref(v___y_4735_);
lean_dec_ref(v_what_4734_);
return v_res_4737_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(lean_object* v_pkgEntries_4741_, lean_object* v_as_4742_, size_t v_i_4743_, size_t v_stop_4744_, lean_object* v_b_4745_, lean_object* v___y_4746_){
_start:
{
lean_object* v_a_4749_; lean_object* v___y_4754_; uint8_t v___x_4756_; 
v___x_4756_ = lean_usize_dec_eq(v_i_4743_, v_stop_4744_);
if (v___x_4756_ == 0)
{
lean_object* v___x_4757_; lean_object* v_src_x3f_4758_; 
v___x_4757_ = lean_array_uget_borrowed(v_as_4742_, v_i_4743_);
v_src_x3f_4758_ = lean_ctor_get(v___x_4757_, 3);
if (lean_obj_tag(v_src_x3f_4758_) == 1)
{
lean_object* v_name_4759_; lean_object* v_val_4760_; lean_object* v___x_4761_; 
v_name_4759_ = lean_ctor_get(v___x_4757_, 0);
v_val_4760_ = lean_ctor_get(v_src_x3f_4758_, 0);
v___x_4761_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_pkgEntries_4741_, v_name_4759_);
if (lean_obj_tag(v___x_4761_) == 1)
{
lean_object* v_val_4762_; lean_object* v___y_4764_; 
v_val_4762_ = lean_ctor_get(v___x_4761_, 0);
lean_inc(v_val_4762_);
lean_dec_ref_known(v___x_4761_, 1);
if (lean_obj_tag(v_val_4760_) == 0)
{
lean_object* v_src_4767_; 
v_src_4767_ = lean_ctor_get(v_val_4762_, 4);
lean_inc_ref(v_src_4767_);
lean_dec(v_val_4762_);
if (lean_obj_tag(v_src_4767_) == 0)
{
lean_object* v___x_4768_; 
lean_dec_ref_known(v_src_4767_, 1);
v___x_4768_ = lean_box(0);
v_a_4749_ = v___x_4768_;
goto v___jp_4748_;
}
else
{
lean_dec_ref(v_src_4767_);
v___y_4764_ = v___y_4746_;
goto v___jp_4763_;
}
}
else
{
lean_object* v_src_4769_; 
v_src_4769_ = lean_ctor_get(v_val_4762_, 4);
lean_inc_ref(v_src_4769_);
lean_dec(v_val_4762_);
if (lean_obj_tag(v_src_4769_) == 1)
{
lean_object* v_url_4770_; lean_object* v_rev_4771_; lean_object* v_url_4772_; lean_object* v_inputRev_x3f_4773_; lean_object* v___y_4775_; uint8_t v___x_4781_; 
v_url_4770_ = lean_ctor_get(v_val_4760_, 0);
v_rev_4771_ = lean_ctor_get(v_val_4760_, 1);
v_url_4772_ = lean_ctor_get(v_src_4769_, 0);
lean_inc_ref(v_url_4772_);
v_inputRev_x3f_4773_ = lean_ctor_get(v_src_4769_, 2);
lean_inc(v_inputRev_x3f_4773_);
lean_dec_ref_known(v_src_4769_, 4);
v___x_4781_ = lean_string_dec_eq(v_url_4770_, v_url_4772_);
lean_dec_ref(v_url_4772_);
if (v___x_4781_ == 0)
{
lean_object* v___x_4782_; lean_object* v___x_4783_; 
v___x_4782_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__2));
lean_inc(v_name_4759_);
v___x_4783_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4759_, v___x_4782_, v___y_4746_);
if (lean_obj_tag(v___x_4783_) == 0)
{
lean_dec_ref_known(v___x_4783_, 1);
v___y_4775_ = v___y_4746_;
goto v___jp_4774_;
}
else
{
lean_dec(v_inputRev_x3f_4773_);
return v___x_4783_;
}
}
else
{
v___y_4775_ = v___y_4746_;
goto v___jp_4774_;
}
v___jp_4774_:
{
lean_object* v___x_4776_; uint8_t v___x_4777_; 
v___x_4776_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
lean_inc(v_rev_4771_);
v___x_4777_ = l_Option_instDecidableEq___redArg(v___x_4776_, v_rev_4771_, v_inputRev_x3f_4773_);
if (v___x_4777_ == 0)
{
lean_object* v___x_4778_; lean_object* v___x_4779_; 
v___x_4778_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__1));
lean_inc(v_name_4759_);
v___x_4779_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4759_, v___x_4778_, v___y_4775_);
v___y_4754_ = v___x_4779_;
goto v___jp_4753_;
}
else
{
lean_object* v___x_4780_; 
v___x_4780_ = lean_box(0);
v_a_4749_ = v___x_4780_;
goto v___jp_4748_;
}
}
}
else
{
lean_dec_ref(v_src_4769_);
v___y_4764_ = v___y_4746_;
goto v___jp_4763_;
}
}
v___jp_4763_:
{
lean_object* v___x_4765_; lean_object* v___x_4766_; 
v___x_4765_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__0));
lean_inc(v_name_4759_);
v___x_4766_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4759_, v___x_4765_, v___y_4764_);
v___y_4754_ = v___x_4766_;
goto v___jp_4753_;
}
}
else
{
lean_object* v___x_4784_; 
lean_dec(v___x_4761_);
v___x_4784_ = lean_box(0);
v_a_4749_ = v___x_4784_;
goto v___jp_4748_;
}
}
else
{
lean_object* v___x_4785_; 
v___x_4785_ = lean_box(0);
v_a_4749_ = v___x_4785_;
goto v___jp_4748_;
}
}
else
{
lean_object* v___x_4786_; 
v___x_4786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4786_, 0, v_b_4745_);
return v___x_4786_;
}
v___jp_4748_:
{
size_t v___x_4750_; size_t v___x_4751_; 
v___x_4750_ = ((size_t)1ULL);
v___x_4751_ = lean_usize_add(v_i_4743_, v___x_4750_);
v_i_4743_ = v___x_4751_;
v_b_4745_ = v_a_4749_;
goto _start;
}
v___jp_4753_:
{
if (lean_obj_tag(v___y_4754_) == 0)
{
lean_object* v_a_4755_; 
v_a_4755_ = lean_ctor_get(v___y_4754_, 0);
lean_inc(v_a_4755_);
lean_dec_ref_known(v___y_4754_, 1);
v_a_4749_ = v_a_4755_;
goto v___jp_4748_;
}
else
{
return v___y_4754_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___boxed(lean_object* v_pkgEntries_4787_, lean_object* v_as_4788_, lean_object* v_i_4789_, lean_object* v_stop_4790_, lean_object* v_b_4791_, lean_object* v___y_4792_, lean_object* v___y_4793_){
_start:
{
size_t v_i_boxed_4794_; size_t v_stop_boxed_4795_; lean_object* v_res_4796_; 
v_i_boxed_4794_ = lean_unbox_usize(v_i_4789_);
lean_dec(v_i_4789_);
v_stop_boxed_4795_ = lean_unbox_usize(v_stop_4790_);
lean_dec(v_stop_4790_);
v_res_4796_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(v_pkgEntries_4787_, v_as_4788_, v_i_boxed_4794_, v_stop_boxed_4795_, v_b_4791_, v___y_4792_);
lean_dec_ref(v___y_4792_);
lean_dec_ref(v_as_4788_);
lean_dec(v_pkgEntries_4787_);
return v_res_4796_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_validateManifest(lean_object* v_pkgEntries_4797_, lean_object* v_deps_4798_, lean_object* v_a_4799_){
_start:
{
lean_object* v___x_4801_; lean_object* v___x_4802_; lean_object* v___x_4803_; uint8_t v___x_4804_; 
v___x_4801_ = lean_unsigned_to_nat(0u);
v___x_4802_ = lean_array_get_size(v_deps_4798_);
v___x_4803_ = lean_box(0);
v___x_4804_ = lean_nat_dec_lt(v___x_4801_, v___x_4802_);
if (v___x_4804_ == 0)
{
lean_object* v___x_4805_; 
v___x_4805_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4805_, 0, v___x_4803_);
return v___x_4805_;
}
else
{
size_t v___x_4806_; size_t v___x_4807_; lean_object* v___x_4808_; 
v___x_4806_ = ((size_t)0ULL);
v___x_4807_ = lean_usize_of_nat(v___x_4802_);
v___x_4808_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(v_pkgEntries_4797_, v_deps_4798_, v___x_4806_, v___x_4807_, v___x_4803_, v_a_4799_);
return v___x_4808_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_validateManifest___boxed(lean_object* v_pkgEntries_4809_, lean_object* v_deps_4810_, lean_object* v_a_4811_, lean_object* v_a_4812_){
_start:
{
lean_object* v_res_4813_; 
v_res_4813_ = l___private_Lake_Load_Resolve_0__Lake_validateManifest(v_pkgEntries_4809_, v_deps_4810_, v_a_4811_);
lean_dec_ref(v_a_4811_);
lean_dec_ref(v_deps_4810_);
lean_dec(v_pkgEntries_4809_);
return v_res_4813_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(lean_object* v_x_4814_, lean_object* v_x_4815_){
_start:
{
if (lean_obj_tag(v_x_4814_) == 0)
{
if (lean_obj_tag(v_x_4815_) == 0)
{
uint8_t v___x_4816_; 
v___x_4816_ = 1;
return v___x_4816_;
}
else
{
uint8_t v___x_4817_; 
v___x_4817_ = 0;
return v___x_4817_;
}
}
else
{
if (lean_obj_tag(v_x_4815_) == 0)
{
uint8_t v___x_4818_; 
v___x_4818_ = 0;
return v___x_4818_;
}
else
{
lean_object* v_val_4819_; lean_object* v_val_4820_; uint8_t v___x_4821_; 
v_val_4819_ = lean_ctor_get(v_x_4814_, 0);
v_val_4820_ = lean_ctor_get(v_x_4815_, 0);
v___x_4821_ = lean_string_dec_eq(v_val_4819_, v_val_4820_);
return v___x_4821_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2___boxed(lean_object* v_x_4822_, lean_object* v_x_4823_){
_start:
{
uint8_t v_res_4824_; lean_object* v_r_4825_; 
v_res_4824_ = l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(v_x_4822_, v_x_4823_);
lean_dec(v_x_4823_);
lean_dec(v_x_4822_);
v_r_4825_ = lean_box(v_res_4824_);
return v_r_4825_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(lean_object* v_pkg_4831_, lean_object* v___y_4832_, lean_object* v___y_4833_, lean_object* v_leanOpts_4834_, uint8_t v_reconfigure_4835_, lean_object* v_as_4836_, size_t v_i_4837_, size_t v_stop_4838_, lean_object* v_b_4839_, lean_object* v___y_4840_){
_start:
{
uint8_t v___x_4842_; 
v___x_4842_ = lean_usize_dec_eq(v_i_4837_, v_stop_4838_);
if (v___x_4842_ == 0)
{
lean_object* v_ws_4843_; lean_object* v_depIdxs_4844_; lean_object* v___x_4846_; uint8_t v_isShared_4847_; uint8_t v_isSharedCheck_4974_; 
v_ws_4843_ = lean_ctor_get(v_b_4839_, 0);
v_depIdxs_4844_ = lean_ctor_get(v_b_4839_, 1);
v_isSharedCheck_4974_ = !lean_is_exclusive(v_b_4839_);
if (v_isSharedCheck_4974_ == 0)
{
v___x_4846_ = v_b_4839_;
v_isShared_4847_ = v_isSharedCheck_4974_;
goto v_resetjp_4845_;
}
else
{
lean_inc(v_depIdxs_4844_);
lean_inc(v_ws_4843_);
lean_dec(v_b_4839_);
v___x_4846_ = lean_box(0);
v_isShared_4847_ = v_isSharedCheck_4974_;
goto v_resetjp_4845_;
}
v_resetjp_4845_:
{
lean_object* v_lakeEnv_4848_; lean_object* v_packages_4849_; size_t v___x_4850_; size_t v___x_4851_; lean_object* v___x_4852_; lean_object* v___f_4853_; lean_object* v___x_4854_; lean_object* v___x_4855_; 
v_lakeEnv_4848_ = lean_ctor_get(v_ws_4843_, 0);
v_packages_4849_ = lean_ctor_get(v_ws_4843_, 4);
v___x_4850_ = ((size_t)1ULL);
v___x_4851_ = lean_usize_sub(v_i_4837_, v___x_4850_);
v___x_4852_ = lean_array_uget_borrowed(v_as_4836_, v___x_4851_);
lean_inc(v___x_4852_);
v___f_4853_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4853_, 0, v___x_4852_);
v___x_4854_ = lean_unsigned_to_nat(0u);
v___x_4855_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_4853_, v_packages_4849_, v___x_4854_);
if (lean_obj_tag(v___x_4855_) == 1)
{
lean_object* v_val_4856_; lean_object* v___x_4857_; lean_object* v___x_4859_; 
v_val_4856_ = lean_ctor_get(v___x_4855_, 0);
lean_inc(v_val_4856_);
lean_dec_ref_known(v___x_4855_, 1);
v___x_4857_ = lean_array_push(v_depIdxs_4844_, v_val_4856_);
if (v_isShared_4847_ == 0)
{
lean_ctor_set(v___x_4846_, 1, v___x_4857_);
v___x_4859_ = v___x_4846_;
goto v_reusejp_4858_;
}
else
{
lean_object* v_reuseFailAlloc_4861_; 
v_reuseFailAlloc_4861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4861_, 0, v_ws_4843_);
lean_ctor_set(v_reuseFailAlloc_4861_, 1, v___x_4857_);
v___x_4859_ = v_reuseFailAlloc_4861_;
goto v_reusejp_4858_;
}
v_reusejp_4858_:
{
v_i_4837_ = v___x_4851_;
v_b_4839_ = v___x_4859_;
goto _start;
}
}
else
{
lean_object* v_wsIdx_4862_; lean_object* v_baseName_4863_; lean_object* v_name_4864_; lean_object* v_opts_4865_; uint8_t v___x_4866_; 
lean_dec(v___x_4855_);
v_wsIdx_4862_ = lean_ctor_get(v_pkg_4831_, 0);
v_baseName_4863_ = lean_ctor_get(v_pkg_4831_, 1);
v_name_4864_ = lean_ctor_get(v___x_4852_, 0);
v_opts_4865_ = lean_ctor_get(v___x_4852_, 4);
v___x_4866_ = lean_name_eq(v_baseName_4863_, v_name_4864_);
if (v___x_4866_ == 0)
{
lean_object* v___x_4867_; 
v___x_4867_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___y_4832_, v_name_4864_);
if (lean_obj_tag(v___x_4867_) == 1)
{
lean_object* v_val_4868_; lean_object* v___x_4869_; lean_object* v_dir_4870_; lean_object* v___x_4871_; 
v_val_4868_ = lean_ctor_get(v___x_4867_, 0);
lean_inc(v_val_4868_);
lean_dec_ref_known(v___x_4867_, 1);
v___x_4869_ = lean_array_fget_borrowed(v_packages_4849_, v___x_4854_);
v_dir_4870_ = lean_ctor_get(v___x_4869_, 4);
lean_inc_ref(v___y_4833_);
lean_inc_ref(v_dir_4870_);
v___x_4871_ = l_Lake_PackageEntry_materialize(v_val_4868_, v_lakeEnv_4848_, v_dir_4870_, v___y_4833_, v___y_4840_);
if (lean_obj_tag(v___x_4871_) == 0)
{
lean_object* v_a_4872_; lean_object* v___x_4874_; uint8_t v_isShared_4875_; uint8_t v_isSharedCheck_4928_; 
v_a_4872_ = lean_ctor_get(v___x_4871_, 0);
v_isSharedCheck_4928_ = !lean_is_exclusive(v___x_4871_);
if (v_isSharedCheck_4928_ == 0)
{
v___x_4874_ = v___x_4871_;
v_isShared_4875_ = v_isSharedCheck_4928_;
goto v_resetjp_4873_;
}
else
{
lean_inc(v_a_4872_);
lean_dec(v___x_4871_);
v___x_4874_ = lean_box(0);
v_isShared_4875_ = v_isSharedCheck_4928_;
goto v_resetjp_4873_;
}
v_resetjp_4873_:
{
lean_object* v___x_4876_; lean_object* v_wsIdx_4877_; lean_object* v___x_4878_; 
v___x_4876_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_4877_ = lean_array_get_size(v_packages_4849_);
lean_inc_ref(v_leanOpts_4834_);
lean_inc(v_opts_4865_);
v___x_4878_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_4843_, v_a_4872_, v_opts_4865_, v_leanOpts_4834_, v_reconfigure_4835_, v___x_4876_);
if (lean_obj_tag(v___x_4878_) == 0)
{
lean_object* v_a_4879_; lean_object* v_a_4880_; lean_object* v___x_4881_; lean_object* v___x_4883_; 
lean_del_object(v___x_4874_);
v_a_4879_ = lean_ctor_get(v___x_4878_, 0);
lean_inc(v_a_4879_);
v_a_4880_ = lean_ctor_get(v___x_4878_, 1);
lean_inc(v_a_4880_);
lean_dec_ref_known(v___x_4878_, 2);
v___x_4881_ = lean_array_push(v_depIdxs_4844_, v_wsIdx_4877_);
if (v_isShared_4847_ == 0)
{
lean_ctor_set(v___x_4846_, 1, v___x_4881_);
lean_ctor_set(v___x_4846_, 0, v_a_4879_);
v___x_4883_ = v___x_4846_;
goto v_reusejp_4882_;
}
else
{
lean_object* v_reuseFailAlloc_4900_; 
v_reuseFailAlloc_4900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4900_, 0, v_a_4879_);
lean_ctor_set(v_reuseFailAlloc_4900_, 1, v___x_4881_);
v___x_4883_ = v_reuseFailAlloc_4900_;
goto v_reusejp_4882_;
}
v_reusejp_4882_:
{
lean_object* v___x_4884_; uint8_t v___x_4885_; 
v___x_4884_ = lean_array_get_size(v_a_4880_);
v___x_4885_ = lean_nat_dec_lt(v___x_4854_, v___x_4884_);
if (v___x_4885_ == 0)
{
lean_dec(v_a_4880_);
v_i_4837_ = v___x_4851_;
v_b_4839_ = v___x_4883_;
goto _start;
}
else
{
lean_object* v___x_4887_; size_t v___x_4888_; size_t v___x_4889_; lean_object* v___x_4890_; 
v___x_4887_ = lean_box(0);
v___x_4888_ = ((size_t)0ULL);
v___x_4889_ = lean_usize_of_nat(v___x_4884_);
v___x_4890_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4880_, v___x_4888_, v___x_4889_, v___x_4887_, v___y_4840_);
lean_dec(v_a_4880_);
if (lean_obj_tag(v___x_4890_) == 0)
{
lean_dec_ref_known(v___x_4890_, 1);
v_i_4837_ = v___x_4851_;
v_b_4839_ = v___x_4883_;
goto _start;
}
else
{
lean_object* v_a_4892_; lean_object* v___x_4894_; uint8_t v_isShared_4895_; uint8_t v_isSharedCheck_4899_; 
lean_dec_ref(v___x_4883_);
lean_dec_ref(v_leanOpts_4834_);
lean_dec_ref(v___y_4833_);
lean_dec_ref(v_pkg_4831_);
v_a_4892_ = lean_ctor_get(v___x_4890_, 0);
v_isSharedCheck_4899_ = !lean_is_exclusive(v___x_4890_);
if (v_isSharedCheck_4899_ == 0)
{
v___x_4894_ = v___x_4890_;
v_isShared_4895_ = v_isSharedCheck_4899_;
goto v_resetjp_4893_;
}
else
{
lean_inc(v_a_4892_);
lean_dec(v___x_4890_);
v___x_4894_ = lean_box(0);
v_isShared_4895_ = v_isSharedCheck_4899_;
goto v_resetjp_4893_;
}
v_resetjp_4893_:
{
lean_object* v___x_4897_; 
if (v_isShared_4895_ == 0)
{
v___x_4897_ = v___x_4894_;
goto v_reusejp_4896_;
}
else
{
lean_object* v_reuseFailAlloc_4898_; 
v_reuseFailAlloc_4898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4898_, 0, v_a_4892_);
v___x_4897_ = v_reuseFailAlloc_4898_;
goto v_reusejp_4896_;
}
v_reusejp_4896_:
{
return v___x_4897_;
}
}
}
}
}
}
else
{
lean_object* v_a_4901_; lean_object* v___x_4902_; uint8_t v___x_4903_; 
lean_del_object(v___x_4846_);
lean_dec_ref(v_depIdxs_4844_);
lean_dec_ref(v_leanOpts_4834_);
lean_dec_ref(v___y_4833_);
lean_dec_ref(v_pkg_4831_);
v_a_4901_ = lean_ctor_get(v___x_4878_, 1);
lean_inc(v_a_4901_);
lean_dec_ref_known(v___x_4878_, 2);
v___x_4902_ = lean_array_get_size(v_a_4901_);
v___x_4903_ = lean_nat_dec_lt(v___x_4854_, v___x_4902_);
if (v___x_4903_ == 0)
{
lean_object* v___x_4904_; lean_object* v___x_4906_; 
lean_dec(v_a_4901_);
v___x_4904_ = lean_box(0);
if (v_isShared_4875_ == 0)
{
lean_ctor_set_tag(v___x_4874_, 1);
lean_ctor_set(v___x_4874_, 0, v___x_4904_);
v___x_4906_ = v___x_4874_;
goto v_reusejp_4905_;
}
else
{
lean_object* v_reuseFailAlloc_4907_; 
v_reuseFailAlloc_4907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4907_, 0, v___x_4904_);
v___x_4906_ = v_reuseFailAlloc_4907_;
goto v_reusejp_4905_;
}
v_reusejp_4905_:
{
return v___x_4906_;
}
}
else
{
lean_object* v___x_4908_; size_t v___x_4909_; size_t v___x_4910_; lean_object* v___x_4911_; 
lean_del_object(v___x_4874_);
v___x_4908_ = lean_box(0);
v___x_4909_ = ((size_t)0ULL);
v___x_4910_ = lean_usize_of_nat(v___x_4902_);
v___x_4911_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4901_, v___x_4909_, v___x_4910_, v___x_4908_, v___y_4840_);
lean_dec(v_a_4901_);
if (lean_obj_tag(v___x_4911_) == 0)
{
lean_object* v___x_4913_; uint8_t v_isShared_4914_; uint8_t v_isSharedCheck_4918_; 
v_isSharedCheck_4918_ = !lean_is_exclusive(v___x_4911_);
if (v_isSharedCheck_4918_ == 0)
{
lean_object* v_unused_4919_; 
v_unused_4919_ = lean_ctor_get(v___x_4911_, 0);
lean_dec(v_unused_4919_);
v___x_4913_ = v___x_4911_;
v_isShared_4914_ = v_isSharedCheck_4918_;
goto v_resetjp_4912_;
}
else
{
lean_dec(v___x_4911_);
v___x_4913_ = lean_box(0);
v_isShared_4914_ = v_isSharedCheck_4918_;
goto v_resetjp_4912_;
}
v_resetjp_4912_:
{
lean_object* v___x_4916_; 
if (v_isShared_4914_ == 0)
{
lean_ctor_set_tag(v___x_4913_, 1);
lean_ctor_set(v___x_4913_, 0, v___x_4908_);
v___x_4916_ = v___x_4913_;
goto v_reusejp_4915_;
}
else
{
lean_object* v_reuseFailAlloc_4917_; 
v_reuseFailAlloc_4917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4917_, 0, v___x_4908_);
v___x_4916_ = v_reuseFailAlloc_4917_;
goto v_reusejp_4915_;
}
v_reusejp_4915_:
{
return v___x_4916_;
}
}
}
else
{
lean_object* v_a_4920_; lean_object* v___x_4922_; uint8_t v_isShared_4923_; uint8_t v_isSharedCheck_4927_; 
v_a_4920_ = lean_ctor_get(v___x_4911_, 0);
v_isSharedCheck_4927_ = !lean_is_exclusive(v___x_4911_);
if (v_isSharedCheck_4927_ == 0)
{
v___x_4922_ = v___x_4911_;
v_isShared_4923_ = v_isSharedCheck_4927_;
goto v_resetjp_4921_;
}
else
{
lean_inc(v_a_4920_);
lean_dec(v___x_4911_);
v___x_4922_ = lean_box(0);
v_isShared_4923_ = v_isSharedCheck_4927_;
goto v_resetjp_4921_;
}
v_resetjp_4921_:
{
lean_object* v___x_4925_; 
if (v_isShared_4923_ == 0)
{
v___x_4925_ = v___x_4922_;
goto v_reusejp_4924_;
}
else
{
lean_object* v_reuseFailAlloc_4926_; 
v_reuseFailAlloc_4926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4926_, 0, v_a_4920_);
v___x_4925_ = v_reuseFailAlloc_4926_;
goto v_reusejp_4924_;
}
v_reusejp_4924_:
{
return v___x_4925_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4929_; lean_object* v___x_4931_; uint8_t v_isShared_4932_; uint8_t v_isSharedCheck_4936_; 
lean_del_object(v___x_4846_);
lean_dec_ref(v_depIdxs_4844_);
lean_dec_ref(v_ws_4843_);
lean_dec_ref(v_leanOpts_4834_);
lean_dec_ref(v___y_4833_);
lean_dec_ref(v_pkg_4831_);
v_a_4929_ = lean_ctor_get(v___x_4871_, 0);
v_isSharedCheck_4936_ = !lean_is_exclusive(v___x_4871_);
if (v_isSharedCheck_4936_ == 0)
{
v___x_4931_ = v___x_4871_;
v_isShared_4932_ = v_isSharedCheck_4936_;
goto v_resetjp_4930_;
}
else
{
lean_inc(v_a_4929_);
lean_dec(v___x_4871_);
v___x_4931_ = lean_box(0);
v_isShared_4932_ = v_isSharedCheck_4936_;
goto v_resetjp_4930_;
}
v_resetjp_4930_:
{
lean_object* v___x_4934_; 
if (v_isShared_4932_ == 0)
{
v___x_4934_ = v___x_4931_;
goto v_reusejp_4933_;
}
else
{
lean_object* v_reuseFailAlloc_4935_; 
v_reuseFailAlloc_4935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4935_, 0, v_a_4929_);
v___x_4934_ = v_reuseFailAlloc_4935_;
goto v_reusejp_4933_;
}
v_reusejp_4933_:
{
return v___x_4934_;
}
}
}
}
else
{
uint8_t v___x_4937_; 
lean_inc(v_baseName_4863_);
lean_inc(v_wsIdx_4862_);
lean_dec(v___x_4867_);
lean_del_object(v___x_4846_);
lean_dec_ref(v_depIdxs_4844_);
lean_dec_ref(v_ws_4843_);
lean_dec_ref(v_leanOpts_4834_);
lean_dec_ref(v___y_4833_);
lean_dec_ref(v_pkg_4831_);
v___x_4937_ = lean_nat_dec_eq(v_wsIdx_4862_, v___x_4854_);
lean_dec(v_wsIdx_4862_);
if (v___x_4937_ == 0)
{
lean_object* v___x_4938_; uint8_t v___x_4939_; lean_object* v___x_4940_; lean_object* v___x_4941_; lean_object* v___x_4942_; lean_object* v___x_4943_; lean_object* v___x_4944_; lean_object* v___x_4945_; lean_object* v___x_4946_; lean_object* v___x_4947_; uint8_t v___x_4948_; lean_object* v___x_4949_; lean_object* v___x_4950_; lean_object* v___x_4951_; lean_object* v___x_4952_; 
v___x_4938_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
v___x_4939_ = 1;
lean_inc(v_name_4864_);
v___x_4940_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4864_, v___x_4939_);
v___x_4941_ = lean_string_append(v___x_4938_, v___x_4940_);
lean_dec_ref(v___x_4940_);
v___x_4942_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__1));
v___x_4943_ = lean_string_append(v___x_4941_, v___x_4942_);
v___x_4944_ = l_Lean_Name_toString(v_baseName_4863_, v___x_4937_);
v___x_4945_ = lean_string_append(v___x_4943_, v___x_4944_);
lean_dec_ref(v___x_4944_);
v___x_4946_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__2));
v___x_4947_ = lean_string_append(v___x_4945_, v___x_4946_);
v___x_4948_ = 3;
v___x_4949_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4949_, 0, v___x_4947_);
lean_ctor_set_uint8(v___x_4949_, sizeof(void*)*1, v___x_4948_);
lean_inc_ref(v___y_4840_);
v___x_4950_ = lean_apply_2(v___y_4840_, v___x_4949_, lean_box(0));
v___x_4951_ = lean_box(0);
v___x_4952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4952_, 0, v___x_4951_);
return v___x_4952_;
}
else
{
lean_object* v___x_4953_; lean_object* v___x_4954_; lean_object* v___x_4955_; lean_object* v___x_4956_; lean_object* v___x_4957_; lean_object* v___x_4958_; lean_object* v___x_4959_; lean_object* v___x_4960_; uint8_t v___x_4961_; lean_object* v___x_4962_; lean_object* v___x_4963_; lean_object* v___x_4964_; lean_object* v___x_4965_; 
lean_dec(v_baseName_4863_);
v___x_4953_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
lean_inc(v_name_4864_);
v___x_4954_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4864_, v___x_4937_);
v___x_4955_ = lean_string_append(v___x_4953_, v___x_4954_);
v___x_4956_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__3));
v___x_4957_ = lean_string_append(v___x_4955_, v___x_4956_);
v___x_4958_ = lean_string_append(v___x_4957_, v___x_4954_);
lean_dec_ref(v___x_4954_);
v___x_4959_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__4));
v___x_4960_ = lean_string_append(v___x_4958_, v___x_4959_);
v___x_4961_ = 3;
v___x_4962_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4962_, 0, v___x_4960_);
lean_ctor_set_uint8(v___x_4962_, sizeof(void*)*1, v___x_4961_);
lean_inc_ref(v___y_4840_);
v___x_4963_ = lean_apply_2(v___y_4840_, v___x_4962_, lean_box(0));
v___x_4964_ = lean_box(0);
v___x_4965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4965_, 0, v___x_4964_);
return v___x_4965_;
}
}
}
else
{
lean_object* v___x_4966_; lean_object* v___x_4967_; lean_object* v___x_4968_; uint8_t v___x_4969_; lean_object* v___x_4970_; lean_object* v___x_4971_; lean_object* v___x_4972_; lean_object* v___x_4973_; 
lean_inc(v_baseName_4863_);
lean_del_object(v___x_4846_);
lean_dec_ref(v_depIdxs_4844_);
lean_dec_ref(v_ws_4843_);
lean_dec_ref(v_leanOpts_4834_);
lean_dec_ref(v___y_4833_);
lean_dec_ref(v_pkg_4831_);
v___x_4966_ = l_Lean_Name_toString(v_baseName_4863_, v___x_4842_);
v___x_4967_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_4968_ = lean_string_append(v___x_4966_, v___x_4967_);
v___x_4969_ = 3;
v___x_4970_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4970_, 0, v___x_4968_);
lean_ctor_set_uint8(v___x_4970_, sizeof(void*)*1, v___x_4969_);
lean_inc_ref(v___y_4840_);
v___x_4971_ = lean_apply_2(v___y_4840_, v___x_4970_, lean_box(0));
v___x_4972_ = lean_box(0);
v___x_4973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4973_, 0, v___x_4972_);
return v___x_4973_;
}
}
}
}
else
{
lean_object* v___x_4975_; 
lean_dec_ref(v_leanOpts_4834_);
lean_dec_ref(v___y_4833_);
lean_dec_ref(v_pkg_4831_);
v___x_4975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4975_, 0, v_b_4839_);
return v___x_4975_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_pkg_4976_, lean_object* v___y_4977_, lean_object* v___y_4978_, lean_object* v_leanOpts_4979_, lean_object* v_reconfigure_4980_, lean_object* v_as_4981_, lean_object* v_i_4982_, lean_object* v_stop_4983_, lean_object* v_b_4984_, lean_object* v___y_4985_, lean_object* v___y_4986_){
_start:
{
uint8_t v_reconfigure_boxed_4987_; size_t v_i_boxed_4988_; size_t v_stop_boxed_4989_; lean_object* v_res_4990_; 
v_reconfigure_boxed_4987_ = lean_unbox(v_reconfigure_4980_);
v_i_boxed_4988_ = lean_unbox_usize(v_i_4982_);
lean_dec(v_i_4982_);
v_stop_boxed_4989_ = lean_unbox_usize(v_stop_4983_);
lean_dec(v_stop_4983_);
v_res_4990_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_4976_, v___y_4977_, v___y_4978_, v_leanOpts_4979_, v_reconfigure_boxed_4987_, v_as_4981_, v_i_boxed_4988_, v_stop_boxed_4989_, v_b_4984_, v___y_4985_);
lean_dec_ref(v___y_4985_);
lean_dec_ref(v_as_4981_);
lean_dec(v___y_4977_);
return v_res_4990_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(lean_object* v_start_4991_, lean_object* v_pkg_4992_, lean_object* v___y_4993_, lean_object* v___y_4994_, lean_object* v_leanOpts_4995_, uint8_t v_reconfigure_4996_, lean_object* v_as_4997_, size_t v_i_4998_, size_t v_stop_4999_, lean_object* v_b_5000_, lean_object* v___y_5001_){
_start:
{
uint8_t v___x_5003_; 
v___x_5003_ = lean_usize_dec_eq(v_i_4998_, v_stop_4999_);
if (v___x_5003_ == 0)
{
lean_object* v_ws_5004_; lean_object* v_depIdxs_5005_; lean_object* v___x_5007_; uint8_t v_isShared_5008_; uint8_t v_isSharedCheck_5135_; 
v_ws_5004_ = lean_ctor_get(v_b_5000_, 0);
v_depIdxs_5005_ = lean_ctor_get(v_b_5000_, 1);
v_isSharedCheck_5135_ = !lean_is_exclusive(v_b_5000_);
if (v_isSharedCheck_5135_ == 0)
{
v___x_5007_ = v_b_5000_;
v_isShared_5008_ = v_isSharedCheck_5135_;
goto v_resetjp_5006_;
}
else
{
lean_inc(v_depIdxs_5005_);
lean_inc(v_ws_5004_);
lean_dec(v_b_5000_);
v___x_5007_ = lean_box(0);
v_isShared_5008_ = v_isSharedCheck_5135_;
goto v_resetjp_5006_;
}
v_resetjp_5006_:
{
lean_object* v_lakeEnv_5009_; lean_object* v_packages_5010_; size_t v___x_5011_; size_t v___x_5012_; lean_object* v___x_5013_; lean_object* v___f_5014_; lean_object* v___x_5015_; lean_object* v___x_5016_; 
v_lakeEnv_5009_ = lean_ctor_get(v_ws_5004_, 0);
v_packages_5010_ = lean_ctor_get(v_ws_5004_, 4);
v___x_5011_ = ((size_t)1ULL);
v___x_5012_ = lean_usize_sub(v_i_4998_, v___x_5011_);
v___x_5013_ = lean_array_uget_borrowed(v_as_4997_, v___x_5012_);
lean_inc(v___x_5013_);
v___f_5014_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5014_, 0, v___x_5013_);
v___x_5015_ = lean_unsigned_to_nat(0u);
v___x_5016_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_5014_, v_packages_5010_, v___x_5015_);
if (lean_obj_tag(v___x_5016_) == 1)
{
lean_object* v_val_5017_; lean_object* v___x_5018_; lean_object* v___x_5020_; 
v_val_5017_ = lean_ctor_get(v___x_5016_, 0);
lean_inc(v_val_5017_);
lean_dec_ref_known(v___x_5016_, 1);
v___x_5018_ = lean_array_push(v_depIdxs_5005_, v_val_5017_);
if (v_isShared_5008_ == 0)
{
lean_ctor_set(v___x_5007_, 1, v___x_5018_);
v___x_5020_ = v___x_5007_;
goto v_reusejp_5019_;
}
else
{
lean_object* v_reuseFailAlloc_5022_; 
v_reuseFailAlloc_5022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5022_, 0, v_ws_5004_);
lean_ctor_set(v_reuseFailAlloc_5022_, 1, v___x_5018_);
v___x_5020_ = v_reuseFailAlloc_5022_;
goto v_reusejp_5019_;
}
v_reusejp_5019_:
{
lean_object* v___x_5021_; 
v___x_5021_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_4992_, v___y_4993_, v___y_4994_, v_leanOpts_4995_, v_reconfigure_4996_, v_as_4997_, v___x_5012_, v_stop_4999_, v___x_5020_, v___y_5001_);
return v___x_5021_;
}
}
else
{
lean_object* v_wsIdx_5023_; lean_object* v_baseName_5024_; lean_object* v_name_5025_; lean_object* v_opts_5026_; uint8_t v___x_5027_; 
lean_dec(v___x_5016_);
v_wsIdx_5023_ = lean_ctor_get(v_pkg_4992_, 0);
v_baseName_5024_ = lean_ctor_get(v_pkg_4992_, 1);
v_name_5025_ = lean_ctor_get(v___x_5013_, 0);
v_opts_5026_ = lean_ctor_get(v___x_5013_, 4);
v___x_5027_ = lean_name_eq(v_baseName_5024_, v_name_5025_);
if (v___x_5027_ == 0)
{
lean_object* v___x_5028_; 
v___x_5028_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___y_4993_, v_name_5025_);
if (lean_obj_tag(v___x_5028_) == 1)
{
lean_object* v_val_5029_; lean_object* v___x_5030_; lean_object* v_dir_5031_; lean_object* v___x_5032_; 
v_val_5029_ = lean_ctor_get(v___x_5028_, 0);
lean_inc(v_val_5029_);
lean_dec_ref_known(v___x_5028_, 1);
v___x_5030_ = lean_array_fget_borrowed(v_packages_5010_, v___x_5015_);
v_dir_5031_ = lean_ctor_get(v___x_5030_, 4);
lean_inc_ref(v___y_4994_);
lean_inc_ref(v_dir_5031_);
v___x_5032_ = l_Lake_PackageEntry_materialize(v_val_5029_, v_lakeEnv_5009_, v_dir_5031_, v___y_4994_, v___y_5001_);
if (lean_obj_tag(v___x_5032_) == 0)
{
lean_object* v_a_5033_; lean_object* v___x_5035_; uint8_t v_isShared_5036_; uint8_t v_isSharedCheck_5089_; 
v_a_5033_ = lean_ctor_get(v___x_5032_, 0);
v_isSharedCheck_5089_ = !lean_is_exclusive(v___x_5032_);
if (v_isSharedCheck_5089_ == 0)
{
v___x_5035_ = v___x_5032_;
v_isShared_5036_ = v_isSharedCheck_5089_;
goto v_resetjp_5034_;
}
else
{
lean_inc(v_a_5033_);
lean_dec(v___x_5032_);
v___x_5035_ = lean_box(0);
v_isShared_5036_ = v_isSharedCheck_5089_;
goto v_resetjp_5034_;
}
v_resetjp_5034_:
{
lean_object* v___x_5037_; lean_object* v_wsIdx_5038_; lean_object* v___x_5039_; 
v___x_5037_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_5038_ = lean_array_get_size(v_packages_5010_);
lean_inc_ref(v_leanOpts_4995_);
lean_inc(v_opts_5026_);
v___x_5039_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_5004_, v_a_5033_, v_opts_5026_, v_leanOpts_4995_, v_reconfigure_4996_, v___x_5037_);
if (lean_obj_tag(v___x_5039_) == 0)
{
lean_object* v_a_5040_; lean_object* v_a_5041_; lean_object* v___x_5042_; lean_object* v___x_5044_; 
lean_del_object(v___x_5035_);
v_a_5040_ = lean_ctor_get(v___x_5039_, 0);
lean_inc(v_a_5040_);
v_a_5041_ = lean_ctor_get(v___x_5039_, 1);
lean_inc(v_a_5041_);
lean_dec_ref_known(v___x_5039_, 2);
v___x_5042_ = lean_array_push(v_depIdxs_5005_, v_wsIdx_5038_);
if (v_isShared_5008_ == 0)
{
lean_ctor_set(v___x_5007_, 1, v___x_5042_);
lean_ctor_set(v___x_5007_, 0, v_a_5040_);
v___x_5044_ = v___x_5007_;
goto v_reusejp_5043_;
}
else
{
lean_object* v_reuseFailAlloc_5061_; 
v_reuseFailAlloc_5061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5061_, 0, v_a_5040_);
lean_ctor_set(v_reuseFailAlloc_5061_, 1, v___x_5042_);
v___x_5044_ = v_reuseFailAlloc_5061_;
goto v_reusejp_5043_;
}
v_reusejp_5043_:
{
lean_object* v___x_5045_; uint8_t v___x_5046_; 
v___x_5045_ = lean_array_get_size(v_a_5041_);
v___x_5046_ = lean_nat_dec_lt(v___x_5015_, v___x_5045_);
if (v___x_5046_ == 0)
{
lean_object* v___x_5047_; 
lean_dec(v_a_5041_);
v___x_5047_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_4992_, v___y_4993_, v___y_4994_, v_leanOpts_4995_, v_reconfigure_4996_, v_as_4997_, v___x_5012_, v_stop_4999_, v___x_5044_, v___y_5001_);
return v___x_5047_;
}
else
{
lean_object* v___x_5048_; size_t v___x_5049_; size_t v___x_5050_; lean_object* v___x_5051_; 
v___x_5048_ = lean_box(0);
v___x_5049_ = ((size_t)0ULL);
v___x_5050_ = lean_usize_of_nat(v___x_5045_);
v___x_5051_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_5041_, v___x_5049_, v___x_5050_, v___x_5048_, v___y_5001_);
lean_dec(v_a_5041_);
if (lean_obj_tag(v___x_5051_) == 0)
{
lean_object* v___x_5052_; 
lean_dec_ref_known(v___x_5051_, 1);
v___x_5052_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_4992_, v___y_4993_, v___y_4994_, v_leanOpts_4995_, v_reconfigure_4996_, v_as_4997_, v___x_5012_, v_stop_4999_, v___x_5044_, v___y_5001_);
return v___x_5052_;
}
else
{
lean_object* v_a_5053_; lean_object* v___x_5055_; uint8_t v_isShared_5056_; uint8_t v_isSharedCheck_5060_; 
lean_dec_ref(v___x_5044_);
lean_dec_ref(v_leanOpts_4995_);
lean_dec_ref(v___y_4994_);
lean_dec_ref(v_pkg_4992_);
v_a_5053_ = lean_ctor_get(v___x_5051_, 0);
v_isSharedCheck_5060_ = !lean_is_exclusive(v___x_5051_);
if (v_isSharedCheck_5060_ == 0)
{
v___x_5055_ = v___x_5051_;
v_isShared_5056_ = v_isSharedCheck_5060_;
goto v_resetjp_5054_;
}
else
{
lean_inc(v_a_5053_);
lean_dec(v___x_5051_);
v___x_5055_ = lean_box(0);
v_isShared_5056_ = v_isSharedCheck_5060_;
goto v_resetjp_5054_;
}
v_resetjp_5054_:
{
lean_object* v___x_5058_; 
if (v_isShared_5056_ == 0)
{
v___x_5058_ = v___x_5055_;
goto v_reusejp_5057_;
}
else
{
lean_object* v_reuseFailAlloc_5059_; 
v_reuseFailAlloc_5059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5059_, 0, v_a_5053_);
v___x_5058_ = v_reuseFailAlloc_5059_;
goto v_reusejp_5057_;
}
v_reusejp_5057_:
{
return v___x_5058_;
}
}
}
}
}
}
else
{
lean_object* v_a_5062_; lean_object* v___x_5063_; uint8_t v___x_5064_; 
lean_del_object(v___x_5007_);
lean_dec_ref(v_depIdxs_5005_);
lean_dec_ref(v_leanOpts_4995_);
lean_dec_ref(v___y_4994_);
lean_dec_ref(v_pkg_4992_);
v_a_5062_ = lean_ctor_get(v___x_5039_, 1);
lean_inc(v_a_5062_);
lean_dec_ref_known(v___x_5039_, 2);
v___x_5063_ = lean_array_get_size(v_a_5062_);
v___x_5064_ = lean_nat_dec_lt(v___x_5015_, v___x_5063_);
if (v___x_5064_ == 0)
{
lean_object* v___x_5065_; lean_object* v___x_5067_; 
lean_dec(v_a_5062_);
v___x_5065_ = lean_box(0);
if (v_isShared_5036_ == 0)
{
lean_ctor_set_tag(v___x_5035_, 1);
lean_ctor_set(v___x_5035_, 0, v___x_5065_);
v___x_5067_ = v___x_5035_;
goto v_reusejp_5066_;
}
else
{
lean_object* v_reuseFailAlloc_5068_; 
v_reuseFailAlloc_5068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5068_, 0, v___x_5065_);
v___x_5067_ = v_reuseFailAlloc_5068_;
goto v_reusejp_5066_;
}
v_reusejp_5066_:
{
return v___x_5067_;
}
}
else
{
lean_object* v___x_5069_; size_t v___x_5070_; size_t v___x_5071_; lean_object* v___x_5072_; 
lean_del_object(v___x_5035_);
v___x_5069_ = lean_box(0);
v___x_5070_ = ((size_t)0ULL);
v___x_5071_ = lean_usize_of_nat(v___x_5063_);
v___x_5072_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_5062_, v___x_5070_, v___x_5071_, v___x_5069_, v___y_5001_);
lean_dec(v_a_5062_);
if (lean_obj_tag(v___x_5072_) == 0)
{
lean_object* v___x_5074_; uint8_t v_isShared_5075_; uint8_t v_isSharedCheck_5079_; 
v_isSharedCheck_5079_ = !lean_is_exclusive(v___x_5072_);
if (v_isSharedCheck_5079_ == 0)
{
lean_object* v_unused_5080_; 
v_unused_5080_ = lean_ctor_get(v___x_5072_, 0);
lean_dec(v_unused_5080_);
v___x_5074_ = v___x_5072_;
v_isShared_5075_ = v_isSharedCheck_5079_;
goto v_resetjp_5073_;
}
else
{
lean_dec(v___x_5072_);
v___x_5074_ = lean_box(0);
v_isShared_5075_ = v_isSharedCheck_5079_;
goto v_resetjp_5073_;
}
v_resetjp_5073_:
{
lean_object* v___x_5077_; 
if (v_isShared_5075_ == 0)
{
lean_ctor_set_tag(v___x_5074_, 1);
lean_ctor_set(v___x_5074_, 0, v___x_5069_);
v___x_5077_ = v___x_5074_;
goto v_reusejp_5076_;
}
else
{
lean_object* v_reuseFailAlloc_5078_; 
v_reuseFailAlloc_5078_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5078_, 0, v___x_5069_);
v___x_5077_ = v_reuseFailAlloc_5078_;
goto v_reusejp_5076_;
}
v_reusejp_5076_:
{
return v___x_5077_;
}
}
}
else
{
lean_object* v_a_5081_; lean_object* v___x_5083_; uint8_t v_isShared_5084_; uint8_t v_isSharedCheck_5088_; 
v_a_5081_ = lean_ctor_get(v___x_5072_, 0);
v_isSharedCheck_5088_ = !lean_is_exclusive(v___x_5072_);
if (v_isSharedCheck_5088_ == 0)
{
v___x_5083_ = v___x_5072_;
v_isShared_5084_ = v_isSharedCheck_5088_;
goto v_resetjp_5082_;
}
else
{
lean_inc(v_a_5081_);
lean_dec(v___x_5072_);
v___x_5083_ = lean_box(0);
v_isShared_5084_ = v_isSharedCheck_5088_;
goto v_resetjp_5082_;
}
v_resetjp_5082_:
{
lean_object* v___x_5086_; 
if (v_isShared_5084_ == 0)
{
v___x_5086_ = v___x_5083_;
goto v_reusejp_5085_;
}
else
{
lean_object* v_reuseFailAlloc_5087_; 
v_reuseFailAlloc_5087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5087_, 0, v_a_5081_);
v___x_5086_ = v_reuseFailAlloc_5087_;
goto v_reusejp_5085_;
}
v_reusejp_5085_:
{
return v___x_5086_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5090_; lean_object* v___x_5092_; uint8_t v_isShared_5093_; uint8_t v_isSharedCheck_5097_; 
lean_del_object(v___x_5007_);
lean_dec_ref(v_depIdxs_5005_);
lean_dec_ref(v_ws_5004_);
lean_dec_ref(v_leanOpts_4995_);
lean_dec_ref(v___y_4994_);
lean_dec_ref(v_pkg_4992_);
v_a_5090_ = lean_ctor_get(v___x_5032_, 0);
v_isSharedCheck_5097_ = !lean_is_exclusive(v___x_5032_);
if (v_isSharedCheck_5097_ == 0)
{
v___x_5092_ = v___x_5032_;
v_isShared_5093_ = v_isSharedCheck_5097_;
goto v_resetjp_5091_;
}
else
{
lean_inc(v_a_5090_);
lean_dec(v___x_5032_);
v___x_5092_ = lean_box(0);
v_isShared_5093_ = v_isSharedCheck_5097_;
goto v_resetjp_5091_;
}
v_resetjp_5091_:
{
lean_object* v___x_5095_; 
if (v_isShared_5093_ == 0)
{
v___x_5095_ = v___x_5092_;
goto v_reusejp_5094_;
}
else
{
lean_object* v_reuseFailAlloc_5096_; 
v_reuseFailAlloc_5096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5096_, 0, v_a_5090_);
v___x_5095_ = v_reuseFailAlloc_5096_;
goto v_reusejp_5094_;
}
v_reusejp_5094_:
{
return v___x_5095_;
}
}
}
}
else
{
uint8_t v___x_5098_; 
lean_inc(v_baseName_5024_);
lean_inc(v_wsIdx_5023_);
lean_dec(v___x_5028_);
lean_del_object(v___x_5007_);
lean_dec_ref(v_depIdxs_5005_);
lean_dec_ref(v_ws_5004_);
lean_dec_ref(v_leanOpts_4995_);
lean_dec_ref(v___y_4994_);
lean_dec_ref(v_pkg_4992_);
v___x_5098_ = lean_nat_dec_eq(v_wsIdx_5023_, v___x_5015_);
lean_dec(v_wsIdx_5023_);
if (v___x_5098_ == 0)
{
lean_object* v___x_5099_; uint8_t v___x_5100_; lean_object* v___x_5101_; lean_object* v___x_5102_; lean_object* v___x_5103_; lean_object* v___x_5104_; lean_object* v___x_5105_; lean_object* v___x_5106_; lean_object* v___x_5107_; lean_object* v___x_5108_; uint8_t v___x_5109_; lean_object* v___x_5110_; lean_object* v___x_5111_; lean_object* v___x_5112_; lean_object* v___x_5113_; 
v___x_5099_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
v___x_5100_ = 1;
lean_inc(v_name_5025_);
v___x_5101_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_5025_, v___x_5100_);
v___x_5102_ = lean_string_append(v___x_5099_, v___x_5101_);
lean_dec_ref(v___x_5101_);
v___x_5103_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__1));
v___x_5104_ = lean_string_append(v___x_5102_, v___x_5103_);
v___x_5105_ = l_Lean_Name_toString(v_baseName_5024_, v___x_5098_);
v___x_5106_ = lean_string_append(v___x_5104_, v___x_5105_);
lean_dec_ref(v___x_5105_);
v___x_5107_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__2));
v___x_5108_ = lean_string_append(v___x_5106_, v___x_5107_);
v___x_5109_ = 3;
v___x_5110_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5110_, 0, v___x_5108_);
lean_ctor_set_uint8(v___x_5110_, sizeof(void*)*1, v___x_5109_);
lean_inc_ref(v___y_5001_);
v___x_5111_ = lean_apply_2(v___y_5001_, v___x_5110_, lean_box(0));
v___x_5112_ = lean_box(0);
v___x_5113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5113_, 0, v___x_5112_);
return v___x_5113_;
}
else
{
lean_object* v___x_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; lean_object* v___x_5117_; lean_object* v___x_5118_; lean_object* v___x_5119_; lean_object* v___x_5120_; lean_object* v___x_5121_; uint8_t v___x_5122_; lean_object* v___x_5123_; lean_object* v___x_5124_; lean_object* v___x_5125_; lean_object* v___x_5126_; 
lean_dec(v_baseName_5024_);
v___x_5114_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
lean_inc(v_name_5025_);
v___x_5115_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_5025_, v___x_5098_);
v___x_5116_ = lean_string_append(v___x_5114_, v___x_5115_);
v___x_5117_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__3));
v___x_5118_ = lean_string_append(v___x_5116_, v___x_5117_);
v___x_5119_ = lean_string_append(v___x_5118_, v___x_5115_);
lean_dec_ref(v___x_5115_);
v___x_5120_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__4));
v___x_5121_ = lean_string_append(v___x_5119_, v___x_5120_);
v___x_5122_ = 3;
v___x_5123_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5123_, 0, v___x_5121_);
lean_ctor_set_uint8(v___x_5123_, sizeof(void*)*1, v___x_5122_);
lean_inc_ref(v___y_5001_);
v___x_5124_ = lean_apply_2(v___y_5001_, v___x_5123_, lean_box(0));
v___x_5125_ = lean_box(0);
v___x_5126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5126_, 0, v___x_5125_);
return v___x_5126_;
}
}
}
else
{
lean_object* v___x_5127_; lean_object* v___x_5128_; lean_object* v___x_5129_; uint8_t v___x_5130_; lean_object* v___x_5131_; lean_object* v___x_5132_; lean_object* v___x_5133_; lean_object* v___x_5134_; 
lean_inc(v_baseName_5024_);
lean_del_object(v___x_5007_);
lean_dec_ref(v_depIdxs_5005_);
lean_dec_ref(v_ws_5004_);
lean_dec_ref(v_leanOpts_4995_);
lean_dec_ref(v___y_4994_);
lean_dec_ref(v_pkg_4992_);
v___x_5127_ = l_Lean_Name_toString(v_baseName_5024_, v___x_5003_);
v___x_5128_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_5129_ = lean_string_append(v___x_5127_, v___x_5128_);
v___x_5130_ = 3;
v___x_5131_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5131_, 0, v___x_5129_);
lean_ctor_set_uint8(v___x_5131_, sizeof(void*)*1, v___x_5130_);
lean_inc_ref(v___y_5001_);
v___x_5132_ = lean_apply_2(v___y_5001_, v___x_5131_, lean_box(0));
v___x_5133_ = lean_box(0);
v___x_5134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5134_, 0, v___x_5133_);
return v___x_5134_;
}
}
}
}
else
{
lean_object* v___x_5136_; 
lean_dec_ref(v_leanOpts_4995_);
lean_dec_ref(v___y_4994_);
lean_dec_ref(v_pkg_4992_);
v___x_5136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5136_, 0, v_b_5000_);
return v___x_5136_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0___boxed(lean_object* v_start_5137_, lean_object* v_pkg_5138_, lean_object* v___y_5139_, lean_object* v___y_5140_, lean_object* v_leanOpts_5141_, lean_object* v_reconfigure_5142_, lean_object* v_as_5143_, lean_object* v_i_5144_, lean_object* v_stop_5145_, lean_object* v_b_5146_, lean_object* v___y_5147_, lean_object* v___y_5148_){
_start:
{
uint8_t v_reconfigure_boxed_5149_; size_t v_i_boxed_5150_; size_t v_stop_boxed_5151_; lean_object* v_res_5152_; 
v_reconfigure_boxed_5149_ = lean_unbox(v_reconfigure_5142_);
v_i_boxed_5150_ = lean_unbox_usize(v_i_5144_);
lean_dec(v_i_5144_);
v_stop_boxed_5151_ = lean_unbox_usize(v_stop_5145_);
lean_dec(v_stop_5145_);
v_res_5152_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_start_5137_, v_pkg_5138_, v___y_5139_, v___y_5140_, v_leanOpts_5141_, v_reconfigure_boxed_5149_, v_as_5143_, v_i_boxed_5150_, v_stop_boxed_5151_, v_b_5146_, v___y_5147_);
lean_dec_ref(v___y_5147_);
lean_dec_ref(v_as_5143_);
lean_dec(v___y_5139_);
lean_dec(v_start_5137_);
return v_res_5152_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(lean_object* v___y_5153_, lean_object* v___y_5154_, lean_object* v_leanOpts_5155_, uint8_t v_reconfigure_5156_, lean_object* v_ws_5157_, lean_object* v_i_5158_, lean_object* v_next_5159_, lean_object* v___y_5160_){
_start:
{
lean_object* v_packages_5162_; lean_object* v_pkg_5163_; lean_object* v_ws_5165_; lean_object* v_depIdxs_5166_; lean_object* v___y_5167_; lean_object* v_____x_5177_; lean_object* v___y_5178_; lean_object* v_depConfigs_5181_; lean_object* v_start_5182_; lean_object* v___x_5183_; lean_object* v___x_5184_; lean_object* v_s_5185_; lean_object* v___x_5186_; uint8_t v___x_5187_; 
v_packages_5162_ = lean_ctor_get(v_ws_5157_, 4);
v_pkg_5163_ = lean_array_fget(v_packages_5162_, v_i_5158_);
lean_dec(v_i_5158_);
v_depConfigs_5181_ = lean_ctor_get(v_pkg_5163_, 12);
v_start_5182_ = lean_array_get_size(v_packages_5162_);
v___x_5183_ = lean_array_get_size(v_depConfigs_5181_);
v___x_5184_ = lean_mk_empty_array_with_capacity(v___x_5183_);
lean_inc_ref(v___x_5184_);
lean_inc_ref(v_ws_5157_);
v_s_5185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_5185_, 0, v_ws_5157_);
lean_ctor_set(v_s_5185_, 1, v___x_5184_);
v___x_5186_ = lean_unsigned_to_nat(0u);
v___x_5187_ = lean_nat_dec_le(v___x_5183_, v___x_5183_);
if (v___x_5187_ == 0)
{
uint8_t v___x_5188_; 
v___x_5188_ = lean_nat_dec_lt(v___x_5186_, v___x_5183_);
if (v___x_5188_ == 0)
{
lean_object* v_ws_5189_; lean_object* v_packages_5190_; lean_object* v___x_5191_; uint8_t v___x_5192_; 
lean_dec_ref_known(v_s_5185_, 2);
v_ws_5189_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_5157_, v_pkg_5163_, v___x_5184_);
v_packages_5190_ = lean_ctor_get(v_ws_5189_, 4);
v___x_5191_ = lean_array_get_size(v_packages_5190_);
v___x_5192_ = lean_nat_dec_lt(v_next_5159_, v___x_5191_);
if (v___x_5192_ == 0)
{
lean_object* v___x_5193_; 
lean_dec(v_next_5159_);
lean_dec_ref(v_leanOpts_5155_);
lean_dec_ref(v___y_5154_);
v___x_5193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5193_, 0, v_ws_5189_);
return v___x_5193_;
}
else
{
lean_object* v___x_5194_; lean_object* v___x_5195_; 
v___x_5194_ = lean_unsigned_to_nat(1u);
v___x_5195_ = lean_nat_add(v_next_5159_, v___x_5194_);
v_ws_5157_ = v_ws_5189_;
v_i_5158_ = v_next_5159_;
v_next_5159_ = v___x_5195_;
goto _start;
}
}
else
{
size_t v___x_5197_; size_t v___x_5198_; lean_object* v___x_5199_; 
lean_dec_ref(v___x_5184_);
lean_dec_ref(v_ws_5157_);
v___x_5197_ = lean_usize_of_nat(v___x_5183_);
v___x_5198_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_5155_);
lean_inc_ref(v___y_5154_);
lean_inc(v_pkg_5163_);
v___x_5199_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_start_5182_, v_pkg_5163_, v___y_5153_, v___y_5154_, v_leanOpts_5155_, v_reconfigure_5156_, v_depConfigs_5181_, v___x_5197_, v___x_5198_, v_s_5185_, v___y_5160_);
if (lean_obj_tag(v___x_5199_) == 0)
{
lean_object* v_a_5200_; 
v_a_5200_ = lean_ctor_get(v___x_5199_, 0);
lean_inc(v_a_5200_);
lean_dec_ref_known(v___x_5199_, 1);
v_____x_5177_ = v_a_5200_;
v___y_5178_ = v___y_5160_;
goto v___jp_5176_;
}
else
{
lean_object* v_a_5201_; lean_object* v___x_5203_; uint8_t v_isShared_5204_; uint8_t v_isSharedCheck_5208_; 
lean_dec(v_pkg_5163_);
lean_dec(v_next_5159_);
lean_dec_ref(v_leanOpts_5155_);
lean_dec_ref(v___y_5154_);
v_a_5201_ = lean_ctor_get(v___x_5199_, 0);
v_isSharedCheck_5208_ = !lean_is_exclusive(v___x_5199_);
if (v_isSharedCheck_5208_ == 0)
{
v___x_5203_ = v___x_5199_;
v_isShared_5204_ = v_isSharedCheck_5208_;
goto v_resetjp_5202_;
}
else
{
lean_inc(v_a_5201_);
lean_dec(v___x_5199_);
v___x_5203_ = lean_box(0);
v_isShared_5204_ = v_isSharedCheck_5208_;
goto v_resetjp_5202_;
}
v_resetjp_5202_:
{
lean_object* v___x_5206_; 
if (v_isShared_5204_ == 0)
{
v___x_5206_ = v___x_5203_;
goto v_reusejp_5205_;
}
else
{
lean_object* v_reuseFailAlloc_5207_; 
v_reuseFailAlloc_5207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5207_, 0, v_a_5201_);
v___x_5206_ = v_reuseFailAlloc_5207_;
goto v_reusejp_5205_;
}
v_reusejp_5205_:
{
return v___x_5206_;
}
}
}
}
}
else
{
uint8_t v___x_5209_; 
v___x_5209_ = lean_nat_dec_lt(v___x_5186_, v___x_5183_);
if (v___x_5209_ == 0)
{
lean_dec_ref_known(v_s_5185_, 2);
v_ws_5165_ = v_ws_5157_;
v_depIdxs_5166_ = v___x_5184_;
v___y_5167_ = v___y_5160_;
goto v___jp_5164_;
}
else
{
size_t v___x_5210_; size_t v___x_5211_; lean_object* v___x_5212_; 
lean_dec_ref(v___x_5184_);
lean_dec_ref(v_ws_5157_);
v___x_5210_ = lean_usize_of_nat(v___x_5183_);
v___x_5211_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_5155_);
lean_inc_ref(v___y_5154_);
lean_inc(v_pkg_5163_);
v___x_5212_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_start_5182_, v_pkg_5163_, v___y_5153_, v___y_5154_, v_leanOpts_5155_, v_reconfigure_5156_, v_depConfigs_5181_, v___x_5210_, v___x_5211_, v_s_5185_, v___y_5160_);
if (lean_obj_tag(v___x_5212_) == 0)
{
lean_object* v_a_5213_; 
v_a_5213_ = lean_ctor_get(v___x_5212_, 0);
lean_inc(v_a_5213_);
lean_dec_ref_known(v___x_5212_, 1);
v_____x_5177_ = v_a_5213_;
v___y_5178_ = v___y_5160_;
goto v___jp_5176_;
}
else
{
lean_object* v_a_5214_; lean_object* v___x_5216_; uint8_t v_isShared_5217_; uint8_t v_isSharedCheck_5221_; 
lean_dec(v_pkg_5163_);
lean_dec(v_next_5159_);
lean_dec_ref(v_leanOpts_5155_);
lean_dec_ref(v___y_5154_);
v_a_5214_ = lean_ctor_get(v___x_5212_, 0);
v_isSharedCheck_5221_ = !lean_is_exclusive(v___x_5212_);
if (v_isSharedCheck_5221_ == 0)
{
v___x_5216_ = v___x_5212_;
v_isShared_5217_ = v_isSharedCheck_5221_;
goto v_resetjp_5215_;
}
else
{
lean_inc(v_a_5214_);
lean_dec(v___x_5212_);
v___x_5216_ = lean_box(0);
v_isShared_5217_ = v_isSharedCheck_5221_;
goto v_resetjp_5215_;
}
v_resetjp_5215_:
{
lean_object* v___x_5219_; 
if (v_isShared_5217_ == 0)
{
v___x_5219_ = v___x_5216_;
goto v_reusejp_5218_;
}
else
{
lean_object* v_reuseFailAlloc_5220_; 
v_reuseFailAlloc_5220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5220_, 0, v_a_5214_);
v___x_5219_ = v_reuseFailAlloc_5220_;
goto v_reusejp_5218_;
}
v_reusejp_5218_:
{
return v___x_5219_;
}
}
}
}
}
v___jp_5164_:
{
lean_object* v_ws_5168_; lean_object* v_packages_5169_; lean_object* v___x_5170_; uint8_t v___x_5171_; 
v_ws_5168_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_5165_, v_pkg_5163_, v_depIdxs_5166_);
v_packages_5169_ = lean_ctor_get(v_ws_5168_, 4);
v___x_5170_ = lean_array_get_size(v_packages_5169_);
v___x_5171_ = lean_nat_dec_lt(v_next_5159_, v___x_5170_);
if (v___x_5171_ == 0)
{
lean_object* v___x_5172_; 
lean_dec(v_next_5159_);
lean_dec_ref(v_leanOpts_5155_);
lean_dec_ref(v___y_5154_);
v___x_5172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5172_, 0, v_ws_5168_);
return v___x_5172_;
}
else
{
lean_object* v___x_5173_; lean_object* v___x_5174_; 
v___x_5173_ = lean_unsigned_to_nat(1u);
v___x_5174_ = lean_nat_add(v_next_5159_, v___x_5173_);
v_ws_5157_ = v_ws_5168_;
v_i_5158_ = v_next_5159_;
v_next_5159_ = v___x_5174_;
v___y_5160_ = v___y_5167_;
goto _start;
}
}
v___jp_5176_:
{
lean_object* v_ws_5179_; lean_object* v_depIdxs_5180_; 
v_ws_5179_ = lean_ctor_get(v_____x_5177_, 0);
lean_inc_ref(v_ws_5179_);
v_depIdxs_5180_ = lean_ctor_get(v_____x_5177_, 1);
lean_inc_ref(v_depIdxs_5180_);
lean_dec_ref(v_____x_5177_);
v_ws_5165_ = v_ws_5179_;
v_depIdxs_5166_ = v_depIdxs_5180_;
v___y_5167_ = v___y_5178_;
goto v___jp_5164_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg___boxed(lean_object* v___y_5222_, lean_object* v___y_5223_, lean_object* v_leanOpts_5224_, lean_object* v_reconfigure_5225_, lean_object* v_ws_5226_, lean_object* v_i_5227_, lean_object* v_next_5228_, lean_object* v___y_5229_, lean_object* v___y_5230_){
_start:
{
uint8_t v_reconfigure_boxed_5231_; lean_object* v_res_5232_; 
v_reconfigure_boxed_5231_ = lean_unbox(v_reconfigure_5225_);
v_res_5232_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_5222_, v___y_5223_, v_leanOpts_5224_, v_reconfigure_boxed_5231_, v_ws_5226_, v_i_5227_, v_next_5228_, v___y_5229_);
lean_dec_ref(v___y_5229_);
lean_dec(v___y_5222_);
return v_res_5232_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(lean_object* v_as_5233_, size_t v_i_5234_, size_t v_stop_5235_, lean_object* v_b_5236_){
_start:
{
uint8_t v___x_5237_; 
v___x_5237_ = lean_usize_dec_eq(v_i_5234_, v_stop_5235_);
if (v___x_5237_ == 0)
{
lean_object* v___x_5238_; lean_object* v_name_5239_; lean_object* v___x_5240_; size_t v___x_5241_; size_t v___x_5242_; 
v___x_5238_ = lean_array_uget_borrowed(v_as_5233_, v_i_5234_);
v_name_5239_ = lean_ctor_get(v___x_5238_, 0);
lean_inc(v___x_5238_);
lean_inc(v_name_5239_);
v___x_5240_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_5239_, v___x_5238_, v_b_5236_);
v___x_5241_ = ((size_t)1ULL);
v___x_5242_ = lean_usize_add(v_i_5234_, v___x_5241_);
v_i_5234_ = v___x_5242_;
v_b_5236_ = v___x_5240_;
goto _start;
}
else
{
return v_b_5236_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2___boxed(lean_object* v_as_5244_, lean_object* v_i_5245_, lean_object* v_stop_5246_, lean_object* v_b_5247_){
_start:
{
size_t v_i_boxed_5248_; size_t v_stop_boxed_5249_; lean_object* v_res_5250_; 
v_i_boxed_5248_ = lean_unbox_usize(v_i_5245_);
lean_dec(v_i_5245_);
v_stop_boxed_5249_ = lean_unbox_usize(v_stop_5246_);
lean_dec(v_stop_5246_);
v_res_5250_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(v_as_5244_, v_i_boxed_5248_, v_stop_boxed_5249_, v_b_5247_);
lean_dec_ref(v_as_5244_);
return v_res_5250_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(lean_object* v_as_5251_, size_t v_i_5252_, size_t v_stop_5253_, lean_object* v_b_5254_){
_start:
{
uint8_t v___x_5255_; 
v___x_5255_ = lean_usize_dec_eq(v_i_5252_, v_stop_5253_);
if (v___x_5255_ == 0)
{
lean_object* v___x_5256_; lean_object* v_name_5257_; lean_object* v___x_5258_; size_t v___x_5259_; size_t v___x_5260_; lean_object* v___x_5261_; 
v___x_5256_ = lean_array_uget_borrowed(v_as_5251_, v_i_5252_);
v_name_5257_ = lean_ctor_get(v___x_5256_, 0);
lean_inc(v___x_5256_);
lean_inc(v_name_5257_);
v___x_5258_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_5257_, v___x_5256_, v_b_5254_);
v___x_5259_ = ((size_t)1ULL);
v___x_5260_ = lean_usize_add(v_i_5252_, v___x_5259_);
v___x_5261_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(v_as_5251_, v___x_5260_, v_stop_5253_, v___x_5258_);
return v___x_5261_;
}
else
{
return v_b_5254_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1___boxed(lean_object* v_as_5262_, lean_object* v_i_5263_, lean_object* v_stop_5264_, lean_object* v_b_5265_){
_start:
{
size_t v_i_boxed_5266_; size_t v_stop_boxed_5267_; lean_object* v_res_5268_; 
v_i_boxed_5266_ = lean_unbox_usize(v_i_5263_);
lean_dec(v_i_5263_);
v_stop_boxed_5267_ = lean_unbox_usize(v_stop_5264_);
lean_dec(v_stop_5264_);
v_res_5268_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_as_5262_, v_i_boxed_5266_, v_stop_boxed_5267_, v_b_5265_);
lean_dec_ref(v_as_5262_);
return v_res_5268_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_materializeDeps(lean_object* v_ws_5278_, lean_object* v_manifest_5279_, lean_object* v_leanOpts_5280_, uint8_t v_reconfigure_5281_, lean_object* v_overrides_5282_, lean_object* v_a_5283_){
_start:
{
lean_object* v___y_5286_; lean_object* v___y_5287_; lean_object* v___y_5288_; lean_object* v___y_5289_; lean_object* v___y_5290_; lean_object* v___y_5303_; lean_object* v___y_5304_; lean_object* v___y_5305_; lean_object* v___y_5306_; lean_object* v___y_5307_; lean_object* v___y_5308_; lean_object* v___y_5309_; lean_object* v___y_5317_; lean_object* v___y_5318_; lean_object* v___y_5319_; lean_object* v___y_5320_; lean_object* v___y_5321_; lean_object* v___y_5322_; lean_object* v___y_5323_; lean_object* v___y_5330_; lean_object* v___y_5331_; lean_object* v___y_5332_; lean_object* v___y_5333_; lean_object* v_packagesDir_x3f_5372_; lean_object* v_packages_5373_; lean_object* v___y_5375_; lean_object* v___y_5376_; lean_object* v___y_5385_; lean_object* v___x_5393_; lean_object* v___x_5394_; uint8_t v___x_5395_; 
v_packagesDir_x3f_5372_ = lean_ctor_get(v_manifest_5279_, 2);
lean_inc(v_packagesDir_x3f_5372_);
v_packages_5373_ = lean_ctor_get(v_manifest_5279_, 3);
lean_inc_ref(v_packages_5373_);
lean_dec_ref(v_manifest_5279_);
v___x_5393_ = lean_array_get_size(v_packages_5373_);
v___x_5394_ = lean_unsigned_to_nat(0u);
v___x_5395_ = lean_nat_dec_eq(v___x_5393_, v___x_5394_);
if (v___x_5395_ == 0)
{
lean_object* v_packages_5396_; lean_object* v___x_5397_; lean_object* v_config_5398_; lean_object* v_toWorkspaceConfig_5399_; lean_object* v___x_5400_; lean_object* v___x_5401_; lean_object* v___x_5402_; uint8_t v___x_5403_; 
v_packages_5396_ = lean_ctor_get(v_ws_5278_, 4);
v___x_5397_ = lean_array_fget_borrowed(v_packages_5396_, v___x_5394_);
v_config_5398_ = lean_ctor_get(v___x_5397_, 6);
v_toWorkspaceConfig_5399_ = lean_ctor_get(v_config_5398_, 0);
lean_inc_ref(v_toWorkspaceConfig_5399_);
v___x_5400_ = l_System_FilePath_normalize(v_toWorkspaceConfig_5399_);
v___x_5401_ = l_Lake_mkRelPathString(v___x_5400_);
v___x_5402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5402_, 0, v___x_5401_);
v___x_5403_ = l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(v_packagesDir_x3f_5372_, v___x_5402_);
lean_dec_ref_known(v___x_5402_, 1);
if (v___x_5403_ == 0)
{
lean_object* v___x_5404_; lean_object* v___x_5405_; 
v___x_5404_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__4));
lean_inc_ref(v_a_5283_);
v___x_5405_ = lean_apply_2(v_a_5283_, v___x_5404_, lean_box(0));
v___y_5385_ = v_a_5283_;
goto v___jp_5384_;
}
else
{
v___y_5385_ = v_a_5283_;
goto v___jp_5384_;
}
}
else
{
v___y_5385_ = v_a_5283_;
goto v___jp_5384_;
}
v___jp_5285_:
{
lean_object* v___x_5291_; lean_object* v___x_5292_; 
v___x_5291_ = lean_array_get_size(v___y_5287_);
lean_dec_ref(v___y_5287_);
v___x_5292_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_5290_, v___y_5288_, v_leanOpts_5280_, v_reconfigure_5281_, v_ws_5278_, v___y_5286_, v___x_5291_, v___y_5289_);
lean_dec(v___y_5290_);
if (lean_obj_tag(v___x_5292_) == 0)
{
lean_object* v_a_5293_; lean_object* v___x_5295_; uint8_t v_isShared_5296_; uint8_t v_isSharedCheck_5301_; 
v_a_5293_ = lean_ctor_get(v___x_5292_, 0);
v_isSharedCheck_5301_ = !lean_is_exclusive(v___x_5292_);
if (v_isSharedCheck_5301_ == 0)
{
v___x_5295_ = v___x_5292_;
v_isShared_5296_ = v_isSharedCheck_5301_;
goto v_resetjp_5294_;
}
else
{
lean_inc(v_a_5293_);
lean_dec(v___x_5292_);
v___x_5295_ = lean_box(0);
v_isShared_5296_ = v_isSharedCheck_5301_;
goto v_resetjp_5294_;
}
v_resetjp_5294_:
{
lean_object* v___x_5297_; lean_object* v___x_5299_; 
v___x_5297_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v_a_5293_);
if (v_isShared_5296_ == 0)
{
lean_ctor_set(v___x_5295_, 0, v___x_5297_);
v___x_5299_ = v___x_5295_;
goto v_reusejp_5298_;
}
else
{
lean_object* v_reuseFailAlloc_5300_; 
v_reuseFailAlloc_5300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5300_, 0, v___x_5297_);
v___x_5299_ = v_reuseFailAlloc_5300_;
goto v_reusejp_5298_;
}
v_reusejp_5298_:
{
return v___x_5299_;
}
}
}
else
{
return v___x_5292_;
}
}
v___jp_5302_:
{
if (lean_obj_tag(v___y_5309_) == 0)
{
lean_dec_ref(v___y_5304_);
v___y_5286_ = v___y_5303_;
v___y_5287_ = v___y_5305_;
v___y_5288_ = v___y_5306_;
v___y_5289_ = v___y_5307_;
v___y_5290_ = v___y_5309_;
goto v___jp_5285_;
}
else
{
lean_object* v___x_5310_; uint8_t v___x_5311_; 
v___x_5310_ = lean_array_get_size(v___y_5304_);
lean_dec_ref(v___y_5304_);
v___x_5311_ = lean_nat_dec_eq(v___x_5310_, v___y_5308_);
if (v___x_5311_ == 0)
{
lean_object* v___x_5312_; lean_object* v___x_5313_; lean_object* v___x_5314_; lean_object* v___x_5315_; 
lean_dec_ref(v___y_5306_);
lean_dec_ref(v___y_5305_);
lean_dec(v___y_5303_);
lean_dec_ref(v_leanOpts_5280_);
lean_dec_ref(v_ws_5278_);
v___x_5312_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__1));
lean_inc_ref(v___y_5307_);
v___x_5313_ = lean_apply_2(v___y_5307_, v___x_5312_, lean_box(0));
v___x_5314_ = lean_box(0);
v___x_5315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5315_, 0, v___x_5314_);
return v___x_5315_;
}
else
{
v___y_5286_ = v___y_5303_;
v___y_5287_ = v___y_5305_;
v___y_5288_ = v___y_5306_;
v___y_5289_ = v___y_5307_;
v___y_5290_ = v___y_5309_;
goto v___jp_5285_;
}
}
}
v___jp_5316_:
{
lean_object* v___x_5324_; uint8_t v___x_5325_; 
v___x_5324_ = lean_array_get_size(v_overrides_5282_);
v___x_5325_ = lean_nat_dec_lt(v___y_5322_, v___x_5324_);
if (v___x_5325_ == 0)
{
v___y_5303_ = v___y_5317_;
v___y_5304_ = v___y_5318_;
v___y_5305_ = v___y_5319_;
v___y_5306_ = v___y_5320_;
v___y_5307_ = v___y_5321_;
v___y_5308_ = v___y_5322_;
v___y_5309_ = v___y_5323_;
goto v___jp_5302_;
}
else
{
size_t v___x_5326_; size_t v___x_5327_; lean_object* v___x_5328_; 
v___x_5326_ = ((size_t)0ULL);
v___x_5327_ = lean_usize_of_nat(v___x_5324_);
v___x_5328_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_overrides_5282_, v___x_5326_, v___x_5327_, v___y_5323_);
v___y_5303_ = v___y_5317_;
v___y_5304_ = v___y_5318_;
v___y_5305_ = v___y_5319_;
v___y_5306_ = v___y_5320_;
v___y_5307_ = v___y_5321_;
v___y_5308_ = v___y_5322_;
v___y_5309_ = v___x_5328_;
goto v___jp_5302_;
}
}
v___jp_5329_:
{
lean_object* v_packages_5334_; lean_object* v___x_5335_; lean_object* v_wsIdx_5336_; lean_object* v_dir_5337_; lean_object* v_depConfigs_5338_; lean_object* v___x_5339_; 
v_packages_5334_ = lean_ctor_get(v_ws_5278_, 4);
v___x_5335_ = lean_array_fget_borrowed(v_packages_5334_, v___y_5332_);
v_wsIdx_5336_ = lean_ctor_get(v___x_5335_, 0);
v_dir_5337_ = lean_ctor_get(v___x_5335_, 4);
v_depConfigs_5338_ = lean_ctor_get(v___x_5335_, 12);
v___x_5339_ = l___private_Lake_Load_Resolve_0__Lake_validateManifest(v___y_5333_, v_depConfigs_5338_, v___y_5331_);
if (lean_obj_tag(v___x_5339_) == 0)
{
lean_object* v___x_5340_; lean_object* v___x_5341_; lean_object* v___x_5342_; lean_object* v___x_5343_; lean_object* v___x_5344_; 
lean_dec_ref_known(v___x_5339_, 1);
v___x_5340_ = l_Lake_defaultLakeDir;
lean_inc_ref(v_dir_5337_);
v___x_5341_ = l_Lake_joinRelative(v_dir_5337_, v___x_5340_);
v___x_5342_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__2));
v___x_5343_ = l_Lake_joinRelative(v___x_5341_, v___x_5342_);
v___x_5344_ = l_Lake_Manifest_tryLoadEntries(v___x_5343_);
if (lean_obj_tag(v___x_5344_) == 0)
{
lean_object* v_a_5345_; lean_object* v___x_5346_; uint8_t v___x_5347_; 
v_a_5345_ = lean_ctor_get(v___x_5344_, 0);
lean_inc(v_a_5345_);
lean_dec_ref_known(v___x_5344_, 1);
v___x_5346_ = lean_array_get_size(v_a_5345_);
v___x_5347_ = lean_nat_dec_lt(v___y_5332_, v___x_5346_);
if (v___x_5347_ == 0)
{
lean_dec(v_a_5345_);
lean_inc_ref(v_packages_5334_);
lean_inc_ref(v_depConfigs_5338_);
lean_inc(v_wsIdx_5336_);
v___y_5317_ = v_wsIdx_5336_;
v___y_5318_ = v_depConfigs_5338_;
v___y_5319_ = v_packages_5334_;
v___y_5320_ = v___y_5330_;
v___y_5321_ = v___y_5331_;
v___y_5322_ = v___y_5332_;
v___y_5323_ = v___y_5333_;
goto v___jp_5316_;
}
else
{
size_t v___x_5348_; size_t v___x_5349_; lean_object* v___x_5350_; 
v___x_5348_ = ((size_t)0ULL);
v___x_5349_ = lean_usize_of_nat(v___x_5346_);
v___x_5350_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_a_5345_, v___x_5348_, v___x_5349_, v___y_5333_);
lean_dec(v_a_5345_);
lean_inc_ref(v_packages_5334_);
lean_inc_ref(v_depConfigs_5338_);
lean_inc(v_wsIdx_5336_);
v___y_5317_ = v_wsIdx_5336_;
v___y_5318_ = v_depConfigs_5338_;
v___y_5319_ = v_packages_5334_;
v___y_5320_ = v___y_5330_;
v___y_5321_ = v___y_5331_;
v___y_5322_ = v___y_5332_;
v___y_5323_ = v___x_5350_;
goto v___jp_5316_;
}
}
else
{
lean_object* v_a_5351_; lean_object* v___x_5353_; uint8_t v_isShared_5354_; uint8_t v_isSharedCheck_5363_; 
lean_dec(v___y_5333_);
lean_dec_ref(v___y_5330_);
lean_dec_ref(v_leanOpts_5280_);
lean_dec_ref(v_ws_5278_);
v_a_5351_ = lean_ctor_get(v___x_5344_, 0);
v_isSharedCheck_5363_ = !lean_is_exclusive(v___x_5344_);
if (v_isSharedCheck_5363_ == 0)
{
v___x_5353_ = v___x_5344_;
v_isShared_5354_ = v_isSharedCheck_5363_;
goto v_resetjp_5352_;
}
else
{
lean_inc(v_a_5351_);
lean_dec(v___x_5344_);
v___x_5353_ = lean_box(0);
v_isShared_5354_ = v_isSharedCheck_5363_;
goto v_resetjp_5352_;
}
v_resetjp_5352_:
{
lean_object* v___x_5355_; uint8_t v___x_5356_; lean_object* v___x_5357_; lean_object* v___x_5358_; lean_object* v___x_5359_; lean_object* v___x_5361_; 
v___x_5355_ = lean_io_error_to_string(v_a_5351_);
v___x_5356_ = 3;
v___x_5357_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5357_, 0, v___x_5355_);
lean_ctor_set_uint8(v___x_5357_, sizeof(void*)*1, v___x_5356_);
lean_inc_ref(v___y_5331_);
v___x_5358_ = lean_apply_2(v___y_5331_, v___x_5357_, lean_box(0));
v___x_5359_ = lean_box(0);
if (v_isShared_5354_ == 0)
{
lean_ctor_set(v___x_5353_, 0, v___x_5359_);
v___x_5361_ = v___x_5353_;
goto v_reusejp_5360_;
}
else
{
lean_object* v_reuseFailAlloc_5362_; 
v_reuseFailAlloc_5362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5362_, 0, v___x_5359_);
v___x_5361_ = v_reuseFailAlloc_5362_;
goto v_reusejp_5360_;
}
v_reusejp_5360_:
{
return v___x_5361_;
}
}
}
}
else
{
lean_object* v_a_5364_; lean_object* v___x_5366_; uint8_t v_isShared_5367_; uint8_t v_isSharedCheck_5371_; 
lean_dec(v___y_5333_);
lean_dec_ref(v___y_5330_);
lean_dec_ref(v_leanOpts_5280_);
lean_dec_ref(v_ws_5278_);
v_a_5364_ = lean_ctor_get(v___x_5339_, 0);
v_isSharedCheck_5371_ = !lean_is_exclusive(v___x_5339_);
if (v_isSharedCheck_5371_ == 0)
{
v___x_5366_ = v___x_5339_;
v_isShared_5367_ = v_isSharedCheck_5371_;
goto v_resetjp_5365_;
}
else
{
lean_inc(v_a_5364_);
lean_dec(v___x_5339_);
v___x_5366_ = lean_box(0);
v_isShared_5367_ = v_isSharedCheck_5371_;
goto v_resetjp_5365_;
}
v_resetjp_5365_:
{
lean_object* v___x_5369_; 
if (v_isShared_5367_ == 0)
{
v___x_5369_ = v___x_5366_;
goto v_reusejp_5368_;
}
else
{
lean_object* v_reuseFailAlloc_5370_; 
v_reuseFailAlloc_5370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5370_, 0, v_a_5364_);
v___x_5369_ = v_reuseFailAlloc_5370_;
goto v_reusejp_5368_;
}
v_reusejp_5368_:
{
return v___x_5369_;
}
}
}
}
v___jp_5374_:
{
lean_object* v_pkgEntries_5377_; lean_object* v___x_5378_; lean_object* v___x_5379_; uint8_t v___x_5380_; 
v_pkgEntries_5377_ = lean_box(1);
v___x_5378_ = lean_unsigned_to_nat(0u);
v___x_5379_ = lean_array_get_size(v_packages_5373_);
v___x_5380_ = lean_nat_dec_lt(v___x_5378_, v___x_5379_);
if (v___x_5380_ == 0)
{
lean_dec_ref(v_packages_5373_);
v___y_5330_ = v___y_5376_;
v___y_5331_ = v___y_5375_;
v___y_5332_ = v___x_5378_;
v___y_5333_ = v_pkgEntries_5377_;
goto v___jp_5329_;
}
else
{
size_t v___x_5381_; size_t v___x_5382_; lean_object* v___x_5383_; 
v___x_5381_ = ((size_t)0ULL);
v___x_5382_ = lean_usize_of_nat(v___x_5379_);
v___x_5383_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_packages_5373_, v___x_5381_, v___x_5382_, v_pkgEntries_5377_);
lean_dec_ref(v_packages_5373_);
v___y_5330_ = v___y_5376_;
v___y_5331_ = v___y_5375_;
v___y_5332_ = v___x_5378_;
v___y_5333_ = v___x_5383_;
goto v___jp_5329_;
}
}
v___jp_5384_:
{
if (lean_obj_tag(v_packagesDir_x3f_5372_) == 0)
{
lean_object* v_packages_5386_; lean_object* v___x_5387_; lean_object* v___x_5388_; lean_object* v_config_5389_; lean_object* v_toWorkspaceConfig_5390_; lean_object* v___x_5391_; 
v_packages_5386_ = lean_ctor_get(v_ws_5278_, 4);
v___x_5387_ = lean_unsigned_to_nat(0u);
v___x_5388_ = lean_array_fget_borrowed(v_packages_5386_, v___x_5387_);
v_config_5389_ = lean_ctor_get(v___x_5388_, 6);
v_toWorkspaceConfig_5390_ = lean_ctor_get(v_config_5389_, 0);
lean_inc_ref(v_toWorkspaceConfig_5390_);
v___x_5391_ = l_System_FilePath_normalize(v_toWorkspaceConfig_5390_);
v___y_5375_ = v___y_5385_;
v___y_5376_ = v___x_5391_;
goto v___jp_5374_;
}
else
{
lean_object* v_val_5392_; 
v_val_5392_ = lean_ctor_get(v_packagesDir_x3f_5372_, 0);
lean_inc(v_val_5392_);
lean_dec_ref_known(v_packagesDir_x3f_5372_, 1);
v___y_5375_ = v___y_5385_;
v___y_5376_ = v_val_5392_;
goto v___jp_5374_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_materializeDeps___boxed(lean_object* v_ws_5406_, lean_object* v_manifest_5407_, lean_object* v_leanOpts_5408_, lean_object* v_reconfigure_5409_, lean_object* v_overrides_5410_, lean_object* v_a_5411_, lean_object* v_a_5412_){
_start:
{
uint8_t v_reconfigure_boxed_5413_; lean_object* v_res_5414_; 
v_reconfigure_boxed_5413_ = lean_unbox(v_reconfigure_5409_);
v_res_5414_ = l_Lake_Workspace_materializeDeps(v_ws_5406_, v_manifest_5407_, v_leanOpts_5408_, v_reconfigure_boxed_5413_, v_overrides_5410_, v_a_5411_);
lean_dec_ref(v_a_5411_);
lean_dec_ref(v_overrides_5410_);
return v_res_5414_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0(lean_object* v___y_5415_, lean_object* v___y_5416_, lean_object* v_leanOpts_5417_, uint8_t v_reconfigure_5418_, lean_object* v_ws_5419_, lean_object* v_i_5420_, lean_object* v_i__lt_5421_, lean_object* v_next_5422_, lean_object* v_lt__next_5423_, lean_object* v___y_5424_){
_start:
{
lean_object* v___x_5426_; 
v___x_5426_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_5415_, v___y_5416_, v_leanOpts_5417_, v_reconfigure_5418_, v_ws_5419_, v_i_5420_, v_next_5422_, v___y_5424_);
return v___x_5426_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___boxed(lean_object* v___y_5427_, lean_object* v___y_5428_, lean_object* v_leanOpts_5429_, lean_object* v_reconfigure_5430_, lean_object* v_ws_5431_, lean_object* v_i_5432_, lean_object* v_i__lt_5433_, lean_object* v_next_5434_, lean_object* v_lt__next_5435_, lean_object* v___y_5436_, lean_object* v___y_5437_){
_start:
{
uint8_t v_reconfigure_boxed_5438_; lean_object* v_res_5439_; 
v_reconfigure_boxed_5438_ = lean_unbox(v_reconfigure_5430_);
v_res_5439_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0(v___y_5427_, v___y_5428_, v_leanOpts_5429_, v_reconfigure_boxed_5438_, v_ws_5431_, v_i_5432_, v_i__lt_5433_, v_next_5434_, v_lt__next_5435_, v___y_5436_);
lean_dec_ref(v___y_5436_);
lean_dec(v___y_5427_);
return v_res_5439_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2(lean_object* v_start_5440_, lean_object* v_pkg_5441_, lean_object* v___y_5442_, lean_object* v___y_5443_, lean_object* v_leanOpts_5444_, uint8_t v_reconfigure_5445_, lean_object* v_as_5446_, size_t v_i_5447_, size_t v_stop_5448_, lean_object* v_b_5449_, lean_object* v___y_5450_){
_start:
{
lean_object* v___x_5452_; 
v___x_5452_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_5441_, v___y_5442_, v___y_5443_, v_leanOpts_5444_, v_reconfigure_5445_, v_as_5446_, v_i_5447_, v_stop_5448_, v_b_5449_, v___y_5450_);
return v___x_5452_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___boxed(lean_object* v_start_5453_, lean_object* v_pkg_5454_, lean_object* v___y_5455_, lean_object* v___y_5456_, lean_object* v_leanOpts_5457_, lean_object* v_reconfigure_5458_, lean_object* v_as_5459_, lean_object* v_i_5460_, lean_object* v_stop_5461_, lean_object* v_b_5462_, lean_object* v___y_5463_, lean_object* v___y_5464_){
_start:
{
uint8_t v_reconfigure_boxed_5465_; size_t v_i_boxed_5466_; size_t v_stop_boxed_5467_; lean_object* v_res_5468_; 
v_reconfigure_boxed_5465_ = lean_unbox(v_reconfigure_5458_);
v_i_boxed_5466_ = lean_unbox_usize(v_i_5460_);
lean_dec(v_i_5460_);
v_stop_boxed_5467_ = lean_unbox_usize(v_stop_5461_);
lean_dec(v_stop_5461_);
v_res_5468_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2(v_start_5453_, v_pkg_5454_, v___y_5455_, v___y_5456_, v_leanOpts_5457_, v_reconfigure_boxed_5465_, v_as_5459_, v_i_boxed_5466_, v_stop_boxed_5467_, v_b_5462_, v___y_5463_);
lean_dec_ref(v___y_5463_);
lean_dec_ref(v_as_5459_);
lean_dec(v___y_5455_);
lean_dec(v_start_5453_);
return v_res_5468_;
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
