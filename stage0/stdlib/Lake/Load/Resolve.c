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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_System_FilePath_normalize(lean_object*);
lean_object* l_Lake_Dependency_materialize(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lake_PackageEntry_materialize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_push(lean_object*, lean_object*);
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
lean_object* lean_io_exit(uint8_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lake_Env_noToolchainVars(lean_object*);
lean_object* lean_io_process_spawn(lean_object*);
lean_object* lean_io_process_child_wait(lean_object*, lean_object*);
uint8_t lean_uint32_to_uint8(uint32_t);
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
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__5_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__5_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__5_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__3_splitter___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint32_t l___private_Lake_Load_Resolve_0__Lake_restartCode;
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
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "cannot auto-restart; you will need to manually restart Lake"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__1 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__1_value;
static const lean_ctor_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__1_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "no Elan detected; you will need to manually restart Lake"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3_value;
static const lean_ctor_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__4 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__4_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "restarting Lake via Elan"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__5 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__5_value;
static const lean_ctor_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__5_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6_value;
static const lean_ctor_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "run"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "--install"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__9 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__9_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lake"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10_value;
static lean_once_cell_t l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__11;
static lean_once_cell_t l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "updating toolchain to '"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "toolchain not updated; no toolchain information found"};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__14 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__14_value;
static const lean_ctor_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__14_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15 = (const lean_object*)&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15_value;
static const lean_string_object l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "toolchain not updated; already up-to-date"};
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6(lean_object* v_start_879_, lean_object* v_leanOpts_880_, uint8_t v_reconfigure_881_, lean_object* v_inst_882_, lean_object* v_resolve_883_, lean_object* v_pkg_884_, lean_object* v_toBind_885_, lean_object* v_baseName_886_, lean_object* v_inst_887_, lean_object* v_toPure_888_, lean_object* v_dep_889_, lean_object* v_s_890_){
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
if (lean_obj_tag(v___x_896_) == 0)
{
lean_object* v_name_897_; lean_object* v_opts_898_; lean_object* v___x_899_; lean_object* v___f_900_; lean_object* v___f_901_; uint8_t v___x_902_; 
lean_dec(v_toPure_888_);
v_name_897_ = lean_ctor_get(v_dep_889_, 0);
v_opts_898_ = lean_ctor_get(v_dep_889_, 4);
v___x_899_ = lean_box(v_reconfigure_881_);
lean_inc(v_opts_898_);
v___f_900_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__3___boxed), 7, 6);
lean_closure_set(v___f_900_, 0, v_start_879_);
lean_closure_set(v___f_900_, 1, v_s_890_);
lean_closure_set(v___f_900_, 2, v_opts_898_);
lean_closure_set(v___f_900_, 3, v_leanOpts_880_);
lean_closure_set(v___f_900_, 4, v___x_899_);
lean_closure_set(v___f_900_, 5, v_inst_882_);
lean_inc_ref(v___f_900_);
lean_inc(v_toBind_885_);
lean_inc_ref(v_ws_891_);
lean_inc_ref(v_dep_889_);
lean_inc_ref(v_pkg_884_);
lean_inc(v_resolve_883_);
v___f_901_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__4), 7, 6);
lean_closure_set(v___f_901_, 0, v_resolve_883_);
lean_closure_set(v___f_901_, 1, v_pkg_884_);
lean_closure_set(v___f_901_, 2, v_dep_889_);
lean_closure_set(v___f_901_, 3, v_ws_891_);
lean_closure_set(v___f_901_, 4, v_toBind_885_);
lean_closure_set(v___f_901_, 5, v___f_900_);
v___x_902_ = lean_name_eq(v_baseName_886_, v_name_897_);
if (v___x_902_ == 0)
{
lean_object* v___x_903_; lean_object* v___x_904_; 
lean_dec_ref(v___f_901_);
lean_dec(v_inst_887_);
lean_dec(v_baseName_886_);
v___x_903_ = lean_box(0);
v___x_904_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__4(v_resolve_883_, v_pkg_884_, v_dep_889_, v_ws_891_, v_toBind_885_, v___f_900_, v___x_903_);
return v___x_904_;
}
else
{
lean_object* v___f_905_; uint8_t v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; 
lean_dec_ref(v___f_900_);
lean_dec_ref(v_ws_891_);
lean_dec_ref(v_dep_889_);
lean_dec_ref(v_pkg_884_);
lean_dec(v_resolve_883_);
v___f_905_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__5), 2, 1);
lean_closure_set(v___f_905_, 0, v___f_901_);
v___x_906_ = 0;
v___x_907_ = l_Lean_Name_toString(v_baseName_886_, v___x_906_);
v___x_908_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_909_ = lean_string_append(v___x_907_, v___x_908_);
v___x_910_ = lean_apply_2(v_inst_887_, lean_box(0), v___x_909_);
v___x_911_ = lean_apply_4(v_toBind_885_, lean_box(0), lean_box(0), v___x_910_, v___f_905_);
return v___x_911_;
}
}
else
{
lean_object* v___x_913_; uint8_t v_isShared_914_; uint8_t v_isSharedCheck_921_; 
lean_inc_ref(v_depIdxs_892_);
lean_dec_ref(v_dep_889_);
lean_dec(v_inst_887_);
lean_dec(v_baseName_886_);
lean_dec(v_toBind_885_);
lean_dec_ref(v_pkg_884_);
lean_dec(v_resolve_883_);
lean_dec(v_inst_882_);
lean_dec_ref(v_leanOpts_880_);
lean_dec(v_start_879_);
v_isSharedCheck_921_ = !lean_is_exclusive(v_s_890_);
if (v_isSharedCheck_921_ == 0)
{
lean_object* v_unused_922_; lean_object* v_unused_923_; 
v_unused_922_ = lean_ctor_get(v_s_890_, 1);
lean_dec(v_unused_922_);
v_unused_923_ = lean_ctor_get(v_s_890_, 0);
lean_dec(v_unused_923_);
v___x_913_ = v_s_890_;
v_isShared_914_ = v_isSharedCheck_921_;
goto v_resetjp_912_;
}
else
{
lean_dec(v_s_890_);
v___x_913_ = lean_box(0);
v_isShared_914_ = v_isSharedCheck_921_;
goto v_resetjp_912_;
}
v_resetjp_912_:
{
lean_object* v_val_915_; lean_object* v___x_916_; lean_object* v___x_918_; 
v_val_915_ = lean_ctor_get(v___x_896_, 0);
lean_inc(v_val_915_);
lean_dec_ref_known(v___x_896_, 1);
v___x_916_ = lean_array_push(v_depIdxs_892_, v_val_915_);
if (v_isShared_914_ == 0)
{
lean_ctor_set(v___x_913_, 1, v___x_916_);
v___x_918_ = v___x_913_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v_ws_891_);
lean_ctor_set(v_reuseFailAlloc_920_, 1, v___x_916_);
v___x_918_ = v_reuseFailAlloc_920_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
lean_object* v___x_919_; 
v___x_919_ = lean_apply_2(v_toPure_888_, lean_box(0), v___x_918_);
return v___x_919_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___boxed(lean_object* v_start_924_, lean_object* v_leanOpts_925_, lean_object* v_reconfigure_926_, lean_object* v_inst_927_, lean_object* v_resolve_928_, lean_object* v_pkg_929_, lean_object* v_toBind_930_, lean_object* v_baseName_931_, lean_object* v_inst_932_, lean_object* v_toPure_933_, lean_object* v_dep_934_, lean_object* v_s_935_){
_start:
{
uint8_t v_reconfigure_boxed_936_; lean_object* v_res_937_; 
v_reconfigure_boxed_936_ = lean_unbox(v_reconfigure_926_);
v_res_937_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6(v_start_924_, v_leanOpts_925_, v_reconfigure_boxed_936_, v_inst_927_, v_resolve_928_, v_pkg_929_, v_toBind_930_, v_baseName_931_, v_inst_932_, v_toPure_933_, v_dep_934_, v_s_935_);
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
lean_inc(v_toPure_999_);
lean_inc(v_toBind_998_);
v___f_1011_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___boxed), 12, 10);
lean_closure_set(v___f_1011_, 0, v_start_1009_);
lean_closure_set(v___f_1011_, 1, v_leanOpts_988_);
lean_closure_set(v___f_1011_, 2, v___x_1010_);
lean_closure_set(v___f_1011_, 3, v_inst_986_);
lean_closure_set(v___f_1011_, 4, v_resolve_987_);
lean_closure_set(v___f_1011_, 5, v_pkg_994_);
lean_closure_set(v___f_1011_, 6, v_toBind_998_);
lean_closure_set(v___f_1011_, 7, v_baseName_996_);
lean_closure_set(v___f_1011_, 8, v_inst_985_);
lean_closure_set(v___f_1011_, 9, v_toPure_999_);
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
if (lean_obj_tag(v_x_1066_) == 0)
{
lean_object* v___x_1069_; 
lean_dec(v_h__1_1067_);
v___x_1069_ = lean_apply_2(v_h__2_1068_, v_x_1066_, lean_box(0));
return v___x_1069_;
}
else
{
lean_object* v_val_1070_; lean_object* v___x_1071_; 
lean_dec(v_h__2_1068_);
v_val_1070_ = lean_ctor_get(v_x_1066_, 0);
lean_inc(v_val_1070_);
lean_dec_ref_known(v_x_1066_, 1);
v___x_1071_ = lean_apply_1(v_h__1_1067_, v_val_1070_);
return v___x_1071_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__1_splitter(lean_object* v_ws_1072_, lean_object* v_s_1073_, lean_object* v_motive_1074_, lean_object* v_x_1075_, lean_object* v_h__1_1076_, lean_object* v_h__2_1077_){
_start:
{
if (lean_obj_tag(v_x_1075_) == 0)
{
lean_object* v___x_1078_; 
lean_dec(v_h__1_1076_);
v___x_1078_ = lean_apply_2(v_h__2_1077_, v_x_1075_, lean_box(0));
return v___x_1078_;
}
else
{
lean_object* v_val_1079_; lean_object* v___x_1080_; 
lean_dec(v_h__2_1077_);
v_val_1079_ = lean_ctor_get(v_x_1075_, 0);
lean_inc(v_val_1079_);
lean_dec_ref_known(v_x_1075_, 1);
v___x_1080_ = lean_apply_1(v_h__1_1076_, v_val_1079_);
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
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__5_splitter___redArg(lean_object* v_x_1088_, lean_object* v_h__1_1089_){
_start:
{
lean_object* v_ws_1090_; lean_object* v_depIdxs_1091_; lean_object* v___x_1092_; 
v_ws_1090_ = lean_ctor_get(v_x_1088_, 0);
lean_inc_ref(v_ws_1090_);
v_depIdxs_1091_ = lean_ctor_get(v_x_1088_, 1);
lean_inc_ref(v_depIdxs_1091_);
lean_dec_ref(v_x_1088_);
v___x_1092_ = lean_apply_4(v_h__1_1089_, v_ws_1090_, v_depIdxs_1091_, lean_box(0), lean_box(0));
return v___x_1092_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__5_splitter(lean_object* v_ws_1093_, lean_object* v_motive_1094_, lean_object* v_x_1095_, lean_object* v_h__1_1096_){
_start:
{
lean_object* v_ws_1097_; lean_object* v_depIdxs_1098_; lean_object* v___x_1099_; 
v_ws_1097_ = lean_ctor_get(v_x_1095_, 0);
lean_inc_ref(v_ws_1097_);
v_depIdxs_1098_ = lean_ctor_get(v_x_1095_, 1);
lean_inc_ref(v_depIdxs_1098_);
lean_dec_ref(v_x_1095_);
v___x_1099_ = lean_apply_4(v_h__1_1096_, v_ws_1097_, v_depIdxs_1098_, lean_box(0), lean_box(0));
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__5_splitter___boxed(lean_object* v_ws_1100_, lean_object* v_motive_1101_, lean_object* v_x_1102_, lean_object* v_h__1_1103_){
_start:
{
lean_object* v_res_1104_; 
v_res_1104_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__5_splitter(v_ws_1100_, v_motive_1101_, v_x_1102_, v_h__1_1103_);
lean_dec_ref(v_ws_1100_);
return v_res_1104_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__3_splitter___redArg(lean_object* v_h__1_1105_){
_start:
{
lean_object* v___x_1106_; 
v___x_1106_ = lean_apply_1(v_h__1_1105_, lean_box(0));
return v___x_1106_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__3_splitter(lean_object* v_ws_1107_, lean_object* v_motive_1108_, lean_object* v_x_1109_, lean_object* v_h__1_1110_){
_start:
{
lean_object* v___x_1111_; 
v___x_1111_ = lean_apply_1(v_h__1_1110_, lean_box(0));
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__3_splitter___boxed(lean_object* v_ws_1112_, lean_object* v_motive_1113_, lean_object* v_x_1114_, lean_object* v_h__1_1115_){
_start:
{
lean_object* v_res_1116_; 
v_res_1116_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__3_splitter(v_ws_1112_, v_motive_1113_, v_x_1114_, v_h__1_1115_);
lean_dec_ref(v_ws_1112_);
return v_res_1116_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg(lean_object* v_inst_1118_, lean_object* v_inst_1119_, lean_object* v_inst_1120_, lean_object* v_ws_1121_, lean_object* v_resolve_1122_, lean_object* v_root_1123_, lean_object* v_next_1124_, lean_object* v_leanOpts_1125_, uint8_t v_reconfigure_1126_){
_start:
{
lean_object* v_toApplicative_1127_; lean_object* v_toFunctor_1128_; lean_object* v_map_1129_; lean_object* v___f_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; 
v_toApplicative_1127_ = lean_ctor_get(v_inst_1118_, 0);
v_toFunctor_1128_ = lean_ctor_get(v_toApplicative_1127_, 0);
v_map_1129_ = lean_ctor_get(v_toFunctor_1128_, 0);
lean_inc(v_map_1129_);
v___f_1130_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___closed__0));
v___x_1131_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(v_inst_1118_, v_inst_1119_, v_inst_1120_, v_resolve_1122_, v_leanOpts_1125_, v_reconfigure_1126_, v_ws_1121_, v_root_1123_, v_next_1124_);
v___x_1132_ = lean_apply_4(v_map_1129_, lean_box(0), lean_box(0), v___f_1130_, v___x_1131_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___boxed(lean_object* v_inst_1133_, lean_object* v_inst_1134_, lean_object* v_inst_1135_, lean_object* v_ws_1136_, lean_object* v_resolve_1137_, lean_object* v_root_1138_, lean_object* v_next_1139_, lean_object* v_leanOpts_1140_, lean_object* v_reconfigure_1141_){
_start:
{
uint8_t v_reconfigure_boxed_1142_; lean_object* v_res_1143_; 
v_reconfigure_boxed_1142_ = lean_unbox(v_reconfigure_1141_);
v_res_1143_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg(v_inst_1133_, v_inst_1134_, v_inst_1135_, v_ws_1136_, v_resolve_1137_, v_root_1138_, v_next_1139_, v_leanOpts_1140_, v_reconfigure_boxed_1142_);
lean_dec(v_root_1138_);
return v_res_1143_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore(lean_object* v_m_1144_, lean_object* v_inst_1145_, lean_object* v_inst_1146_, lean_object* v_inst_1147_, lean_object* v_ws_1148_, lean_object* v_resolve_1149_, lean_object* v_root_1150_, lean_object* v_root__lt_1151_, lean_object* v_next_1152_, lean_object* v_next__lt_1153_, lean_object* v_leanOpts_1154_, uint8_t v_reconfigure_1155_){
_start:
{
lean_object* v_toApplicative_1156_; lean_object* v_toFunctor_1157_; lean_object* v_map_1158_; lean_object* v___f_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; 
v_toApplicative_1156_ = lean_ctor_get(v_inst_1145_, 0);
v_toFunctor_1157_ = lean_ctor_get(v_toApplicative_1156_, 0);
v_map_1158_ = lean_ctor_get(v_toFunctor_1157_, 0);
lean_inc(v_map_1158_);
v___f_1159_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___redArg___closed__0));
v___x_1160_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg(v_inst_1145_, v_inst_1146_, v_inst_1147_, v_resolve_1149_, v_leanOpts_1154_, v_reconfigure_1155_, v_ws_1148_, v_root_1150_, v_next_1152_);
v___x_1161_ = lean_apply_4(v_map_1158_, lean_box(0), lean_box(0), v___f_1159_, v___x_1160_);
return v___x_1161_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore___boxed(lean_object* v_m_1162_, lean_object* v_inst_1163_, lean_object* v_inst_1164_, lean_object* v_inst_1165_, lean_object* v_ws_1166_, lean_object* v_resolve_1167_, lean_object* v_root_1168_, lean_object* v_root__lt_1169_, lean_object* v_next_1170_, lean_object* v_next__lt_1171_, lean_object* v_leanOpts_1172_, lean_object* v_reconfigure_1173_){
_start:
{
uint8_t v_reconfigure_boxed_1174_; lean_object* v_res_1175_; 
v_reconfigure_boxed_1174_ = lean_unbox(v_reconfigure_1173_);
v_res_1175_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore(v_m_1162_, v_inst_1163_, v_inst_1164_, v_inst_1165_, v_ws_1166_, v_resolve_1167_, v_root_1168_, v_root__lt_1169_, v_next_1170_, v_next__lt_1171_, v_leanOpts_1172_, v_reconfigure_boxed_1174_);
lean_dec(v_root_1168_);
return v_res_1175_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_UpdateT_run___redArg(lean_object* v_x_1176_, lean_object* v_init_1177_){
_start:
{
lean_object* v___x_1178_; 
v___x_1178_ = lean_apply_1(v_x_1176_, v_init_1177_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_UpdateT_run(lean_object* v_m_1179_, lean_object* v_00_u03b1_1180_, lean_object* v_x_1181_, lean_object* v_init_1182_){
_start:
{
lean_object* v___x_1183_; 
v___x_1183_ = lean_apply_1(v_x_1181_, v_init_1182_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2(lean_object* v_as_1184_, size_t v_i_1185_, size_t v_stop_1186_, lean_object* v_b_1187_){
_start:
{
uint8_t v___x_1188_; 
v___x_1188_ = lean_usize_dec_eq(v_i_1185_, v_stop_1186_);
if (v___x_1188_ == 0)
{
lean_object* v___x_1189_; lean_object* v_name_1190_; lean_object* v___x_1191_; size_t v___x_1192_; size_t v___x_1193_; 
v___x_1189_ = lean_array_uget_borrowed(v_as_1184_, v_i_1185_);
v_name_1190_ = lean_ctor_get(v___x_1189_, 0);
lean_inc(v_name_1190_);
v___x_1191_ = l_Lean_NameSet_insert(v_b_1187_, v_name_1190_);
v___x_1192_ = ((size_t)1ULL);
v___x_1193_ = lean_usize_add(v_i_1185_, v___x_1192_);
v_i_1185_ = v___x_1193_;
v_b_1187_ = v___x_1191_;
goto _start;
}
else
{
return v_b_1187_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2___boxed(lean_object* v_as_1195_, lean_object* v_i_1196_, lean_object* v_stop_1197_, lean_object* v_b_1198_){
_start:
{
size_t v_i_boxed_1199_; size_t v_stop_boxed_1200_; lean_object* v_res_1201_; 
v_i_boxed_1199_ = lean_unbox_usize(v_i_1196_);
lean_dec(v_i_1196_);
v_stop_boxed_1200_ = lean_unbox_usize(v_stop_1197_);
lean_dec(v_stop_1197_);
v_res_1201_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2(v_as_1195_, v_i_boxed_1199_, v_stop_boxed_1200_, v_b_1198_);
lean_dec_ref(v_as_1195_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(lean_object* v_as_1202_, size_t v_sz_1203_, size_t v_i_1204_, lean_object* v_b_1205_, lean_object* v___y_1206_){
_start:
{
uint8_t v___x_1208_; 
v___x_1208_ = lean_usize_dec_lt(v_i_1204_, v_sz_1203_);
if (v___x_1208_ == 0)
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1209_, 0, v_b_1205_);
lean_ctor_set(v___x_1209_, 1, v___y_1206_);
v___x_1210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1209_);
return v___x_1210_;
}
else
{
lean_object* v_a_1211_; lean_object* v_name_1212_; lean_object* v___x_1213_; size_t v___x_1214_; size_t v___x_1215_; 
v_a_1211_ = lean_array_uget_borrowed(v_as_1202_, v_i_1204_);
v_name_1212_ = lean_ctor_get(v_a_1211_, 0);
lean_inc(v_name_1212_);
v___x_1213_ = l_Lean_NameSet_insert(v_b_1205_, v_name_1212_);
v___x_1214_ = ((size_t)1ULL);
v___x_1215_ = lean_usize_add(v_i_1204_, v___x_1214_);
v_i_1204_ = v___x_1215_;
v_b_1205_ = v___x_1213_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg___boxed(lean_object* v_as_1217_, lean_object* v_sz_1218_, lean_object* v_i_1219_, lean_object* v_b_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_){
_start:
{
size_t v_sz_boxed_1223_; size_t v_i_boxed_1224_; lean_object* v_res_1225_; 
v_sz_boxed_1223_ = lean_unbox_usize(v_sz_1218_);
lean_dec(v_sz_1218_);
v_i_boxed_1224_ = lean_unbox_usize(v_i_1219_);
lean_dec(v_i_1219_);
v_res_1225_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(v_as_1217_, v_sz_boxed_1223_, v_i_boxed_1224_, v_b_1220_, v___y_1221_);
lean_dec_ref(v_as_1217_);
return v_res_1225_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(lean_object* v_fst_1228_, lean_object* v_init_1229_, lean_object* v_x_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_){
_start:
{
if (lean_obj_tag(v_x_1230_) == 0)
{
lean_object* v_k_1234_; lean_object* v_l_1235_; lean_object* v_r_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; 
v_k_1234_ = lean_ctor_get(v_x_1230_, 1);
lean_inc(v_k_1234_);
v_l_1235_ = lean_ctor_get(v_x_1230_, 3);
lean_inc(v_l_1235_);
v_r_1236_ = lean_ctor_get(v_x_1230_, 4);
lean_inc(v_r_1236_);
lean_dec_ref_known(v_x_1230_, 5);
v___x_1237_ = lean_box(0);
v___x_1238_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(v_fst_1228_, v_init_1229_, v_l_1235_, v___y_1231_, v___y_1232_);
if (lean_obj_tag(v___x_1238_) == 0)
{
lean_object* v_a_1239_; lean_object* v___x_1241_; uint8_t v_isShared_1242_; uint8_t v_isSharedCheck_1257_; 
v_a_1239_ = lean_ctor_get(v___x_1238_, 0);
v_isSharedCheck_1257_ = !lean_is_exclusive(v___x_1238_);
if (v_isSharedCheck_1257_ == 0)
{
v___x_1241_ = v___x_1238_;
v_isShared_1242_ = v_isSharedCheck_1257_;
goto v_resetjp_1240_;
}
else
{
lean_inc(v_a_1239_);
lean_dec(v___x_1238_);
v___x_1241_ = lean_box(0);
v_isShared_1242_ = v_isSharedCheck_1257_;
goto v_resetjp_1240_;
}
v_resetjp_1240_:
{
lean_object* v_snd_1243_; uint8_t v___x_1244_; 
v_snd_1243_ = lean_ctor_get(v_a_1239_, 1);
lean_inc(v_snd_1243_);
lean_dec(v_a_1239_);
v___x_1244_ = l_Lean_NameSet_contains(v_fst_1228_, v_k_1234_);
if (v___x_1244_ == 0)
{
lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1254_; 
lean_dec(v_snd_1243_);
lean_dec(v_r_1236_);
v___x_1245_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__0));
v___x_1246_ = l_Lean_Name_toString(v_k_1234_, v___x_1244_);
v___x_1247_ = lean_string_append(v___x_1245_, v___x_1246_);
lean_dec_ref(v___x_1246_);
v___x_1248_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___closed__1));
v___x_1249_ = lean_string_append(v___x_1247_, v___x_1248_);
v___x_1250_ = 3;
v___x_1251_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1251_, 0, v___x_1249_);
lean_ctor_set_uint8(v___x_1251_, sizeof(void*)*1, v___x_1250_);
lean_inc_ref(v___y_1232_);
v___x_1252_ = lean_apply_2(v___y_1232_, v___x_1251_, lean_box(0));
if (v_isShared_1242_ == 0)
{
lean_ctor_set_tag(v___x_1241_, 1);
lean_ctor_set(v___x_1241_, 0, v___x_1237_);
v___x_1254_ = v___x_1241_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1255_; 
v_reuseFailAlloc_1255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1255_, 0, v___x_1237_);
v___x_1254_ = v_reuseFailAlloc_1255_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
return v___x_1254_;
}
}
else
{
lean_del_object(v___x_1241_);
lean_dec(v_k_1234_);
v_init_1229_ = v___x_1237_;
v_x_1230_ = v_r_1236_;
v___y_1231_ = v_snd_1243_;
goto _start;
}
}
}
else
{
lean_dec(v_r_1236_);
lean_dec(v_k_1234_);
return v___x_1238_;
}
}
else
{
lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; 
v___x_1258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1258_, 0, v_init_1229_);
v___x_1259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1259_, 0, v___x_1258_);
lean_ctor_set(v___x_1259_, 1, v___y_1231_);
v___x_1260_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1260_, 0, v___x_1259_);
return v___x_1260_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1___boxed(lean_object* v_fst_1261_, lean_object* v_init_1262_, lean_object* v_x_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(v_fst_1261_, v_init_1262_, v_x_1263_, v___y_1264_, v___y_1265_);
lean_dec_ref(v___y_1265_);
lean_dec(v_fst_1261_);
return v_res_1267_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(lean_object* v_toUpdate_1268_, lean_object* v_depConfigs_1269_, lean_object* v___x_1270_, lean_object* v_entries_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_){
_start:
{
lean_object* v___y_1276_; 
if (lean_obj_tag(v_toUpdate_1268_) == 0)
{
lean_object* v___x_1318_; lean_object* v___x_1319_; uint8_t v___x_1320_; 
v___x_1318_ = l_Lean_NameSet_empty;
v___x_1319_ = lean_array_get_size(v_depConfigs_1269_);
v___x_1320_ = lean_nat_dec_lt(v___x_1270_, v___x_1319_);
if (v___x_1320_ == 0)
{
v___y_1276_ = v___x_1318_;
goto v___jp_1275_;
}
else
{
size_t v___x_1321_; size_t v___x_1322_; lean_object* v___x_1323_; 
v___x_1321_ = ((size_t)0ULL);
v___x_1322_ = lean_usize_of_nat(v___x_1319_);
v___x_1323_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__2(v_depConfigs_1269_, v___x_1321_, v___x_1322_, v___x_1318_);
v___y_1276_ = v___x_1323_;
goto v___jp_1275_;
}
}
else
{
lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; 
v___x_1324_ = lean_box(0);
v___x_1325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1325_, 0, v___x_1324_);
lean_ctor_set(v___x_1325_, 1, v___y_1272_);
v___x_1326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1326_, 0, v___x_1325_);
return v___x_1326_;
}
v___jp_1275_:
{
size_t v_sz_1277_; size_t v___x_1278_; lean_object* v___x_1279_; 
v_sz_1277_ = lean_array_size(v_entries_1271_);
v___x_1278_ = ((size_t)0ULL);
v___x_1279_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(v_entries_1271_, v_sz_1277_, v___x_1278_, v___y_1276_, v___y_1272_);
if (lean_obj_tag(v___x_1279_) == 0)
{
lean_object* v_a_1280_; lean_object* v_fst_1281_; lean_object* v_snd_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; 
v_a_1280_ = lean_ctor_get(v___x_1279_, 0);
lean_inc(v_a_1280_);
lean_dec_ref_known(v___x_1279_, 1);
v_fst_1281_ = lean_ctor_get(v_a_1280_, 0);
lean_inc(v_fst_1281_);
v_snd_1282_ = lean_ctor_get(v_a_1280_, 1);
lean_inc(v_snd_1282_);
lean_dec(v_a_1280_);
v___x_1283_ = lean_box(0);
v___x_1284_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__1(v_fst_1281_, v___x_1283_, v_toUpdate_1268_, v_snd_1282_, v___y_1273_);
lean_dec(v_fst_1281_);
if (lean_obj_tag(v___x_1284_) == 0)
{
lean_object* v_a_1285_; lean_object* v___x_1287_; uint8_t v_isShared_1288_; uint8_t v_isSharedCheck_1301_; 
v_a_1285_ = lean_ctor_get(v___x_1284_, 0);
v_isSharedCheck_1301_ = !lean_is_exclusive(v___x_1284_);
if (v_isSharedCheck_1301_ == 0)
{
v___x_1287_ = v___x_1284_;
v_isShared_1288_ = v_isSharedCheck_1301_;
goto v_resetjp_1286_;
}
else
{
lean_inc(v_a_1285_);
lean_dec(v___x_1284_);
v___x_1287_ = lean_box(0);
v_isShared_1288_ = v_isSharedCheck_1301_;
goto v_resetjp_1286_;
}
v_resetjp_1286_:
{
lean_object* v_snd_1289_; lean_object* v___x_1291_; uint8_t v_isShared_1292_; uint8_t v_isSharedCheck_1299_; 
v_snd_1289_ = lean_ctor_get(v_a_1285_, 1);
v_isSharedCheck_1299_ = !lean_is_exclusive(v_a_1285_);
if (v_isSharedCheck_1299_ == 0)
{
lean_object* v_unused_1300_; 
v_unused_1300_ = lean_ctor_get(v_a_1285_, 0);
lean_dec(v_unused_1300_);
v___x_1291_ = v_a_1285_;
v_isShared_1292_ = v_isSharedCheck_1299_;
goto v_resetjp_1290_;
}
else
{
lean_inc(v_snd_1289_);
lean_dec(v_a_1285_);
v___x_1291_ = lean_box(0);
v_isShared_1292_ = v_isSharedCheck_1299_;
goto v_resetjp_1290_;
}
v_resetjp_1290_:
{
lean_object* v___x_1294_; 
if (v_isShared_1292_ == 0)
{
lean_ctor_set(v___x_1291_, 0, v___x_1283_);
v___x_1294_ = v___x_1291_;
goto v_reusejp_1293_;
}
else
{
lean_object* v_reuseFailAlloc_1298_; 
v_reuseFailAlloc_1298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1298_, 0, v___x_1283_);
lean_ctor_set(v_reuseFailAlloc_1298_, 1, v_snd_1289_);
v___x_1294_ = v_reuseFailAlloc_1298_;
goto v_reusejp_1293_;
}
v_reusejp_1293_:
{
lean_object* v___x_1296_; 
if (v_isShared_1288_ == 0)
{
lean_ctor_set(v___x_1287_, 0, v___x_1294_);
v___x_1296_ = v___x_1287_;
goto v_reusejp_1295_;
}
else
{
lean_object* v_reuseFailAlloc_1297_; 
v_reuseFailAlloc_1297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1297_, 0, v___x_1294_);
v___x_1296_ = v_reuseFailAlloc_1297_;
goto v_reusejp_1295_;
}
v_reusejp_1295_:
{
return v___x_1296_;
}
}
}
}
}
else
{
lean_object* v_a_1302_; lean_object* v___x_1304_; uint8_t v_isShared_1305_; uint8_t v_isSharedCheck_1309_; 
v_a_1302_ = lean_ctor_get(v___x_1284_, 0);
v_isSharedCheck_1309_ = !lean_is_exclusive(v___x_1284_);
if (v_isSharedCheck_1309_ == 0)
{
v___x_1304_ = v___x_1284_;
v_isShared_1305_ = v_isSharedCheck_1309_;
goto v_resetjp_1303_;
}
else
{
lean_inc(v_a_1302_);
lean_dec(v___x_1284_);
v___x_1304_ = lean_box(0);
v_isShared_1305_ = v_isSharedCheck_1309_;
goto v_resetjp_1303_;
}
v_resetjp_1303_:
{
lean_object* v___x_1307_; 
if (v_isShared_1305_ == 0)
{
v___x_1307_ = v___x_1304_;
goto v_reusejp_1306_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v_a_1302_);
v___x_1307_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1306_;
}
v_reusejp_1306_:
{
return v___x_1307_;
}
}
}
}
else
{
lean_object* v_a_1310_; lean_object* v___x_1312_; uint8_t v_isShared_1313_; uint8_t v_isSharedCheck_1317_; 
lean_dec(v_toUpdate_1268_);
v_a_1310_ = lean_ctor_get(v___x_1279_, 0);
v_isSharedCheck_1317_ = !lean_is_exclusive(v___x_1279_);
if (v_isSharedCheck_1317_ == 0)
{
v___x_1312_ = v___x_1279_;
v_isShared_1313_ = v_isSharedCheck_1317_;
goto v_resetjp_1311_;
}
else
{
lean_inc(v_a_1310_);
lean_dec(v___x_1279_);
v___x_1312_ = lean_box(0);
v_isShared_1313_ = v_isSharedCheck_1317_;
goto v_resetjp_1311_;
}
v_resetjp_1311_:
{
lean_object* v___x_1315_; 
if (v_isShared_1313_ == 0)
{
v___x_1315_ = v___x_1312_;
goto v_reusejp_1314_;
}
else
{
lean_object* v_reuseFailAlloc_1316_; 
v_reuseFailAlloc_1316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1316_, 0, v_a_1310_);
v___x_1315_ = v_reuseFailAlloc_1316_;
goto v_reusejp_1314_;
}
v_reusejp_1314_:
{
return v___x_1315_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0___boxed(lean_object* v_toUpdate_1327_, lean_object* v_depConfigs_1328_, lean_object* v___x_1329_, lean_object* v_entries_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_){
_start:
{
lean_object* v_res_1334_; 
v_res_1334_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_1327_, v_depConfigs_1328_, v___x_1329_, v_entries_1330_, v___y_1331_, v___y_1332_);
lean_dec_ref(v___y_1332_);
lean_dec_ref(v_entries_1330_);
lean_dec(v___x_1329_);
lean_dec_ref(v_depConfigs_1328_);
return v_res_1334_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(lean_object* v_as_1335_, size_t v_i_1336_, size_t v_stop_1337_, lean_object* v_b_1338_, lean_object* v___y_1339_){
_start:
{
uint8_t v___x_1341_; 
v___x_1341_ = lean_usize_dec_eq(v_i_1336_, v_stop_1337_);
if (v___x_1341_ == 0)
{
lean_object* v___x_1342_; lean_object* v___x_1343_; size_t v___x_1344_; size_t v___x_1345_; 
v___x_1342_ = lean_array_uget_borrowed(v_as_1335_, v_i_1336_);
lean_inc_ref(v___y_1339_);
lean_inc(v___x_1342_);
v___x_1343_ = lean_apply_2(v___y_1339_, v___x_1342_, lean_box(0));
v___x_1344_ = ((size_t)1ULL);
v___x_1345_ = lean_usize_add(v_i_1336_, v___x_1344_);
v_i_1336_ = v___x_1345_;
v_b_1338_ = v___x_1343_;
goto _start;
}
else
{
lean_object* v___x_1347_; 
v___x_1347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1347_, 0, v_b_1338_);
return v___x_1347_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3___boxed(lean_object* v_as_1348_, lean_object* v_i_1349_, lean_object* v_stop_1350_, lean_object* v_b_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_){
_start:
{
size_t v_i_boxed_1354_; size_t v_stop_boxed_1355_; lean_object* v_res_1356_; 
v_i_boxed_1354_ = lean_unbox_usize(v_i_1349_);
lean_dec(v_i_1349_);
v_stop_boxed_1355_ = lean_unbox_usize(v_stop_1350_);
lean_dec(v_stop_1350_);
v_res_1356_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_as_1348_, v_i_boxed_1354_, v_stop_boxed_1355_, v_b_1351_, v___y_1352_);
lean_dec_ref(v___y_1352_);
lean_dec_ref(v_as_1348_);
return v_res_1356_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(lean_object* v_toUpdate_1357_, lean_object* v_as_1358_, size_t v_i_1359_, size_t v_stop_1360_, lean_object* v_b_1361_, lean_object* v___y_1362_){
_start:
{
lean_object* v_fst_1365_; lean_object* v_snd_1366_; uint8_t v___x_1372_; 
v___x_1372_ = lean_usize_dec_eq(v_i_1359_, v_stop_1360_);
if (v___x_1372_ == 0)
{
lean_object* v___x_1373_; uint8_t v_inherited_1374_; 
v___x_1373_ = lean_array_uget_borrowed(v_as_1358_, v_i_1359_);
v_inherited_1374_ = lean_ctor_get_uint8(v___x_1373_, sizeof(void*)*5);
if (v_inherited_1374_ == 0)
{
lean_object* v_name_1375_; uint8_t v___x_1376_; 
v_name_1375_ = lean_ctor_get(v___x_1373_, 0);
v___x_1376_ = l_Lean_NameSet_contains(v_toUpdate_1357_, v_name_1375_);
if (v___x_1376_ == 0)
{
lean_object* v___x_1377_; lean_object* v___x_1378_; 
v___x_1377_ = lean_box(0);
lean_inc(v___x_1373_);
lean_inc(v_name_1375_);
v___x_1378_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1375_, v___x_1373_, v___y_1362_);
v_fst_1365_ = v___x_1377_;
v_snd_1366_ = v___x_1378_;
goto v___jp_1364_;
}
else
{
goto v___jp_1370_;
}
}
else
{
goto v___jp_1370_;
}
}
else
{
lean_object* v___x_1379_; lean_object* v___x_1380_; 
v___x_1379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1379_, 0, v_b_1361_);
lean_ctor_set(v___x_1379_, 1, v___y_1362_);
v___x_1380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1380_, 0, v___x_1379_);
return v___x_1380_;
}
v___jp_1364_:
{
size_t v___x_1367_; size_t v___x_1368_; 
v___x_1367_ = ((size_t)1ULL);
v___x_1368_ = lean_usize_add(v_i_1359_, v___x_1367_);
v_i_1359_ = v___x_1368_;
v_b_1361_ = v_fst_1365_;
v___y_1362_ = v_snd_1366_;
goto _start;
}
v___jp_1370_:
{
lean_object* v___x_1371_; 
v___x_1371_ = lean_box(0);
v_fst_1365_ = v___x_1371_;
v_snd_1366_ = v___y_1362_;
goto v___jp_1364_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg___boxed(lean_object* v_toUpdate_1381_, lean_object* v_as_1382_, lean_object* v_i_1383_, lean_object* v_stop_1384_, lean_object* v_b_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_){
_start:
{
size_t v_i_boxed_1388_; size_t v_stop_boxed_1389_; lean_object* v_res_1390_; 
v_i_boxed_1388_ = lean_unbox_usize(v_i_1383_);
lean_dec(v_i_1383_);
v_stop_boxed_1389_ = lean_unbox_usize(v_stop_1384_);
lean_dec(v_stop_1384_);
v_res_1390_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_1381_, v_as_1382_, v_i_boxed_1388_, v_stop_boxed_1389_, v_b_1385_, v___y_1386_);
lean_dec_ref(v_as_1382_);
lean_dec(v_toUpdate_1381_);
return v_res_1390_;
}
}
static lean_object* _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5(void){
_start:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; 
v___x_1397_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_1398_ = lean_array_get_size(v___x_1397_);
return v___x_1398_;
}
}
static uint8_t _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6(void){
_start:
{
lean_object* v___x_1399_; lean_object* v___x_1400_; uint8_t v___x_1401_; 
v___x_1399_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5);
v___x_1400_ = lean_unsigned_to_nat(0u);
v___x_1401_ = lean_nat_dec_lt(v___x_1400_, v___x_1399_);
return v___x_1401_;
}
}
static size_t _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7(void){
_start:
{
lean_object* v___x_1402_; size_t v___x_1403_; 
v___x_1402_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__5);
v___x_1403_ = lean_usize_of_nat(v___x_1402_);
return v___x_1403_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest(lean_object* v_ws_1406_, lean_object* v_toUpdate_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_){
_start:
{
lean_object* v___y_1412_; lean_object* v___y_1417_; lean_object* v_fst_1418_; lean_object* v_snd_1419_; lean_object* v_packages_1445_; lean_object* v___x_1446_; lean_object* v___y_1448_; lean_object* v___y_1449_; lean_object* v___y_1450_; lean_object* v_val_1451_; lean_object* v___y_1467_; lean_object* v___y_1468_; lean_object* v___y_1469_; lean_object* v_a_1470_; lean_object* v___x_1472_; lean_object* v_baseName_1473_; lean_object* v_dir_1474_; lean_object* v_config_1475_; lean_object* v_relManifestFile_1476_; lean_object* v_depConfigs_1477_; lean_object* v___y_1479_; lean_object* v___y_1480_; lean_object* v___y_1481_; uint8_t v_fst_1482_; lean_object* v_snd_1483_; lean_object* v_packagesDir_x3f_1514_; lean_object* v___y_1515_; lean_object* v___y_1516_; uint8_t v___x_1537_; lean_object* v_rootName_1538_; lean_object* v_fst_1540_; lean_object* v_snd_1541_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v_val_1608_; lean_object* v___x_1622_; 
v_packages_1445_ = lean_ctor_get(v_ws_1406_, 4);
v___x_1446_ = lean_unsigned_to_nat(0u);
v___x_1472_ = lean_array_fget_borrowed(v_packages_1445_, v___x_1446_);
v_baseName_1473_ = lean_ctor_get(v___x_1472_, 1);
v_dir_1474_ = lean_ctor_get(v___x_1472_, 4);
v_config_1475_ = lean_ctor_get(v___x_1472_, 6);
v_relManifestFile_1476_ = lean_ctor_get(v___x_1472_, 9);
v_depConfigs_1477_ = lean_ctor_get(v___x_1472_, 12);
v___x_1537_ = 0;
lean_inc(v_baseName_1473_);
v_rootName_1538_ = l_Lean_Name_toString(v_baseName_1473_, v___x_1537_);
lean_inc_ref(v_relManifestFile_1476_);
lean_inc_ref(v_dir_1474_);
v___x_1605_ = l_Lake_joinRelative(v_dir_1474_, v_relManifestFile_1476_);
v___x_1606_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_1622_ = l_Lake_Manifest_load(v___x_1605_);
if (lean_obj_tag(v___x_1622_) == 0)
{
lean_object* v_a_1623_; lean_object* v___x_1625_; uint8_t v_isShared_1626_; uint8_t v_isSharedCheck_1630_; 
v_a_1623_ = lean_ctor_get(v___x_1622_, 0);
v_isSharedCheck_1630_ = !lean_is_exclusive(v___x_1622_);
if (v_isSharedCheck_1630_ == 0)
{
v___x_1625_ = v___x_1622_;
v_isShared_1626_ = v_isSharedCheck_1630_;
goto v_resetjp_1624_;
}
else
{
lean_inc(v_a_1623_);
lean_dec(v___x_1622_);
v___x_1625_ = lean_box(0);
v_isShared_1626_ = v_isSharedCheck_1630_;
goto v_resetjp_1624_;
}
v_resetjp_1624_:
{
lean_object* v___x_1628_; 
if (v_isShared_1626_ == 0)
{
lean_ctor_set_tag(v___x_1625_, 1);
v___x_1628_ = v___x_1625_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v_a_1623_);
v___x_1628_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
v_val_1608_ = v___x_1628_;
goto v___jp_1607_;
}
}
}
else
{
lean_object* v_a_1631_; lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1638_; 
v_a_1631_ = lean_ctor_get(v___x_1622_, 0);
v_isSharedCheck_1638_ = !lean_is_exclusive(v___x_1622_);
if (v_isSharedCheck_1638_ == 0)
{
v___x_1633_ = v___x_1622_;
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
else
{
lean_inc(v_a_1631_);
lean_dec(v___x_1622_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v___x_1636_; 
if (v_isShared_1634_ == 0)
{
lean_ctor_set_tag(v___x_1633_, 0);
v___x_1636_ = v___x_1633_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1637_; 
v_reuseFailAlloc_1637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1637_, 0, v_a_1631_);
v___x_1636_ = v_reuseFailAlloc_1637_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
v_val_1608_ = v___x_1636_;
goto v___jp_1607_;
}
}
}
v___jp_1411_:
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; 
v___x_1413_ = lean_box(0);
v___x_1414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1414_, 0, v___x_1413_);
lean_ctor_set(v___x_1414_, 1, v___y_1412_);
v___x_1415_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1415_, 0, v___x_1414_);
return v___x_1415_;
}
v___jp_1416_:
{
if (lean_obj_tag(v_fst_1418_) == 0)
{
lean_object* v_a_1420_; lean_object* v___x_1422_; uint8_t v_isShared_1423_; uint8_t v_isSharedCheck_1434_; 
lean_dec(v_snd_1419_);
v_a_1420_ = lean_ctor_get(v_fst_1418_, 0);
v_isSharedCheck_1434_ = !lean_is_exclusive(v_fst_1418_);
if (v_isSharedCheck_1434_ == 0)
{
v___x_1422_ = v_fst_1418_;
v_isShared_1423_ = v_isSharedCheck_1434_;
goto v_resetjp_1421_;
}
else
{
lean_inc(v_a_1420_);
lean_dec(v_fst_1418_);
v___x_1422_ = lean_box(0);
v_isShared_1423_ = v_isSharedCheck_1434_;
goto v_resetjp_1421_;
}
v_resetjp_1421_:
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; uint8_t v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1432_; 
v___x_1424_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__0));
v___x_1425_ = lean_io_error_to_string(v_a_1420_);
v___x_1426_ = lean_string_append(v___x_1424_, v___x_1425_);
lean_dec_ref(v___x_1425_);
v___x_1427_ = 3;
v___x_1428_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1428_, 0, v___x_1426_);
lean_ctor_set_uint8(v___x_1428_, sizeof(void*)*1, v___x_1427_);
lean_inc_ref(v___y_1417_);
v___x_1429_ = lean_apply_2(v___y_1417_, v___x_1428_, lean_box(0));
v___x_1430_ = lean_box(0);
if (v_isShared_1423_ == 0)
{
lean_ctor_set_tag(v___x_1422_, 1);
lean_ctor_set(v___x_1422_, 0, v___x_1430_);
v___x_1432_ = v___x_1422_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v___x_1430_);
v___x_1432_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
return v___x_1432_;
}
}
}
else
{
lean_object* v___x_1436_; uint8_t v_isShared_1437_; uint8_t v_isSharedCheck_1443_; 
v_isSharedCheck_1443_ = !lean_is_exclusive(v_fst_1418_);
if (v_isSharedCheck_1443_ == 0)
{
lean_object* v_unused_1444_; 
v_unused_1444_ = lean_ctor_get(v_fst_1418_, 0);
lean_dec(v_unused_1444_);
v___x_1436_ = v_fst_1418_;
v_isShared_1437_ = v_isSharedCheck_1443_;
goto v_resetjp_1435_;
}
else
{
lean_dec(v_fst_1418_);
v___x_1436_ = lean_box(0);
v_isShared_1437_ = v_isSharedCheck_1443_;
goto v_resetjp_1435_;
}
v_resetjp_1435_:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1441_; 
v___x_1438_ = lean_box(0);
v___x_1439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1439_, 0, v___x_1438_);
lean_ctor_set(v___x_1439_, 1, v_snd_1419_);
if (v_isShared_1437_ == 0)
{
lean_ctor_set_tag(v___x_1436_, 0);
lean_ctor_set(v___x_1436_, 0, v___x_1439_);
v___x_1441_ = v___x_1436_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v___x_1439_);
v___x_1441_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
return v___x_1441_;
}
}
}
}
v___jp_1447_:
{
lean_object* v___x_1452_; uint8_t v___x_1453_; 
v___x_1452_ = lean_array_get_size(v___y_1448_);
v___x_1453_ = lean_nat_dec_lt(v___x_1446_, v___x_1452_);
if (v___x_1453_ == 0)
{
v___y_1417_ = v___y_1449_;
v_fst_1418_ = v_val_1451_;
v_snd_1419_ = v___y_1450_;
goto v___jp_1416_;
}
else
{
lean_object* v___x_1454_; size_t v___x_1455_; size_t v___x_1456_; lean_object* v___x_1457_; 
v___x_1454_ = lean_box(0);
v___x_1455_ = ((size_t)0ULL);
v___x_1456_ = lean_usize_of_nat(v___x_1452_);
v___x_1457_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_1448_, v___x_1455_, v___x_1456_, v___x_1454_, v___y_1449_);
if (lean_obj_tag(v___x_1457_) == 0)
{
lean_dec_ref_known(v___x_1457_, 1);
v___y_1417_ = v___y_1449_;
v_fst_1418_ = v_val_1451_;
v_snd_1419_ = v___y_1450_;
goto v___jp_1416_;
}
else
{
lean_object* v_a_1458_; lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1465_; 
lean_dec_ref(v_val_1451_);
lean_dec(v___y_1450_);
v_a_1458_ = lean_ctor_get(v___x_1457_, 0);
v_isSharedCheck_1465_ = !lean_is_exclusive(v___x_1457_);
if (v_isSharedCheck_1465_ == 0)
{
v___x_1460_ = v___x_1457_;
v_isShared_1461_ = v_isSharedCheck_1465_;
goto v_resetjp_1459_;
}
else
{
lean_inc(v_a_1458_);
lean_dec(v___x_1457_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1465_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
lean_object* v___x_1463_; 
if (v_isShared_1461_ == 0)
{
v___x_1463_ = v___x_1460_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v_a_1458_);
v___x_1463_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1462_;
}
v_reusejp_1462_:
{
return v___x_1463_;
}
}
}
}
}
v___jp_1466_:
{
lean_object* v___x_1471_; 
v___x_1471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1471_, 0, v_a_1470_);
v___y_1448_ = v___y_1467_;
v___y_1449_ = v___y_1469_;
v___y_1450_ = v___y_1468_;
v_val_1451_ = v___x_1471_;
goto v___jp_1447_;
}
v___jp_1478_:
{
lean_object* v_toWorkspaceConfig_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; uint8_t v___x_1488_; 
v_toWorkspaceConfig_1484_ = lean_ctor_get(v_config_1475_, 0);
v___x_1485_ = l_System_FilePath_normalize(v___y_1479_);
lean_inc_ref(v_toWorkspaceConfig_1484_);
v___x_1486_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1484_);
lean_inc_ref(v___x_1486_);
v___x_1487_ = l_System_FilePath_normalize(v___x_1486_);
v___x_1488_ = lean_string_dec_eq(v___x_1485_, v___x_1487_);
lean_dec_ref(v___x_1487_);
lean_dec_ref(v___x_1485_);
if (v___x_1488_ == 0)
{
if (v_fst_1482_ == 0)
{
lean_dec_ref(v___x_1486_);
lean_dec_ref(v___y_1481_);
v___y_1412_ = v_snd_1483_;
goto v___jp_1411_;
}
else
{
lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; uint8_t v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; 
v___x_1489_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__1));
v___x_1490_ = lean_string_append(v___x_1489_, v___y_1481_);
v___x_1491_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__2));
v___x_1492_ = lean_string_append(v___x_1490_, v___x_1491_);
lean_inc_ref(v_dir_1474_);
v___x_1493_ = l_Lake_joinRelative(v_dir_1474_, v___x_1486_);
v___x_1494_ = lean_string_append(v___x_1492_, v___x_1493_);
v___x_1495_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_1496_ = lean_string_append(v___x_1494_, v___x_1495_);
v___x_1497_ = 1;
v___x_1498_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1498_, 0, v___x_1496_);
lean_ctor_set_uint8(v___x_1498_, sizeof(void*)*1, v___x_1497_);
lean_inc_ref(v___y_1480_);
v___x_1499_ = lean_apply_2(v___y_1480_, v___x_1498_, lean_box(0));
v___x_1500_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___x_1493_);
v___x_1501_ = l_Lake_createParentDirs(v___x_1493_);
if (lean_obj_tag(v___x_1501_) == 0)
{
lean_object* v___x_1502_; 
lean_dec_ref_known(v___x_1501_, 1);
v___x_1502_ = lean_io_rename(v___y_1481_, v___x_1493_);
lean_dec_ref(v___x_1493_);
lean_dec_ref(v___y_1481_);
if (lean_obj_tag(v___x_1502_) == 0)
{
lean_object* v_a_1503_; lean_object* v___x_1505_; uint8_t v_isShared_1506_; uint8_t v_isSharedCheck_1510_; 
v_a_1503_ = lean_ctor_get(v___x_1502_, 0);
v_isSharedCheck_1510_ = !lean_is_exclusive(v___x_1502_);
if (v_isSharedCheck_1510_ == 0)
{
v___x_1505_ = v___x_1502_;
v_isShared_1506_ = v_isSharedCheck_1510_;
goto v_resetjp_1504_;
}
else
{
lean_inc(v_a_1503_);
lean_dec(v___x_1502_);
v___x_1505_ = lean_box(0);
v_isShared_1506_ = v_isSharedCheck_1510_;
goto v_resetjp_1504_;
}
v_resetjp_1504_:
{
lean_object* v___x_1508_; 
if (v_isShared_1506_ == 0)
{
lean_ctor_set_tag(v___x_1505_, 1);
v___x_1508_ = v___x_1505_;
goto v_reusejp_1507_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v_a_1503_);
v___x_1508_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1507_;
}
v_reusejp_1507_:
{
v___y_1448_ = v___x_1500_;
v___y_1449_ = v___y_1480_;
v___y_1450_ = v_snd_1483_;
v_val_1451_ = v___x_1508_;
goto v___jp_1447_;
}
}
}
else
{
lean_object* v_a_1511_; 
v_a_1511_ = lean_ctor_get(v___x_1502_, 0);
lean_inc(v_a_1511_);
lean_dec_ref_known(v___x_1502_, 1);
v___y_1467_ = v___x_1500_;
v___y_1468_ = v_snd_1483_;
v___y_1469_ = v___y_1480_;
v_a_1470_ = v_a_1511_;
goto v___jp_1466_;
}
}
else
{
lean_object* v_a_1512_; 
lean_dec_ref(v___x_1493_);
lean_dec_ref(v___y_1481_);
v_a_1512_ = lean_ctor_get(v___x_1501_, 0);
lean_inc(v_a_1512_);
lean_dec_ref_known(v___x_1501_, 1);
v___y_1467_ = v___x_1500_;
v___y_1468_ = v_snd_1483_;
v___y_1469_ = v___y_1480_;
v_a_1470_ = v_a_1512_;
goto v___jp_1466_;
}
}
}
else
{
lean_dec_ref(v___x_1486_);
lean_dec_ref(v___y_1481_);
v___y_1412_ = v_snd_1483_;
goto v___jp_1411_;
}
}
v___jp_1513_:
{
if (lean_obj_tag(v_packagesDir_x3f_1514_) == 0)
{
lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; 
v___x_1517_ = lean_box(0);
v___x_1518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1517_);
lean_ctor_set(v___x_1518_, 1, v___y_1515_);
v___x_1519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1519_, 0, v___x_1518_);
return v___x_1519_;
}
else
{
lean_object* v_val_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; uint8_t v___x_1523_; uint8_t v___x_1524_; 
v_val_1520_ = lean_ctor_get(v_packagesDir_x3f_1514_, 0);
lean_inc_n(v_val_1520_, 2);
lean_dec_ref_known(v_packagesDir_x3f_1514_, 1);
lean_inc_ref(v_dir_1474_);
v___x_1521_ = l_Lake_joinRelative(v_dir_1474_, v_val_1520_);
v___x_1522_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_1523_ = l_System_FilePath_pathExists(v___x_1521_);
v___x_1524_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_1524_ == 0)
{
v___y_1479_ = v_val_1520_;
v___y_1480_ = v___y_1516_;
v___y_1481_ = v___x_1521_;
v_fst_1482_ = v___x_1523_;
v_snd_1483_ = v___y_1515_;
goto v___jp_1478_;
}
else
{
lean_object* v___x_1525_; size_t v___x_1526_; size_t v___x_1527_; lean_object* v___x_1528_; 
v___x_1525_ = lean_box(0);
v___x_1526_ = ((size_t)0ULL);
v___x_1527_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_1528_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_1522_, v___x_1526_, v___x_1527_, v___x_1525_, v___y_1516_);
if (lean_obj_tag(v___x_1528_) == 0)
{
lean_dec_ref_known(v___x_1528_, 1);
v___y_1479_ = v_val_1520_;
v___y_1480_ = v___y_1516_;
v___y_1481_ = v___x_1521_;
v_fst_1482_ = v___x_1523_;
v_snd_1483_ = v___y_1515_;
goto v___jp_1478_;
}
else
{
lean_object* v_a_1529_; lean_object* v___x_1531_; uint8_t v_isShared_1532_; uint8_t v_isSharedCheck_1536_; 
lean_dec_ref(v___x_1521_);
lean_dec(v_val_1520_);
lean_dec(v___y_1515_);
v_a_1529_ = lean_ctor_get(v___x_1528_, 0);
v_isSharedCheck_1536_ = !lean_is_exclusive(v___x_1528_);
if (v_isSharedCheck_1536_ == 0)
{
v___x_1531_ = v___x_1528_;
v_isShared_1532_ = v_isSharedCheck_1536_;
goto v_resetjp_1530_;
}
else
{
lean_inc(v_a_1529_);
lean_dec(v___x_1528_);
v___x_1531_ = lean_box(0);
v_isShared_1532_ = v_isSharedCheck_1536_;
goto v_resetjp_1530_;
}
v_resetjp_1530_:
{
lean_object* v___x_1534_; 
if (v_isShared_1532_ == 0)
{
v___x_1534_ = v___x_1531_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1535_; 
v_reuseFailAlloc_1535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1535_, 0, v_a_1529_);
v___x_1534_ = v_reuseFailAlloc_1535_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
return v___x_1534_;
}
}
}
}
}
}
v___jp_1539_:
{
if (lean_obj_tag(v_fst_1540_) == 0)
{
lean_object* v_a_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1589_; 
v_a_1542_ = lean_ctor_get(v_fst_1540_, 0);
v_isSharedCheck_1589_ = !lean_is_exclusive(v_fst_1540_);
if (v_isSharedCheck_1589_ == 0)
{
v___x_1544_ = v_fst_1540_;
v_isShared_1545_ = v_isSharedCheck_1589_;
goto v_resetjp_1543_;
}
else
{
lean_inc(v_a_1542_);
lean_dec(v_fst_1540_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1589_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
if (lean_obj_tag(v_a_1542_) == 11)
{
lean_object* v___x_1546_; lean_object* v___x_1547_; 
lean_dec_ref_known(v_a_1542_, 2);
lean_del_object(v___x_1544_);
v___x_1546_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_1547_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_1407_, v_depConfigs_1477_, v___x_1446_, v___x_1546_, v_snd_1541_, v_a_1409_);
if (lean_obj_tag(v___x_1547_) == 0)
{
lean_object* v_a_1548_; lean_object* v___x_1550_; uint8_t v_isShared_1551_; uint8_t v_isSharedCheck_1569_; 
v_a_1548_ = lean_ctor_get(v___x_1547_, 0);
v_isSharedCheck_1569_ = !lean_is_exclusive(v___x_1547_);
if (v_isSharedCheck_1569_ == 0)
{
v___x_1550_ = v___x_1547_;
v_isShared_1551_ = v_isSharedCheck_1569_;
goto v_resetjp_1549_;
}
else
{
lean_inc(v_a_1548_);
lean_dec(v___x_1547_);
v___x_1550_ = lean_box(0);
v_isShared_1551_ = v_isSharedCheck_1569_;
goto v_resetjp_1549_;
}
v_resetjp_1549_:
{
lean_object* v_snd_1552_; lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1567_; 
v_snd_1552_ = lean_ctor_get(v_a_1548_, 1);
v_isSharedCheck_1567_ = !lean_is_exclusive(v_a_1548_);
if (v_isSharedCheck_1567_ == 0)
{
lean_object* v_unused_1568_; 
v_unused_1568_ = lean_ctor_get(v_a_1548_, 0);
lean_dec(v_unused_1568_);
v___x_1554_ = v_a_1548_;
v_isShared_1555_ = v_isSharedCheck_1567_;
goto v_resetjp_1553_;
}
else
{
lean_inc(v_snd_1552_);
lean_dec(v_a_1548_);
v___x_1554_ = lean_box(0);
v_isShared_1555_ = v_isSharedCheck_1567_;
goto v_resetjp_1553_;
}
v_resetjp_1553_:
{
lean_object* v___x_1556_; lean_object* v___x_1557_; uint8_t v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1562_; 
v___x_1556_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__8));
v___x_1557_ = lean_string_append(v_rootName_1538_, v___x_1556_);
v___x_1558_ = 1;
v___x_1559_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1559_, 0, v___x_1557_);
lean_ctor_set_uint8(v___x_1559_, sizeof(void*)*1, v___x_1558_);
lean_inc_ref(v_a_1409_);
v___x_1560_ = lean_apply_2(v_a_1409_, v___x_1559_, lean_box(0));
if (v_isShared_1555_ == 0)
{
lean_ctor_set(v___x_1554_, 0, v___x_1560_);
v___x_1562_ = v___x_1554_;
goto v_reusejp_1561_;
}
else
{
lean_object* v_reuseFailAlloc_1566_; 
v_reuseFailAlloc_1566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1566_, 0, v___x_1560_);
lean_ctor_set(v_reuseFailAlloc_1566_, 1, v_snd_1552_);
v___x_1562_ = v_reuseFailAlloc_1566_;
goto v_reusejp_1561_;
}
v_reusejp_1561_:
{
lean_object* v___x_1564_; 
if (v_isShared_1551_ == 0)
{
lean_ctor_set(v___x_1550_, 0, v___x_1562_);
v___x_1564_ = v___x_1550_;
goto v_reusejp_1563_;
}
else
{
lean_object* v_reuseFailAlloc_1565_; 
v_reuseFailAlloc_1565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1565_, 0, v___x_1562_);
v___x_1564_ = v_reuseFailAlloc_1565_;
goto v_reusejp_1563_;
}
v_reusejp_1563_:
{
return v___x_1564_;
}
}
}
}
}
else
{
lean_dec_ref(v_rootName_1538_);
return v___x_1547_;
}
}
else
{
if (lean_obj_tag(v_toUpdate_1407_) == 0)
{
lean_object* v___x_1570_; uint8_t v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1576_; 
lean_dec_ref_known(v_toUpdate_1407_, 5);
lean_dec(v_snd_1541_);
lean_dec_ref(v_rootName_1538_);
v___x_1570_ = lean_io_error_to_string(v_a_1542_);
v___x_1571_ = 3;
v___x_1572_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1572_, 0, v___x_1570_);
lean_ctor_set_uint8(v___x_1572_, sizeof(void*)*1, v___x_1571_);
lean_inc_ref(v_a_1409_);
v___x_1573_ = lean_apply_2(v_a_1409_, v___x_1572_, lean_box(0));
v___x_1574_ = lean_box(0);
if (v_isShared_1545_ == 0)
{
lean_ctor_set_tag(v___x_1544_, 1);
lean_ctor_set(v___x_1544_, 0, v___x_1574_);
v___x_1576_ = v___x_1544_;
goto v_reusejp_1575_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v___x_1574_);
v___x_1576_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1575_;
}
v_reusejp_1575_:
{
return v___x_1576_;
}
}
else
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; uint8_t v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1587_; 
v___x_1578_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__9));
v___x_1579_ = lean_string_append(v_rootName_1538_, v___x_1578_);
v___x_1580_ = lean_io_error_to_string(v_a_1542_);
v___x_1581_ = lean_string_append(v___x_1579_, v___x_1580_);
lean_dec_ref(v___x_1580_);
v___x_1582_ = 2;
v___x_1583_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1583_, 0, v___x_1581_);
lean_ctor_set_uint8(v___x_1583_, sizeof(void*)*1, v___x_1582_);
lean_inc_ref(v_a_1409_);
v___x_1584_ = lean_apply_2(v_a_1409_, v___x_1583_, lean_box(0));
v___x_1585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1585_, 0, v___x_1584_);
lean_ctor_set(v___x_1585_, 1, v_snd_1541_);
if (v_isShared_1545_ == 0)
{
lean_ctor_set(v___x_1544_, 0, v___x_1585_);
v___x_1587_ = v___x_1544_;
goto v_reusejp_1586_;
}
else
{
lean_object* v_reuseFailAlloc_1588_; 
v_reuseFailAlloc_1588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1588_, 0, v___x_1585_);
v___x_1587_ = v_reuseFailAlloc_1588_;
goto v_reusejp_1586_;
}
v_reusejp_1586_:
{
return v___x_1587_;
}
}
}
}
}
else
{
lean_object* v_a_1590_; lean_object* v_packagesDir_x3f_1591_; lean_object* v_packages_1592_; lean_object* v___x_1593_; 
lean_dec_ref(v_rootName_1538_);
v_a_1590_ = lean_ctor_get(v_fst_1540_, 0);
lean_inc(v_a_1590_);
lean_dec_ref_known(v_fst_1540_, 1);
v_packagesDir_x3f_1591_ = lean_ctor_get(v_a_1590_, 2);
lean_inc(v_packagesDir_x3f_1591_);
v_packages_1592_ = lean_ctor_get(v_a_1590_, 3);
lean_inc_ref(v_packages_1592_);
lean_dec(v_a_1590_);
lean_inc(v_toUpdate_1407_);
v___x_1593_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_1407_, v_depConfigs_1477_, v___x_1446_, v_packages_1592_, v_snd_1541_, v_a_1409_);
if (lean_obj_tag(v___x_1593_) == 0)
{
lean_object* v_a_1594_; 
v_a_1594_ = lean_ctor_get(v___x_1593_, 0);
lean_inc(v_a_1594_);
lean_dec_ref_known(v___x_1593_, 1);
if (lean_obj_tag(v_toUpdate_1407_) == 0)
{
lean_object* v_snd_1595_; lean_object* v___x_1596_; uint8_t v___x_1597_; 
v_snd_1595_ = lean_ctor_get(v_a_1594_, 1);
lean_inc(v_snd_1595_);
lean_dec(v_a_1594_);
v___x_1596_ = lean_array_get_size(v_packages_1592_);
v___x_1597_ = lean_nat_dec_lt(v___x_1446_, v___x_1596_);
if (v___x_1597_ == 0)
{
lean_dec_ref_known(v_toUpdate_1407_, 5);
lean_dec_ref(v_packages_1592_);
v_packagesDir_x3f_1514_ = v_packagesDir_x3f_1591_;
v___y_1515_ = v_snd_1595_;
v___y_1516_ = v_a_1409_;
goto v___jp_1513_;
}
else
{
lean_object* v___x_1598_; size_t v___x_1599_; size_t v___x_1600_; lean_object* v___x_1601_; 
v___x_1598_ = lean_box(0);
v___x_1599_ = ((size_t)0ULL);
v___x_1600_ = lean_usize_of_nat(v___x_1596_);
v___x_1601_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_1407_, v_packages_1592_, v___x_1599_, v___x_1600_, v___x_1598_, v_snd_1595_);
lean_dec_ref(v_packages_1592_);
lean_dec_ref_known(v_toUpdate_1407_, 5);
if (lean_obj_tag(v___x_1601_) == 0)
{
lean_object* v_a_1602_; lean_object* v_snd_1603_; 
v_a_1602_ = lean_ctor_get(v___x_1601_, 0);
lean_inc(v_a_1602_);
lean_dec_ref_known(v___x_1601_, 1);
v_snd_1603_ = lean_ctor_get(v_a_1602_, 1);
lean_inc(v_snd_1603_);
lean_dec(v_a_1602_);
v_packagesDir_x3f_1514_ = v_packagesDir_x3f_1591_;
v___y_1515_ = v_snd_1603_;
v___y_1516_ = v_a_1409_;
goto v___jp_1513_;
}
else
{
lean_dec(v_packagesDir_x3f_1591_);
return v___x_1601_;
}
}
}
else
{
lean_object* v_snd_1604_; 
lean_dec_ref(v_packages_1592_);
v_snd_1604_ = lean_ctor_get(v_a_1594_, 1);
lean_inc(v_snd_1604_);
lean_dec(v_a_1594_);
v_packagesDir_x3f_1514_ = v_packagesDir_x3f_1591_;
v___y_1515_ = v_snd_1604_;
v___y_1516_ = v_a_1409_;
goto v___jp_1513_;
}
}
else
{
lean_dec_ref(v_packages_1592_);
lean_dec(v_packagesDir_x3f_1591_);
lean_dec(v_toUpdate_1407_);
return v___x_1593_;
}
}
}
v___jp_1607_:
{
uint8_t v___x_1609_; 
v___x_1609_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_1609_ == 0)
{
v_fst_1540_ = v_val_1608_;
v_snd_1541_ = v_a_1408_;
goto v___jp_1539_;
}
else
{
lean_object* v___x_1610_; size_t v___x_1611_; size_t v___x_1612_; lean_object* v___x_1613_; 
v___x_1610_ = lean_box(0);
v___x_1611_ = ((size_t)0ULL);
v___x_1612_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_1613_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_1606_, v___x_1611_, v___x_1612_, v___x_1610_, v_a_1409_);
if (lean_obj_tag(v___x_1613_) == 0)
{
lean_dec_ref_known(v___x_1613_, 1);
v_fst_1540_ = v_val_1608_;
v_snd_1541_ = v_a_1408_;
goto v___jp_1539_;
}
else
{
lean_object* v_a_1614_; lean_object* v___x_1616_; uint8_t v_isShared_1617_; uint8_t v_isSharedCheck_1621_; 
lean_dec_ref(v_val_1608_);
lean_dec_ref(v_rootName_1538_);
lean_dec(v_a_1408_);
lean_dec(v_toUpdate_1407_);
v_a_1614_ = lean_ctor_get(v___x_1613_, 0);
v_isSharedCheck_1621_ = !lean_is_exclusive(v___x_1613_);
if (v_isSharedCheck_1621_ == 0)
{
v___x_1616_ = v___x_1613_;
v_isShared_1617_ = v_isSharedCheck_1621_;
goto v_resetjp_1615_;
}
else
{
lean_inc(v_a_1614_);
lean_dec(v___x_1613_);
v___x_1616_ = lean_box(0);
v_isShared_1617_ = v_isSharedCheck_1621_;
goto v_resetjp_1615_;
}
v_resetjp_1615_:
{
lean_object* v___x_1619_; 
if (v_isShared_1617_ == 0)
{
v___x_1619_ = v___x_1616_;
goto v_reusejp_1618_;
}
else
{
lean_object* v_reuseFailAlloc_1620_; 
v_reuseFailAlloc_1620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1620_, 0, v_a_1614_);
v___x_1619_ = v_reuseFailAlloc_1620_;
goto v_reusejp_1618_;
}
v_reusejp_1618_:
{
return v___x_1619_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___boxed(lean_object* v_ws_1639_, lean_object* v_toUpdate_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_, lean_object* v_a_1643_){
_start:
{
lean_object* v_res_1644_; 
v_res_1644_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest(v_ws_1639_, v_toUpdate_1640_, v_a_1641_, v_a_1642_);
lean_dec_ref(v_a_1642_);
lean_dec_ref(v_ws_1639_);
return v_res_1644_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0(lean_object* v_as_1645_, size_t v_sz_1646_, size_t v_i_1647_, lean_object* v_b_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_){
_start:
{
lean_object* v___x_1652_; 
v___x_1652_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(v_as_1645_, v_sz_1646_, v_i_1647_, v_b_1648_, v___y_1649_);
return v___x_1652_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___boxed(lean_object* v_as_1653_, lean_object* v_sz_1654_, lean_object* v_i_1655_, lean_object* v_b_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_){
_start:
{
size_t v_sz_boxed_1660_; size_t v_i_boxed_1661_; lean_object* v_res_1662_; 
v_sz_boxed_1660_ = lean_unbox_usize(v_sz_1654_);
lean_dec(v_sz_1654_);
v_i_boxed_1661_ = lean_unbox_usize(v_i_1655_);
lean_dec(v_i_1655_);
v_res_1662_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0(v_as_1653_, v_sz_boxed_1660_, v_i_boxed_1661_, v_b_1656_, v___y_1657_, v___y_1658_);
lean_dec_ref(v___y_1658_);
lean_dec_ref(v_as_1653_);
return v_res_1662_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4(lean_object* v_toUpdate_1663_, lean_object* v_as_1664_, size_t v_i_1665_, size_t v_stop_1666_, lean_object* v_b_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_){
_start:
{
lean_object* v___x_1671_; 
v___x_1671_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_1663_, v_as_1664_, v_i_1665_, v_stop_1666_, v_b_1667_, v___y_1668_);
return v___x_1671_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___boxed(lean_object* v_toUpdate_1672_, lean_object* v_as_1673_, lean_object* v_i_1674_, lean_object* v_stop_1675_, lean_object* v_b_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_){
_start:
{
size_t v_i_boxed_1680_; size_t v_stop_boxed_1681_; lean_object* v_res_1682_; 
v_i_boxed_1680_ = lean_unbox_usize(v_i_1674_);
lean_dec(v_i_1674_);
v_stop_boxed_1681_ = lean_unbox_usize(v_stop_1675_);
lean_dec(v_stop_1675_);
v_res_1682_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4(v_toUpdate_1672_, v_as_1673_, v_i_boxed_1680_, v_stop_boxed_1681_, v_b_1676_, v___y_1677_, v___y_1678_);
lean_dec_ref(v___y_1678_);
lean_dec_ref(v_as_1673_);
lean_dec(v_toUpdate_1672_);
return v_res_1682_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(lean_object* v_dep_1683_, lean_object* v_as_1684_, size_t v_i_1685_, size_t v_stop_1686_, lean_object* v_b_1687_, lean_object* v___y_1688_){
_start:
{
lean_object* v_fst_1691_; lean_object* v_snd_1692_; lean_object* v___y_1697_; lean_object* v_name_1698_; uint8_t v___x_1701_; 
v___x_1701_ = lean_usize_dec_eq(v_i_1685_, v_stop_1686_);
if (v___x_1701_ == 0)
{
lean_object* v___x_1702_; lean_object* v_name_1703_; lean_object* v_scope_1704_; lean_object* v_configFile_1705_; lean_object* v_manifestFile_x3f_1706_; lean_object* v_src_1707_; lean_object* v___x_1709_; uint8_t v_isShared_1710_; uint8_t v_isSharedCheck_1734_; 
v___x_1702_ = lean_array_uget(v_as_1684_, v_i_1685_);
v_name_1703_ = lean_ctor_get(v___x_1702_, 0);
v_scope_1704_ = lean_ctor_get(v___x_1702_, 1);
v_configFile_1705_ = lean_ctor_get(v___x_1702_, 2);
v_manifestFile_x3f_1706_ = lean_ctor_get(v___x_1702_, 3);
v_src_1707_ = lean_ctor_get(v___x_1702_, 4);
v_isSharedCheck_1734_ = !lean_is_exclusive(v___x_1702_);
if (v_isSharedCheck_1734_ == 0)
{
v___x_1709_ = v___x_1702_;
v_isShared_1710_ = v_isSharedCheck_1734_;
goto v_resetjp_1708_;
}
else
{
lean_inc(v_src_1707_);
lean_inc(v_manifestFile_x3f_1706_);
lean_inc(v_configFile_1705_);
lean_inc(v_scope_1704_);
lean_inc(v_name_1703_);
lean_dec(v___x_1702_);
v___x_1709_ = lean_box(0);
v_isShared_1710_ = v_isSharedCheck_1734_;
goto v_resetjp_1708_;
}
v_resetjp_1708_:
{
uint8_t v___x_1711_; 
v___x_1711_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_name_1703_, v___y_1688_);
if (v___x_1711_ == 0)
{
uint8_t v___x_1712_; 
v___x_1712_ = 1;
if (lean_obj_tag(v_src_1707_) == 0)
{
uint8_t v_copy_1713_; 
v_copy_1713_ = lean_ctor_get_uint8(v_src_1707_, sizeof(void*)*1);
if (v_copy_1713_ == 0)
{
lean_object* v_dir_1714_; lean_object* v___x_1716_; uint8_t v_isShared_1717_; uint8_t v_isSharedCheck_1726_; 
v_dir_1714_ = lean_ctor_get(v_src_1707_, 0);
v_isSharedCheck_1726_ = !lean_is_exclusive(v_src_1707_);
if (v_isSharedCheck_1726_ == 0)
{
v___x_1716_ = v_src_1707_;
v_isShared_1717_ = v_isSharedCheck_1726_;
goto v_resetjp_1715_;
}
else
{
lean_inc(v_dir_1714_);
lean_dec(v_src_1707_);
v___x_1716_ = lean_box(0);
v_isShared_1717_ = v_isSharedCheck_1726_;
goto v_resetjp_1715_;
}
v_resetjp_1715_:
{
lean_object* v_relPkgDir_1718_; lean_object* v___x_1719_; lean_object* v___x_1721_; 
v_relPkgDir_1718_ = lean_ctor_get(v_dep_1683_, 1);
lean_inc_ref(v_relPkgDir_1718_);
v___x_1719_ = l_Lake_joinRelative(v_relPkgDir_1718_, v_dir_1714_);
if (v_isShared_1717_ == 0)
{
lean_ctor_set(v___x_1716_, 0, v___x_1719_);
v___x_1721_ = v___x_1716_;
goto v_reusejp_1720_;
}
else
{
lean_object* v_reuseFailAlloc_1725_; 
v_reuseFailAlloc_1725_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1725_, 0, v___x_1719_);
lean_ctor_set_uint8(v_reuseFailAlloc_1725_, sizeof(void*)*1, v_copy_1713_);
v___x_1721_ = v_reuseFailAlloc_1725_;
goto v_reusejp_1720_;
}
v_reusejp_1720_:
{
lean_object* v___x_1723_; 
lean_inc(v_name_1703_);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v___x_1721_);
v___x_1723_ = v___x_1709_;
goto v_reusejp_1722_;
}
else
{
lean_object* v_reuseFailAlloc_1724_; 
v_reuseFailAlloc_1724_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1724_, 0, v_name_1703_);
lean_ctor_set(v_reuseFailAlloc_1724_, 1, v_scope_1704_);
lean_ctor_set(v_reuseFailAlloc_1724_, 2, v_configFile_1705_);
lean_ctor_set(v_reuseFailAlloc_1724_, 3, v_manifestFile_x3f_1706_);
lean_ctor_set(v_reuseFailAlloc_1724_, 4, v___x_1721_);
v___x_1723_ = v_reuseFailAlloc_1724_;
goto v_reusejp_1722_;
}
v_reusejp_1722_:
{
lean_ctor_set_uint8(v___x_1723_, sizeof(void*)*5, v___x_1712_);
v___y_1697_ = v___x_1723_;
v_name_1698_ = v_name_1703_;
goto v___jp_1696_;
}
}
}
}
else
{
lean_object* v___x_1728_; 
lean_inc(v_name_1703_);
if (v_isShared_1710_ == 0)
{
v___x_1728_ = v___x_1709_;
goto v_reusejp_1727_;
}
else
{
lean_object* v_reuseFailAlloc_1729_; 
v_reuseFailAlloc_1729_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1729_, 0, v_name_1703_);
lean_ctor_set(v_reuseFailAlloc_1729_, 1, v_scope_1704_);
lean_ctor_set(v_reuseFailAlloc_1729_, 2, v_configFile_1705_);
lean_ctor_set(v_reuseFailAlloc_1729_, 3, v_manifestFile_x3f_1706_);
lean_ctor_set(v_reuseFailAlloc_1729_, 4, v_src_1707_);
v___x_1728_ = v_reuseFailAlloc_1729_;
goto v_reusejp_1727_;
}
v_reusejp_1727_:
{
lean_ctor_set_uint8(v___x_1728_, sizeof(void*)*5, v___x_1712_);
v___y_1697_ = v___x_1728_;
v_name_1698_ = v_name_1703_;
goto v___jp_1696_;
}
}
}
else
{
lean_object* v___x_1731_; 
lean_inc(v_name_1703_);
if (v_isShared_1710_ == 0)
{
v___x_1731_ = v___x_1709_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1732_; 
v_reuseFailAlloc_1732_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1732_, 0, v_name_1703_);
lean_ctor_set(v_reuseFailAlloc_1732_, 1, v_scope_1704_);
lean_ctor_set(v_reuseFailAlloc_1732_, 2, v_configFile_1705_);
lean_ctor_set(v_reuseFailAlloc_1732_, 3, v_manifestFile_x3f_1706_);
lean_ctor_set(v_reuseFailAlloc_1732_, 4, v_src_1707_);
v___x_1731_ = v_reuseFailAlloc_1732_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
lean_ctor_set_uint8(v___x_1731_, sizeof(void*)*5, v___x_1712_);
v___y_1697_ = v___x_1731_;
v_name_1698_ = v_name_1703_;
goto v___jp_1696_;
}
}
}
else
{
lean_object* v___x_1733_; 
lean_del_object(v___x_1709_);
lean_dec_ref(v_src_1707_);
lean_dec(v_manifestFile_x3f_1706_);
lean_dec_ref(v_configFile_1705_);
lean_dec_ref(v_scope_1704_);
lean_dec(v_name_1703_);
v___x_1733_ = lean_box(0);
v_fst_1691_ = v___x_1733_;
v_snd_1692_ = v___y_1688_;
goto v___jp_1690_;
}
}
}
else
{
lean_object* v___x_1735_; lean_object* v___x_1736_; 
lean_dec_ref(v_dep_1683_);
v___x_1735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1735_, 0, v_b_1687_);
lean_ctor_set(v___x_1735_, 1, v___y_1688_);
v___x_1736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1736_, 0, v___x_1735_);
return v___x_1736_;
}
v___jp_1690_:
{
size_t v___x_1693_; size_t v___x_1694_; 
v___x_1693_ = ((size_t)1ULL);
v___x_1694_ = lean_usize_add(v_i_1685_, v___x_1693_);
v_i_1685_ = v___x_1694_;
v_b_1687_ = v_fst_1691_;
v___y_1688_ = v_snd_1692_;
goto _start;
}
v___jp_1696_:
{
lean_object* v___x_1699_; lean_object* v___x_1700_; 
v___x_1699_ = lean_box(0);
v___x_1700_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1698_, v___y_1697_, v___y_1688_);
v_fst_1691_ = v___x_1699_;
v_snd_1692_ = v___x_1700_;
goto v___jp_1690_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg___boxed(lean_object* v_dep_1737_, lean_object* v_as_1738_, lean_object* v_i_1739_, lean_object* v_stop_1740_, lean_object* v_b_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_){
_start:
{
size_t v_i_boxed_1744_; size_t v_stop_boxed_1745_; lean_object* v_res_1746_; 
v_i_boxed_1744_ = lean_unbox_usize(v_i_1739_);
lean_dec(v_i_1739_);
v_stop_boxed_1745_ = lean_unbox_usize(v_stop_1740_);
lean_dec(v_stop_1740_);
v_res_1746_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1737_, v_as_1738_, v_i_boxed_1744_, v_stop_boxed_1745_, v_b_1741_, v___y_1742_);
lean_dec_ref(v_as_1738_);
return v_res_1746_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(lean_object* v_dep_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_){
_start:
{
lean_object* v_manifestEntry_1753_; lean_object* v_pkgDir_1754_; lean_object* v_name_1755_; lean_object* v_manifestFile_x3f_1756_; lean_object* v___y_1758_; lean_object* v_fst_1759_; lean_object* v_snd_1760_; lean_object* v___y_1809_; lean_object* v___y_1810_; lean_object* v___y_1811_; lean_object* v_val_1812_; lean_object* v___y_1828_; 
v_manifestEntry_1753_ = lean_ctor_get(v_dep_1749_, 4);
v_pkgDir_1754_ = lean_ctor_get(v_dep_1749_, 0);
v_name_1755_ = lean_ctor_get(v_manifestEntry_1753_, 0);
v_manifestFile_x3f_1756_ = lean_ctor_get(v_manifestEntry_1753_, 3);
if (lean_obj_tag(v_manifestFile_x3f_1756_) == 0)
{
lean_object* v___x_1848_; lean_object* v___x_1849_; 
v___x_1848_ = l_Lake_defaultManifestFile;
lean_inc_ref(v_pkgDir_1754_);
v___x_1849_ = l_Lake_joinRelative(v_pkgDir_1754_, v___x_1848_);
v___y_1828_ = v___x_1849_;
goto v___jp_1827_;
}
else
{
lean_object* v_val_1850_; lean_object* v___x_1851_; 
v_val_1850_ = lean_ctor_get(v_manifestFile_x3f_1756_, 0);
lean_inc(v_val_1850_);
lean_inc_ref(v_pkgDir_1754_);
v___x_1851_ = l_Lake_joinRelative(v_pkgDir_1754_, v_val_1850_);
v___y_1828_ = v___x_1851_;
goto v___jp_1827_;
}
v___jp_1757_:
{
if (lean_obj_tag(v_fst_1759_) == 0)
{
lean_object* v_a_1761_; lean_object* v___x_1763_; uint8_t v_isShared_1764_; uint8_t v_isSharedCheck_1790_; 
lean_inc(v_name_1755_);
lean_dec_ref(v_dep_1749_);
v_a_1761_ = lean_ctor_get(v_fst_1759_, 0);
v_isSharedCheck_1790_ = !lean_is_exclusive(v_fst_1759_);
if (v_isSharedCheck_1790_ == 0)
{
v___x_1763_ = v_fst_1759_;
v_isShared_1764_ = v_isSharedCheck_1790_;
goto v_resetjp_1762_;
}
else
{
lean_inc(v_a_1761_);
lean_dec(v_fst_1759_);
v___x_1763_ = lean_box(0);
v_isShared_1764_ = v_isSharedCheck_1790_;
goto v_resetjp_1762_;
}
v_resetjp_1762_:
{
if (lean_obj_tag(v_a_1761_) == 11)
{
uint8_t v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; uint8_t v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1775_; 
lean_dec_ref_known(v_a_1761_, 2);
v___x_1765_ = 0;
v___x_1766_ = l_Lean_Name_toString(v_name_1755_, v___x_1765_);
v___x_1767_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0));
v___x_1768_ = lean_string_append(v___x_1766_, v___x_1767_);
v___x_1769_ = lean_string_append(v___x_1768_, v___y_1758_);
lean_dec_ref(v___y_1758_);
v___x_1770_ = 2;
v___x_1771_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1771_, 0, v___x_1769_);
lean_ctor_set_uint8(v___x_1771_, sizeof(void*)*1, v___x_1770_);
lean_inc_ref(v_a_1751_);
v___x_1772_ = lean_apply_2(v_a_1751_, v___x_1771_, lean_box(0));
v___x_1773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1773_, 0, v___x_1772_);
lean_ctor_set(v___x_1773_, 1, v_snd_1760_);
if (v_isShared_1764_ == 0)
{
lean_ctor_set(v___x_1763_, 0, v___x_1773_);
v___x_1775_ = v___x_1763_;
goto v_reusejp_1774_;
}
else
{
lean_object* v_reuseFailAlloc_1776_; 
v_reuseFailAlloc_1776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1776_, 0, v___x_1773_);
v___x_1775_ = v_reuseFailAlloc_1776_;
goto v_reusejp_1774_;
}
v_reusejp_1774_:
{
return v___x_1775_;
}
}
else
{
uint8_t v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; uint8_t v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1788_; 
lean_dec_ref(v___y_1758_);
v___x_1777_ = 0;
v___x_1778_ = l_Lean_Name_toString(v_name_1755_, v___x_1777_);
v___x_1779_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1));
v___x_1780_ = lean_string_append(v___x_1778_, v___x_1779_);
v___x_1781_ = lean_io_error_to_string(v_a_1761_);
v___x_1782_ = lean_string_append(v___x_1780_, v___x_1781_);
lean_dec_ref(v___x_1781_);
v___x_1783_ = 2;
v___x_1784_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1784_, 0, v___x_1782_);
lean_ctor_set_uint8(v___x_1784_, sizeof(void*)*1, v___x_1783_);
lean_inc_ref(v_a_1751_);
v___x_1785_ = lean_apply_2(v_a_1751_, v___x_1784_, lean_box(0));
v___x_1786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1786_, 0, v___x_1785_);
lean_ctor_set(v___x_1786_, 1, v_snd_1760_);
if (v_isShared_1764_ == 0)
{
lean_ctor_set(v___x_1763_, 0, v___x_1786_);
v___x_1788_ = v___x_1763_;
goto v_reusejp_1787_;
}
else
{
lean_object* v_reuseFailAlloc_1789_; 
v_reuseFailAlloc_1789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1789_, 0, v___x_1786_);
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
else
{
lean_object* v_a_1791_; lean_object* v___x_1793_; uint8_t v_isShared_1794_; uint8_t v_isSharedCheck_1807_; 
lean_dec_ref(v___y_1758_);
v_a_1791_ = lean_ctor_get(v_fst_1759_, 0);
v_isSharedCheck_1807_ = !lean_is_exclusive(v_fst_1759_);
if (v_isSharedCheck_1807_ == 0)
{
v___x_1793_ = v_fst_1759_;
v_isShared_1794_ = v_isSharedCheck_1807_;
goto v_resetjp_1792_;
}
else
{
lean_inc(v_a_1791_);
lean_dec(v_fst_1759_);
v___x_1793_ = lean_box(0);
v_isShared_1794_ = v_isSharedCheck_1807_;
goto v_resetjp_1792_;
}
v_resetjp_1792_:
{
lean_object* v_packages_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; uint8_t v___x_1799_; 
v_packages_1795_ = lean_ctor_get(v_a_1791_, 3);
lean_inc_ref(v_packages_1795_);
lean_dec(v_a_1791_);
v___x_1796_ = lean_unsigned_to_nat(0u);
v___x_1797_ = lean_array_get_size(v_packages_1795_);
v___x_1798_ = lean_box(0);
v___x_1799_ = lean_nat_dec_lt(v___x_1796_, v___x_1797_);
if (v___x_1799_ == 0)
{
lean_object* v___x_1800_; lean_object* v___x_1802_; 
lean_dec_ref(v_packages_1795_);
lean_dec_ref(v_dep_1749_);
v___x_1800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1800_, 0, v___x_1798_);
lean_ctor_set(v___x_1800_, 1, v_snd_1760_);
if (v_isShared_1794_ == 0)
{
lean_ctor_set_tag(v___x_1793_, 0);
lean_ctor_set(v___x_1793_, 0, v___x_1800_);
v___x_1802_ = v___x_1793_;
goto v_reusejp_1801_;
}
else
{
lean_object* v_reuseFailAlloc_1803_; 
v_reuseFailAlloc_1803_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1803_, 0, v___x_1800_);
v___x_1802_ = v_reuseFailAlloc_1803_;
goto v_reusejp_1801_;
}
v_reusejp_1801_:
{
return v___x_1802_;
}
}
else
{
size_t v___x_1804_; size_t v___x_1805_; lean_object* v___x_1806_; 
lean_del_object(v___x_1793_);
v___x_1804_ = ((size_t)0ULL);
v___x_1805_ = lean_usize_of_nat(v___x_1797_);
v___x_1806_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1749_, v_packages_1795_, v___x_1804_, v___x_1805_, v___x_1798_, v_snd_1760_);
lean_dec_ref(v_packages_1795_);
return v___x_1806_;
}
}
}
}
v___jp_1808_:
{
lean_object* v___x_1813_; uint8_t v___x_1814_; 
v___x_1813_ = lean_array_get_size(v___y_1811_);
v___x_1814_ = lean_nat_dec_lt(v___y_1810_, v___x_1813_);
if (v___x_1814_ == 0)
{
v___y_1758_ = v___y_1809_;
v_fst_1759_ = v_val_1812_;
v_snd_1760_ = v_a_1750_;
goto v___jp_1757_;
}
else
{
lean_object* v___x_1815_; size_t v___x_1816_; size_t v___x_1817_; lean_object* v___x_1818_; 
v___x_1815_ = lean_box(0);
v___x_1816_ = ((size_t)0ULL);
v___x_1817_ = lean_usize_of_nat(v___x_1813_);
v___x_1818_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_1811_, v___x_1816_, v___x_1817_, v___x_1815_, v_a_1751_);
if (lean_obj_tag(v___x_1818_) == 0)
{
lean_dec_ref_known(v___x_1818_, 1);
v___y_1758_ = v___y_1809_;
v_fst_1759_ = v_val_1812_;
v_snd_1760_ = v_a_1750_;
goto v___jp_1757_;
}
else
{
lean_object* v_a_1819_; lean_object* v___x_1821_; uint8_t v_isShared_1822_; uint8_t v_isSharedCheck_1826_; 
lean_dec_ref(v_val_1812_);
lean_dec_ref(v___y_1809_);
lean_dec(v_a_1750_);
lean_dec_ref(v_dep_1749_);
v_a_1819_ = lean_ctor_get(v___x_1818_, 0);
v_isSharedCheck_1826_ = !lean_is_exclusive(v___x_1818_);
if (v_isSharedCheck_1826_ == 0)
{
v___x_1821_ = v___x_1818_;
v_isShared_1822_ = v_isSharedCheck_1826_;
goto v_resetjp_1820_;
}
else
{
lean_inc(v_a_1819_);
lean_dec(v___x_1818_);
v___x_1821_ = lean_box(0);
v_isShared_1822_ = v_isSharedCheck_1826_;
goto v_resetjp_1820_;
}
v_resetjp_1820_:
{
lean_object* v___x_1824_; 
if (v_isShared_1822_ == 0)
{
v___x_1824_ = v___x_1821_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v_a_1819_);
v___x_1824_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
return v___x_1824_;
}
}
}
}
}
v___jp_1827_:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; 
v___x_1829_ = lean_unsigned_to_nat(0u);
v___x_1830_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___y_1828_);
v___x_1831_ = l_Lake_Manifest_load(v___y_1828_);
if (lean_obj_tag(v___x_1831_) == 0)
{
lean_object* v_a_1832_; lean_object* v___x_1834_; uint8_t v_isShared_1835_; uint8_t v_isSharedCheck_1839_; 
v_a_1832_ = lean_ctor_get(v___x_1831_, 0);
v_isSharedCheck_1839_ = !lean_is_exclusive(v___x_1831_);
if (v_isSharedCheck_1839_ == 0)
{
v___x_1834_ = v___x_1831_;
v_isShared_1835_ = v_isSharedCheck_1839_;
goto v_resetjp_1833_;
}
else
{
lean_inc(v_a_1832_);
lean_dec(v___x_1831_);
v___x_1834_ = lean_box(0);
v_isShared_1835_ = v_isSharedCheck_1839_;
goto v_resetjp_1833_;
}
v_resetjp_1833_:
{
lean_object* v___x_1837_; 
if (v_isShared_1835_ == 0)
{
lean_ctor_set_tag(v___x_1834_, 1);
v___x_1837_ = v___x_1834_;
goto v_reusejp_1836_;
}
else
{
lean_object* v_reuseFailAlloc_1838_; 
v_reuseFailAlloc_1838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1838_, 0, v_a_1832_);
v___x_1837_ = v_reuseFailAlloc_1838_;
goto v_reusejp_1836_;
}
v_reusejp_1836_:
{
v___y_1809_ = v___y_1828_;
v___y_1810_ = v___x_1829_;
v___y_1811_ = v___x_1830_;
v_val_1812_ = v___x_1837_;
goto v___jp_1808_;
}
}
}
else
{
lean_object* v_a_1840_; lean_object* v___x_1842_; uint8_t v_isShared_1843_; uint8_t v_isSharedCheck_1847_; 
v_a_1840_ = lean_ctor_get(v___x_1831_, 0);
v_isSharedCheck_1847_ = !lean_is_exclusive(v___x_1831_);
if (v_isSharedCheck_1847_ == 0)
{
v___x_1842_ = v___x_1831_;
v_isShared_1843_ = v_isSharedCheck_1847_;
goto v_resetjp_1841_;
}
else
{
lean_inc(v_a_1840_);
lean_dec(v___x_1831_);
v___x_1842_ = lean_box(0);
v_isShared_1843_ = v_isSharedCheck_1847_;
goto v_resetjp_1841_;
}
v_resetjp_1841_:
{
lean_object* v___x_1845_; 
if (v_isShared_1843_ == 0)
{
lean_ctor_set_tag(v___x_1842_, 0);
v___x_1845_ = v___x_1842_;
goto v_reusejp_1844_;
}
else
{
lean_object* v_reuseFailAlloc_1846_; 
v_reuseFailAlloc_1846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1846_, 0, v_a_1840_);
v___x_1845_ = v_reuseFailAlloc_1846_;
goto v_reusejp_1844_;
}
v_reusejp_1844_:
{
v___y_1809_ = v___y_1828_;
v___y_1810_ = v___x_1829_;
v___y_1811_ = v___x_1830_;
v_val_1812_ = v___x_1845_;
goto v___jp_1808_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___boxed(lean_object* v_dep_1852_, lean_object* v_a_1853_, lean_object* v_a_1854_, lean_object* v_a_1855_){
_start:
{
lean_object* v_res_1856_; 
v_res_1856_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v_dep_1852_, v_a_1853_, v_a_1854_);
lean_dec_ref(v_a_1854_);
return v_res_1856_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0(lean_object* v_dep_1857_, lean_object* v_as_1858_, size_t v_i_1859_, size_t v_stop_1860_, lean_object* v_b_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_){
_start:
{
lean_object* v___x_1865_; 
v___x_1865_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1857_, v_as_1858_, v_i_1859_, v_stop_1860_, v_b_1861_, v___y_1862_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___boxed(lean_object* v_dep_1866_, lean_object* v_as_1867_, lean_object* v_i_1868_, lean_object* v_stop_1869_, lean_object* v_b_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_){
_start:
{
size_t v_i_boxed_1874_; size_t v_stop_boxed_1875_; lean_object* v_res_1876_; 
v_i_boxed_1874_ = lean_unbox_usize(v_i_1868_);
lean_dec(v_i_1868_);
v_stop_boxed_1875_ = lean_unbox_usize(v_stop_1869_);
lean_dec(v_stop_1869_);
v_res_1876_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0(v_dep_1866_, v_as_1867_, v_i_boxed_1874_, v_stop_boxed_1875_, v_b_1870_, v___y_1871_, v___y_1872_);
lean_dec_ref(v___y_1872_);
lean_dec_ref(v_as_1867_);
return v_res_1876_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(lean_object* v_ws_1878_, lean_object* v_pkg_1879_, lean_object* v_dep_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_){
_start:
{
uint8_t v___y_1885_; lean_object* v___y_1886_; lean_object* v_name_1916_; lean_object* v___x_1917_; 
v_name_1916_ = lean_ctor_get(v_dep_1880_, 0);
v___x_1917_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_1881_, v_name_1916_);
if (lean_obj_tag(v___x_1917_) == 0)
{
lean_object* v_wsIdx_1918_; lean_object* v_relDir_1919_; uint8_t v___y_1921_; lean_object* v___x_1925_; uint8_t v___x_1926_; 
v_wsIdx_1918_ = lean_ctor_get(v_pkg_1879_, 0);
lean_inc(v_wsIdx_1918_);
v_relDir_1919_ = lean_ctor_get(v_pkg_1879_, 5);
lean_inc_ref(v_relDir_1919_);
lean_dec_ref(v_pkg_1879_);
v___x_1925_ = lean_unsigned_to_nat(0u);
v___x_1926_ = lean_nat_dec_eq(v_wsIdx_1918_, v___x_1925_);
lean_dec(v_wsIdx_1918_);
if (v___x_1926_ == 0)
{
uint8_t v___x_1927_; 
v___x_1927_ = 1;
v___y_1921_ = v___x_1927_;
goto v___jp_1920_;
}
else
{
uint8_t v___x_1928_; 
v___x_1928_ = 0;
v___y_1921_ = v___x_1928_;
goto v___jp_1920_;
}
v___jp_1920_:
{
lean_object* v___x_1922_; uint8_t v___x_1923_; 
v___x_1922_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0));
v___x_1923_ = lean_string_dec_eq(v_relDir_1919_, v___x_1922_);
if (v___x_1923_ == 0)
{
lean_object* v___x_1924_; 
v___x_1924_ = l_Lake_joinRelative(v_relDir_1919_, v___x_1922_);
v___y_1885_ = v___y_1921_;
v___y_1886_ = v___x_1924_;
goto v___jp_1884_;
}
else
{
v___y_1885_ = v___y_1921_;
v___y_1886_ = v_relDir_1919_;
goto v___jp_1884_;
}
}
}
else
{
lean_object* v_val_1929_; lean_object* v_lakeEnv_1930_; lean_object* v_packages_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v_config_1934_; lean_object* v_dir_1935_; lean_object* v_toWorkspaceConfig_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; 
lean_dec_ref(v_dep_1880_);
lean_dec_ref(v_pkg_1879_);
v_val_1929_ = lean_ctor_get(v___x_1917_, 0);
lean_inc(v_val_1929_);
lean_dec_ref_known(v___x_1917_, 1);
v_lakeEnv_1930_ = lean_ctor_get(v_ws_1878_, 0);
lean_inc_ref(v_lakeEnv_1930_);
v_packages_1931_ = lean_ctor_get(v_ws_1878_, 4);
lean_inc_ref(v_packages_1931_);
lean_dec_ref(v_ws_1878_);
v___x_1932_ = lean_unsigned_to_nat(0u);
v___x_1933_ = lean_array_fget(v_packages_1931_, v___x_1932_);
lean_dec_ref(v_packages_1931_);
v_config_1934_ = lean_ctor_get(v___x_1933_, 6);
lean_inc_ref(v_config_1934_);
v_dir_1935_ = lean_ctor_get(v___x_1933_, 4);
lean_inc_ref(v_dir_1935_);
lean_dec(v___x_1933_);
v_toWorkspaceConfig_1936_ = lean_ctor_get(v_config_1934_, 0);
lean_inc_ref(v_toWorkspaceConfig_1936_);
lean_dec_ref(v_config_1934_);
v___x_1937_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1936_);
v___x_1938_ = l_Lake_PackageEntry_materialize(v_val_1929_, v_lakeEnv_1930_, v_dir_1935_, v___x_1937_, v_a_1882_);
lean_dec_ref(v_lakeEnv_1930_);
if (lean_obj_tag(v___x_1938_) == 0)
{
lean_object* v_a_1939_; lean_object* v___x_1941_; uint8_t v_isShared_1942_; uint8_t v_isSharedCheck_1947_; 
v_a_1939_ = lean_ctor_get(v___x_1938_, 0);
v_isSharedCheck_1947_ = !lean_is_exclusive(v___x_1938_);
if (v_isSharedCheck_1947_ == 0)
{
v___x_1941_ = v___x_1938_;
v_isShared_1942_ = v_isSharedCheck_1947_;
goto v_resetjp_1940_;
}
else
{
lean_inc(v_a_1939_);
lean_dec(v___x_1938_);
v___x_1941_ = lean_box(0);
v_isShared_1942_ = v_isSharedCheck_1947_;
goto v_resetjp_1940_;
}
v_resetjp_1940_:
{
lean_object* v___x_1943_; lean_object* v___x_1945_; 
v___x_1943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1943_, 0, v_a_1939_);
lean_ctor_set(v___x_1943_, 1, v_a_1881_);
if (v_isShared_1942_ == 0)
{
lean_ctor_set(v___x_1941_, 0, v___x_1943_);
v___x_1945_ = v___x_1941_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v___x_1943_);
v___x_1945_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
return v___x_1945_;
}
}
}
else
{
lean_object* v_a_1948_; lean_object* v___x_1950_; uint8_t v_isShared_1951_; uint8_t v_isSharedCheck_1955_; 
lean_dec(v_a_1881_);
v_a_1948_ = lean_ctor_get(v___x_1938_, 0);
v_isSharedCheck_1955_ = !lean_is_exclusive(v___x_1938_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1950_ = v___x_1938_;
v_isShared_1951_ = v_isSharedCheck_1955_;
goto v_resetjp_1949_;
}
else
{
lean_inc(v_a_1948_);
lean_dec(v___x_1938_);
v___x_1950_ = lean_box(0);
v_isShared_1951_ = v_isSharedCheck_1955_;
goto v_resetjp_1949_;
}
v_resetjp_1949_:
{
lean_object* v___x_1953_; 
if (v_isShared_1951_ == 0)
{
v___x_1953_ = v___x_1950_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v_a_1948_);
v___x_1953_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
return v___x_1953_;
}
}
}
}
v___jp_1884_:
{
lean_object* v_lakeEnv_1887_; lean_object* v_packages_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v_config_1891_; lean_object* v_dir_1892_; lean_object* v_toWorkspaceConfig_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; 
v_lakeEnv_1887_ = lean_ctor_get(v_ws_1878_, 0);
lean_inc_ref(v_lakeEnv_1887_);
v_packages_1888_ = lean_ctor_get(v_ws_1878_, 4);
lean_inc_ref(v_packages_1888_);
lean_dec_ref(v_ws_1878_);
v___x_1889_ = lean_unsigned_to_nat(0u);
v___x_1890_ = lean_array_fget(v_packages_1888_, v___x_1889_);
lean_dec_ref(v_packages_1888_);
v_config_1891_ = lean_ctor_get(v___x_1890_, 6);
lean_inc_ref(v_config_1891_);
v_dir_1892_ = lean_ctor_get(v___x_1890_, 4);
lean_inc_ref(v_dir_1892_);
lean_dec(v___x_1890_);
v_toWorkspaceConfig_1893_ = lean_ctor_get(v_config_1891_, 0);
lean_inc_ref(v_toWorkspaceConfig_1893_);
lean_dec_ref(v_config_1891_);
v___x_1894_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1893_);
v___x_1895_ = l_Lake_Dependency_materialize(v_dep_1880_, v___y_1885_, v_lakeEnv_1887_, v_dir_1892_, v___x_1894_, v___y_1886_, v_a_1882_);
if (lean_obj_tag(v___x_1895_) == 0)
{
lean_object* v_a_1896_; lean_object* v___x_1898_; uint8_t v_isShared_1899_; uint8_t v_isSharedCheck_1907_; 
v_a_1896_ = lean_ctor_get(v___x_1895_, 0);
v_isSharedCheck_1907_ = !lean_is_exclusive(v___x_1895_);
if (v_isSharedCheck_1907_ == 0)
{
v___x_1898_ = v___x_1895_;
v_isShared_1899_ = v_isSharedCheck_1907_;
goto v_resetjp_1897_;
}
else
{
lean_inc(v_a_1896_);
lean_dec(v___x_1895_);
v___x_1898_ = lean_box(0);
v_isShared_1899_ = v_isSharedCheck_1907_;
goto v_resetjp_1897_;
}
v_resetjp_1897_:
{
lean_object* v_manifestEntry_1900_; lean_object* v_name_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1905_; 
v_manifestEntry_1900_ = lean_ctor_get(v_a_1896_, 4);
v_name_1901_ = lean_ctor_get(v_manifestEntry_1900_, 0);
lean_inc_ref(v_manifestEntry_1900_);
lean_inc(v_name_1901_);
v___x_1902_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1901_, v_manifestEntry_1900_, v_a_1881_);
v___x_1903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1903_, 0, v_a_1896_);
lean_ctor_set(v___x_1903_, 1, v___x_1902_);
if (v_isShared_1899_ == 0)
{
lean_ctor_set(v___x_1898_, 0, v___x_1903_);
v___x_1905_ = v___x_1898_;
goto v_reusejp_1904_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v___x_1903_);
v___x_1905_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1904_;
}
v_reusejp_1904_:
{
return v___x_1905_;
}
}
}
else
{
lean_object* v_a_1908_; lean_object* v___x_1910_; uint8_t v_isShared_1911_; uint8_t v_isSharedCheck_1915_; 
lean_dec(v_a_1881_);
v_a_1908_ = lean_ctor_get(v___x_1895_, 0);
v_isSharedCheck_1915_ = !lean_is_exclusive(v___x_1895_);
if (v_isSharedCheck_1915_ == 0)
{
v___x_1910_ = v___x_1895_;
v_isShared_1911_ = v_isSharedCheck_1915_;
goto v_resetjp_1909_;
}
else
{
lean_inc(v_a_1908_);
lean_dec(v___x_1895_);
v___x_1910_ = lean_box(0);
v_isShared_1911_ = v_isSharedCheck_1915_;
goto v_resetjp_1909_;
}
v_resetjp_1909_:
{
lean_object* v___x_1913_; 
if (v_isShared_1911_ == 0)
{
v___x_1913_ = v___x_1910_;
goto v_reusejp_1912_;
}
else
{
lean_object* v_reuseFailAlloc_1914_; 
v_reuseFailAlloc_1914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1914_, 0, v_a_1908_);
v___x_1913_ = v_reuseFailAlloc_1914_;
goto v_reusejp_1912_;
}
v_reusejp_1912_:
{
return v___x_1913_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___boxed(lean_object* v_ws_1956_, lean_object* v_pkg_1957_, lean_object* v_dep_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_){
_start:
{
lean_object* v_res_1962_; 
v_res_1962_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_1956_, v_pkg_1957_, v_dep_1958_, v_a_1959_, v_a_1960_);
lean_dec_ref(v_a_1960_);
return v_res_1962_;
}
}
static uint32_t _init_l___private_Lake_Load_Resolve_0__Lake_restartCode(void){
_start:
{
uint32_t v___x_1963_; 
v___x_1963_ = 4;
return v___x_1963_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace(lean_object* v_src_1964_, lean_object* v_tc_x3f_1965_, uint8_t v_fixed_1966_, lean_object* v_self_1967_){
_start:
{
lean_object* v_clashes_1968_; lean_object* v___x_1970_; uint8_t v_isShared_1971_; uint8_t v_isSharedCheck_1975_; 
v_clashes_1968_ = lean_ctor_get(v_self_1967_, 2);
v_isSharedCheck_1975_ = !lean_is_exclusive(v_self_1967_);
if (v_isSharedCheck_1975_ == 0)
{
lean_object* v_unused_1976_; lean_object* v_unused_1977_; 
v_unused_1976_ = lean_ctor_get(v_self_1967_, 1);
lean_dec(v_unused_1976_);
v_unused_1977_ = lean_ctor_get(v_self_1967_, 0);
lean_dec(v_unused_1977_);
v___x_1970_ = v_self_1967_;
v_isShared_1971_ = v_isSharedCheck_1975_;
goto v_resetjp_1969_;
}
else
{
lean_inc(v_clashes_1968_);
lean_dec(v_self_1967_);
v___x_1970_ = lean_box(0);
v_isShared_1971_ = v_isSharedCheck_1975_;
goto v_resetjp_1969_;
}
v_resetjp_1969_:
{
lean_object* v___x_1973_; 
if (v_isShared_1971_ == 0)
{
lean_ctor_set(v___x_1970_, 1, v_tc_x3f_1965_);
lean_ctor_set(v___x_1970_, 0, v_src_1964_);
v___x_1973_ = v___x_1970_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v_src_1964_);
lean_ctor_set(v_reuseFailAlloc_1974_, 1, v_tc_x3f_1965_);
lean_ctor_set(v_reuseFailAlloc_1974_, 2, v_clashes_1968_);
v___x_1973_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
lean_ctor_set_uint8(v___x_1973_, sizeof(void*)*3, v_fixed_1966_);
return v___x_1973_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace___boxed(lean_object* v_src_1978_, lean_object* v_tc_x3f_1979_, lean_object* v_fixed_1980_, lean_object* v_self_1981_){
_start:
{
uint8_t v_fixed_boxed_1982_; lean_object* v_res_1983_; 
v_fixed_boxed_1982_ = lean_unbox(v_fixed_1980_);
v_res_1983_ = l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace(v_src_1978_, v_tc_x3f_1979_, v_fixed_boxed_1982_, v_self_1981_);
return v_res_1983_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash(lean_object* v_src_1984_, lean_object* v_ver_1985_, uint8_t v_fixed_1986_, lean_object* v_self_1987_){
_start:
{
lean_object* v_src_1988_; lean_object* v_tc_x3f_1989_; lean_object* v_clashes_1990_; uint8_t v_fixed_1991_; lean_object* v___x_1993_; uint8_t v_isShared_1994_; uint8_t v_isSharedCheck_2000_; 
v_src_1988_ = lean_ctor_get(v_self_1987_, 0);
v_tc_x3f_1989_ = lean_ctor_get(v_self_1987_, 1);
v_clashes_1990_ = lean_ctor_get(v_self_1987_, 2);
v_fixed_1991_ = lean_ctor_get_uint8(v_self_1987_, sizeof(void*)*3);
v_isSharedCheck_2000_ = !lean_is_exclusive(v_self_1987_);
if (v_isSharedCheck_2000_ == 0)
{
v___x_1993_ = v_self_1987_;
v_isShared_1994_ = v_isSharedCheck_2000_;
goto v_resetjp_1992_;
}
else
{
lean_inc(v_clashes_1990_);
lean_inc(v_tc_x3f_1989_);
lean_inc(v_src_1988_);
lean_dec(v_self_1987_);
v___x_1993_ = lean_box(0);
v_isShared_1994_ = v_isSharedCheck_2000_;
goto v_resetjp_1992_;
}
v_resetjp_1992_:
{
lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1998_; 
v___x_1995_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1995_, 0, v_src_1984_);
lean_ctor_set(v___x_1995_, 1, v_ver_1985_);
lean_ctor_set_uint8(v___x_1995_, sizeof(void*)*2, v_fixed_1986_);
v___x_1996_ = lean_array_push(v_clashes_1990_, v___x_1995_);
if (v_isShared_1994_ == 0)
{
lean_ctor_set(v___x_1993_, 2, v___x_1996_);
v___x_1998_ = v___x_1993_;
goto v_reusejp_1997_;
}
else
{
lean_object* v_reuseFailAlloc_1999_; 
v_reuseFailAlloc_1999_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1999_, 0, v_src_1988_);
lean_ctor_set(v_reuseFailAlloc_1999_, 1, v_tc_x3f_1989_);
lean_ctor_set(v_reuseFailAlloc_1999_, 2, v___x_1996_);
lean_ctor_set_uint8(v_reuseFailAlloc_1999_, sizeof(void*)*3, v_fixed_1991_);
v___x_1998_ = v_reuseFailAlloc_1999_;
goto v_reusejp_1997_;
}
v_reusejp_1997_:
{
return v___x_1998_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash___boxed(lean_object* v_src_2001_, lean_object* v_ver_2002_, lean_object* v_fixed_2003_, lean_object* v_self_2004_){
_start:
{
uint8_t v_fixed_boxed_2005_; lean_object* v_res_2006_; 
v_fixed_boxed_2005_ = lean_unbox(v_fixed_2003_);
v_res_2006_ = l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash(v_src_2001_, v_ver_2002_, v_fixed_boxed_2005_, v_self_2004_);
return v_res_2006_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(lean_object* v___x_2011_, lean_object* v_as_2012_, size_t v_i_2013_, size_t v_stop_2014_, lean_object* v_b_2015_){
_start:
{
uint8_t v___x_2016_; 
v___x_2016_ = lean_usize_dec_eq(v_i_2013_, v_stop_2014_);
if (v___x_2016_ == 0)
{
lean_object* v___x_2017_; lean_object* v_src_2018_; lean_object* v_ver_2019_; uint8_t v_fixed_2020_; lean_object* v___x_2021_; uint8_t v___x_2022_; lean_object* v___y_2024_; lean_object* v___y_2025_; lean_object* v___y_2026_; lean_object* v___y_2037_; 
v___x_2017_ = lean_array_uget_borrowed(v_as_2012_, v_i_2013_);
v_src_2018_ = lean_ctor_get(v___x_2017_, 0);
v_ver_2019_ = lean_ctor_get(v___x_2017_, 1);
v_fixed_2020_ = lean_ctor_get_uint8(v___x_2017_, sizeof(void*)*2);
v___x_2021_ = lean_unsigned_to_nat(0u);
v___x_2022_ = lean_nat_dec_lt(v___x_2021_, v___x_2011_);
if (v_fixed_2020_ == 0)
{
lean_object* v___x_2041_; 
v___x_2041_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_2037_ = v___x_2041_;
goto v___jp_2036_;
}
else
{
lean_object* v___x_2042_; 
v___x_2042_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_2037_ = v___x_2042_;
goto v___jp_2036_;
}
v___jp_2023_:
{
lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; size_t v___x_2033_; size_t v___x_2034_; 
v___x_2027_ = lean_string_append(v___y_2025_, v___y_2026_);
lean_dec_ref(v___y_2026_);
v___x_2028_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_2029_ = lean_string_append(v___x_2027_, v___x_2028_);
lean_inc(v_src_2018_);
v___x_2030_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_src_2018_, v___x_2022_);
v___x_2031_ = lean_string_append(v___x_2029_, v___x_2030_);
lean_dec_ref(v___x_2030_);
v___x_2032_ = lean_string_append(v___x_2031_, v___y_2024_);
v___x_2033_ = ((size_t)1ULL);
v___x_2034_ = lean_usize_add(v_i_2013_, v___x_2033_);
v_i_2013_ = v___x_2034_;
v_b_2015_ = v___x_2032_;
goto _start;
}
v___jp_2036_:
{
lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v_toString_2040_; 
v___x_2038_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__1));
v___x_2039_ = lean_string_append(v_b_2015_, v___x_2038_);
v_toString_2040_ = lean_ctor_get(v_ver_2019_, 0);
lean_inc_ref(v_toString_2040_);
v___y_2024_ = v___y_2037_;
v___y_2025_ = v___x_2039_;
v___y_2026_ = v_toString_2040_;
goto v___jp_2023_;
}
}
else
{
return v_b_2015_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___boxed(lean_object* v___x_2043_, lean_object* v_as_2044_, lean_object* v_i_2045_, lean_object* v_stop_2046_, lean_object* v_b_2047_){
_start:
{
size_t v_i_boxed_2048_; size_t v_stop_boxed_2049_; lean_object* v_res_2050_; 
v_i_boxed_2048_ = lean_unbox_usize(v_i_2045_);
lean_dec(v_i_2045_);
v_stop_boxed_2049_ = lean_unbox_usize(v_stop_2046_);
lean_dec(v_stop_2046_);
v_res_2050_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(v___x_2043_, v_as_2044_, v_i_boxed_2048_, v_stop_boxed_2049_, v_b_2047_);
lean_dec_ref(v_as_2044_);
lean_dec(v___x_2043_);
return v_res_2050_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(lean_object* v___x_2051_, lean_object* v_as_2052_, size_t v_i_2053_, size_t v_stop_2054_, lean_object* v_b_2055_){
_start:
{
uint8_t v___x_2056_; 
v___x_2056_ = lean_usize_dec_eq(v_i_2053_, v_stop_2054_);
if (v___x_2056_ == 0)
{
lean_object* v___x_2057_; lean_object* v_src_2058_; lean_object* v_ver_2059_; uint8_t v_fixed_2060_; lean_object* v___x_2061_; uint8_t v___x_2062_; lean_object* v___y_2064_; lean_object* v___y_2065_; lean_object* v___y_2066_; lean_object* v___y_2077_; 
v___x_2057_ = lean_array_uget_borrowed(v_as_2052_, v_i_2053_);
v_src_2058_ = lean_ctor_get(v___x_2057_, 0);
v_ver_2059_ = lean_ctor_get(v___x_2057_, 1);
v_fixed_2060_ = lean_ctor_get_uint8(v___x_2057_, sizeof(void*)*2);
v___x_2061_ = lean_unsigned_to_nat(0u);
v___x_2062_ = lean_nat_dec_lt(v___x_2061_, v___x_2051_);
if (v_fixed_2060_ == 0)
{
lean_object* v___x_2081_; 
v___x_2081_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_2077_ = v___x_2081_;
goto v___jp_2076_;
}
else
{
lean_object* v___x_2082_; 
v___x_2082_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_2077_ = v___x_2082_;
goto v___jp_2076_;
}
v___jp_2063_:
{
lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; size_t v___x_2073_; size_t v___x_2074_; lean_object* v___x_2075_; 
v___x_2067_ = lean_string_append(v___y_2065_, v___y_2066_);
lean_dec_ref(v___y_2066_);
v___x_2068_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_2069_ = lean_string_append(v___x_2067_, v___x_2068_);
lean_inc(v_src_2058_);
v___x_2070_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_src_2058_, v___x_2062_);
v___x_2071_ = lean_string_append(v___x_2069_, v___x_2070_);
lean_dec_ref(v___x_2070_);
v___x_2072_ = lean_string_append(v___x_2071_, v___y_2064_);
v___x_2073_ = ((size_t)1ULL);
v___x_2074_ = lean_usize_add(v_i_2053_, v___x_2073_);
v___x_2075_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(v___x_2051_, v_as_2052_, v___x_2074_, v_stop_2054_, v___x_2072_);
return v___x_2075_;
}
v___jp_2076_:
{
lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v_toString_2080_; 
v___x_2078_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__1));
v___x_2079_ = lean_string_append(v_b_2055_, v___x_2078_);
v_toString_2080_ = lean_ctor_get(v_ver_2059_, 0);
lean_inc_ref(v_toString_2080_);
v___y_2064_ = v___y_2077_;
v___y_2065_ = v___x_2079_;
v___y_2066_ = v_toString_2080_;
goto v___jp_2063_;
}
}
else
{
return v_b_2055_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0___boxed(lean_object* v___x_2083_, lean_object* v_as_2084_, lean_object* v_i_2085_, lean_object* v_stop_2086_, lean_object* v_b_2087_){
_start:
{
size_t v_i_boxed_2088_; size_t v_stop_boxed_2089_; lean_object* v_res_2090_; 
v_i_boxed_2088_ = lean_unbox_usize(v_i_2085_);
lean_dec(v_i_2085_);
v_stop_boxed_2089_ = lean_unbox_usize(v_stop_2086_);
lean_dec(v_stop_2086_);
v_res_2090_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___x_2083_, v_as_2084_, v_i_boxed_2088_, v_stop_boxed_2089_, v_b_2087_);
lean_dec_ref(v_as_2084_);
lean_dec(v___x_2083_);
return v_res_2090_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(lean_object* v___x_2091_, lean_object* v_as_2092_, size_t v_i_2093_, size_t v_stop_2094_, lean_object* v_b_2095_, lean_object* v___y_2096_){
_start:
{
lean_object* v_a_2099_; uint8_t v___x_2103_; 
v___x_2103_ = lean_usize_dec_eq(v_i_2093_, v_stop_2094_);
if (v___x_2103_ == 0)
{
lean_object* v___x_2104_; lean_object* v_relPkgDir_2105_; lean_object* v_manifestEntry_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; 
v___x_2104_ = lean_array_uget_borrowed(v_as_2092_, v_i_2093_);
v_relPkgDir_2105_ = lean_ctor_get(v___x_2104_, 1);
v_manifestEntry_2106_ = lean_ctor_get(v___x_2104_, 4);
lean_inc_ref(v_relPkgDir_2105_);
lean_inc_ref(v___x_2091_);
v___x_2107_ = l_Lake_joinRelative(v___x_2091_, v_relPkgDir_2105_);
v___x_2108_ = l_Lake_toolchainFileName;
v___x_2109_ = l_System_FilePath_join(v___x_2107_, v___x_2108_);
v___x_2110_ = l_Lake_ToolchainVer_ofFile_x3f(v___x_2109_);
lean_dec_ref(v___x_2109_);
if (lean_obj_tag(v___x_2110_) == 0)
{
lean_object* v_a_2111_; 
v_a_2111_ = lean_ctor_get(v___x_2110_, 0);
lean_inc(v_a_2111_);
lean_dec_ref_known(v___x_2110_, 1);
if (lean_obj_tag(v_a_2111_) == 0)
{
v_a_2099_ = v_b_2095_;
goto v___jp_2098_;
}
else
{
lean_object* v_tc_x3f_2112_; 
v_tc_x3f_2112_ = lean_ctor_get(v_b_2095_, 1);
if (lean_obj_tag(v_tc_x3f_2112_) == 0)
{
lean_object* v_clashes_2113_; lean_object* v___x_2115_; uint8_t v_isShared_2116_; uint8_t v_isSharedCheck_2122_; 
v_clashes_2113_ = lean_ctor_get(v_b_2095_, 2);
v_isSharedCheck_2122_ = !lean_is_exclusive(v_b_2095_);
if (v_isSharedCheck_2122_ == 0)
{
lean_object* v_unused_2123_; lean_object* v_unused_2124_; 
v_unused_2123_ = lean_ctor_get(v_b_2095_, 1);
lean_dec(v_unused_2123_);
v_unused_2124_ = lean_ctor_get(v_b_2095_, 0);
lean_dec(v_unused_2124_);
v___x_2115_ = v_b_2095_;
v_isShared_2116_ = v_isSharedCheck_2122_;
goto v_resetjp_2114_;
}
else
{
lean_inc(v_clashes_2113_);
lean_dec(v_b_2095_);
v___x_2115_ = lean_box(0);
v_isShared_2116_ = v_isSharedCheck_2122_;
goto v_resetjp_2114_;
}
v_resetjp_2114_:
{
lean_object* v_name_2117_; uint8_t v___x_2118_; lean_object* v___x_2120_; 
v_name_2117_ = lean_ctor_get(v_manifestEntry_2106_, 0);
v___x_2118_ = l_Lake_MaterializedDep_fixedToolchain(v___x_2104_);
lean_inc(v_name_2117_);
if (v_isShared_2116_ == 0)
{
lean_ctor_set(v___x_2115_, 1, v_a_2111_);
lean_ctor_set(v___x_2115_, 0, v_name_2117_);
v___x_2120_ = v___x_2115_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v_name_2117_);
lean_ctor_set(v_reuseFailAlloc_2121_, 1, v_a_2111_);
lean_ctor_set(v_reuseFailAlloc_2121_, 2, v_clashes_2113_);
v___x_2120_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
lean_ctor_set_uint8(v___x_2120_, sizeof(void*)*3, v___x_2118_);
v_a_2099_ = v___x_2120_;
goto v___jp_2098_;
}
}
}
else
{
lean_object* v_val_2125_; lean_object* v_src_2126_; lean_object* v_clashes_2127_; uint8_t v_fixed_2128_; lean_object* v_val_2129_; uint8_t v___x_2130_; 
v_val_2125_ = lean_ctor_get(v_a_2111_, 0);
v_src_2126_ = lean_ctor_get(v_b_2095_, 0);
v_clashes_2127_ = lean_ctor_get(v_b_2095_, 2);
v_fixed_2128_ = lean_ctor_get_uint8(v_b_2095_, sizeof(void*)*3);
v_val_2129_ = lean_ctor_get(v_tc_x3f_2112_, 0);
v___x_2130_ = l_Lake_MaterializedDep_fixedToolchain(v___x_2104_);
if (v___x_2130_ == 0)
{
uint8_t v___x_2136_; 
v___x_2136_ = l_Lake_ToolchainVer_ble(v_val_2125_, v_val_2129_);
if (v___x_2136_ == 0)
{
lean_object* v___x_2138_; uint8_t v_isShared_2139_; uint8_t v_isSharedCheck_2145_; 
lean_inc_ref(v_clashes_2127_);
lean_inc(v_src_2126_);
lean_inc_ref(v_tc_x3f_2112_);
v_isSharedCheck_2145_ = !lean_is_exclusive(v_b_2095_);
if (v_isSharedCheck_2145_ == 0)
{
lean_object* v_unused_2146_; lean_object* v_unused_2147_; lean_object* v_unused_2148_; 
v_unused_2146_ = lean_ctor_get(v_b_2095_, 2);
lean_dec(v_unused_2146_);
v_unused_2147_ = lean_ctor_get(v_b_2095_, 1);
lean_dec(v_unused_2147_);
v_unused_2148_ = lean_ctor_get(v_b_2095_, 0);
lean_dec(v_unused_2148_);
v___x_2138_ = v_b_2095_;
v_isShared_2139_ = v_isSharedCheck_2145_;
goto v_resetjp_2137_;
}
else
{
lean_dec(v_b_2095_);
v___x_2138_ = lean_box(0);
v_isShared_2139_ = v_isSharedCheck_2145_;
goto v_resetjp_2137_;
}
v_resetjp_2137_:
{
if (v_fixed_2128_ == 0)
{
uint8_t v___x_2140_; 
v___x_2140_ = l_Lake_ToolchainVer_blt(v_val_2129_, v_val_2125_);
if (v___x_2140_ == 0)
{
lean_inc(v_val_2125_);
lean_del_object(v___x_2138_);
lean_dec_ref_known(v_a_2111_, 1);
goto v___jp_2131_;
}
else
{
lean_object* v_name_2141_; lean_object* v___x_2143_; 
lean_dec(v_src_2126_);
lean_dec_ref_known(v_tc_x3f_2112_, 1);
v_name_2141_ = lean_ctor_get(v_manifestEntry_2106_, 0);
lean_inc(v_name_2141_);
if (v_isShared_2139_ == 0)
{
lean_ctor_set(v___x_2138_, 1, v_a_2111_);
lean_ctor_set(v___x_2138_, 0, v_name_2141_);
v___x_2143_ = v___x_2138_;
goto v_reusejp_2142_;
}
else
{
lean_object* v_reuseFailAlloc_2144_; 
v_reuseFailAlloc_2144_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2144_, 0, v_name_2141_);
lean_ctor_set(v_reuseFailAlloc_2144_, 1, v_a_2111_);
lean_ctor_set(v_reuseFailAlloc_2144_, 2, v_clashes_2127_);
v___x_2143_ = v_reuseFailAlloc_2144_;
goto v_reusejp_2142_;
}
v_reusejp_2142_:
{
lean_ctor_set_uint8(v___x_2143_, sizeof(void*)*3, v___x_2130_);
v_a_2099_ = v___x_2143_;
goto v___jp_2098_;
}
}
}
else
{
lean_inc(v_val_2125_);
lean_del_object(v___x_2138_);
lean_dec_ref_known(v_a_2111_, 1);
goto v___jp_2131_;
}
}
}
else
{
lean_dec_ref_known(v_a_2111_, 1);
v_a_2099_ = v_b_2095_;
goto v___jp_2098_;
}
}
else
{
if (v_fixed_2128_ == 0)
{
lean_object* v___x_2150_; uint8_t v_isShared_2151_; uint8_t v_isSharedCheck_2163_; 
lean_inc_ref(v_clashes_2127_);
lean_inc(v_src_2126_);
lean_inc_ref(v_tc_x3f_2112_);
v_isSharedCheck_2163_ = !lean_is_exclusive(v_b_2095_);
if (v_isSharedCheck_2163_ == 0)
{
lean_object* v_unused_2164_; lean_object* v_unused_2165_; lean_object* v_unused_2166_; 
v_unused_2164_ = lean_ctor_get(v_b_2095_, 2);
lean_dec(v_unused_2164_);
v_unused_2165_ = lean_ctor_get(v_b_2095_, 1);
lean_dec(v_unused_2165_);
v_unused_2166_ = lean_ctor_get(v_b_2095_, 0);
lean_dec(v_unused_2166_);
v___x_2150_ = v_b_2095_;
v_isShared_2151_ = v_isSharedCheck_2163_;
goto v_resetjp_2149_;
}
else
{
lean_dec(v_b_2095_);
v___x_2150_ = lean_box(0);
v_isShared_2151_ = v_isSharedCheck_2163_;
goto v_resetjp_2149_;
}
v_resetjp_2149_:
{
uint8_t v___x_2152_; 
v___x_2152_ = l_Lake_ToolchainVer_ble(v_val_2129_, v_val_2125_);
if (v___x_2152_ == 0)
{
lean_object* v_name_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2157_; 
lean_inc(v_val_2125_);
lean_dec_ref_known(v_a_2111_, 1);
v_name_2153_ = lean_ctor_get(v_manifestEntry_2106_, 0);
lean_inc(v_name_2153_);
v___x_2154_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2154_, 0, v_name_2153_);
lean_ctor_set(v___x_2154_, 1, v_val_2125_);
lean_ctor_set_uint8(v___x_2154_, sizeof(void*)*2, v___x_2130_);
v___x_2155_ = lean_array_push(v_clashes_2127_, v___x_2154_);
if (v_isShared_2151_ == 0)
{
lean_ctor_set(v___x_2150_, 2, v___x_2155_);
v___x_2157_ = v___x_2150_;
goto v_reusejp_2156_;
}
else
{
lean_object* v_reuseFailAlloc_2158_; 
v_reuseFailAlloc_2158_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2158_, 0, v_src_2126_);
lean_ctor_set(v_reuseFailAlloc_2158_, 1, v_tc_x3f_2112_);
lean_ctor_set(v_reuseFailAlloc_2158_, 2, v___x_2155_);
lean_ctor_set_uint8(v_reuseFailAlloc_2158_, sizeof(void*)*3, v_fixed_2128_);
v___x_2157_ = v_reuseFailAlloc_2158_;
goto v_reusejp_2156_;
}
v_reusejp_2156_:
{
v_a_2099_ = v___x_2157_;
goto v___jp_2098_;
}
}
else
{
lean_object* v_name_2159_; lean_object* v___x_2161_; 
lean_dec(v_src_2126_);
lean_dec_ref_known(v_tc_x3f_2112_, 1);
v_name_2159_ = lean_ctor_get(v_manifestEntry_2106_, 0);
lean_inc(v_name_2159_);
if (v_isShared_2151_ == 0)
{
lean_ctor_set(v___x_2150_, 1, v_a_2111_);
lean_ctor_set(v___x_2150_, 0, v_name_2159_);
v___x_2161_ = v___x_2150_;
goto v_reusejp_2160_;
}
else
{
lean_object* v_reuseFailAlloc_2162_; 
v_reuseFailAlloc_2162_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2162_, 0, v_name_2159_);
lean_ctor_set(v_reuseFailAlloc_2162_, 1, v_a_2111_);
lean_ctor_set(v_reuseFailAlloc_2162_, 2, v_clashes_2127_);
v___x_2161_ = v_reuseFailAlloc_2162_;
goto v_reusejp_2160_;
}
v_reusejp_2160_:
{
lean_ctor_set_uint8(v___x_2161_, sizeof(void*)*3, v___x_2130_);
v_a_2099_ = v___x_2161_;
goto v___jp_2098_;
}
}
}
}
else
{
uint8_t v___x_2167_; 
lean_inc_n(v_val_2125_, 2);
lean_dec_ref_known(v_a_2111_, 1);
lean_inc(v_val_2129_);
v___x_2167_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_2129_, v_val_2125_);
if (v___x_2167_ == 0)
{
lean_object* v___x_2169_; uint8_t v_isShared_2170_; uint8_t v_isSharedCheck_2177_; 
lean_inc_ref(v_clashes_2127_);
lean_inc(v_src_2126_);
lean_inc_ref(v_tc_x3f_2112_);
v_isSharedCheck_2177_ = !lean_is_exclusive(v_b_2095_);
if (v_isSharedCheck_2177_ == 0)
{
lean_object* v_unused_2178_; lean_object* v_unused_2179_; lean_object* v_unused_2180_; 
v_unused_2178_ = lean_ctor_get(v_b_2095_, 2);
lean_dec(v_unused_2178_);
v_unused_2179_ = lean_ctor_get(v_b_2095_, 1);
lean_dec(v_unused_2179_);
v_unused_2180_ = lean_ctor_get(v_b_2095_, 0);
lean_dec(v_unused_2180_);
v___x_2169_ = v_b_2095_;
v_isShared_2170_ = v_isSharedCheck_2177_;
goto v_resetjp_2168_;
}
else
{
lean_dec(v_b_2095_);
v___x_2169_ = lean_box(0);
v_isShared_2170_ = v_isSharedCheck_2177_;
goto v_resetjp_2168_;
}
v_resetjp_2168_:
{
lean_object* v_name_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2175_; 
v_name_2171_ = lean_ctor_get(v_manifestEntry_2106_, 0);
lean_inc(v_name_2171_);
v___x_2172_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2172_, 0, v_name_2171_);
lean_ctor_set(v___x_2172_, 1, v_val_2125_);
lean_ctor_set_uint8(v___x_2172_, sizeof(void*)*2, v___x_2130_);
v___x_2173_ = lean_array_push(v_clashes_2127_, v___x_2172_);
if (v_isShared_2170_ == 0)
{
lean_ctor_set(v___x_2169_, 2, v___x_2173_);
v___x_2175_ = v___x_2169_;
goto v_reusejp_2174_;
}
else
{
lean_object* v_reuseFailAlloc_2176_; 
v_reuseFailAlloc_2176_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2176_, 0, v_src_2126_);
lean_ctor_set(v_reuseFailAlloc_2176_, 1, v_tc_x3f_2112_);
lean_ctor_set(v_reuseFailAlloc_2176_, 2, v___x_2173_);
lean_ctor_set_uint8(v_reuseFailAlloc_2176_, sizeof(void*)*3, v_fixed_2128_);
v___x_2175_ = v_reuseFailAlloc_2176_;
goto v_reusejp_2174_;
}
v_reusejp_2174_:
{
v_a_2099_ = v___x_2175_;
goto v___jp_2098_;
}
}
}
else
{
lean_dec(v_val_2125_);
v_a_2099_ = v_b_2095_;
goto v___jp_2098_;
}
}
}
v___jp_2131_:
{
lean_object* v_name_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; 
v_name_2132_ = lean_ctor_get(v_manifestEntry_2106_, 0);
lean_inc(v_name_2132_);
v___x_2133_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2133_, 0, v_name_2132_);
lean_ctor_set(v___x_2133_, 1, v_val_2125_);
lean_ctor_set_uint8(v___x_2133_, sizeof(void*)*2, v___x_2130_);
v___x_2134_ = lean_array_push(v_clashes_2127_, v___x_2133_);
v___x_2135_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2135_, 0, v_src_2126_);
lean_ctor_set(v___x_2135_, 1, v_tc_x3f_2112_);
lean_ctor_set(v___x_2135_, 2, v___x_2134_);
lean_ctor_set_uint8(v___x_2135_, sizeof(void*)*3, v_fixed_2128_);
v_a_2099_ = v___x_2135_;
goto v___jp_2098_;
}
}
}
}
else
{
lean_object* v_a_2181_; lean_object* v___x_2183_; uint8_t v_isShared_2184_; uint8_t v_isSharedCheck_2193_; 
lean_dec_ref(v_b_2095_);
lean_dec_ref(v___x_2091_);
v_a_2181_ = lean_ctor_get(v___x_2110_, 0);
v_isSharedCheck_2193_ = !lean_is_exclusive(v___x_2110_);
if (v_isSharedCheck_2193_ == 0)
{
v___x_2183_ = v___x_2110_;
v_isShared_2184_ = v_isSharedCheck_2193_;
goto v_resetjp_2182_;
}
else
{
lean_inc(v_a_2181_);
lean_dec(v___x_2110_);
v___x_2183_ = lean_box(0);
v_isShared_2184_ = v_isSharedCheck_2193_;
goto v_resetjp_2182_;
}
v_resetjp_2182_:
{
lean_object* v___x_2185_; uint8_t v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2191_; 
v___x_2185_ = lean_io_error_to_string(v_a_2181_);
v___x_2186_ = 3;
v___x_2187_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2187_, 0, v___x_2185_);
lean_ctor_set_uint8(v___x_2187_, sizeof(void*)*1, v___x_2186_);
lean_inc_ref(v___y_2096_);
v___x_2188_ = lean_apply_2(v___y_2096_, v___x_2187_, lean_box(0));
v___x_2189_ = lean_box(0);
if (v_isShared_2184_ == 0)
{
lean_ctor_set(v___x_2183_, 0, v___x_2189_);
v___x_2191_ = v___x_2183_;
goto v_reusejp_2190_;
}
else
{
lean_object* v_reuseFailAlloc_2192_; 
v_reuseFailAlloc_2192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2192_, 0, v___x_2189_);
v___x_2191_ = v_reuseFailAlloc_2192_;
goto v_reusejp_2190_;
}
v_reusejp_2190_:
{
return v___x_2191_;
}
}
}
}
else
{
lean_object* v___x_2194_; 
lean_dec_ref(v___x_2091_);
v___x_2194_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2194_, 0, v_b_2095_);
return v___x_2194_;
}
v___jp_2098_:
{
size_t v___x_2100_; size_t v___x_2101_; 
v___x_2100_ = ((size_t)1ULL);
v___x_2101_ = lean_usize_add(v_i_2093_, v___x_2100_);
v_i_2093_ = v___x_2101_;
v_b_2095_ = v_a_2099_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1___boxed(lean_object* v___x_2195_, lean_object* v_as_2196_, lean_object* v_i_2197_, lean_object* v_stop_2198_, lean_object* v_b_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_){
_start:
{
size_t v_i_boxed_2202_; size_t v_stop_boxed_2203_; lean_object* v_res_2204_; 
v_i_boxed_2202_ = lean_unbox_usize(v_i_2197_);
lean_dec(v_i_2197_);
v_stop_boxed_2203_ = lean_unbox_usize(v_stop_2198_);
lean_dec(v_stop_2198_);
v_res_2204_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v___x_2195_, v_as_2196_, v_i_boxed_2202_, v_stop_boxed_2203_, v_b_2199_, v___y_2200_);
lean_dec_ref(v___y_2200_);
lean_dec_ref(v_as_2196_);
return v_res_2204_;
}
}
static lean_object* _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__11(void){
_start:
{
lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; 
v___x_2223_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8));
v___x_2224_ = lean_unsigned_to_nat(4u);
v___x_2225_ = lean_mk_empty_array_with_capacity(v___x_2224_);
v___x_2226_ = lean_array_push(v___x_2225_, v___x_2223_);
return v___x_2226_;
}
}
static lean_object* _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12(void){
_start:
{
lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; 
v___x_2227_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__9));
v___x_2228_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__11, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__11_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__11);
v___x_2229_ = lean_array_push(v___x_2228_, v___x_2227_);
return v___x_2229_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain(lean_object* v_ws_2242_, lean_object* v_rootDeps_2243_, lean_object* v_a_2244_){
_start:
{
lean_object* v___y_2247_; lean_object* v___y_2253_; lean_object* v___y_2254_; lean_object* v___y_2255_; lean_object* v___y_2260_; lean_object* v___y_2261_; uint8_t v___y_2262_; lean_object* v___y_2263_; lean_object* v___y_2264_; lean_object* v___y_2265_; lean_object* v___y_2266_; lean_object* v___y_2274_; lean_object* v___y_2275_; lean_object* v___y_2276_; uint8_t v___y_2277_; lean_object* v___y_2278_; lean_object* v___y_2279_; lean_object* v_lakeEnv_2282_; lean_object* v_lakeArgs_x3f_2283_; lean_object* v_packages_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v_baseName_2287_; lean_object* v_dir_2288_; lean_object* v_config_2289_; lean_object* v___x_2290_; lean_object* v_rootToolchainFile_2291_; lean_object* v___y_2293_; uint8_t v___y_2294_; uint8_t v___y_2295_; lean_object* v___y_2296_; lean_object* v___y_2437_; uint8_t v___y_2438_; lean_object* v___x_2442_; lean_object* v___x_2443_; 
v_lakeEnv_2282_ = lean_ctor_get(v_ws_2242_, 0);
lean_inc_ref(v_lakeEnv_2282_);
v_lakeArgs_x3f_2283_ = lean_ctor_get(v_ws_2242_, 3);
lean_inc(v_lakeArgs_x3f_2283_);
v_packages_2284_ = lean_ctor_get(v_ws_2242_, 4);
lean_inc_ref(v_packages_2284_);
lean_dec_ref(v_ws_2242_);
v___x_2285_ = lean_unsigned_to_nat(0u);
v___x_2286_ = lean_array_fget(v_packages_2284_, v___x_2285_);
lean_dec_ref(v_packages_2284_);
v_baseName_2287_ = lean_ctor_get(v___x_2286_, 1);
lean_inc(v_baseName_2287_);
v_dir_2288_ = lean_ctor_get(v___x_2286_, 4);
lean_inc_ref_n(v_dir_2288_, 3);
v_config_2289_ = lean_ctor_get(v___x_2286_, 6);
lean_inc_ref(v_config_2289_);
lean_dec(v___x_2286_);
v___x_2290_ = l_Lake_toolchainFileName;
v_rootToolchainFile_2291_ = l_Lake_joinRelative(v_dir_2288_, v___x_2290_);
v___x_2442_ = l_System_FilePath_join(v_dir_2288_, v___x_2290_);
v___x_2443_ = l_Lake_ToolchainVer_ofFile_x3f(v___x_2442_);
lean_dec_ref(v___x_2442_);
if (lean_obj_tag(v___x_2443_) == 0)
{
lean_object* v_a_2444_; lean_object* v___x_2446_; uint8_t v_isShared_2447_; uint8_t v_isSharedCheck_2496_; 
v_a_2444_ = lean_ctor_get(v___x_2443_, 0);
v_isSharedCheck_2496_ = !lean_is_exclusive(v___x_2443_);
if (v_isSharedCheck_2496_ == 0)
{
v___x_2446_ = v___x_2443_;
v_isShared_2447_ = v_isSharedCheck_2496_;
goto v_resetjp_2445_;
}
else
{
lean_inc(v_a_2444_);
lean_dec(v___x_2443_);
v___x_2446_ = lean_box(0);
v_isShared_2447_ = v_isSharedCheck_2496_;
goto v_resetjp_2445_;
}
v_resetjp_2445_:
{
lean_object* v_src_2449_; lean_object* v_tc_x3f_2450_; lean_object* v_clashes_2451_; uint8_t v_fixed_2452_; uint8_t v_fixedToolchain_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; uint8_t v___x_2478_; 
v_fixedToolchain_2475_ = lean_ctor_get_uint8(v_config_2289_, sizeof(void*)*29 + 6);
lean_dec_ref(v_config_2289_);
v___x_2476_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__19));
v___x_2477_ = lean_array_get_size(v_rootDeps_2243_);
v___x_2478_ = lean_nat_dec_lt(v___x_2285_, v___x_2477_);
if (v___x_2478_ == 0)
{
lean_dec_ref(v_dir_2288_);
lean_inc(v_a_2444_);
v_src_2449_ = v_baseName_2287_;
v_tc_x3f_2450_ = v_a_2444_;
v_clashes_2451_ = v___x_2476_;
v_fixed_2452_ = v_fixedToolchain_2475_;
goto v___jp_2448_;
}
else
{
lean_object* v___x_2479_; size_t v___x_2480_; size_t v___x_2481_; lean_object* v___x_2482_; 
lean_inc(v_a_2444_);
v___x_2479_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2479_, 0, v_baseName_2287_);
lean_ctor_set(v___x_2479_, 1, v_a_2444_);
lean_ctor_set(v___x_2479_, 2, v___x_2476_);
lean_ctor_set_uint8(v___x_2479_, sizeof(void*)*3, v_fixedToolchain_2475_);
v___x_2480_ = ((size_t)0ULL);
v___x_2481_ = lean_usize_of_nat(v___x_2477_);
v___x_2482_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v_dir_2288_, v_rootDeps_2243_, v___x_2480_, v___x_2481_, v___x_2479_, v_a_2244_);
if (lean_obj_tag(v___x_2482_) == 0)
{
lean_object* v_a_2483_; lean_object* v_src_2484_; lean_object* v_tc_x3f_2485_; lean_object* v_clashes_2486_; uint8_t v_fixed_2487_; 
v_a_2483_ = lean_ctor_get(v___x_2482_, 0);
lean_inc(v_a_2483_);
lean_dec_ref_known(v___x_2482_, 1);
v_src_2484_ = lean_ctor_get(v_a_2483_, 0);
lean_inc(v_src_2484_);
v_tc_x3f_2485_ = lean_ctor_get(v_a_2483_, 1);
lean_inc(v_tc_x3f_2485_);
v_clashes_2486_ = lean_ctor_get(v_a_2483_, 2);
lean_inc_ref(v_clashes_2486_);
v_fixed_2487_ = lean_ctor_get_uint8(v_a_2483_, sizeof(void*)*3);
lean_dec(v_a_2483_);
v_src_2449_ = v_src_2484_;
v_tc_x3f_2450_ = v_tc_x3f_2485_;
v_clashes_2451_ = v_clashes_2486_;
v_fixed_2452_ = v_fixed_2487_;
goto v___jp_2448_;
}
else
{
lean_object* v_a_2488_; lean_object* v___x_2490_; uint8_t v_isShared_2491_; uint8_t v_isSharedCheck_2495_; 
lean_del_object(v___x_2446_);
lean_dec(v_a_2444_);
lean_dec_ref(v_rootToolchainFile_2291_);
lean_dec(v_lakeArgs_x3f_2283_);
lean_dec_ref(v_lakeEnv_2282_);
v_a_2488_ = lean_ctor_get(v___x_2482_, 0);
v_isSharedCheck_2495_ = !lean_is_exclusive(v___x_2482_);
if (v_isSharedCheck_2495_ == 0)
{
v___x_2490_ = v___x_2482_;
v_isShared_2491_ = v_isSharedCheck_2495_;
goto v_resetjp_2489_;
}
else
{
lean_inc(v_a_2488_);
lean_dec(v___x_2482_);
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
v___jp_2448_:
{
lean_object* v___x_2453_; uint8_t v___x_2454_; 
v___x_2453_ = lean_array_get_size(v_clashes_2451_);
v___x_2454_ = lean_nat_dec_lt(v___x_2285_, v___x_2453_);
if (v___x_2454_ == 0)
{
lean_dec_ref(v_clashes_2451_);
lean_dec(v_src_2449_);
if (lean_obj_tag(v_tc_x3f_2450_) == 0)
{
lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2458_; 
lean_dec(v_a_2444_);
lean_dec_ref(v_rootToolchainFile_2291_);
lean_dec(v_lakeArgs_x3f_2283_);
lean_dec_ref(v_lakeEnv_2282_);
v___x_2455_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15));
lean_inc_ref(v_a_2244_);
v___x_2456_ = lean_apply_2(v_a_2244_, v___x_2455_, lean_box(0));
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 0, v___x_2456_);
v___x_2458_ = v___x_2446_;
goto v_reusejp_2457_;
}
else
{
lean_object* v_reuseFailAlloc_2459_; 
v_reuseFailAlloc_2459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2459_, 0, v___x_2456_);
v___x_2458_ = v_reuseFailAlloc_2459_;
goto v_reusejp_2457_;
}
v_reusejp_2457_:
{
return v___x_2458_;
}
}
else
{
if (lean_obj_tag(v_a_2444_) == 0)
{
lean_object* v_val_2460_; 
lean_del_object(v___x_2446_);
v_val_2460_ = lean_ctor_get(v_tc_x3f_2450_, 0);
lean_inc(v_val_2460_);
lean_dec_ref_known(v_tc_x3f_2450_, 1);
v___y_2437_ = v_val_2460_;
v___y_2438_ = v___x_2454_;
goto v___jp_2436_;
}
else
{
lean_object* v_val_2461_; lean_object* v_val_2462_; uint8_t v___x_2463_; 
v_val_2461_ = lean_ctor_get(v_tc_x3f_2450_, 0);
lean_inc_n(v_val_2461_, 2);
lean_dec_ref_known(v_tc_x3f_2450_, 1);
v_val_2462_ = lean_ctor_get(v_a_2444_, 0);
lean_inc(v_val_2462_);
lean_dec_ref_known(v_a_2444_, 1);
v___x_2463_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_2462_, v_val_2461_);
if (v___x_2463_ == 0)
{
lean_del_object(v___x_2446_);
v___y_2437_ = v_val_2461_;
v___y_2438_ = v___x_2463_;
goto v___jp_2436_;
}
else
{
lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2468_; 
lean_dec(v_val_2461_);
lean_dec_ref(v_rootToolchainFile_2291_);
lean_dec(v_lakeArgs_x3f_2283_);
lean_dec_ref(v_lakeEnv_2282_);
v___x_2464_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__17));
lean_inc_ref(v_a_2244_);
v___x_2465_ = lean_apply_2(v_a_2244_, v___x_2464_, lean_box(0));
v___x_2466_ = lean_box(0);
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 0, v___x_2466_);
v___x_2468_ = v___x_2446_;
goto v_reusejp_2467_;
}
else
{
lean_object* v_reuseFailAlloc_2469_; 
v_reuseFailAlloc_2469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2469_, 0, v___x_2466_);
v___x_2468_ = v_reuseFailAlloc_2469_;
goto v_reusejp_2467_;
}
v_reusejp_2467_:
{
return v___x_2468_;
}
}
}
}
}
else
{
lean_del_object(v___x_2446_);
lean_dec(v_a_2444_);
lean_dec_ref(v_rootToolchainFile_2291_);
lean_dec(v_lakeArgs_x3f_2283_);
lean_dec_ref(v_lakeEnv_2282_);
if (lean_obj_tag(v_tc_x3f_2450_) == 0)
{
lean_object* v___x_2470_; 
lean_dec(v_src_2449_);
v___x_2470_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__18));
v___y_2253_ = v_clashes_2451_;
v___y_2254_ = v___x_2453_;
v___y_2255_ = v___x_2470_;
goto v___jp_2252_;
}
else
{
if (v_fixed_2452_ == 0)
{
lean_object* v_val_2471_; lean_object* v___x_2472_; 
v_val_2471_ = lean_ctor_get(v_tc_x3f_2450_, 0);
lean_inc(v_val_2471_);
lean_dec_ref_known(v_tc_x3f_2450_, 1);
v___x_2472_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_2274_ = v_clashes_2451_;
v___y_2275_ = v___x_2453_;
v___y_2276_ = v_val_2471_;
v___y_2277_ = v___x_2454_;
v___y_2278_ = v_src_2449_;
v___y_2279_ = v___x_2472_;
goto v___jp_2273_;
}
else
{
lean_object* v_val_2473_; lean_object* v___x_2474_; 
v_val_2473_ = lean_ctor_get(v_tc_x3f_2450_, 0);
lean_inc(v_val_2473_);
lean_dec_ref_known(v_tc_x3f_2450_, 1);
v___x_2474_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_2274_ = v_clashes_2451_;
v___y_2275_ = v___x_2453_;
v___y_2276_ = v_val_2473_;
v___y_2277_ = v___x_2454_;
v___y_2278_ = v_src_2449_;
v___y_2279_ = v___x_2474_;
goto v___jp_2273_;
}
}
}
}
}
}
else
{
lean_object* v_a_2497_; lean_object* v___x_2499_; uint8_t v_isShared_2500_; uint8_t v_isSharedCheck_2509_; 
lean_dec_ref(v_rootToolchainFile_2291_);
lean_dec_ref(v_config_2289_);
lean_dec_ref(v_dir_2288_);
lean_dec(v_baseName_2287_);
lean_dec(v_lakeArgs_x3f_2283_);
lean_dec_ref(v_lakeEnv_2282_);
v_a_2497_ = lean_ctor_get(v___x_2443_, 0);
v_isSharedCheck_2509_ = !lean_is_exclusive(v___x_2443_);
if (v_isSharedCheck_2509_ == 0)
{
v___x_2499_ = v___x_2443_;
v_isShared_2500_ = v_isSharedCheck_2509_;
goto v_resetjp_2498_;
}
else
{
lean_inc(v_a_2497_);
lean_dec(v___x_2443_);
v___x_2499_ = lean_box(0);
v_isShared_2500_ = v_isSharedCheck_2509_;
goto v_resetjp_2498_;
}
v_resetjp_2498_:
{
lean_object* v___x_2501_; uint8_t v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2507_; 
v___x_2501_ = lean_io_error_to_string(v_a_2497_);
v___x_2502_ = 3;
v___x_2503_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2503_, 0, v___x_2501_);
lean_ctor_set_uint8(v___x_2503_, sizeof(void*)*1, v___x_2502_);
lean_inc_ref(v_a_2244_);
v___x_2504_ = lean_apply_2(v_a_2244_, v___x_2503_, lean_box(0));
v___x_2505_ = lean_box(0);
if (v_isShared_2500_ == 0)
{
lean_ctor_set(v___x_2499_, 0, v___x_2505_);
v___x_2507_ = v___x_2499_;
goto v_reusejp_2506_;
}
else
{
lean_object* v_reuseFailAlloc_2508_; 
v_reuseFailAlloc_2508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2508_, 0, v___x_2505_);
v___x_2507_ = v_reuseFailAlloc_2508_;
goto v_reusejp_2506_;
}
v_reusejp_2506_:
{
return v___x_2507_;
}
}
}
v___jp_2246_:
{
uint8_t v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; 
v___x_2248_ = 2;
v___x_2249_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2249_, 0, v___y_2247_);
lean_ctor_set_uint8(v___x_2249_, sizeof(void*)*1, v___x_2248_);
lean_inc_ref(v_a_2244_);
v___x_2250_ = lean_apply_2(v_a_2244_, v___x_2249_, lean_box(0));
v___x_2251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2251_, 0, v___x_2250_);
return v___x_2251_;
}
v___jp_2252_:
{
size_t v___x_2256_; size_t v___x_2257_; lean_object* v___x_2258_; 
v___x_2256_ = ((size_t)0ULL);
v___x_2257_ = lean_usize_of_nat(v___y_2254_);
v___x_2258_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___y_2254_, v___y_2253_, v___x_2256_, v___x_2257_, v___y_2255_);
lean_dec_ref(v___y_2253_);
lean_dec(v___y_2254_);
v___y_2247_ = v___x_2258_;
goto v___jp_2246_;
}
v___jp_2259_:
{
lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; 
lean_inc_ref(v___y_2264_);
v___x_2267_ = lean_string_append(v___y_2264_, v___y_2266_);
lean_dec_ref(v___y_2266_);
v___x_2268_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_2269_ = lean_string_append(v___x_2267_, v___x_2268_);
v___x_2270_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_2263_, v___y_2262_);
v___x_2271_ = lean_string_append(v___x_2269_, v___x_2270_);
lean_dec_ref(v___x_2270_);
v___x_2272_ = lean_string_append(v___x_2271_, v___y_2265_);
if (v___y_2262_ == 0)
{
lean_dec(v___y_2261_);
lean_dec_ref(v___y_2260_);
v___y_2247_ = v___x_2272_;
goto v___jp_2246_;
}
else
{
v___y_2253_ = v___y_2260_;
v___y_2254_ = v___y_2261_;
v___y_2255_ = v___x_2272_;
goto v___jp_2252_;
}
}
v___jp_2273_:
{
lean_object* v___x_2280_; lean_object* v_toString_2281_; 
v___x_2280_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__0));
v_toString_2281_ = lean_ctor_get(v___y_2276_, 0);
lean_inc_ref(v_toString_2281_);
lean_dec_ref(v___y_2276_);
v___y_2260_ = v___y_2274_;
v___y_2261_ = v___y_2275_;
v___y_2262_ = v___y_2277_;
v___y_2263_ = v___y_2278_;
v___y_2264_ = v___x_2280_;
v___y_2265_ = v___y_2279_;
v___y_2266_ = v_toString_2281_;
goto v___jp_2259_;
}
v___jp_2292_:
{
lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; uint8_t v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; 
lean_inc_ref(v___y_2293_);
v___x_2297_ = lean_string_append(v___y_2293_, v___y_2296_);
v___x_2298_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_2299_ = lean_string_append(v___x_2297_, v___x_2298_);
v___x_2300_ = 1;
v___x_2301_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2301_, 0, v___x_2299_);
lean_ctor_set_uint8(v___x_2301_, sizeof(void*)*1, v___x_2300_);
lean_inc_ref(v_a_2244_);
v___x_2302_ = lean_apply_2(v_a_2244_, v___x_2301_, lean_box(0));
v___x_2303_ = l_IO_FS_writeFile(v_rootToolchainFile_2291_, v___y_2296_);
lean_dec_ref(v_rootToolchainFile_2291_);
if (lean_obj_tag(v___x_2303_) == 0)
{
lean_dec_ref_known(v___x_2303_, 1);
if (lean_obj_tag(v_lakeArgs_x3f_2283_) == 0)
{
lean_object* v___x_2304_; lean_object* v___x_2305_; uint8_t v___x_2306_; lean_object* v___x_2307_; 
lean_dec_ref(v___y_2296_);
lean_dec_ref(v_lakeEnv_2282_);
v___x_2304_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2));
lean_inc_ref(v_a_2244_);
v___x_2305_ = lean_apply_2(v_a_2244_, v___x_2304_, lean_box(0));
v___x_2306_ = 4;
v___x_2307_ = lean_io_exit(v___x_2306_);
if (lean_obj_tag(v___x_2307_) == 0)
{
lean_object* v_a_2308_; lean_object* v___x_2310_; uint8_t v_isShared_2311_; uint8_t v_isSharedCheck_2315_; 
v_a_2308_ = lean_ctor_get(v___x_2307_, 0);
v_isSharedCheck_2315_ = !lean_is_exclusive(v___x_2307_);
if (v_isSharedCheck_2315_ == 0)
{
v___x_2310_ = v___x_2307_;
v_isShared_2311_ = v_isSharedCheck_2315_;
goto v_resetjp_2309_;
}
else
{
lean_inc(v_a_2308_);
lean_dec(v___x_2307_);
v___x_2310_ = lean_box(0);
v_isShared_2311_ = v_isSharedCheck_2315_;
goto v_resetjp_2309_;
}
v_resetjp_2309_:
{
lean_object* v___x_2313_; 
if (v_isShared_2311_ == 0)
{
v___x_2313_ = v___x_2310_;
goto v_reusejp_2312_;
}
else
{
lean_object* v_reuseFailAlloc_2314_; 
v_reuseFailAlloc_2314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2314_, 0, v_a_2308_);
v___x_2313_ = v_reuseFailAlloc_2314_;
goto v_reusejp_2312_;
}
v_reusejp_2312_:
{
return v___x_2313_;
}
}
}
else
{
lean_object* v_a_2316_; lean_object* v___x_2318_; uint8_t v_isShared_2319_; uint8_t v_isSharedCheck_2328_; 
v_a_2316_ = lean_ctor_get(v___x_2307_, 0);
v_isSharedCheck_2328_ = !lean_is_exclusive(v___x_2307_);
if (v_isSharedCheck_2328_ == 0)
{
v___x_2318_ = v___x_2307_;
v_isShared_2319_ = v_isSharedCheck_2328_;
goto v_resetjp_2317_;
}
else
{
lean_inc(v_a_2316_);
lean_dec(v___x_2307_);
v___x_2318_ = lean_box(0);
v_isShared_2319_ = v_isSharedCheck_2328_;
goto v_resetjp_2317_;
}
v_resetjp_2317_:
{
lean_object* v___x_2320_; uint8_t v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2326_; 
v___x_2320_ = lean_io_error_to_string(v_a_2316_);
v___x_2321_ = 3;
v___x_2322_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2322_, 0, v___x_2320_);
lean_ctor_set_uint8(v___x_2322_, sizeof(void*)*1, v___x_2321_);
lean_inc_ref(v_a_2244_);
v___x_2323_ = lean_apply_2(v_a_2244_, v___x_2322_, lean_box(0));
v___x_2324_ = lean_box(0);
if (v_isShared_2319_ == 0)
{
lean_ctor_set(v___x_2318_, 0, v___x_2324_);
v___x_2326_ = v___x_2318_;
goto v_reusejp_2325_;
}
else
{
lean_object* v_reuseFailAlloc_2327_; 
v_reuseFailAlloc_2327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2327_, 0, v___x_2324_);
v___x_2326_ = v_reuseFailAlloc_2327_;
goto v_reusejp_2325_;
}
v_reusejp_2325_:
{
return v___x_2326_;
}
}
}
}
else
{
lean_object* v_elan_x3f_2329_; 
v_elan_x3f_2329_ = lean_ctor_get(v_lakeEnv_2282_, 2);
if (lean_obj_tag(v_elan_x3f_2329_) == 0)
{
lean_object* v___x_2330_; lean_object* v___x_2331_; uint8_t v___x_2332_; lean_object* v___x_2333_; 
lean_dec_ref_known(v_lakeArgs_x3f_2283_, 1);
lean_dec_ref(v___y_2296_);
lean_dec_ref(v_lakeEnv_2282_);
v___x_2330_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__4));
lean_inc_ref(v_a_2244_);
v___x_2331_ = lean_apply_2(v_a_2244_, v___x_2330_, lean_box(0));
v___x_2332_ = 4;
v___x_2333_ = lean_io_exit(v___x_2332_);
if (lean_obj_tag(v___x_2333_) == 0)
{
lean_object* v_a_2334_; lean_object* v___x_2336_; uint8_t v_isShared_2337_; uint8_t v_isSharedCheck_2341_; 
v_a_2334_ = lean_ctor_get(v___x_2333_, 0);
v_isSharedCheck_2341_ = !lean_is_exclusive(v___x_2333_);
if (v_isSharedCheck_2341_ == 0)
{
v___x_2336_ = v___x_2333_;
v_isShared_2337_ = v_isSharedCheck_2341_;
goto v_resetjp_2335_;
}
else
{
lean_inc(v_a_2334_);
lean_dec(v___x_2333_);
v___x_2336_ = lean_box(0);
v_isShared_2337_ = v_isSharedCheck_2341_;
goto v_resetjp_2335_;
}
v_resetjp_2335_:
{
lean_object* v___x_2339_; 
if (v_isShared_2337_ == 0)
{
v___x_2339_ = v___x_2336_;
goto v_reusejp_2338_;
}
else
{
lean_object* v_reuseFailAlloc_2340_; 
v_reuseFailAlloc_2340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2340_, 0, v_a_2334_);
v___x_2339_ = v_reuseFailAlloc_2340_;
goto v_reusejp_2338_;
}
v_reusejp_2338_:
{
return v___x_2339_;
}
}
}
else
{
lean_object* v_a_2342_; lean_object* v___x_2344_; uint8_t v_isShared_2345_; uint8_t v_isSharedCheck_2354_; 
v_a_2342_ = lean_ctor_get(v___x_2333_, 0);
v_isSharedCheck_2354_ = !lean_is_exclusive(v___x_2333_);
if (v_isSharedCheck_2354_ == 0)
{
v___x_2344_ = v___x_2333_;
v_isShared_2345_ = v_isSharedCheck_2354_;
goto v_resetjp_2343_;
}
else
{
lean_inc(v_a_2342_);
lean_dec(v___x_2333_);
v___x_2344_ = lean_box(0);
v_isShared_2345_ = v_isSharedCheck_2354_;
goto v_resetjp_2343_;
}
v_resetjp_2343_:
{
lean_object* v___x_2346_; uint8_t v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2352_; 
v___x_2346_ = lean_io_error_to_string(v_a_2342_);
v___x_2347_ = 3;
v___x_2348_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2348_, 0, v___x_2346_);
lean_ctor_set_uint8(v___x_2348_, sizeof(void*)*1, v___x_2347_);
lean_inc_ref(v_a_2244_);
v___x_2349_ = lean_apply_2(v_a_2244_, v___x_2348_, lean_box(0));
v___x_2350_ = lean_box(0);
if (v_isShared_2345_ == 0)
{
lean_ctor_set(v___x_2344_, 0, v___x_2350_);
v___x_2352_ = v___x_2344_;
goto v_reusejp_2351_;
}
else
{
lean_object* v_reuseFailAlloc_2353_; 
v_reuseFailAlloc_2353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2353_, 0, v___x_2350_);
v___x_2352_ = v_reuseFailAlloc_2353_;
goto v_reusejp_2351_;
}
v_reusejp_2351_:
{
return v___x_2352_;
}
}
}
}
else
{
lean_object* v_val_2355_; lean_object* v_val_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v_elan_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; 
v_val_2355_ = lean_ctor_get(v_lakeArgs_x3f_2283_, 0);
lean_inc(v_val_2355_);
lean_dec_ref_known(v_lakeArgs_x3f_2283_, 1);
v_val_2356_ = lean_ctor_get(v_elan_x3f_2329_, 0);
v___x_2357_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6));
lean_inc_ref(v_a_2244_);
v___x_2358_ = lean_apply_2(v_a_2244_, v___x_2357_, lean_box(0));
v___x_2359_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7));
v_elan_2360_ = lean_ctor_get(v_val_2356_, 1);
lean_inc_ref(v_elan_2360_);
v___x_2361_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10));
v___x_2362_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12);
v___x_2363_ = lean_array_push(v___x_2362_, v___y_2296_);
v___x_2364_ = lean_array_push(v___x_2363_, v___x_2361_);
v___x_2365_ = l_Array_append___redArg(v___x_2364_, v_val_2355_);
lean_dec(v_val_2355_);
v___x_2366_ = lean_box(0);
v___x_2367_ = l_Lake_Env_noToolchainVars(v_lakeEnv_2282_);
v___x_2368_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_2368_, 0, v___x_2359_);
lean_ctor_set(v___x_2368_, 1, v_elan_2360_);
lean_ctor_set(v___x_2368_, 2, v___x_2365_);
lean_ctor_set(v___x_2368_, 3, v___x_2366_);
lean_ctor_set(v___x_2368_, 4, v___x_2367_);
lean_ctor_set_uint8(v___x_2368_, sizeof(void*)*5, v___y_2295_);
lean_ctor_set_uint8(v___x_2368_, sizeof(void*)*5 + 1, v___y_2294_);
v___x_2369_ = lean_io_process_spawn(v___x_2368_);
if (lean_obj_tag(v___x_2369_) == 0)
{
lean_object* v_a_2370_; lean_object* v___x_2371_; 
v_a_2370_ = lean_ctor_get(v___x_2369_, 0);
lean_inc(v_a_2370_);
lean_dec_ref_known(v___x_2369_, 1);
v___x_2371_ = lean_io_process_child_wait(v___x_2359_, v_a_2370_);
lean_dec(v_a_2370_);
if (lean_obj_tag(v___x_2371_) == 0)
{
lean_object* v_a_2372_; uint32_t v___x_2373_; uint8_t v___x_2374_; lean_object* v___x_2375_; 
v_a_2372_ = lean_ctor_get(v___x_2371_, 0);
lean_inc(v_a_2372_);
lean_dec_ref_known(v___x_2371_, 1);
v___x_2373_ = lean_unbox_uint32(v_a_2372_);
lean_dec(v_a_2372_);
v___x_2374_ = lean_uint32_to_uint8(v___x_2373_);
v___x_2375_ = lean_io_exit(v___x_2374_);
if (lean_obj_tag(v___x_2375_) == 0)
{
lean_object* v_a_2376_; lean_object* v___x_2378_; uint8_t v_isShared_2379_; uint8_t v_isSharedCheck_2383_; 
v_a_2376_ = lean_ctor_get(v___x_2375_, 0);
v_isSharedCheck_2383_ = !lean_is_exclusive(v___x_2375_);
if (v_isSharedCheck_2383_ == 0)
{
v___x_2378_ = v___x_2375_;
v_isShared_2379_ = v_isSharedCheck_2383_;
goto v_resetjp_2377_;
}
else
{
lean_inc(v_a_2376_);
lean_dec(v___x_2375_);
v___x_2378_ = lean_box(0);
v_isShared_2379_ = v_isSharedCheck_2383_;
goto v_resetjp_2377_;
}
v_resetjp_2377_:
{
lean_object* v___x_2381_; 
if (v_isShared_2379_ == 0)
{
v___x_2381_ = v___x_2378_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v_a_2376_);
v___x_2381_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
return v___x_2381_;
}
}
}
else
{
lean_object* v_a_2384_; lean_object* v___x_2386_; uint8_t v_isShared_2387_; uint8_t v_isSharedCheck_2396_; 
v_a_2384_ = lean_ctor_get(v___x_2375_, 0);
v_isSharedCheck_2396_ = !lean_is_exclusive(v___x_2375_);
if (v_isSharedCheck_2396_ == 0)
{
v___x_2386_ = v___x_2375_;
v_isShared_2387_ = v_isSharedCheck_2396_;
goto v_resetjp_2385_;
}
else
{
lean_inc(v_a_2384_);
lean_dec(v___x_2375_);
v___x_2386_ = lean_box(0);
v_isShared_2387_ = v_isSharedCheck_2396_;
goto v_resetjp_2385_;
}
v_resetjp_2385_:
{
lean_object* v___x_2388_; uint8_t v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2394_; 
v___x_2388_ = lean_io_error_to_string(v_a_2384_);
v___x_2389_ = 3;
v___x_2390_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2390_, 0, v___x_2388_);
lean_ctor_set_uint8(v___x_2390_, sizeof(void*)*1, v___x_2389_);
lean_inc_ref(v_a_2244_);
v___x_2391_ = lean_apply_2(v_a_2244_, v___x_2390_, lean_box(0));
v___x_2392_ = lean_box(0);
if (v_isShared_2387_ == 0)
{
lean_ctor_set(v___x_2386_, 0, v___x_2392_);
v___x_2394_ = v___x_2386_;
goto v_reusejp_2393_;
}
else
{
lean_object* v_reuseFailAlloc_2395_; 
v_reuseFailAlloc_2395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2395_, 0, v___x_2392_);
v___x_2394_ = v_reuseFailAlloc_2395_;
goto v_reusejp_2393_;
}
v_reusejp_2393_:
{
return v___x_2394_;
}
}
}
}
else
{
lean_object* v_a_2397_; lean_object* v___x_2399_; uint8_t v_isShared_2400_; uint8_t v_isSharedCheck_2409_; 
v_a_2397_ = lean_ctor_get(v___x_2371_, 0);
v_isSharedCheck_2409_ = !lean_is_exclusive(v___x_2371_);
if (v_isSharedCheck_2409_ == 0)
{
v___x_2399_ = v___x_2371_;
v_isShared_2400_ = v_isSharedCheck_2409_;
goto v_resetjp_2398_;
}
else
{
lean_inc(v_a_2397_);
lean_dec(v___x_2371_);
v___x_2399_ = lean_box(0);
v_isShared_2400_ = v_isSharedCheck_2409_;
goto v_resetjp_2398_;
}
v_resetjp_2398_:
{
lean_object* v___x_2401_; uint8_t v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2407_; 
v___x_2401_ = lean_io_error_to_string(v_a_2397_);
v___x_2402_ = 3;
v___x_2403_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2403_, 0, v___x_2401_);
lean_ctor_set_uint8(v___x_2403_, sizeof(void*)*1, v___x_2402_);
lean_inc_ref(v_a_2244_);
v___x_2404_ = lean_apply_2(v_a_2244_, v___x_2403_, lean_box(0));
v___x_2405_ = lean_box(0);
if (v_isShared_2400_ == 0)
{
lean_ctor_set(v___x_2399_, 0, v___x_2405_);
v___x_2407_ = v___x_2399_;
goto v_reusejp_2406_;
}
else
{
lean_object* v_reuseFailAlloc_2408_; 
v_reuseFailAlloc_2408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2408_, 0, v___x_2405_);
v___x_2407_ = v_reuseFailAlloc_2408_;
goto v_reusejp_2406_;
}
v_reusejp_2406_:
{
return v___x_2407_;
}
}
}
}
else
{
lean_object* v_a_2410_; lean_object* v___x_2412_; uint8_t v_isShared_2413_; uint8_t v_isSharedCheck_2422_; 
v_a_2410_ = lean_ctor_get(v___x_2369_, 0);
v_isSharedCheck_2422_ = !lean_is_exclusive(v___x_2369_);
if (v_isSharedCheck_2422_ == 0)
{
v___x_2412_ = v___x_2369_;
v_isShared_2413_ = v_isSharedCheck_2422_;
goto v_resetjp_2411_;
}
else
{
lean_inc(v_a_2410_);
lean_dec(v___x_2369_);
v___x_2412_ = lean_box(0);
v_isShared_2413_ = v_isSharedCheck_2422_;
goto v_resetjp_2411_;
}
v_resetjp_2411_:
{
lean_object* v___x_2414_; uint8_t v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2420_; 
v___x_2414_ = lean_io_error_to_string(v_a_2410_);
v___x_2415_ = 3;
v___x_2416_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2416_, 0, v___x_2414_);
lean_ctor_set_uint8(v___x_2416_, sizeof(void*)*1, v___x_2415_);
lean_inc_ref(v_a_2244_);
v___x_2417_ = lean_apply_2(v_a_2244_, v___x_2416_, lean_box(0));
v___x_2418_ = lean_box(0);
if (v_isShared_2413_ == 0)
{
lean_ctor_set(v___x_2412_, 0, v___x_2418_);
v___x_2420_ = v___x_2412_;
goto v_reusejp_2419_;
}
else
{
lean_object* v_reuseFailAlloc_2421_; 
v_reuseFailAlloc_2421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2421_, 0, v___x_2418_);
v___x_2420_ = v_reuseFailAlloc_2421_;
goto v_reusejp_2419_;
}
v_reusejp_2419_:
{
return v___x_2420_;
}
}
}
}
}
}
else
{
lean_object* v_a_2423_; lean_object* v___x_2425_; uint8_t v_isShared_2426_; uint8_t v_isSharedCheck_2435_; 
lean_dec_ref(v___y_2296_);
lean_dec(v_lakeArgs_x3f_2283_);
lean_dec_ref(v_lakeEnv_2282_);
v_a_2423_ = lean_ctor_get(v___x_2303_, 0);
v_isSharedCheck_2435_ = !lean_is_exclusive(v___x_2303_);
if (v_isSharedCheck_2435_ == 0)
{
v___x_2425_ = v___x_2303_;
v_isShared_2426_ = v_isSharedCheck_2435_;
goto v_resetjp_2424_;
}
else
{
lean_inc(v_a_2423_);
lean_dec(v___x_2303_);
v___x_2425_ = lean_box(0);
v_isShared_2426_ = v_isSharedCheck_2435_;
goto v_resetjp_2424_;
}
v_resetjp_2424_:
{
lean_object* v___x_2427_; uint8_t v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2433_; 
v___x_2427_ = lean_io_error_to_string(v_a_2423_);
v___x_2428_ = 3;
v___x_2429_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2429_, 0, v___x_2427_);
lean_ctor_set_uint8(v___x_2429_, sizeof(void*)*1, v___x_2428_);
lean_inc_ref(v_a_2244_);
v___x_2430_ = lean_apply_2(v_a_2244_, v___x_2429_, lean_box(0));
v___x_2431_ = lean_box(0);
if (v_isShared_2426_ == 0)
{
lean_ctor_set(v___x_2425_, 0, v___x_2431_);
v___x_2433_ = v___x_2425_;
goto v_reusejp_2432_;
}
else
{
lean_object* v_reuseFailAlloc_2434_; 
v_reuseFailAlloc_2434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2434_, 0, v___x_2431_);
v___x_2433_ = v_reuseFailAlloc_2434_;
goto v_reusejp_2432_;
}
v_reusejp_2432_:
{
return v___x_2433_;
}
}
}
}
v___jp_2436_:
{
uint8_t v___x_2439_; lean_object* v___x_2440_; lean_object* v_toString_2441_; 
v___x_2439_ = 1;
v___x_2440_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13));
v_toString_2441_ = lean_ctor_get(v___y_2437_, 0);
lean_inc_ref(v_toString_2441_);
lean_dec_ref(v___y_2437_);
v___y_2293_ = v___x_2440_;
v___y_2294_ = v___y_2438_;
v___y_2295_ = v___x_2439_;
v___y_2296_ = v_toString_2441_;
goto v___jp_2292_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___boxed(lean_object* v_ws_2510_, lean_object* v_rootDeps_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_){
_start:
{
lean_object* v_res_2514_; 
v_res_2514_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain(v_ws_2510_, v_rootDeps_2511_, v_a_2512_);
lean_dec_ref(v_a_2512_);
lean_dec_ref(v_rootDeps_2511_);
return v_res_2514_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep(lean_object* v_pkg_2515_, lean_object* v_dep_2516_, lean_object* v_ws_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_){
_start:
{
lean_object* v___x_2521_; 
v___x_2521_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_2517_, v_pkg_2515_, v_dep_2516_, v_a_2518_, v_a_2519_);
if (lean_obj_tag(v___x_2521_) == 0)
{
lean_object* v_a_2522_; lean_object* v_fst_2523_; lean_object* v_snd_2524_; lean_object* v___x_2525_; 
v_a_2522_ = lean_ctor_get(v___x_2521_, 0);
lean_inc(v_a_2522_);
lean_dec_ref_known(v___x_2521_, 1);
v_fst_2523_ = lean_ctor_get(v_a_2522_, 0);
lean_inc_n(v_fst_2523_, 2);
v_snd_2524_ = lean_ctor_get(v_a_2522_, 1);
lean_inc(v_snd_2524_);
lean_dec(v_a_2522_);
v___x_2525_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v_fst_2523_, v_snd_2524_, v_a_2519_);
if (lean_obj_tag(v___x_2525_) == 0)
{
lean_object* v_a_2526_; lean_object* v___x_2528_; uint8_t v_isShared_2529_; uint8_t v_isSharedCheck_2542_; 
v_a_2526_ = lean_ctor_get(v___x_2525_, 0);
v_isSharedCheck_2542_ = !lean_is_exclusive(v___x_2525_);
if (v_isSharedCheck_2542_ == 0)
{
v___x_2528_ = v___x_2525_;
v_isShared_2529_ = v_isSharedCheck_2542_;
goto v_resetjp_2527_;
}
else
{
lean_inc(v_a_2526_);
lean_dec(v___x_2525_);
v___x_2528_ = lean_box(0);
v_isShared_2529_ = v_isSharedCheck_2542_;
goto v_resetjp_2527_;
}
v_resetjp_2527_:
{
lean_object* v_snd_2530_; lean_object* v___x_2532_; uint8_t v_isShared_2533_; uint8_t v_isSharedCheck_2540_; 
v_snd_2530_ = lean_ctor_get(v_a_2526_, 1);
v_isSharedCheck_2540_ = !lean_is_exclusive(v_a_2526_);
if (v_isSharedCheck_2540_ == 0)
{
lean_object* v_unused_2541_; 
v_unused_2541_ = lean_ctor_get(v_a_2526_, 0);
lean_dec(v_unused_2541_);
v___x_2532_ = v_a_2526_;
v_isShared_2533_ = v_isSharedCheck_2540_;
goto v_resetjp_2531_;
}
else
{
lean_inc(v_snd_2530_);
lean_dec(v_a_2526_);
v___x_2532_ = lean_box(0);
v_isShared_2533_ = v_isSharedCheck_2540_;
goto v_resetjp_2531_;
}
v_resetjp_2531_:
{
lean_object* v___x_2535_; 
if (v_isShared_2533_ == 0)
{
lean_ctor_set(v___x_2532_, 0, v_fst_2523_);
v___x_2535_ = v___x_2532_;
goto v_reusejp_2534_;
}
else
{
lean_object* v_reuseFailAlloc_2539_; 
v_reuseFailAlloc_2539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2539_, 0, v_fst_2523_);
lean_ctor_set(v_reuseFailAlloc_2539_, 1, v_snd_2530_);
v___x_2535_ = v_reuseFailAlloc_2539_;
goto v_reusejp_2534_;
}
v_reusejp_2534_:
{
lean_object* v___x_2537_; 
if (v_isShared_2529_ == 0)
{
lean_ctor_set(v___x_2528_, 0, v___x_2535_);
v___x_2537_ = v___x_2528_;
goto v_reusejp_2536_;
}
else
{
lean_object* v_reuseFailAlloc_2538_; 
v_reuseFailAlloc_2538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2538_, 0, v___x_2535_);
v___x_2537_ = v_reuseFailAlloc_2538_;
goto v_reusejp_2536_;
}
v_reusejp_2536_:
{
return v___x_2537_;
}
}
}
}
}
else
{
lean_object* v_a_2543_; lean_object* v___x_2545_; uint8_t v_isShared_2546_; uint8_t v_isSharedCheck_2550_; 
lean_dec(v_fst_2523_);
v_a_2543_ = lean_ctor_get(v___x_2525_, 0);
v_isSharedCheck_2550_ = !lean_is_exclusive(v___x_2525_);
if (v_isSharedCheck_2550_ == 0)
{
v___x_2545_ = v___x_2525_;
v_isShared_2546_ = v_isSharedCheck_2550_;
goto v_resetjp_2544_;
}
else
{
lean_inc(v_a_2543_);
lean_dec(v___x_2525_);
v___x_2545_ = lean_box(0);
v_isShared_2546_ = v_isSharedCheck_2550_;
goto v_resetjp_2544_;
}
v_resetjp_2544_:
{
lean_object* v___x_2548_; 
if (v_isShared_2546_ == 0)
{
v___x_2548_ = v___x_2545_;
goto v_reusejp_2547_;
}
else
{
lean_object* v_reuseFailAlloc_2549_; 
v_reuseFailAlloc_2549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2549_, 0, v_a_2543_);
v___x_2548_ = v_reuseFailAlloc_2549_;
goto v_reusejp_2547_;
}
v_reusejp_2547_:
{
return v___x_2548_;
}
}
}
}
else
{
return v___x_2521_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep___boxed(lean_object* v_pkg_2551_, lean_object* v_dep_2552_, lean_object* v_ws_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_){
_start:
{
lean_object* v_res_2557_; 
v_res_2557_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep(v_pkg_2551_, v_dep_2552_, v_ws_2553_, v_a_2554_, v_a_2555_);
lean_dec_ref(v_a_2555_);
return v_res_2557_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(lean_object* v___y_2558_, lean_object* v_ws_2559_, lean_object* v_pkg_2560_, lean_object* v_dep_2561_, lean_object* v_a_2562_){
_start:
{
uint8_t v___y_2565_; lean_object* v___y_2566_; lean_object* v_name_2596_; lean_object* v___x_2597_; 
v_name_2596_ = lean_ctor_get(v_dep_2561_, 0);
v___x_2597_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_2562_, v_name_2596_);
if (lean_obj_tag(v___x_2597_) == 0)
{
lean_object* v_wsIdx_2598_; lean_object* v_relDir_2599_; uint8_t v___y_2601_; lean_object* v___x_2605_; uint8_t v___x_2606_; 
v_wsIdx_2598_ = lean_ctor_get(v_pkg_2560_, 0);
lean_inc(v_wsIdx_2598_);
v_relDir_2599_ = lean_ctor_get(v_pkg_2560_, 5);
lean_inc_ref(v_relDir_2599_);
lean_dec_ref(v_pkg_2560_);
v___x_2605_ = lean_unsigned_to_nat(0u);
v___x_2606_ = lean_nat_dec_eq(v_wsIdx_2598_, v___x_2605_);
lean_dec(v_wsIdx_2598_);
if (v___x_2606_ == 0)
{
uint8_t v___x_2607_; 
v___x_2607_ = 1;
v___y_2601_ = v___x_2607_;
goto v___jp_2600_;
}
else
{
uint8_t v___x_2608_; 
v___x_2608_ = 0;
v___y_2601_ = v___x_2608_;
goto v___jp_2600_;
}
v___jp_2600_:
{
lean_object* v___x_2602_; uint8_t v___x_2603_; 
v___x_2602_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0));
v___x_2603_ = lean_string_dec_eq(v_relDir_2599_, v___x_2602_);
if (v___x_2603_ == 0)
{
lean_object* v___x_2604_; 
v___x_2604_ = l_Lake_joinRelative(v_relDir_2599_, v___x_2602_);
v___y_2565_ = v___y_2601_;
v___y_2566_ = v___x_2604_;
goto v___jp_2564_;
}
else
{
v___y_2565_ = v___y_2601_;
v___y_2566_ = v_relDir_2599_;
goto v___jp_2564_;
}
}
}
else
{
lean_object* v_val_2609_; lean_object* v_lakeEnv_2610_; lean_object* v_packages_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v_config_2614_; lean_object* v_dir_2615_; lean_object* v_toWorkspaceConfig_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; 
lean_dec_ref(v_dep_2561_);
lean_dec_ref(v_pkg_2560_);
v_val_2609_ = lean_ctor_get(v___x_2597_, 0);
lean_inc(v_val_2609_);
lean_dec_ref_known(v___x_2597_, 1);
v_lakeEnv_2610_ = lean_ctor_get(v_ws_2559_, 0);
lean_inc_ref(v_lakeEnv_2610_);
v_packages_2611_ = lean_ctor_get(v_ws_2559_, 4);
lean_inc_ref(v_packages_2611_);
lean_dec_ref(v_ws_2559_);
v___x_2612_ = lean_unsigned_to_nat(0u);
v___x_2613_ = lean_array_fget(v_packages_2611_, v___x_2612_);
lean_dec_ref(v_packages_2611_);
v_config_2614_ = lean_ctor_get(v___x_2613_, 6);
lean_inc_ref(v_config_2614_);
v_dir_2615_ = lean_ctor_get(v___x_2613_, 4);
lean_inc_ref(v_dir_2615_);
lean_dec(v___x_2613_);
v_toWorkspaceConfig_2616_ = lean_ctor_get(v_config_2614_, 0);
lean_inc_ref(v_toWorkspaceConfig_2616_);
lean_dec_ref(v_config_2614_);
v___x_2617_ = l_System_FilePath_normalize(v_toWorkspaceConfig_2616_);
v___x_2618_ = l_Lake_PackageEntry_materialize(v_val_2609_, v_lakeEnv_2610_, v_dir_2615_, v___x_2617_, v___y_2558_);
lean_dec_ref(v_lakeEnv_2610_);
if (lean_obj_tag(v___x_2618_) == 0)
{
lean_object* v_a_2619_; lean_object* v___x_2621_; uint8_t v_isShared_2622_; uint8_t v_isSharedCheck_2627_; 
v_a_2619_ = lean_ctor_get(v___x_2618_, 0);
v_isSharedCheck_2627_ = !lean_is_exclusive(v___x_2618_);
if (v_isSharedCheck_2627_ == 0)
{
v___x_2621_ = v___x_2618_;
v_isShared_2622_ = v_isSharedCheck_2627_;
goto v_resetjp_2620_;
}
else
{
lean_inc(v_a_2619_);
lean_dec(v___x_2618_);
v___x_2621_ = lean_box(0);
v_isShared_2622_ = v_isSharedCheck_2627_;
goto v_resetjp_2620_;
}
v_resetjp_2620_:
{
lean_object* v___x_2623_; lean_object* v___x_2625_; 
v___x_2623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2623_, 0, v_a_2619_);
lean_ctor_set(v___x_2623_, 1, v_a_2562_);
if (v_isShared_2622_ == 0)
{
lean_ctor_set(v___x_2621_, 0, v___x_2623_);
v___x_2625_ = v___x_2621_;
goto v_reusejp_2624_;
}
else
{
lean_object* v_reuseFailAlloc_2626_; 
v_reuseFailAlloc_2626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2626_, 0, v___x_2623_);
v___x_2625_ = v_reuseFailAlloc_2626_;
goto v_reusejp_2624_;
}
v_reusejp_2624_:
{
return v___x_2625_;
}
}
}
else
{
lean_object* v_a_2628_; lean_object* v___x_2630_; uint8_t v_isShared_2631_; uint8_t v_isSharedCheck_2635_; 
lean_dec(v_a_2562_);
v_a_2628_ = lean_ctor_get(v___x_2618_, 0);
v_isSharedCheck_2635_ = !lean_is_exclusive(v___x_2618_);
if (v_isSharedCheck_2635_ == 0)
{
v___x_2630_ = v___x_2618_;
v_isShared_2631_ = v_isSharedCheck_2635_;
goto v_resetjp_2629_;
}
else
{
lean_inc(v_a_2628_);
lean_dec(v___x_2618_);
v___x_2630_ = lean_box(0);
v_isShared_2631_ = v_isSharedCheck_2635_;
goto v_resetjp_2629_;
}
v_resetjp_2629_:
{
lean_object* v___x_2633_; 
if (v_isShared_2631_ == 0)
{
v___x_2633_ = v___x_2630_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2634_; 
v_reuseFailAlloc_2634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2634_, 0, v_a_2628_);
v___x_2633_ = v_reuseFailAlloc_2634_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
return v___x_2633_;
}
}
}
}
v___jp_2564_:
{
lean_object* v_lakeEnv_2567_; lean_object* v_packages_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v_config_2571_; lean_object* v_dir_2572_; lean_object* v_toWorkspaceConfig_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; 
v_lakeEnv_2567_ = lean_ctor_get(v_ws_2559_, 0);
lean_inc_ref(v_lakeEnv_2567_);
v_packages_2568_ = lean_ctor_get(v_ws_2559_, 4);
lean_inc_ref(v_packages_2568_);
lean_dec_ref(v_ws_2559_);
v___x_2569_ = lean_unsigned_to_nat(0u);
v___x_2570_ = lean_array_fget(v_packages_2568_, v___x_2569_);
lean_dec_ref(v_packages_2568_);
v_config_2571_ = lean_ctor_get(v___x_2570_, 6);
lean_inc_ref(v_config_2571_);
v_dir_2572_ = lean_ctor_get(v___x_2570_, 4);
lean_inc_ref(v_dir_2572_);
lean_dec(v___x_2570_);
v_toWorkspaceConfig_2573_ = lean_ctor_get(v_config_2571_, 0);
lean_inc_ref(v_toWorkspaceConfig_2573_);
lean_dec_ref(v_config_2571_);
v___x_2574_ = l_System_FilePath_normalize(v_toWorkspaceConfig_2573_);
v___x_2575_ = l_Lake_Dependency_materialize(v_dep_2561_, v___y_2565_, v_lakeEnv_2567_, v_dir_2572_, v___x_2574_, v___y_2566_, v___y_2558_);
if (lean_obj_tag(v___x_2575_) == 0)
{
lean_object* v_a_2576_; lean_object* v___x_2578_; uint8_t v_isShared_2579_; uint8_t v_isSharedCheck_2587_; 
v_a_2576_ = lean_ctor_get(v___x_2575_, 0);
v_isSharedCheck_2587_ = !lean_is_exclusive(v___x_2575_);
if (v_isSharedCheck_2587_ == 0)
{
v___x_2578_ = v___x_2575_;
v_isShared_2579_ = v_isSharedCheck_2587_;
goto v_resetjp_2577_;
}
else
{
lean_inc(v_a_2576_);
lean_dec(v___x_2575_);
v___x_2578_ = lean_box(0);
v_isShared_2579_ = v_isSharedCheck_2587_;
goto v_resetjp_2577_;
}
v_resetjp_2577_:
{
lean_object* v_manifestEntry_2580_; lean_object* v_name_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2585_; 
v_manifestEntry_2580_ = lean_ctor_get(v_a_2576_, 4);
v_name_2581_ = lean_ctor_get(v_manifestEntry_2580_, 0);
lean_inc_ref(v_manifestEntry_2580_);
lean_inc(v_name_2581_);
v___x_2582_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_2581_, v_manifestEntry_2580_, v_a_2562_);
v___x_2583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2583_, 0, v_a_2576_);
lean_ctor_set(v___x_2583_, 1, v___x_2582_);
if (v_isShared_2579_ == 0)
{
lean_ctor_set(v___x_2578_, 0, v___x_2583_);
v___x_2585_ = v___x_2578_;
goto v_reusejp_2584_;
}
else
{
lean_object* v_reuseFailAlloc_2586_; 
v_reuseFailAlloc_2586_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2586_, 0, v___x_2583_);
v___x_2585_ = v_reuseFailAlloc_2586_;
goto v_reusejp_2584_;
}
v_reusejp_2584_:
{
return v___x_2585_;
}
}
}
else
{
lean_object* v_a_2588_; lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2595_; 
lean_dec(v_a_2562_);
v_a_2588_ = lean_ctor_get(v___x_2575_, 0);
v_isSharedCheck_2595_ = !lean_is_exclusive(v___x_2575_);
if (v_isSharedCheck_2595_ == 0)
{
v___x_2590_ = v___x_2575_;
v_isShared_2591_ = v_isSharedCheck_2595_;
goto v_resetjp_2589_;
}
else
{
lean_inc(v_a_2588_);
lean_dec(v___x_2575_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2595_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v___x_2593_; 
if (v_isShared_2591_ == 0)
{
v___x_2593_ = v___x_2590_;
goto v_reusejp_2592_;
}
else
{
lean_object* v_reuseFailAlloc_2594_; 
v_reuseFailAlloc_2594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2594_, 0, v_a_2588_);
v___x_2593_ = v_reuseFailAlloc_2594_;
goto v_reusejp_2592_;
}
v_reusejp_2592_:
{
return v___x_2593_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0___boxed(lean_object* v___y_2636_, lean_object* v_ws_2637_, lean_object* v_pkg_2638_, lean_object* v_dep_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_){
_start:
{
lean_object* v_res_2642_; 
v_res_2642_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(v___y_2636_, v_ws_2637_, v_pkg_2638_, v_dep_2639_, v_a_2640_);
lean_dec_ref(v___y_2636_);
return v_res_2642_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(lean_object* v___y_2643_, lean_object* v_dep_2644_, lean_object* v_a_2645_){
_start:
{
lean_object* v_manifestEntry_2647_; lean_object* v_pkgDir_2648_; lean_object* v_name_2649_; lean_object* v_manifestFile_x3f_2650_; lean_object* v___y_2652_; lean_object* v_fst_2653_; lean_object* v_snd_2654_; lean_object* v___y_2703_; lean_object* v___y_2704_; lean_object* v___y_2705_; lean_object* v_val_2706_; lean_object* v___y_2722_; 
v_manifestEntry_2647_ = lean_ctor_get(v_dep_2644_, 4);
v_pkgDir_2648_ = lean_ctor_get(v_dep_2644_, 0);
v_name_2649_ = lean_ctor_get(v_manifestEntry_2647_, 0);
v_manifestFile_x3f_2650_ = lean_ctor_get(v_manifestEntry_2647_, 3);
if (lean_obj_tag(v_manifestFile_x3f_2650_) == 0)
{
lean_object* v___x_2742_; lean_object* v___x_2743_; 
v___x_2742_ = l_Lake_defaultManifestFile;
lean_inc_ref(v_pkgDir_2648_);
v___x_2743_ = l_Lake_joinRelative(v_pkgDir_2648_, v___x_2742_);
v___y_2722_ = v___x_2743_;
goto v___jp_2721_;
}
else
{
lean_object* v_val_2744_; lean_object* v___x_2745_; 
v_val_2744_ = lean_ctor_get(v_manifestFile_x3f_2650_, 0);
lean_inc(v_val_2744_);
lean_inc_ref(v_pkgDir_2648_);
v___x_2745_ = l_Lake_joinRelative(v_pkgDir_2648_, v_val_2744_);
v___y_2722_ = v___x_2745_;
goto v___jp_2721_;
}
v___jp_2651_:
{
if (lean_obj_tag(v_fst_2653_) == 0)
{
lean_object* v_a_2655_; lean_object* v___x_2657_; uint8_t v_isShared_2658_; uint8_t v_isSharedCheck_2684_; 
lean_inc(v_name_2649_);
lean_dec_ref(v_dep_2644_);
v_a_2655_ = lean_ctor_get(v_fst_2653_, 0);
v_isSharedCheck_2684_ = !lean_is_exclusive(v_fst_2653_);
if (v_isSharedCheck_2684_ == 0)
{
v___x_2657_ = v_fst_2653_;
v_isShared_2658_ = v_isSharedCheck_2684_;
goto v_resetjp_2656_;
}
else
{
lean_inc(v_a_2655_);
lean_dec(v_fst_2653_);
v___x_2657_ = lean_box(0);
v_isShared_2658_ = v_isSharedCheck_2684_;
goto v_resetjp_2656_;
}
v_resetjp_2656_:
{
if (lean_obj_tag(v_a_2655_) == 11)
{
uint8_t v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; uint8_t v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2669_; 
lean_dec_ref_known(v_a_2655_, 2);
v___x_2659_ = 0;
v___x_2660_ = l_Lean_Name_toString(v_name_2649_, v___x_2659_);
v___x_2661_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0));
v___x_2662_ = lean_string_append(v___x_2660_, v___x_2661_);
v___x_2663_ = lean_string_append(v___x_2662_, v___y_2652_);
lean_dec_ref(v___y_2652_);
v___x_2664_ = 2;
v___x_2665_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2665_, 0, v___x_2663_);
lean_ctor_set_uint8(v___x_2665_, sizeof(void*)*1, v___x_2664_);
v___x_2666_ = lean_apply_2(v___y_2643_, v___x_2665_, lean_box(0));
v___x_2667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2667_, 0, v___x_2666_);
lean_ctor_set(v___x_2667_, 1, v_snd_2654_);
if (v_isShared_2658_ == 0)
{
lean_ctor_set(v___x_2657_, 0, v___x_2667_);
v___x_2669_ = v___x_2657_;
goto v_reusejp_2668_;
}
else
{
lean_object* v_reuseFailAlloc_2670_; 
v_reuseFailAlloc_2670_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2670_, 0, v___x_2667_);
v___x_2669_ = v_reuseFailAlloc_2670_;
goto v_reusejp_2668_;
}
v_reusejp_2668_:
{
return v___x_2669_;
}
}
else
{
uint8_t v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; uint8_t v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2682_; 
lean_dec_ref(v___y_2652_);
v___x_2671_ = 0;
v___x_2672_ = l_Lean_Name_toString(v_name_2649_, v___x_2671_);
v___x_2673_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1));
v___x_2674_ = lean_string_append(v___x_2672_, v___x_2673_);
v___x_2675_ = lean_io_error_to_string(v_a_2655_);
v___x_2676_ = lean_string_append(v___x_2674_, v___x_2675_);
lean_dec_ref(v___x_2675_);
v___x_2677_ = 2;
v___x_2678_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2678_, 0, v___x_2676_);
lean_ctor_set_uint8(v___x_2678_, sizeof(void*)*1, v___x_2677_);
v___x_2679_ = lean_apply_2(v___y_2643_, v___x_2678_, lean_box(0));
v___x_2680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2680_, 0, v___x_2679_);
lean_ctor_set(v___x_2680_, 1, v_snd_2654_);
if (v_isShared_2658_ == 0)
{
lean_ctor_set(v___x_2657_, 0, v___x_2680_);
v___x_2682_ = v___x_2657_;
goto v_reusejp_2681_;
}
else
{
lean_object* v_reuseFailAlloc_2683_; 
v_reuseFailAlloc_2683_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2683_, 0, v___x_2680_);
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
else
{
lean_object* v_a_2685_; lean_object* v___x_2687_; uint8_t v_isShared_2688_; uint8_t v_isSharedCheck_2701_; 
lean_dec_ref(v___y_2652_);
lean_dec_ref(v___y_2643_);
v_a_2685_ = lean_ctor_get(v_fst_2653_, 0);
v_isSharedCheck_2701_ = !lean_is_exclusive(v_fst_2653_);
if (v_isSharedCheck_2701_ == 0)
{
v___x_2687_ = v_fst_2653_;
v_isShared_2688_ = v_isSharedCheck_2701_;
goto v_resetjp_2686_;
}
else
{
lean_inc(v_a_2685_);
lean_dec(v_fst_2653_);
v___x_2687_ = lean_box(0);
v_isShared_2688_ = v_isSharedCheck_2701_;
goto v_resetjp_2686_;
}
v_resetjp_2686_:
{
lean_object* v_packages_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; uint8_t v___x_2693_; 
v_packages_2689_ = lean_ctor_get(v_a_2685_, 3);
lean_inc_ref(v_packages_2689_);
lean_dec(v_a_2685_);
v___x_2690_ = lean_unsigned_to_nat(0u);
v___x_2691_ = lean_array_get_size(v_packages_2689_);
v___x_2692_ = lean_box(0);
v___x_2693_ = lean_nat_dec_lt(v___x_2690_, v___x_2691_);
if (v___x_2693_ == 0)
{
lean_object* v___x_2694_; lean_object* v___x_2696_; 
lean_dec_ref(v_packages_2689_);
lean_dec_ref(v_dep_2644_);
v___x_2694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2694_, 0, v___x_2692_);
lean_ctor_set(v___x_2694_, 1, v_snd_2654_);
if (v_isShared_2688_ == 0)
{
lean_ctor_set_tag(v___x_2687_, 0);
lean_ctor_set(v___x_2687_, 0, v___x_2694_);
v___x_2696_ = v___x_2687_;
goto v_reusejp_2695_;
}
else
{
lean_object* v_reuseFailAlloc_2697_; 
v_reuseFailAlloc_2697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2697_, 0, v___x_2694_);
v___x_2696_ = v_reuseFailAlloc_2697_;
goto v_reusejp_2695_;
}
v_reusejp_2695_:
{
return v___x_2696_;
}
}
else
{
size_t v___x_2698_; size_t v___x_2699_; lean_object* v___x_2700_; 
lean_del_object(v___x_2687_);
v___x_2698_ = ((size_t)0ULL);
v___x_2699_ = lean_usize_of_nat(v___x_2691_);
v___x_2700_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_2644_, v_packages_2689_, v___x_2698_, v___x_2699_, v___x_2692_, v_snd_2654_);
lean_dec_ref(v_packages_2689_);
return v___x_2700_;
}
}
}
}
v___jp_2702_:
{
lean_object* v___x_2707_; uint8_t v___x_2708_; 
v___x_2707_ = lean_array_get_size(v___y_2703_);
v___x_2708_ = lean_nat_dec_lt(v___y_2705_, v___x_2707_);
if (v___x_2708_ == 0)
{
v___y_2652_ = v___y_2704_;
v_fst_2653_ = v_val_2706_;
v_snd_2654_ = v_a_2645_;
goto v___jp_2651_;
}
else
{
lean_object* v___x_2709_; size_t v___x_2710_; size_t v___x_2711_; lean_object* v___x_2712_; 
v___x_2709_ = lean_box(0);
v___x_2710_ = ((size_t)0ULL);
v___x_2711_ = lean_usize_of_nat(v___x_2707_);
v___x_2712_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_2703_, v___x_2710_, v___x_2711_, v___x_2709_, v___y_2643_);
if (lean_obj_tag(v___x_2712_) == 0)
{
lean_dec_ref_known(v___x_2712_, 1);
v___y_2652_ = v___y_2704_;
v_fst_2653_ = v_val_2706_;
v_snd_2654_ = v_a_2645_;
goto v___jp_2651_;
}
else
{
lean_object* v_a_2713_; lean_object* v___x_2715_; uint8_t v_isShared_2716_; uint8_t v_isSharedCheck_2720_; 
lean_dec_ref(v_val_2706_);
lean_dec_ref(v___y_2704_);
lean_dec(v_a_2645_);
lean_dec_ref(v_dep_2644_);
lean_dec_ref(v___y_2643_);
v_a_2713_ = lean_ctor_get(v___x_2712_, 0);
v_isSharedCheck_2720_ = !lean_is_exclusive(v___x_2712_);
if (v_isSharedCheck_2720_ == 0)
{
v___x_2715_ = v___x_2712_;
v_isShared_2716_ = v_isSharedCheck_2720_;
goto v_resetjp_2714_;
}
else
{
lean_inc(v_a_2713_);
lean_dec(v___x_2712_);
v___x_2715_ = lean_box(0);
v_isShared_2716_ = v_isSharedCheck_2720_;
goto v_resetjp_2714_;
}
v_resetjp_2714_:
{
lean_object* v___x_2718_; 
if (v_isShared_2716_ == 0)
{
v___x_2718_ = v___x_2715_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2719_; 
v_reuseFailAlloc_2719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2719_, 0, v_a_2713_);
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
v___jp_2721_:
{
lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; 
v___x_2723_ = lean_unsigned_to_nat(0u);
v___x_2724_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___y_2722_);
v___x_2725_ = l_Lake_Manifest_load(v___y_2722_);
if (lean_obj_tag(v___x_2725_) == 0)
{
lean_object* v_a_2726_; lean_object* v___x_2728_; uint8_t v_isShared_2729_; uint8_t v_isSharedCheck_2733_; 
v_a_2726_ = lean_ctor_get(v___x_2725_, 0);
v_isSharedCheck_2733_ = !lean_is_exclusive(v___x_2725_);
if (v_isSharedCheck_2733_ == 0)
{
v___x_2728_ = v___x_2725_;
v_isShared_2729_ = v_isSharedCheck_2733_;
goto v_resetjp_2727_;
}
else
{
lean_inc(v_a_2726_);
lean_dec(v___x_2725_);
v___x_2728_ = lean_box(0);
v_isShared_2729_ = v_isSharedCheck_2733_;
goto v_resetjp_2727_;
}
v_resetjp_2727_:
{
lean_object* v___x_2731_; 
if (v_isShared_2729_ == 0)
{
lean_ctor_set_tag(v___x_2728_, 1);
v___x_2731_ = v___x_2728_;
goto v_reusejp_2730_;
}
else
{
lean_object* v_reuseFailAlloc_2732_; 
v_reuseFailAlloc_2732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2732_, 0, v_a_2726_);
v___x_2731_ = v_reuseFailAlloc_2732_;
goto v_reusejp_2730_;
}
v_reusejp_2730_:
{
v___y_2703_ = v___x_2724_;
v___y_2704_ = v___y_2722_;
v___y_2705_ = v___x_2723_;
v_val_2706_ = v___x_2731_;
goto v___jp_2702_;
}
}
}
else
{
lean_object* v_a_2734_; lean_object* v___x_2736_; uint8_t v_isShared_2737_; uint8_t v_isSharedCheck_2741_; 
v_a_2734_ = lean_ctor_get(v___x_2725_, 0);
v_isSharedCheck_2741_ = !lean_is_exclusive(v___x_2725_);
if (v_isSharedCheck_2741_ == 0)
{
v___x_2736_ = v___x_2725_;
v_isShared_2737_ = v_isSharedCheck_2741_;
goto v_resetjp_2735_;
}
else
{
lean_inc(v_a_2734_);
lean_dec(v___x_2725_);
v___x_2736_ = lean_box(0);
v_isShared_2737_ = v_isSharedCheck_2741_;
goto v_resetjp_2735_;
}
v_resetjp_2735_:
{
lean_object* v___x_2739_; 
if (v_isShared_2737_ == 0)
{
lean_ctor_set_tag(v___x_2736_, 0);
v___x_2739_ = v___x_2736_;
goto v_reusejp_2738_;
}
else
{
lean_object* v_reuseFailAlloc_2740_; 
v_reuseFailAlloc_2740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2740_, 0, v_a_2734_);
v___x_2739_ = v_reuseFailAlloc_2740_;
goto v_reusejp_2738_;
}
v_reusejp_2738_:
{
v___y_2703_ = v___x_2724_;
v___y_2704_ = v___y_2722_;
v___y_2705_ = v___x_2723_;
v_val_2706_ = v___x_2739_;
goto v___jp_2702_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1___boxed(lean_object* v___y_2746_, lean_object* v_dep_2747_, lean_object* v_a_2748_, lean_object* v_a_2749_){
_start:
{
lean_object* v_res_2750_; 
v_res_2750_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(v___y_2746_, v_dep_2747_, v_a_2748_);
return v_res_2750_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(lean_object* v___y_2751_, lean_object* v___y_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_){
_start:
{
lean_object* v___x_2757_; 
v___x_2757_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(v___y_2755_, v___y_2753_, v___y_2751_, v___y_2752_, v___y_2754_);
if (lean_obj_tag(v___x_2757_) == 0)
{
lean_object* v_a_2758_; lean_object* v_fst_2759_; lean_object* v_snd_2760_; lean_object* v___x_2761_; 
v_a_2758_ = lean_ctor_get(v___x_2757_, 0);
lean_inc(v_a_2758_);
lean_dec_ref_known(v___x_2757_, 1);
v_fst_2759_ = lean_ctor_get(v_a_2758_, 0);
lean_inc_n(v_fst_2759_, 2);
v_snd_2760_ = lean_ctor_get(v_a_2758_, 1);
lean_inc(v_snd_2760_);
lean_dec(v_a_2758_);
v___x_2761_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(v___y_2755_, v_fst_2759_, v_snd_2760_);
if (lean_obj_tag(v___x_2761_) == 0)
{
lean_object* v_a_2762_; lean_object* v___x_2764_; uint8_t v_isShared_2765_; uint8_t v_isSharedCheck_2778_; 
v_a_2762_ = lean_ctor_get(v___x_2761_, 0);
v_isSharedCheck_2778_ = !lean_is_exclusive(v___x_2761_);
if (v_isSharedCheck_2778_ == 0)
{
v___x_2764_ = v___x_2761_;
v_isShared_2765_ = v_isSharedCheck_2778_;
goto v_resetjp_2763_;
}
else
{
lean_inc(v_a_2762_);
lean_dec(v___x_2761_);
v___x_2764_ = lean_box(0);
v_isShared_2765_ = v_isSharedCheck_2778_;
goto v_resetjp_2763_;
}
v_resetjp_2763_:
{
lean_object* v_snd_2766_; lean_object* v___x_2768_; uint8_t v_isShared_2769_; uint8_t v_isSharedCheck_2776_; 
v_snd_2766_ = lean_ctor_get(v_a_2762_, 1);
v_isSharedCheck_2776_ = !lean_is_exclusive(v_a_2762_);
if (v_isSharedCheck_2776_ == 0)
{
lean_object* v_unused_2777_; 
v_unused_2777_ = lean_ctor_get(v_a_2762_, 0);
lean_dec(v_unused_2777_);
v___x_2768_ = v_a_2762_;
v_isShared_2769_ = v_isSharedCheck_2776_;
goto v_resetjp_2767_;
}
else
{
lean_inc(v_snd_2766_);
lean_dec(v_a_2762_);
v___x_2768_ = lean_box(0);
v_isShared_2769_ = v_isSharedCheck_2776_;
goto v_resetjp_2767_;
}
v_resetjp_2767_:
{
lean_object* v___x_2771_; 
if (v_isShared_2769_ == 0)
{
lean_ctor_set(v___x_2768_, 0, v_fst_2759_);
v___x_2771_ = v___x_2768_;
goto v_reusejp_2770_;
}
else
{
lean_object* v_reuseFailAlloc_2775_; 
v_reuseFailAlloc_2775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2775_, 0, v_fst_2759_);
lean_ctor_set(v_reuseFailAlloc_2775_, 1, v_snd_2766_);
v___x_2771_ = v_reuseFailAlloc_2775_;
goto v_reusejp_2770_;
}
v_reusejp_2770_:
{
lean_object* v___x_2773_; 
if (v_isShared_2765_ == 0)
{
lean_ctor_set(v___x_2764_, 0, v___x_2771_);
v___x_2773_ = v___x_2764_;
goto v_reusejp_2772_;
}
else
{
lean_object* v_reuseFailAlloc_2774_; 
v_reuseFailAlloc_2774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2774_, 0, v___x_2771_);
v___x_2773_ = v_reuseFailAlloc_2774_;
goto v_reusejp_2772_;
}
v_reusejp_2772_:
{
return v___x_2773_;
}
}
}
}
}
else
{
lean_object* v_a_2779_; lean_object* v___x_2781_; uint8_t v_isShared_2782_; uint8_t v_isSharedCheck_2786_; 
lean_dec(v_fst_2759_);
v_a_2779_ = lean_ctor_get(v___x_2761_, 0);
v_isSharedCheck_2786_ = !lean_is_exclusive(v___x_2761_);
if (v_isSharedCheck_2786_ == 0)
{
v___x_2781_ = v___x_2761_;
v_isShared_2782_ = v_isSharedCheck_2786_;
goto v_resetjp_2780_;
}
else
{
lean_inc(v_a_2779_);
lean_dec(v___x_2761_);
v___x_2781_ = lean_box(0);
v_isShared_2782_ = v_isSharedCheck_2786_;
goto v_resetjp_2780_;
}
v_resetjp_2780_:
{
lean_object* v___x_2784_; 
if (v_isShared_2782_ == 0)
{
v___x_2784_ = v___x_2781_;
goto v_reusejp_2783_;
}
else
{
lean_object* v_reuseFailAlloc_2785_; 
v_reuseFailAlloc_2785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2785_, 0, v_a_2779_);
v___x_2784_ = v_reuseFailAlloc_2785_;
goto v_reusejp_2783_;
}
v_reusejp_2783_:
{
return v___x_2784_;
}
}
}
}
else
{
lean_dec_ref(v___y_2755_);
return v___x_2757_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0___boxed(lean_object* v___y_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_){
_start:
{
lean_object* v_res_2793_; 
v_res_2793_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(v___y_2787_, v___y_2788_, v___y_2789_, v___y_2790_, v___y_2791_);
return v_res_2793_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(lean_object* v_a_2794_, lean_object* v_ws_2795_, lean_object* v_toUpdate_2796_, lean_object* v_a_2797_){
_start:
{
lean_object* v___y_2800_; lean_object* v___y_2805_; lean_object* v_fst_2806_; lean_object* v_snd_2807_; lean_object* v_packages_2833_; lean_object* v___x_2834_; lean_object* v___y_2836_; lean_object* v___y_2837_; lean_object* v___y_2838_; lean_object* v_val_2839_; lean_object* v___y_2855_; lean_object* v___y_2856_; lean_object* v___y_2857_; lean_object* v_a_2858_; lean_object* v___x_2860_; lean_object* v_baseName_2861_; lean_object* v_dir_2862_; lean_object* v_config_2863_; lean_object* v_relManifestFile_2864_; lean_object* v_depConfigs_2865_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; uint8_t v_fst_2870_; lean_object* v_snd_2871_; lean_object* v_packagesDir_x3f_2902_; lean_object* v___y_2903_; lean_object* v___y_2904_; uint8_t v___x_2925_; lean_object* v_rootName_2926_; lean_object* v_fst_2928_; lean_object* v_snd_2929_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v_val_2996_; lean_object* v___x_3010_; 
v_packages_2833_ = lean_ctor_get(v_ws_2795_, 4);
v___x_2834_ = lean_unsigned_to_nat(0u);
v___x_2860_ = lean_array_fget_borrowed(v_packages_2833_, v___x_2834_);
v_baseName_2861_ = lean_ctor_get(v___x_2860_, 1);
v_dir_2862_ = lean_ctor_get(v___x_2860_, 4);
v_config_2863_ = lean_ctor_get(v___x_2860_, 6);
v_relManifestFile_2864_ = lean_ctor_get(v___x_2860_, 9);
v_depConfigs_2865_ = lean_ctor_get(v___x_2860_, 12);
v___x_2925_ = 0;
lean_inc(v_baseName_2861_);
v_rootName_2926_ = l_Lean_Name_toString(v_baseName_2861_, v___x_2925_);
lean_inc_ref(v_relManifestFile_2864_);
lean_inc_ref(v_dir_2862_);
v___x_2993_ = l_Lake_joinRelative(v_dir_2862_, v_relManifestFile_2864_);
v___x_2994_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_3010_ = l_Lake_Manifest_load(v___x_2993_);
if (lean_obj_tag(v___x_3010_) == 0)
{
lean_object* v_a_3011_; lean_object* v___x_3013_; uint8_t v_isShared_3014_; uint8_t v_isSharedCheck_3018_; 
v_a_3011_ = lean_ctor_get(v___x_3010_, 0);
v_isSharedCheck_3018_ = !lean_is_exclusive(v___x_3010_);
if (v_isSharedCheck_3018_ == 0)
{
v___x_3013_ = v___x_3010_;
v_isShared_3014_ = v_isSharedCheck_3018_;
goto v_resetjp_3012_;
}
else
{
lean_inc(v_a_3011_);
lean_dec(v___x_3010_);
v___x_3013_ = lean_box(0);
v_isShared_3014_ = v_isSharedCheck_3018_;
goto v_resetjp_3012_;
}
v_resetjp_3012_:
{
lean_object* v___x_3016_; 
if (v_isShared_3014_ == 0)
{
lean_ctor_set_tag(v___x_3013_, 1);
v___x_3016_ = v___x_3013_;
goto v_reusejp_3015_;
}
else
{
lean_object* v_reuseFailAlloc_3017_; 
v_reuseFailAlloc_3017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3017_, 0, v_a_3011_);
v___x_3016_ = v_reuseFailAlloc_3017_;
goto v_reusejp_3015_;
}
v_reusejp_3015_:
{
v_val_2996_ = v___x_3016_;
goto v___jp_2995_;
}
}
}
else
{
lean_object* v_a_3019_; lean_object* v___x_3021_; uint8_t v_isShared_3022_; uint8_t v_isSharedCheck_3026_; 
v_a_3019_ = lean_ctor_get(v___x_3010_, 0);
v_isSharedCheck_3026_ = !lean_is_exclusive(v___x_3010_);
if (v_isSharedCheck_3026_ == 0)
{
v___x_3021_ = v___x_3010_;
v_isShared_3022_ = v_isSharedCheck_3026_;
goto v_resetjp_3020_;
}
else
{
lean_inc(v_a_3019_);
lean_dec(v___x_3010_);
v___x_3021_ = lean_box(0);
v_isShared_3022_ = v_isSharedCheck_3026_;
goto v_resetjp_3020_;
}
v_resetjp_3020_:
{
lean_object* v___x_3024_; 
if (v_isShared_3022_ == 0)
{
lean_ctor_set_tag(v___x_3021_, 0);
v___x_3024_ = v___x_3021_;
goto v_reusejp_3023_;
}
else
{
lean_object* v_reuseFailAlloc_3025_; 
v_reuseFailAlloc_3025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3025_, 0, v_a_3019_);
v___x_3024_ = v_reuseFailAlloc_3025_;
goto v_reusejp_3023_;
}
v_reusejp_3023_:
{
v_val_2996_ = v___x_3024_;
goto v___jp_2995_;
}
}
}
v___jp_2799_:
{
lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; 
v___x_2801_ = lean_box(0);
v___x_2802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2802_, 0, v___x_2801_);
lean_ctor_set(v___x_2802_, 1, v___y_2800_);
v___x_2803_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2803_, 0, v___x_2802_);
return v___x_2803_;
}
v___jp_2804_:
{
if (lean_obj_tag(v_fst_2806_) == 0)
{
lean_object* v_a_2808_; lean_object* v___x_2810_; uint8_t v_isShared_2811_; uint8_t v_isSharedCheck_2822_; 
lean_dec(v_snd_2807_);
v_a_2808_ = lean_ctor_get(v_fst_2806_, 0);
v_isSharedCheck_2822_ = !lean_is_exclusive(v_fst_2806_);
if (v_isSharedCheck_2822_ == 0)
{
v___x_2810_ = v_fst_2806_;
v_isShared_2811_ = v_isSharedCheck_2822_;
goto v_resetjp_2809_;
}
else
{
lean_inc(v_a_2808_);
lean_dec(v_fst_2806_);
v___x_2810_ = lean_box(0);
v_isShared_2811_ = v_isSharedCheck_2822_;
goto v_resetjp_2809_;
}
v_resetjp_2809_:
{
lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; uint8_t v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2820_; 
v___x_2812_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__0));
v___x_2813_ = lean_io_error_to_string(v_a_2808_);
v___x_2814_ = lean_string_append(v___x_2812_, v___x_2813_);
lean_dec_ref(v___x_2813_);
v___x_2815_ = 3;
v___x_2816_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2816_, 0, v___x_2814_);
lean_ctor_set_uint8(v___x_2816_, sizeof(void*)*1, v___x_2815_);
lean_inc_ref(v___y_2805_);
v___x_2817_ = lean_apply_2(v___y_2805_, v___x_2816_, lean_box(0));
v___x_2818_ = lean_box(0);
if (v_isShared_2811_ == 0)
{
lean_ctor_set_tag(v___x_2810_, 1);
lean_ctor_set(v___x_2810_, 0, v___x_2818_);
v___x_2820_ = v___x_2810_;
goto v_reusejp_2819_;
}
else
{
lean_object* v_reuseFailAlloc_2821_; 
v_reuseFailAlloc_2821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2821_, 0, v___x_2818_);
v___x_2820_ = v_reuseFailAlloc_2821_;
goto v_reusejp_2819_;
}
v_reusejp_2819_:
{
return v___x_2820_;
}
}
}
else
{
lean_object* v___x_2824_; uint8_t v_isShared_2825_; uint8_t v_isSharedCheck_2831_; 
v_isSharedCheck_2831_ = !lean_is_exclusive(v_fst_2806_);
if (v_isSharedCheck_2831_ == 0)
{
lean_object* v_unused_2832_; 
v_unused_2832_ = lean_ctor_get(v_fst_2806_, 0);
lean_dec(v_unused_2832_);
v___x_2824_ = v_fst_2806_;
v_isShared_2825_ = v_isSharedCheck_2831_;
goto v_resetjp_2823_;
}
else
{
lean_dec(v_fst_2806_);
v___x_2824_ = lean_box(0);
v_isShared_2825_ = v_isSharedCheck_2831_;
goto v_resetjp_2823_;
}
v_resetjp_2823_:
{
lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2829_; 
v___x_2826_ = lean_box(0);
v___x_2827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2827_, 0, v___x_2826_);
lean_ctor_set(v___x_2827_, 1, v_snd_2807_);
if (v_isShared_2825_ == 0)
{
lean_ctor_set_tag(v___x_2824_, 0);
lean_ctor_set(v___x_2824_, 0, v___x_2827_);
v___x_2829_ = v___x_2824_;
goto v_reusejp_2828_;
}
else
{
lean_object* v_reuseFailAlloc_2830_; 
v_reuseFailAlloc_2830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2830_, 0, v___x_2827_);
v___x_2829_ = v_reuseFailAlloc_2830_;
goto v_reusejp_2828_;
}
v_reusejp_2828_:
{
return v___x_2829_;
}
}
}
}
v___jp_2835_:
{
lean_object* v___x_2840_; uint8_t v___x_2841_; 
v___x_2840_ = lean_array_get_size(v___y_2836_);
v___x_2841_ = lean_nat_dec_lt(v___x_2834_, v___x_2840_);
if (v___x_2841_ == 0)
{
v___y_2805_ = v___y_2837_;
v_fst_2806_ = v_val_2839_;
v_snd_2807_ = v___y_2838_;
goto v___jp_2804_;
}
else
{
lean_object* v___x_2842_; size_t v___x_2843_; size_t v___x_2844_; lean_object* v___x_2845_; 
v___x_2842_ = lean_box(0);
v___x_2843_ = ((size_t)0ULL);
v___x_2844_ = lean_usize_of_nat(v___x_2840_);
v___x_2845_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_2836_, v___x_2843_, v___x_2844_, v___x_2842_, v___y_2837_);
if (lean_obj_tag(v___x_2845_) == 0)
{
lean_dec_ref_known(v___x_2845_, 1);
v___y_2805_ = v___y_2837_;
v_fst_2806_ = v_val_2839_;
v_snd_2807_ = v___y_2838_;
goto v___jp_2804_;
}
else
{
lean_object* v_a_2846_; lean_object* v___x_2848_; uint8_t v_isShared_2849_; uint8_t v_isSharedCheck_2853_; 
lean_dec_ref(v_val_2839_);
lean_dec(v___y_2838_);
v_a_2846_ = lean_ctor_get(v___x_2845_, 0);
v_isSharedCheck_2853_ = !lean_is_exclusive(v___x_2845_);
if (v_isSharedCheck_2853_ == 0)
{
v___x_2848_ = v___x_2845_;
v_isShared_2849_ = v_isSharedCheck_2853_;
goto v_resetjp_2847_;
}
else
{
lean_inc(v_a_2846_);
lean_dec(v___x_2845_);
v___x_2848_ = lean_box(0);
v_isShared_2849_ = v_isSharedCheck_2853_;
goto v_resetjp_2847_;
}
v_resetjp_2847_:
{
lean_object* v___x_2851_; 
if (v_isShared_2849_ == 0)
{
v___x_2851_ = v___x_2848_;
goto v_reusejp_2850_;
}
else
{
lean_object* v_reuseFailAlloc_2852_; 
v_reuseFailAlloc_2852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2852_, 0, v_a_2846_);
v___x_2851_ = v_reuseFailAlloc_2852_;
goto v_reusejp_2850_;
}
v_reusejp_2850_:
{
return v___x_2851_;
}
}
}
}
}
v___jp_2854_:
{
lean_object* v___x_2859_; 
v___x_2859_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2859_, 0, v_a_2858_);
v___y_2836_ = v___y_2855_;
v___y_2837_ = v___y_2856_;
v___y_2838_ = v___y_2857_;
v_val_2839_ = v___x_2859_;
goto v___jp_2835_;
}
v___jp_2866_:
{
lean_object* v_toWorkspaceConfig_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; uint8_t v___x_2876_; 
v_toWorkspaceConfig_2872_ = lean_ctor_get(v_config_2863_, 0);
v___x_2873_ = l_System_FilePath_normalize(v___y_2868_);
lean_inc_ref(v_toWorkspaceConfig_2872_);
v___x_2874_ = l_System_FilePath_normalize(v_toWorkspaceConfig_2872_);
lean_inc_ref(v___x_2874_);
v___x_2875_ = l_System_FilePath_normalize(v___x_2874_);
v___x_2876_ = lean_string_dec_eq(v___x_2873_, v___x_2875_);
lean_dec_ref(v___x_2875_);
lean_dec_ref(v___x_2873_);
if (v___x_2876_ == 0)
{
if (v_fst_2870_ == 0)
{
lean_dec_ref(v___x_2874_);
lean_dec_ref(v___y_2869_);
v___y_2800_ = v_snd_2871_;
goto v___jp_2799_;
}
else
{
lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; uint8_t v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; 
v___x_2877_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__1));
v___x_2878_ = lean_string_append(v___x_2877_, v___y_2869_);
v___x_2879_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__2));
v___x_2880_ = lean_string_append(v___x_2878_, v___x_2879_);
lean_inc_ref(v_dir_2862_);
v___x_2881_ = l_Lake_joinRelative(v_dir_2862_, v___x_2874_);
v___x_2882_ = lean_string_append(v___x_2880_, v___x_2881_);
v___x_2883_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_2884_ = lean_string_append(v___x_2882_, v___x_2883_);
v___x_2885_ = 1;
v___x_2886_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2886_, 0, v___x_2884_);
lean_ctor_set_uint8(v___x_2886_, sizeof(void*)*1, v___x_2885_);
lean_inc_ref(v___y_2867_);
v___x_2887_ = lean_apply_2(v___y_2867_, v___x_2886_, lean_box(0));
v___x_2888_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___x_2881_);
v___x_2889_ = l_Lake_createParentDirs(v___x_2881_);
if (lean_obj_tag(v___x_2889_) == 0)
{
lean_object* v___x_2890_; 
lean_dec_ref_known(v___x_2889_, 1);
v___x_2890_ = lean_io_rename(v___y_2869_, v___x_2881_);
lean_dec_ref(v___x_2881_);
lean_dec_ref(v___y_2869_);
if (lean_obj_tag(v___x_2890_) == 0)
{
lean_object* v_a_2891_; lean_object* v___x_2893_; uint8_t v_isShared_2894_; uint8_t v_isSharedCheck_2898_; 
v_a_2891_ = lean_ctor_get(v___x_2890_, 0);
v_isSharedCheck_2898_ = !lean_is_exclusive(v___x_2890_);
if (v_isSharedCheck_2898_ == 0)
{
v___x_2893_ = v___x_2890_;
v_isShared_2894_ = v_isSharedCheck_2898_;
goto v_resetjp_2892_;
}
else
{
lean_inc(v_a_2891_);
lean_dec(v___x_2890_);
v___x_2893_ = lean_box(0);
v_isShared_2894_ = v_isSharedCheck_2898_;
goto v_resetjp_2892_;
}
v_resetjp_2892_:
{
lean_object* v___x_2896_; 
if (v_isShared_2894_ == 0)
{
lean_ctor_set_tag(v___x_2893_, 1);
v___x_2896_ = v___x_2893_;
goto v_reusejp_2895_;
}
else
{
lean_object* v_reuseFailAlloc_2897_; 
v_reuseFailAlloc_2897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2897_, 0, v_a_2891_);
v___x_2896_ = v_reuseFailAlloc_2897_;
goto v_reusejp_2895_;
}
v_reusejp_2895_:
{
v___y_2836_ = v___x_2888_;
v___y_2837_ = v___y_2867_;
v___y_2838_ = v_snd_2871_;
v_val_2839_ = v___x_2896_;
goto v___jp_2835_;
}
}
}
else
{
lean_object* v_a_2899_; 
v_a_2899_ = lean_ctor_get(v___x_2890_, 0);
lean_inc(v_a_2899_);
lean_dec_ref_known(v___x_2890_, 1);
v___y_2855_ = v___x_2888_;
v___y_2856_ = v___y_2867_;
v___y_2857_ = v_snd_2871_;
v_a_2858_ = v_a_2899_;
goto v___jp_2854_;
}
}
else
{
lean_object* v_a_2900_; 
lean_dec_ref(v___x_2881_);
lean_dec_ref(v___y_2869_);
v_a_2900_ = lean_ctor_get(v___x_2889_, 0);
lean_inc(v_a_2900_);
lean_dec_ref_known(v___x_2889_, 1);
v___y_2855_ = v___x_2888_;
v___y_2856_ = v___y_2867_;
v___y_2857_ = v_snd_2871_;
v_a_2858_ = v_a_2900_;
goto v___jp_2854_;
}
}
}
else
{
lean_dec_ref(v___x_2874_);
lean_dec_ref(v___y_2869_);
v___y_2800_ = v_snd_2871_;
goto v___jp_2799_;
}
}
v___jp_2901_:
{
if (lean_obj_tag(v_packagesDir_x3f_2902_) == 0)
{
lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; 
v___x_2905_ = lean_box(0);
v___x_2906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2906_, 0, v___x_2905_);
lean_ctor_set(v___x_2906_, 1, v___y_2903_);
v___x_2907_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2907_, 0, v___x_2906_);
return v___x_2907_;
}
else
{
lean_object* v_val_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; uint8_t v___x_2911_; uint8_t v___x_2912_; 
v_val_2908_ = lean_ctor_get(v_packagesDir_x3f_2902_, 0);
lean_inc_n(v_val_2908_, 2);
lean_dec_ref_known(v_packagesDir_x3f_2902_, 1);
lean_inc_ref(v_dir_2862_);
v___x_2909_ = l_Lake_joinRelative(v_dir_2862_, v_val_2908_);
v___x_2910_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_2911_ = l_System_FilePath_pathExists(v___x_2909_);
v___x_2912_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_2912_ == 0)
{
v___y_2867_ = v___y_2904_;
v___y_2868_ = v_val_2908_;
v___y_2869_ = v___x_2909_;
v_fst_2870_ = v___x_2911_;
v_snd_2871_ = v___y_2903_;
goto v___jp_2866_;
}
else
{
lean_object* v___x_2913_; size_t v___x_2914_; size_t v___x_2915_; lean_object* v___x_2916_; 
v___x_2913_ = lean_box(0);
v___x_2914_ = ((size_t)0ULL);
v___x_2915_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_2916_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_2910_, v___x_2914_, v___x_2915_, v___x_2913_, v___y_2904_);
if (lean_obj_tag(v___x_2916_) == 0)
{
lean_dec_ref_known(v___x_2916_, 1);
v___y_2867_ = v___y_2904_;
v___y_2868_ = v_val_2908_;
v___y_2869_ = v___x_2909_;
v_fst_2870_ = v___x_2911_;
v_snd_2871_ = v___y_2903_;
goto v___jp_2866_;
}
else
{
lean_object* v_a_2917_; lean_object* v___x_2919_; uint8_t v_isShared_2920_; uint8_t v_isSharedCheck_2924_; 
lean_dec_ref(v___x_2909_);
lean_dec(v_val_2908_);
lean_dec(v___y_2903_);
v_a_2917_ = lean_ctor_get(v___x_2916_, 0);
v_isSharedCheck_2924_ = !lean_is_exclusive(v___x_2916_);
if (v_isSharedCheck_2924_ == 0)
{
v___x_2919_ = v___x_2916_;
v_isShared_2920_ = v_isSharedCheck_2924_;
goto v_resetjp_2918_;
}
else
{
lean_inc(v_a_2917_);
lean_dec(v___x_2916_);
v___x_2919_ = lean_box(0);
v_isShared_2920_ = v_isSharedCheck_2924_;
goto v_resetjp_2918_;
}
v_resetjp_2918_:
{
lean_object* v___x_2922_; 
if (v_isShared_2920_ == 0)
{
v___x_2922_ = v___x_2919_;
goto v_reusejp_2921_;
}
else
{
lean_object* v_reuseFailAlloc_2923_; 
v_reuseFailAlloc_2923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2923_, 0, v_a_2917_);
v___x_2922_ = v_reuseFailAlloc_2923_;
goto v_reusejp_2921_;
}
v_reusejp_2921_:
{
return v___x_2922_;
}
}
}
}
}
}
v___jp_2927_:
{
if (lean_obj_tag(v_fst_2928_) == 0)
{
lean_object* v_a_2930_; lean_object* v___x_2932_; uint8_t v_isShared_2933_; uint8_t v_isSharedCheck_2977_; 
v_a_2930_ = lean_ctor_get(v_fst_2928_, 0);
v_isSharedCheck_2977_ = !lean_is_exclusive(v_fst_2928_);
if (v_isSharedCheck_2977_ == 0)
{
v___x_2932_ = v_fst_2928_;
v_isShared_2933_ = v_isSharedCheck_2977_;
goto v_resetjp_2931_;
}
else
{
lean_inc(v_a_2930_);
lean_dec(v_fst_2928_);
v___x_2932_ = lean_box(0);
v_isShared_2933_ = v_isSharedCheck_2977_;
goto v_resetjp_2931_;
}
v_resetjp_2931_:
{
if (lean_obj_tag(v_a_2930_) == 11)
{
lean_object* v___x_2934_; lean_object* v___x_2935_; 
lean_dec_ref_known(v_a_2930_, 2);
lean_del_object(v___x_2932_);
v___x_2934_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_2935_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_2796_, v_depConfigs_2865_, v___x_2834_, v___x_2934_, v_snd_2929_, v_a_2794_);
if (lean_obj_tag(v___x_2935_) == 0)
{
lean_object* v_a_2936_; lean_object* v___x_2938_; uint8_t v_isShared_2939_; uint8_t v_isSharedCheck_2957_; 
v_a_2936_ = lean_ctor_get(v___x_2935_, 0);
v_isSharedCheck_2957_ = !lean_is_exclusive(v___x_2935_);
if (v_isSharedCheck_2957_ == 0)
{
v___x_2938_ = v___x_2935_;
v_isShared_2939_ = v_isSharedCheck_2957_;
goto v_resetjp_2937_;
}
else
{
lean_inc(v_a_2936_);
lean_dec(v___x_2935_);
v___x_2938_ = lean_box(0);
v_isShared_2939_ = v_isSharedCheck_2957_;
goto v_resetjp_2937_;
}
v_resetjp_2937_:
{
lean_object* v_snd_2940_; lean_object* v___x_2942_; uint8_t v_isShared_2943_; uint8_t v_isSharedCheck_2955_; 
v_snd_2940_ = lean_ctor_get(v_a_2936_, 1);
v_isSharedCheck_2955_ = !lean_is_exclusive(v_a_2936_);
if (v_isSharedCheck_2955_ == 0)
{
lean_object* v_unused_2956_; 
v_unused_2956_ = lean_ctor_get(v_a_2936_, 0);
lean_dec(v_unused_2956_);
v___x_2942_ = v_a_2936_;
v_isShared_2943_ = v_isSharedCheck_2955_;
goto v_resetjp_2941_;
}
else
{
lean_inc(v_snd_2940_);
lean_dec(v_a_2936_);
v___x_2942_ = lean_box(0);
v_isShared_2943_ = v_isSharedCheck_2955_;
goto v_resetjp_2941_;
}
v_resetjp_2941_:
{
lean_object* v___x_2944_; lean_object* v___x_2945_; uint8_t v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2950_; 
v___x_2944_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__8));
v___x_2945_ = lean_string_append(v_rootName_2926_, v___x_2944_);
v___x_2946_ = 1;
v___x_2947_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2947_, 0, v___x_2945_);
lean_ctor_set_uint8(v___x_2947_, sizeof(void*)*1, v___x_2946_);
lean_inc_ref(v_a_2794_);
v___x_2948_ = lean_apply_2(v_a_2794_, v___x_2947_, lean_box(0));
if (v_isShared_2943_ == 0)
{
lean_ctor_set(v___x_2942_, 0, v___x_2948_);
v___x_2950_ = v___x_2942_;
goto v_reusejp_2949_;
}
else
{
lean_object* v_reuseFailAlloc_2954_; 
v_reuseFailAlloc_2954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2954_, 0, v___x_2948_);
lean_ctor_set(v_reuseFailAlloc_2954_, 1, v_snd_2940_);
v___x_2950_ = v_reuseFailAlloc_2954_;
goto v_reusejp_2949_;
}
v_reusejp_2949_:
{
lean_object* v___x_2952_; 
if (v_isShared_2939_ == 0)
{
lean_ctor_set(v___x_2938_, 0, v___x_2950_);
v___x_2952_ = v___x_2938_;
goto v_reusejp_2951_;
}
else
{
lean_object* v_reuseFailAlloc_2953_; 
v_reuseFailAlloc_2953_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2953_, 0, v___x_2950_);
v___x_2952_ = v_reuseFailAlloc_2953_;
goto v_reusejp_2951_;
}
v_reusejp_2951_:
{
return v___x_2952_;
}
}
}
}
}
else
{
lean_dec_ref(v_rootName_2926_);
return v___x_2935_;
}
}
else
{
if (lean_obj_tag(v_toUpdate_2796_) == 0)
{
lean_object* v___x_2958_; uint8_t v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2964_; 
lean_dec_ref_known(v_toUpdate_2796_, 5);
lean_dec(v_snd_2929_);
lean_dec_ref(v_rootName_2926_);
v___x_2958_ = lean_io_error_to_string(v_a_2930_);
v___x_2959_ = 3;
v___x_2960_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2960_, 0, v___x_2958_);
lean_ctor_set_uint8(v___x_2960_, sizeof(void*)*1, v___x_2959_);
lean_inc_ref(v_a_2794_);
v___x_2961_ = lean_apply_2(v_a_2794_, v___x_2960_, lean_box(0));
v___x_2962_ = lean_box(0);
if (v_isShared_2933_ == 0)
{
lean_ctor_set_tag(v___x_2932_, 1);
lean_ctor_set(v___x_2932_, 0, v___x_2962_);
v___x_2964_ = v___x_2932_;
goto v_reusejp_2963_;
}
else
{
lean_object* v_reuseFailAlloc_2965_; 
v_reuseFailAlloc_2965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2965_, 0, v___x_2962_);
v___x_2964_ = v_reuseFailAlloc_2965_;
goto v_reusejp_2963_;
}
v_reusejp_2963_:
{
return v___x_2964_;
}
}
else
{
lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; uint8_t v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2975_; 
v___x_2966_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__9));
v___x_2967_ = lean_string_append(v_rootName_2926_, v___x_2966_);
v___x_2968_ = lean_io_error_to_string(v_a_2930_);
v___x_2969_ = lean_string_append(v___x_2967_, v___x_2968_);
lean_dec_ref(v___x_2968_);
v___x_2970_ = 2;
v___x_2971_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2971_, 0, v___x_2969_);
lean_ctor_set_uint8(v___x_2971_, sizeof(void*)*1, v___x_2970_);
lean_inc_ref(v_a_2794_);
v___x_2972_ = lean_apply_2(v_a_2794_, v___x_2971_, lean_box(0));
v___x_2973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2973_, 0, v___x_2972_);
lean_ctor_set(v___x_2973_, 1, v_snd_2929_);
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 0, v___x_2973_);
v___x_2975_ = v___x_2932_;
goto v_reusejp_2974_;
}
else
{
lean_object* v_reuseFailAlloc_2976_; 
v_reuseFailAlloc_2976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2976_, 0, v___x_2973_);
v___x_2975_ = v_reuseFailAlloc_2976_;
goto v_reusejp_2974_;
}
v_reusejp_2974_:
{
return v___x_2975_;
}
}
}
}
}
else
{
lean_object* v_a_2978_; lean_object* v_packagesDir_x3f_2979_; lean_object* v_packages_2980_; lean_object* v___x_2981_; 
lean_dec_ref(v_rootName_2926_);
v_a_2978_ = lean_ctor_get(v_fst_2928_, 0);
lean_inc(v_a_2978_);
lean_dec_ref_known(v_fst_2928_, 1);
v_packagesDir_x3f_2979_ = lean_ctor_get(v_a_2978_, 2);
lean_inc(v_packagesDir_x3f_2979_);
v_packages_2980_ = lean_ctor_get(v_a_2978_, 3);
lean_inc_ref(v_packages_2980_);
lean_dec(v_a_2978_);
lean_inc(v_toUpdate_2796_);
v___x_2981_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_2796_, v_depConfigs_2865_, v___x_2834_, v_packages_2980_, v_snd_2929_, v_a_2794_);
if (lean_obj_tag(v___x_2981_) == 0)
{
lean_object* v_a_2982_; 
v_a_2982_ = lean_ctor_get(v___x_2981_, 0);
lean_inc(v_a_2982_);
lean_dec_ref_known(v___x_2981_, 1);
if (lean_obj_tag(v_toUpdate_2796_) == 0)
{
lean_object* v_snd_2983_; lean_object* v___x_2984_; uint8_t v___x_2985_; 
v_snd_2983_ = lean_ctor_get(v_a_2982_, 1);
lean_inc(v_snd_2983_);
lean_dec(v_a_2982_);
v___x_2984_ = lean_array_get_size(v_packages_2980_);
v___x_2985_ = lean_nat_dec_lt(v___x_2834_, v___x_2984_);
if (v___x_2985_ == 0)
{
lean_dec_ref_known(v_toUpdate_2796_, 5);
lean_dec_ref(v_packages_2980_);
v_packagesDir_x3f_2902_ = v_packagesDir_x3f_2979_;
v___y_2903_ = v_snd_2983_;
v___y_2904_ = v_a_2794_;
goto v___jp_2901_;
}
else
{
lean_object* v___x_2986_; size_t v___x_2987_; size_t v___x_2988_; lean_object* v___x_2989_; 
v___x_2986_ = lean_box(0);
v___x_2987_ = ((size_t)0ULL);
v___x_2988_ = lean_usize_of_nat(v___x_2984_);
v___x_2989_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_2796_, v_packages_2980_, v___x_2987_, v___x_2988_, v___x_2986_, v_snd_2983_);
lean_dec_ref(v_packages_2980_);
lean_dec_ref_known(v_toUpdate_2796_, 5);
if (lean_obj_tag(v___x_2989_) == 0)
{
lean_object* v_a_2990_; lean_object* v_snd_2991_; 
v_a_2990_ = lean_ctor_get(v___x_2989_, 0);
lean_inc(v_a_2990_);
lean_dec_ref_known(v___x_2989_, 1);
v_snd_2991_ = lean_ctor_get(v_a_2990_, 1);
lean_inc(v_snd_2991_);
lean_dec(v_a_2990_);
v_packagesDir_x3f_2902_ = v_packagesDir_x3f_2979_;
v___y_2903_ = v_snd_2991_;
v___y_2904_ = v_a_2794_;
goto v___jp_2901_;
}
else
{
lean_dec(v_packagesDir_x3f_2979_);
return v___x_2989_;
}
}
}
else
{
lean_object* v_snd_2992_; 
lean_dec_ref(v_packages_2980_);
v_snd_2992_ = lean_ctor_get(v_a_2982_, 1);
lean_inc(v_snd_2992_);
lean_dec(v_a_2982_);
v_packagesDir_x3f_2902_ = v_packagesDir_x3f_2979_;
v___y_2903_ = v_snd_2992_;
v___y_2904_ = v_a_2794_;
goto v___jp_2901_;
}
}
else
{
lean_dec_ref(v_packages_2980_);
lean_dec(v_packagesDir_x3f_2979_);
lean_dec(v_toUpdate_2796_);
return v___x_2981_;
}
}
}
v___jp_2995_:
{
uint8_t v___x_2997_; 
v___x_2997_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_2997_ == 0)
{
v_fst_2928_ = v_val_2996_;
v_snd_2929_ = v_a_2797_;
goto v___jp_2927_;
}
else
{
lean_object* v___x_2998_; size_t v___x_2999_; size_t v___x_3000_; lean_object* v___x_3001_; 
v___x_2998_ = lean_box(0);
v___x_2999_ = ((size_t)0ULL);
v___x_3000_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_3001_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_2994_, v___x_2999_, v___x_3000_, v___x_2998_, v_a_2794_);
if (lean_obj_tag(v___x_3001_) == 0)
{
lean_dec_ref_known(v___x_3001_, 1);
v_fst_2928_ = v_val_2996_;
v_snd_2929_ = v_a_2797_;
goto v___jp_2927_;
}
else
{
lean_object* v_a_3002_; lean_object* v___x_3004_; uint8_t v_isShared_3005_; uint8_t v_isSharedCheck_3009_; 
lean_dec_ref(v_val_2996_);
lean_dec_ref(v_rootName_2926_);
lean_dec(v_a_2797_);
lean_dec(v_toUpdate_2796_);
v_a_3002_ = lean_ctor_get(v___x_3001_, 0);
v_isSharedCheck_3009_ = !lean_is_exclusive(v___x_3001_);
if (v_isSharedCheck_3009_ == 0)
{
v___x_3004_ = v___x_3001_;
v_isShared_3005_ = v_isSharedCheck_3009_;
goto v_resetjp_3003_;
}
else
{
lean_inc(v_a_3002_);
lean_dec(v___x_3001_);
v___x_3004_ = lean_box(0);
v_isShared_3005_ = v_isSharedCheck_3009_;
goto v_resetjp_3003_;
}
v_resetjp_3003_:
{
lean_object* v___x_3007_; 
if (v_isShared_3005_ == 0)
{
v___x_3007_ = v___x_3004_;
goto v_reusejp_3006_;
}
else
{
lean_object* v_reuseFailAlloc_3008_; 
v_reuseFailAlloc_3008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3008_, 0, v_a_3002_);
v___x_3007_ = v_reuseFailAlloc_3008_;
goto v_reusejp_3006_;
}
v_reusejp_3006_:
{
return v___x_3007_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3___boxed(lean_object* v_a_3027_, lean_object* v_ws_3028_, lean_object* v_toUpdate_3029_, lean_object* v_a_3030_, lean_object* v_a_3031_){
_start:
{
lean_object* v_res_3032_; 
v_res_3032_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_3027_, v_ws_3028_, v_toUpdate_3029_, v_a_3030_);
lean_dec_ref(v_ws_3028_);
lean_dec_ref(v_a_3027_);
return v_res_3032_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(lean_object* v_a_3033_, lean_object* v_ws_3034_, lean_object* v_rootDeps_3035_){
_start:
{
lean_object* v___y_3038_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; uint8_t v___y_3051_; lean_object* v___y_3052_; lean_object* v___y_3053_; lean_object* v___y_3054_; lean_object* v___y_3055_; lean_object* v___y_3056_; lean_object* v___y_3057_; uint8_t v___y_3065_; lean_object* v___y_3066_; lean_object* v___y_3067_; lean_object* v___y_3068_; lean_object* v___y_3069_; lean_object* v___y_3070_; lean_object* v_lakeEnv_3073_; lean_object* v_lakeArgs_x3f_3074_; lean_object* v_packages_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v_baseName_3078_; lean_object* v_dir_3079_; lean_object* v_config_3080_; lean_object* v___x_3081_; lean_object* v_rootToolchainFile_3082_; uint8_t v___y_3084_; lean_object* v___y_3085_; uint8_t v___y_3086_; lean_object* v___y_3087_; lean_object* v___y_3230_; uint8_t v___y_3231_; lean_object* v___x_3235_; lean_object* v___x_3236_; 
v_lakeEnv_3073_ = lean_ctor_get(v_ws_3034_, 0);
lean_inc_ref(v_lakeEnv_3073_);
v_lakeArgs_x3f_3074_ = lean_ctor_get(v_ws_3034_, 3);
lean_inc(v_lakeArgs_x3f_3074_);
v_packages_3075_ = lean_ctor_get(v_ws_3034_, 4);
lean_inc_ref(v_packages_3075_);
lean_dec_ref(v_ws_3034_);
v___x_3076_ = lean_unsigned_to_nat(0u);
v___x_3077_ = lean_array_fget(v_packages_3075_, v___x_3076_);
lean_dec_ref(v_packages_3075_);
v_baseName_3078_ = lean_ctor_get(v___x_3077_, 1);
lean_inc(v_baseName_3078_);
v_dir_3079_ = lean_ctor_get(v___x_3077_, 4);
lean_inc_ref_n(v_dir_3079_, 3);
v_config_3080_ = lean_ctor_get(v___x_3077_, 6);
lean_inc_ref(v_config_3080_);
lean_dec(v___x_3077_);
v___x_3081_ = l_Lake_toolchainFileName;
v_rootToolchainFile_3082_ = l_Lake_joinRelative(v_dir_3079_, v___x_3081_);
v___x_3235_ = l_System_FilePath_join(v_dir_3079_, v___x_3081_);
v___x_3236_ = l_Lake_ToolchainVer_ofFile_x3f(v___x_3235_);
lean_dec_ref(v___x_3235_);
if (lean_obj_tag(v___x_3236_) == 0)
{
lean_object* v_a_3237_; lean_object* v___x_3239_; uint8_t v_isShared_3240_; uint8_t v_isSharedCheck_3289_; 
v_a_3237_ = lean_ctor_get(v___x_3236_, 0);
v_isSharedCheck_3289_ = !lean_is_exclusive(v___x_3236_);
if (v_isSharedCheck_3289_ == 0)
{
v___x_3239_ = v___x_3236_;
v_isShared_3240_ = v_isSharedCheck_3289_;
goto v_resetjp_3238_;
}
else
{
lean_inc(v_a_3237_);
lean_dec(v___x_3236_);
v___x_3239_ = lean_box(0);
v_isShared_3240_ = v_isSharedCheck_3289_;
goto v_resetjp_3238_;
}
v_resetjp_3238_:
{
lean_object* v_src_3242_; lean_object* v_tc_x3f_3243_; lean_object* v_clashes_3244_; uint8_t v_fixed_3245_; uint8_t v_fixedToolchain_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; uint8_t v___x_3271_; 
v_fixedToolchain_3268_ = lean_ctor_get_uint8(v_config_3080_, sizeof(void*)*29 + 6);
lean_dec_ref(v_config_3080_);
v___x_3269_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__19));
v___x_3270_ = lean_array_get_size(v_rootDeps_3035_);
v___x_3271_ = lean_nat_dec_lt(v___x_3076_, v___x_3270_);
if (v___x_3271_ == 0)
{
lean_dec_ref(v_dir_3079_);
lean_inc(v_a_3237_);
v_src_3242_ = v_baseName_3078_;
v_tc_x3f_3243_ = v_a_3237_;
v_clashes_3244_ = v___x_3269_;
v_fixed_3245_ = v_fixedToolchain_3268_;
goto v___jp_3241_;
}
else
{
lean_object* v___x_3272_; size_t v___x_3273_; size_t v___x_3274_; lean_object* v___x_3275_; 
lean_inc(v_a_3237_);
v___x_3272_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3272_, 0, v_baseName_3078_);
lean_ctor_set(v___x_3272_, 1, v_a_3237_);
lean_ctor_set(v___x_3272_, 2, v___x_3269_);
lean_ctor_set_uint8(v___x_3272_, sizeof(void*)*3, v_fixedToolchain_3268_);
v___x_3273_ = ((size_t)0ULL);
v___x_3274_ = lean_usize_of_nat(v___x_3270_);
v___x_3275_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v_dir_3079_, v_rootDeps_3035_, v___x_3273_, v___x_3274_, v___x_3272_, v_a_3033_);
if (lean_obj_tag(v___x_3275_) == 0)
{
lean_object* v_a_3276_; lean_object* v_src_3277_; lean_object* v_tc_x3f_3278_; lean_object* v_clashes_3279_; uint8_t v_fixed_3280_; 
v_a_3276_ = lean_ctor_get(v___x_3275_, 0);
lean_inc(v_a_3276_);
lean_dec_ref_known(v___x_3275_, 1);
v_src_3277_ = lean_ctor_get(v_a_3276_, 0);
lean_inc(v_src_3277_);
v_tc_x3f_3278_ = lean_ctor_get(v_a_3276_, 1);
lean_inc(v_tc_x3f_3278_);
v_clashes_3279_ = lean_ctor_get(v_a_3276_, 2);
lean_inc_ref(v_clashes_3279_);
v_fixed_3280_ = lean_ctor_get_uint8(v_a_3276_, sizeof(void*)*3);
lean_dec(v_a_3276_);
v_src_3242_ = v_src_3277_;
v_tc_x3f_3243_ = v_tc_x3f_3278_;
v_clashes_3244_ = v_clashes_3279_;
v_fixed_3245_ = v_fixed_3280_;
goto v___jp_3241_;
}
else
{
lean_object* v_a_3281_; lean_object* v___x_3283_; uint8_t v_isShared_3284_; uint8_t v_isSharedCheck_3288_; 
lean_del_object(v___x_3239_);
lean_dec(v_a_3237_);
lean_dec_ref(v_rootToolchainFile_3082_);
lean_dec(v_lakeArgs_x3f_3074_);
lean_dec_ref(v_lakeEnv_3073_);
v_a_3281_ = lean_ctor_get(v___x_3275_, 0);
v_isSharedCheck_3288_ = !lean_is_exclusive(v___x_3275_);
if (v_isSharedCheck_3288_ == 0)
{
v___x_3283_ = v___x_3275_;
v_isShared_3284_ = v_isSharedCheck_3288_;
goto v_resetjp_3282_;
}
else
{
lean_inc(v_a_3281_);
lean_dec(v___x_3275_);
v___x_3283_ = lean_box(0);
v_isShared_3284_ = v_isSharedCheck_3288_;
goto v_resetjp_3282_;
}
v_resetjp_3282_:
{
lean_object* v___x_3286_; 
if (v_isShared_3284_ == 0)
{
v___x_3286_ = v___x_3283_;
goto v_reusejp_3285_;
}
else
{
lean_object* v_reuseFailAlloc_3287_; 
v_reuseFailAlloc_3287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3287_, 0, v_a_3281_);
v___x_3286_ = v_reuseFailAlloc_3287_;
goto v_reusejp_3285_;
}
v_reusejp_3285_:
{
return v___x_3286_;
}
}
}
}
v___jp_3241_:
{
lean_object* v___x_3246_; uint8_t v___x_3247_; 
v___x_3246_ = lean_array_get_size(v_clashes_3244_);
v___x_3247_ = lean_nat_dec_lt(v___x_3076_, v___x_3246_);
if (v___x_3247_ == 0)
{
lean_dec_ref(v_clashes_3244_);
lean_dec(v_src_3242_);
if (lean_obj_tag(v_tc_x3f_3243_) == 0)
{
lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3251_; 
lean_dec(v_a_3237_);
lean_dec_ref(v_rootToolchainFile_3082_);
lean_dec(v_lakeArgs_x3f_3074_);
lean_dec_ref(v_lakeEnv_3073_);
v___x_3248_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15));
lean_inc_ref(v_a_3033_);
v___x_3249_ = lean_apply_2(v_a_3033_, v___x_3248_, lean_box(0));
if (v_isShared_3240_ == 0)
{
lean_ctor_set(v___x_3239_, 0, v___x_3249_);
v___x_3251_ = v___x_3239_;
goto v_reusejp_3250_;
}
else
{
lean_object* v_reuseFailAlloc_3252_; 
v_reuseFailAlloc_3252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3252_, 0, v___x_3249_);
v___x_3251_ = v_reuseFailAlloc_3252_;
goto v_reusejp_3250_;
}
v_reusejp_3250_:
{
return v___x_3251_;
}
}
else
{
if (lean_obj_tag(v_a_3237_) == 0)
{
lean_object* v_val_3253_; 
lean_del_object(v___x_3239_);
v_val_3253_ = lean_ctor_get(v_tc_x3f_3243_, 0);
lean_inc(v_val_3253_);
lean_dec_ref_known(v_tc_x3f_3243_, 1);
v___y_3230_ = v_val_3253_;
v___y_3231_ = v___x_3247_;
goto v___jp_3229_;
}
else
{
lean_object* v_val_3254_; lean_object* v_val_3255_; uint8_t v___x_3256_; 
v_val_3254_ = lean_ctor_get(v_tc_x3f_3243_, 0);
lean_inc_n(v_val_3254_, 2);
lean_dec_ref_known(v_tc_x3f_3243_, 1);
v_val_3255_ = lean_ctor_get(v_a_3237_, 0);
lean_inc(v_val_3255_);
lean_dec_ref_known(v_a_3237_, 1);
v___x_3256_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_3255_, v_val_3254_);
if (v___x_3256_ == 0)
{
lean_del_object(v___x_3239_);
v___y_3230_ = v_val_3254_;
v___y_3231_ = v___x_3256_;
goto v___jp_3229_;
}
else
{
lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3261_; 
lean_dec(v_val_3254_);
lean_dec_ref(v_rootToolchainFile_3082_);
lean_dec(v_lakeArgs_x3f_3074_);
lean_dec_ref(v_lakeEnv_3073_);
v___x_3257_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__17));
lean_inc_ref(v_a_3033_);
v___x_3258_ = lean_apply_2(v_a_3033_, v___x_3257_, lean_box(0));
v___x_3259_ = lean_box(0);
if (v_isShared_3240_ == 0)
{
lean_ctor_set(v___x_3239_, 0, v___x_3259_);
v___x_3261_ = v___x_3239_;
goto v_reusejp_3260_;
}
else
{
lean_object* v_reuseFailAlloc_3262_; 
v_reuseFailAlloc_3262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3262_, 0, v___x_3259_);
v___x_3261_ = v_reuseFailAlloc_3262_;
goto v_reusejp_3260_;
}
v_reusejp_3260_:
{
return v___x_3261_;
}
}
}
}
}
else
{
lean_del_object(v___x_3239_);
lean_dec(v_a_3237_);
lean_dec_ref(v_rootToolchainFile_3082_);
lean_dec(v_lakeArgs_x3f_3074_);
lean_dec_ref(v_lakeEnv_3073_);
if (lean_obj_tag(v_tc_x3f_3243_) == 0)
{
lean_object* v___x_3263_; 
lean_dec(v_src_3242_);
v___x_3263_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__18));
v___y_3044_ = v_clashes_3244_;
v___y_3045_ = v___x_3246_;
v___y_3046_ = v___x_3263_;
goto v___jp_3043_;
}
else
{
if (v_fixed_3245_ == 0)
{
lean_object* v_val_3264_; lean_object* v___x_3265_; 
v_val_3264_ = lean_ctor_get(v_tc_x3f_3243_, 0);
lean_inc(v_val_3264_);
lean_dec_ref_known(v_tc_x3f_3243_, 1);
v___x_3265_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_3065_ = v___x_3247_;
v___y_3066_ = v_src_3242_;
v___y_3067_ = v_clashes_3244_;
v___y_3068_ = v___x_3246_;
v___y_3069_ = v_val_3264_;
v___y_3070_ = v___x_3265_;
goto v___jp_3064_;
}
else
{
lean_object* v_val_3266_; lean_object* v___x_3267_; 
v_val_3266_ = lean_ctor_get(v_tc_x3f_3243_, 0);
lean_inc(v_val_3266_);
lean_dec_ref_known(v_tc_x3f_3243_, 1);
v___x_3267_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_3065_ = v___x_3247_;
v___y_3066_ = v_src_3242_;
v___y_3067_ = v_clashes_3244_;
v___y_3068_ = v___x_3246_;
v___y_3069_ = v_val_3266_;
v___y_3070_ = v___x_3267_;
goto v___jp_3064_;
}
}
}
}
}
}
else
{
lean_object* v_a_3290_; lean_object* v___x_3292_; uint8_t v_isShared_3293_; uint8_t v_isSharedCheck_3302_; 
lean_dec_ref(v_rootToolchainFile_3082_);
lean_dec_ref(v_config_3080_);
lean_dec_ref(v_dir_3079_);
lean_dec(v_baseName_3078_);
lean_dec(v_lakeArgs_x3f_3074_);
lean_dec_ref(v_lakeEnv_3073_);
v_a_3290_ = lean_ctor_get(v___x_3236_, 0);
v_isSharedCheck_3302_ = !lean_is_exclusive(v___x_3236_);
if (v_isSharedCheck_3302_ == 0)
{
v___x_3292_ = v___x_3236_;
v_isShared_3293_ = v_isSharedCheck_3302_;
goto v_resetjp_3291_;
}
else
{
lean_inc(v_a_3290_);
lean_dec(v___x_3236_);
v___x_3292_ = lean_box(0);
v_isShared_3293_ = v_isSharedCheck_3302_;
goto v_resetjp_3291_;
}
v_resetjp_3291_:
{
lean_object* v___x_3294_; uint8_t v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___x_3300_; 
v___x_3294_ = lean_io_error_to_string(v_a_3290_);
v___x_3295_ = 3;
v___x_3296_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3296_, 0, v___x_3294_);
lean_ctor_set_uint8(v___x_3296_, sizeof(void*)*1, v___x_3295_);
lean_inc_ref(v_a_3033_);
v___x_3297_ = lean_apply_2(v_a_3033_, v___x_3296_, lean_box(0));
v___x_3298_ = lean_box(0);
if (v_isShared_3293_ == 0)
{
lean_ctor_set(v___x_3292_, 0, v___x_3298_);
v___x_3300_ = v___x_3292_;
goto v_reusejp_3299_;
}
else
{
lean_object* v_reuseFailAlloc_3301_; 
v_reuseFailAlloc_3301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3301_, 0, v___x_3298_);
v___x_3300_ = v_reuseFailAlloc_3301_;
goto v_reusejp_3299_;
}
v_reusejp_3299_:
{
return v___x_3300_;
}
}
}
v___jp_3037_:
{
uint8_t v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; 
v___x_3039_ = 2;
v___x_3040_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3040_, 0, v___y_3038_);
lean_ctor_set_uint8(v___x_3040_, sizeof(void*)*1, v___x_3039_);
lean_inc_ref(v_a_3033_);
v___x_3041_ = lean_apply_2(v_a_3033_, v___x_3040_, lean_box(0));
v___x_3042_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3042_, 0, v___x_3041_);
return v___x_3042_;
}
v___jp_3043_:
{
size_t v___x_3047_; size_t v___x_3048_; lean_object* v___x_3049_; 
v___x_3047_ = ((size_t)0ULL);
v___x_3048_ = lean_usize_of_nat(v___y_3045_);
v___x_3049_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___y_3045_, v___y_3044_, v___x_3047_, v___x_3048_, v___y_3046_);
lean_dec_ref(v___y_3044_);
lean_dec(v___y_3045_);
v___y_3038_ = v___x_3049_;
goto v___jp_3037_;
}
v___jp_3050_:
{
lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; 
lean_inc_ref(v___y_3056_);
v___x_3058_ = lean_string_append(v___y_3056_, v___y_3057_);
lean_dec_ref(v___y_3057_);
v___x_3059_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_3060_ = lean_string_append(v___x_3058_, v___x_3059_);
v___x_3061_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_3053_, v___y_3051_);
v___x_3062_ = lean_string_append(v___x_3060_, v___x_3061_);
lean_dec_ref(v___x_3061_);
v___x_3063_ = lean_string_append(v___x_3062_, v___y_3052_);
if (v___y_3051_ == 0)
{
lean_dec(v___y_3055_);
lean_dec_ref(v___y_3054_);
v___y_3038_ = v___x_3063_;
goto v___jp_3037_;
}
else
{
v___y_3044_ = v___y_3054_;
v___y_3045_ = v___y_3055_;
v___y_3046_ = v___x_3063_;
goto v___jp_3043_;
}
}
v___jp_3064_:
{
lean_object* v___x_3071_; lean_object* v_toString_3072_; 
v___x_3071_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__0));
v_toString_3072_ = lean_ctor_get(v___y_3069_, 0);
lean_inc_ref(v_toString_3072_);
lean_dec_ref(v___y_3069_);
v___y_3051_ = v___y_3065_;
v___y_3052_ = v___y_3070_;
v___y_3053_ = v___y_3066_;
v___y_3054_ = v___y_3067_;
v___y_3055_ = v___y_3068_;
v___y_3056_ = v___x_3071_;
v___y_3057_ = v_toString_3072_;
goto v___jp_3050_;
}
v___jp_3083_:
{
lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; uint8_t v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; 
lean_inc_ref(v___y_3085_);
v___x_3088_ = lean_string_append(v___y_3085_, v___y_3087_);
v___x_3089_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_3090_ = lean_string_append(v___x_3088_, v___x_3089_);
v___x_3091_ = 1;
v___x_3092_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3092_, 0, v___x_3090_);
lean_ctor_set_uint8(v___x_3092_, sizeof(void*)*1, v___x_3091_);
lean_inc_ref(v_a_3033_);
v___x_3093_ = lean_apply_2(v_a_3033_, v___x_3092_, lean_box(0));
v___x_3094_ = l_IO_FS_writeFile(v_rootToolchainFile_3082_, v___y_3087_);
lean_dec_ref(v_rootToolchainFile_3082_);
if (lean_obj_tag(v___x_3094_) == 0)
{
lean_dec_ref_known(v___x_3094_, 1);
if (lean_obj_tag(v_lakeArgs_x3f_3074_) == 0)
{
lean_object* v___x_3095_; lean_object* v___x_3096_; uint8_t v___x_3097_; lean_object* v___x_3098_; 
lean_dec_ref(v___y_3087_);
lean_dec_ref(v_lakeEnv_3073_);
v___x_3095_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2));
lean_inc_ref(v_a_3033_);
v___x_3096_ = lean_apply_2(v_a_3033_, v___x_3095_, lean_box(0));
v___x_3097_ = 4;
v___x_3098_ = lean_io_exit(v___x_3097_);
if (lean_obj_tag(v___x_3098_) == 0)
{
lean_object* v_a_3099_; lean_object* v___x_3101_; uint8_t v_isShared_3102_; uint8_t v_isSharedCheck_3106_; 
v_a_3099_ = lean_ctor_get(v___x_3098_, 0);
v_isSharedCheck_3106_ = !lean_is_exclusive(v___x_3098_);
if (v_isSharedCheck_3106_ == 0)
{
v___x_3101_ = v___x_3098_;
v_isShared_3102_ = v_isSharedCheck_3106_;
goto v_resetjp_3100_;
}
else
{
lean_inc(v_a_3099_);
lean_dec(v___x_3098_);
v___x_3101_ = lean_box(0);
v_isShared_3102_ = v_isSharedCheck_3106_;
goto v_resetjp_3100_;
}
v_resetjp_3100_:
{
lean_object* v___x_3104_; 
if (v_isShared_3102_ == 0)
{
v___x_3104_ = v___x_3101_;
goto v_reusejp_3103_;
}
else
{
lean_object* v_reuseFailAlloc_3105_; 
v_reuseFailAlloc_3105_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3105_, 0, v_a_3099_);
v___x_3104_ = v_reuseFailAlloc_3105_;
goto v_reusejp_3103_;
}
v_reusejp_3103_:
{
return v___x_3104_;
}
}
}
else
{
lean_object* v_a_3107_; lean_object* v___x_3109_; uint8_t v_isShared_3110_; uint8_t v_isSharedCheck_3119_; 
v_a_3107_ = lean_ctor_get(v___x_3098_, 0);
v_isSharedCheck_3119_ = !lean_is_exclusive(v___x_3098_);
if (v_isSharedCheck_3119_ == 0)
{
v___x_3109_ = v___x_3098_;
v_isShared_3110_ = v_isSharedCheck_3119_;
goto v_resetjp_3108_;
}
else
{
lean_inc(v_a_3107_);
lean_dec(v___x_3098_);
v___x_3109_ = lean_box(0);
v_isShared_3110_ = v_isSharedCheck_3119_;
goto v_resetjp_3108_;
}
v_resetjp_3108_:
{
lean_object* v___x_3111_; uint8_t v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3117_; 
v___x_3111_ = lean_io_error_to_string(v_a_3107_);
v___x_3112_ = 3;
v___x_3113_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3113_, 0, v___x_3111_);
lean_ctor_set_uint8(v___x_3113_, sizeof(void*)*1, v___x_3112_);
lean_inc_ref(v_a_3033_);
v___x_3114_ = lean_apply_2(v_a_3033_, v___x_3113_, lean_box(0));
v___x_3115_ = lean_box(0);
if (v_isShared_3110_ == 0)
{
lean_ctor_set(v___x_3109_, 0, v___x_3115_);
v___x_3117_ = v___x_3109_;
goto v_reusejp_3116_;
}
else
{
lean_object* v_reuseFailAlloc_3118_; 
v_reuseFailAlloc_3118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3118_, 0, v___x_3115_);
v___x_3117_ = v_reuseFailAlloc_3118_;
goto v_reusejp_3116_;
}
v_reusejp_3116_:
{
return v___x_3117_;
}
}
}
}
else
{
lean_object* v_elan_x3f_3120_; 
v_elan_x3f_3120_ = lean_ctor_get(v_lakeEnv_3073_, 2);
if (lean_obj_tag(v_elan_x3f_3120_) == 0)
{
lean_object* v___x_3121_; lean_object* v___x_3122_; uint8_t v___x_3123_; lean_object* v___x_3124_; 
lean_dec_ref_known(v_lakeArgs_x3f_3074_, 1);
lean_dec_ref(v___y_3087_);
lean_dec_ref(v_lakeEnv_3073_);
v___x_3121_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__4));
lean_inc_ref(v_a_3033_);
v___x_3122_ = lean_apply_2(v_a_3033_, v___x_3121_, lean_box(0));
v___x_3123_ = 4;
v___x_3124_ = lean_io_exit(v___x_3123_);
if (lean_obj_tag(v___x_3124_) == 0)
{
lean_object* v_a_3125_; lean_object* v___x_3127_; uint8_t v_isShared_3128_; uint8_t v_isSharedCheck_3132_; 
v_a_3125_ = lean_ctor_get(v___x_3124_, 0);
v_isSharedCheck_3132_ = !lean_is_exclusive(v___x_3124_);
if (v_isSharedCheck_3132_ == 0)
{
v___x_3127_ = v___x_3124_;
v_isShared_3128_ = v_isSharedCheck_3132_;
goto v_resetjp_3126_;
}
else
{
lean_inc(v_a_3125_);
lean_dec(v___x_3124_);
v___x_3127_ = lean_box(0);
v_isShared_3128_ = v_isSharedCheck_3132_;
goto v_resetjp_3126_;
}
v_resetjp_3126_:
{
lean_object* v___x_3130_; 
if (v_isShared_3128_ == 0)
{
v___x_3130_ = v___x_3127_;
goto v_reusejp_3129_;
}
else
{
lean_object* v_reuseFailAlloc_3131_; 
v_reuseFailAlloc_3131_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3131_, 0, v_a_3125_);
v___x_3130_ = v_reuseFailAlloc_3131_;
goto v_reusejp_3129_;
}
v_reusejp_3129_:
{
return v___x_3130_;
}
}
}
else
{
lean_object* v_a_3133_; lean_object* v___x_3135_; uint8_t v_isShared_3136_; uint8_t v_isSharedCheck_3145_; 
v_a_3133_ = lean_ctor_get(v___x_3124_, 0);
v_isSharedCheck_3145_ = !lean_is_exclusive(v___x_3124_);
if (v_isSharedCheck_3145_ == 0)
{
v___x_3135_ = v___x_3124_;
v_isShared_3136_ = v_isSharedCheck_3145_;
goto v_resetjp_3134_;
}
else
{
lean_inc(v_a_3133_);
lean_dec(v___x_3124_);
v___x_3135_ = lean_box(0);
v_isShared_3136_ = v_isSharedCheck_3145_;
goto v_resetjp_3134_;
}
v_resetjp_3134_:
{
lean_object* v___x_3137_; uint8_t v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3143_; 
v___x_3137_ = lean_io_error_to_string(v_a_3133_);
v___x_3138_ = 3;
v___x_3139_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3139_, 0, v___x_3137_);
lean_ctor_set_uint8(v___x_3139_, sizeof(void*)*1, v___x_3138_);
lean_inc_ref(v_a_3033_);
v___x_3140_ = lean_apply_2(v_a_3033_, v___x_3139_, lean_box(0));
v___x_3141_ = lean_box(0);
if (v_isShared_3136_ == 0)
{
lean_ctor_set(v___x_3135_, 0, v___x_3141_);
v___x_3143_ = v___x_3135_;
goto v_reusejp_3142_;
}
else
{
lean_object* v_reuseFailAlloc_3144_; 
v_reuseFailAlloc_3144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3144_, 0, v___x_3141_);
v___x_3143_ = v_reuseFailAlloc_3144_;
goto v_reusejp_3142_;
}
v_reusejp_3142_:
{
return v___x_3143_;
}
}
}
}
else
{
lean_object* v_val_3146_; lean_object* v_val_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v_elan_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; 
v_val_3146_ = lean_ctor_get(v_lakeArgs_x3f_3074_, 0);
lean_inc(v_val_3146_);
lean_dec_ref_known(v_lakeArgs_x3f_3074_, 1);
v_val_3147_ = lean_ctor_get(v_elan_x3f_3120_, 0);
v___x_3148_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6));
lean_inc_ref(v_a_3033_);
v___x_3149_ = lean_apply_2(v_a_3033_, v___x_3148_, lean_box(0));
v___x_3150_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7));
v_elan_3151_ = lean_ctor_get(v_val_3147_, 1);
lean_inc_ref(v_elan_3151_);
v___x_3152_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10));
v___x_3153_ = lean_unsigned_to_nat(4u);
v___x_3154_ = lean_mk_empty_array_with_capacity(v___x_3153_);
lean_dec_ref(v___x_3154_);
v___x_3155_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12);
v___x_3156_ = lean_array_push(v___x_3155_, v___y_3087_);
v___x_3157_ = lean_array_push(v___x_3156_, v___x_3152_);
v___x_3158_ = l_Array_append___redArg(v___x_3157_, v_val_3146_);
lean_dec(v_val_3146_);
v___x_3159_ = lean_box(0);
v___x_3160_ = l_Lake_Env_noToolchainVars(v_lakeEnv_3073_);
v___x_3161_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_3161_, 0, v___x_3150_);
lean_ctor_set(v___x_3161_, 1, v_elan_3151_);
lean_ctor_set(v___x_3161_, 2, v___x_3158_);
lean_ctor_set(v___x_3161_, 3, v___x_3159_);
lean_ctor_set(v___x_3161_, 4, v___x_3160_);
lean_ctor_set_uint8(v___x_3161_, sizeof(void*)*5, v___y_3086_);
lean_ctor_set_uint8(v___x_3161_, sizeof(void*)*5 + 1, v___y_3084_);
v___x_3162_ = lean_io_process_spawn(v___x_3161_);
if (lean_obj_tag(v___x_3162_) == 0)
{
lean_object* v_a_3163_; lean_object* v___x_3164_; 
v_a_3163_ = lean_ctor_get(v___x_3162_, 0);
lean_inc(v_a_3163_);
lean_dec_ref_known(v___x_3162_, 1);
v___x_3164_ = lean_io_process_child_wait(v___x_3150_, v_a_3163_);
lean_dec(v_a_3163_);
if (lean_obj_tag(v___x_3164_) == 0)
{
lean_object* v_a_3165_; uint32_t v___x_3166_; uint8_t v___x_3167_; lean_object* v___x_3168_; 
v_a_3165_ = lean_ctor_get(v___x_3164_, 0);
lean_inc(v_a_3165_);
lean_dec_ref_known(v___x_3164_, 1);
v___x_3166_ = lean_unbox_uint32(v_a_3165_);
lean_dec(v_a_3165_);
v___x_3167_ = lean_uint32_to_uint8(v___x_3166_);
v___x_3168_ = lean_io_exit(v___x_3167_);
if (lean_obj_tag(v___x_3168_) == 0)
{
lean_object* v_a_3169_; lean_object* v___x_3171_; uint8_t v_isShared_3172_; uint8_t v_isSharedCheck_3176_; 
v_a_3169_ = lean_ctor_get(v___x_3168_, 0);
v_isSharedCheck_3176_ = !lean_is_exclusive(v___x_3168_);
if (v_isSharedCheck_3176_ == 0)
{
v___x_3171_ = v___x_3168_;
v_isShared_3172_ = v_isSharedCheck_3176_;
goto v_resetjp_3170_;
}
else
{
lean_inc(v_a_3169_);
lean_dec(v___x_3168_);
v___x_3171_ = lean_box(0);
v_isShared_3172_ = v_isSharedCheck_3176_;
goto v_resetjp_3170_;
}
v_resetjp_3170_:
{
lean_object* v___x_3174_; 
if (v_isShared_3172_ == 0)
{
v___x_3174_ = v___x_3171_;
goto v_reusejp_3173_;
}
else
{
lean_object* v_reuseFailAlloc_3175_; 
v_reuseFailAlloc_3175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3175_, 0, v_a_3169_);
v___x_3174_ = v_reuseFailAlloc_3175_;
goto v_reusejp_3173_;
}
v_reusejp_3173_:
{
return v___x_3174_;
}
}
}
else
{
lean_object* v_a_3177_; lean_object* v___x_3179_; uint8_t v_isShared_3180_; uint8_t v_isSharedCheck_3189_; 
v_a_3177_ = lean_ctor_get(v___x_3168_, 0);
v_isSharedCheck_3189_ = !lean_is_exclusive(v___x_3168_);
if (v_isSharedCheck_3189_ == 0)
{
v___x_3179_ = v___x_3168_;
v_isShared_3180_ = v_isSharedCheck_3189_;
goto v_resetjp_3178_;
}
else
{
lean_inc(v_a_3177_);
lean_dec(v___x_3168_);
v___x_3179_ = lean_box(0);
v_isShared_3180_ = v_isSharedCheck_3189_;
goto v_resetjp_3178_;
}
v_resetjp_3178_:
{
lean_object* v___x_3181_; uint8_t v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3187_; 
v___x_3181_ = lean_io_error_to_string(v_a_3177_);
v___x_3182_ = 3;
v___x_3183_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3183_, 0, v___x_3181_);
lean_ctor_set_uint8(v___x_3183_, sizeof(void*)*1, v___x_3182_);
lean_inc_ref(v_a_3033_);
v___x_3184_ = lean_apply_2(v_a_3033_, v___x_3183_, lean_box(0));
v___x_3185_ = lean_box(0);
if (v_isShared_3180_ == 0)
{
lean_ctor_set(v___x_3179_, 0, v___x_3185_);
v___x_3187_ = v___x_3179_;
goto v_reusejp_3186_;
}
else
{
lean_object* v_reuseFailAlloc_3188_; 
v_reuseFailAlloc_3188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3188_, 0, v___x_3185_);
v___x_3187_ = v_reuseFailAlloc_3188_;
goto v_reusejp_3186_;
}
v_reusejp_3186_:
{
return v___x_3187_;
}
}
}
}
else
{
lean_object* v_a_3190_; lean_object* v___x_3192_; uint8_t v_isShared_3193_; uint8_t v_isSharedCheck_3202_; 
v_a_3190_ = lean_ctor_get(v___x_3164_, 0);
v_isSharedCheck_3202_ = !lean_is_exclusive(v___x_3164_);
if (v_isSharedCheck_3202_ == 0)
{
v___x_3192_ = v___x_3164_;
v_isShared_3193_ = v_isSharedCheck_3202_;
goto v_resetjp_3191_;
}
else
{
lean_inc(v_a_3190_);
lean_dec(v___x_3164_);
v___x_3192_ = lean_box(0);
v_isShared_3193_ = v_isSharedCheck_3202_;
goto v_resetjp_3191_;
}
v_resetjp_3191_:
{
lean_object* v___x_3194_; uint8_t v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3200_; 
v___x_3194_ = lean_io_error_to_string(v_a_3190_);
v___x_3195_ = 3;
v___x_3196_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3196_, 0, v___x_3194_);
lean_ctor_set_uint8(v___x_3196_, sizeof(void*)*1, v___x_3195_);
lean_inc_ref(v_a_3033_);
v___x_3197_ = lean_apply_2(v_a_3033_, v___x_3196_, lean_box(0));
v___x_3198_ = lean_box(0);
if (v_isShared_3193_ == 0)
{
lean_ctor_set(v___x_3192_, 0, v___x_3198_);
v___x_3200_ = v___x_3192_;
goto v_reusejp_3199_;
}
else
{
lean_object* v_reuseFailAlloc_3201_; 
v_reuseFailAlloc_3201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3201_, 0, v___x_3198_);
v___x_3200_ = v_reuseFailAlloc_3201_;
goto v_reusejp_3199_;
}
v_reusejp_3199_:
{
return v___x_3200_;
}
}
}
}
else
{
lean_object* v_a_3203_; lean_object* v___x_3205_; uint8_t v_isShared_3206_; uint8_t v_isSharedCheck_3215_; 
v_a_3203_ = lean_ctor_get(v___x_3162_, 0);
v_isSharedCheck_3215_ = !lean_is_exclusive(v___x_3162_);
if (v_isSharedCheck_3215_ == 0)
{
v___x_3205_ = v___x_3162_;
v_isShared_3206_ = v_isSharedCheck_3215_;
goto v_resetjp_3204_;
}
else
{
lean_inc(v_a_3203_);
lean_dec(v___x_3162_);
v___x_3205_ = lean_box(0);
v_isShared_3206_ = v_isSharedCheck_3215_;
goto v_resetjp_3204_;
}
v_resetjp_3204_:
{
lean_object* v___x_3207_; uint8_t v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3213_; 
v___x_3207_ = lean_io_error_to_string(v_a_3203_);
v___x_3208_ = 3;
v___x_3209_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3209_, 0, v___x_3207_);
lean_ctor_set_uint8(v___x_3209_, sizeof(void*)*1, v___x_3208_);
lean_inc_ref(v_a_3033_);
v___x_3210_ = lean_apply_2(v_a_3033_, v___x_3209_, lean_box(0));
v___x_3211_ = lean_box(0);
if (v_isShared_3206_ == 0)
{
lean_ctor_set(v___x_3205_, 0, v___x_3211_);
v___x_3213_ = v___x_3205_;
goto v_reusejp_3212_;
}
else
{
lean_object* v_reuseFailAlloc_3214_; 
v_reuseFailAlloc_3214_ = lean_alloc_ctor(1, 1, 0);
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
}
}
else
{
lean_object* v_a_3216_; lean_object* v___x_3218_; uint8_t v_isShared_3219_; uint8_t v_isSharedCheck_3228_; 
lean_dec_ref(v___y_3087_);
lean_dec(v_lakeArgs_x3f_3074_);
lean_dec_ref(v_lakeEnv_3073_);
v_a_3216_ = lean_ctor_get(v___x_3094_, 0);
v_isSharedCheck_3228_ = !lean_is_exclusive(v___x_3094_);
if (v_isSharedCheck_3228_ == 0)
{
v___x_3218_ = v___x_3094_;
v_isShared_3219_ = v_isSharedCheck_3228_;
goto v_resetjp_3217_;
}
else
{
lean_inc(v_a_3216_);
lean_dec(v___x_3094_);
v___x_3218_ = lean_box(0);
v_isShared_3219_ = v_isSharedCheck_3228_;
goto v_resetjp_3217_;
}
v_resetjp_3217_:
{
lean_object* v___x_3220_; uint8_t v___x_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3226_; 
v___x_3220_ = lean_io_error_to_string(v_a_3216_);
v___x_3221_ = 3;
v___x_3222_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3222_, 0, v___x_3220_);
lean_ctor_set_uint8(v___x_3222_, sizeof(void*)*1, v___x_3221_);
lean_inc_ref(v_a_3033_);
v___x_3223_ = lean_apply_2(v_a_3033_, v___x_3222_, lean_box(0));
v___x_3224_ = lean_box(0);
if (v_isShared_3219_ == 0)
{
lean_ctor_set(v___x_3218_, 0, v___x_3224_);
v___x_3226_ = v___x_3218_;
goto v_reusejp_3225_;
}
else
{
lean_object* v_reuseFailAlloc_3227_; 
v_reuseFailAlloc_3227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3227_, 0, v___x_3224_);
v___x_3226_ = v_reuseFailAlloc_3227_;
goto v_reusejp_3225_;
}
v_reusejp_3225_:
{
return v___x_3226_;
}
}
}
}
v___jp_3229_:
{
uint8_t v___x_3232_; lean_object* v___x_3233_; lean_object* v_toString_3234_; 
v___x_3232_ = 1;
v___x_3233_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13));
v_toString_3234_ = lean_ctor_get(v___y_3230_, 0);
lean_inc_ref(v_toString_3234_);
lean_dec_ref(v___y_3230_);
v___y_3084_ = v___y_3231_;
v___y_3085_ = v___x_3233_;
v___y_3086_ = v___x_3232_;
v___y_3087_ = v_toString_3234_;
goto v___jp_3083_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9___boxed(lean_object* v_a_3303_, lean_object* v_ws_3304_, lean_object* v_rootDeps_3305_, lean_object* v_a_3306_){
_start:
{
lean_object* v_res_3307_; 
v_res_3307_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_3303_, v_ws_3304_, v_rootDeps_3305_);
lean_dec_ref(v_rootDeps_3305_);
lean_dec_ref(v_a_3303_);
return v_res_3307_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(lean_object* v_msg_3308_){
_start:
{
lean_object* v___x_3309_; lean_object* v___x_3310_; 
v___x_3309_ = lean_box(1);
v___x_3310_ = lean_panic_fn_borrowed(v___x_3309_, v_msg_3308_);
return v___x_3310_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; 
v___x_3314_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__2));
v___x_3315_ = lean_unsigned_to_nat(35u);
v___x_3316_ = lean_unsigned_to_nat(182u);
v___x_3317_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__1));
v___x_3318_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3319_ = l_mkPanicMessageWithDecl(v___x_3318_, v___x_3317_, v___x_3316_, v___x_3315_, v___x_3314_);
return v___x_3319_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4(void){
_start:
{
lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; 
v___x_3320_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__2));
v___x_3321_ = lean_unsigned_to_nat(21u);
v___x_3322_ = lean_unsigned_to_nat(183u);
v___x_3323_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__1));
v___x_3324_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3325_ = l_mkPanicMessageWithDecl(v___x_3324_, v___x_3323_, v___x_3322_, v___x_3321_, v___x_3320_);
return v___x_3325_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7(void){
_start:
{
lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; 
v___x_3328_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__6));
v___x_3329_ = lean_unsigned_to_nat(35u);
v___x_3330_ = lean_unsigned_to_nat(276u);
v___x_3331_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__5));
v___x_3332_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3333_ = l_mkPanicMessageWithDecl(v___x_3332_, v___x_3331_, v___x_3330_, v___x_3329_, v___x_3328_);
return v___x_3333_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8(void){
_start:
{
lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; 
v___x_3334_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__6));
v___x_3335_ = lean_unsigned_to_nat(21u);
v___x_3336_ = lean_unsigned_to_nat(277u);
v___x_3337_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__5));
v___x_3338_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3339_ = l_mkPanicMessageWithDecl(v___x_3338_, v___x_3337_, v___x_3336_, v___x_3335_, v___x_3334_);
return v___x_3339_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(lean_object* v_k_3340_, lean_object* v_v_3341_, lean_object* v_t_3342_){
_start:
{
if (lean_obj_tag(v_t_3342_) == 0)
{
lean_object* v_size_3343_; lean_object* v_k_3344_; lean_object* v_v_3345_; lean_object* v_l_3346_; lean_object* v_r_3347_; lean_object* v___x_3349_; uint8_t v_isShared_3350_; uint8_t v_isSharedCheck_3703_; 
v_size_3343_ = lean_ctor_get(v_t_3342_, 0);
v_k_3344_ = lean_ctor_get(v_t_3342_, 1);
v_v_3345_ = lean_ctor_get(v_t_3342_, 2);
v_l_3346_ = lean_ctor_get(v_t_3342_, 3);
v_r_3347_ = lean_ctor_get(v_t_3342_, 4);
v_isSharedCheck_3703_ = !lean_is_exclusive(v_t_3342_);
if (v_isSharedCheck_3703_ == 0)
{
v___x_3349_ = v_t_3342_;
v_isShared_3350_ = v_isSharedCheck_3703_;
goto v_resetjp_3348_;
}
else
{
lean_inc(v_r_3347_);
lean_inc(v_l_3346_);
lean_inc(v_v_3345_);
lean_inc(v_k_3344_);
lean_inc(v_size_3343_);
lean_dec(v_t_3342_);
v___x_3349_ = lean_box(0);
v_isShared_3350_ = v_isSharedCheck_3703_;
goto v_resetjp_3348_;
}
v_resetjp_3348_:
{
uint8_t v___x_3351_; 
v___x_3351_ = lean_string_compare(v_k_3340_, v_k_3344_);
switch(v___x_3351_)
{
case 0:
{
lean_object* v___x_3352_; 
lean_dec(v_size_3343_);
v___x_3352_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_3340_, v_v_3341_, v_l_3346_);
if (lean_obj_tag(v_r_3347_) == 0)
{
if (lean_obj_tag(v___x_3352_) == 0)
{
lean_object* v_size_3353_; lean_object* v_size_3354_; lean_object* v_k_3355_; lean_object* v_v_3356_; lean_object* v_l_3357_; lean_object* v_r_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; uint8_t v___x_3361_; 
v_size_3353_ = lean_ctor_get(v_r_3347_, 0);
v_size_3354_ = lean_ctor_get(v___x_3352_, 0);
v_k_3355_ = lean_ctor_get(v___x_3352_, 1);
v_v_3356_ = lean_ctor_get(v___x_3352_, 2);
v_l_3357_ = lean_ctor_get(v___x_3352_, 3);
v_r_3358_ = lean_ctor_get(v___x_3352_, 4);
lean_inc(v_r_3358_);
v___x_3359_ = lean_unsigned_to_nat(3u);
v___x_3360_ = lean_nat_mul(v___x_3359_, v_size_3353_);
v___x_3361_ = lean_nat_dec_lt(v___x_3360_, v_size_3354_);
lean_dec(v___x_3360_);
if (v___x_3361_ == 0)
{
lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3366_; 
lean_dec(v_r_3358_);
v___x_3362_ = lean_unsigned_to_nat(1u);
v___x_3363_ = lean_nat_add(v___x_3362_, v_size_3354_);
v___x_3364_ = lean_nat_add(v___x_3363_, v_size_3353_);
lean_dec(v___x_3363_);
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 3, v___x_3352_);
lean_ctor_set(v___x_3349_, 0, v___x_3364_);
v___x_3366_ = v___x_3349_;
goto v_reusejp_3365_;
}
else
{
lean_object* v_reuseFailAlloc_3367_; 
v_reuseFailAlloc_3367_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3367_, 0, v___x_3364_);
lean_ctor_set(v_reuseFailAlloc_3367_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3367_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3367_, 3, v___x_3352_);
lean_ctor_set(v_reuseFailAlloc_3367_, 4, v_r_3347_);
v___x_3366_ = v_reuseFailAlloc_3367_;
goto v_reusejp_3365_;
}
v_reusejp_3365_:
{
return v___x_3366_;
}
}
else
{
lean_object* v___x_3369_; uint8_t v_isShared_3370_; uint8_t v_isSharedCheck_3439_; 
lean_inc(v_l_3357_);
lean_inc(v_v_3356_);
lean_inc(v_k_3355_);
lean_inc(v_size_3354_);
v_isSharedCheck_3439_ = !lean_is_exclusive(v___x_3352_);
if (v_isSharedCheck_3439_ == 0)
{
lean_object* v_unused_3440_; lean_object* v_unused_3441_; lean_object* v_unused_3442_; lean_object* v_unused_3443_; lean_object* v_unused_3444_; 
v_unused_3440_ = lean_ctor_get(v___x_3352_, 4);
lean_dec(v_unused_3440_);
v_unused_3441_ = lean_ctor_get(v___x_3352_, 3);
lean_dec(v_unused_3441_);
v_unused_3442_ = lean_ctor_get(v___x_3352_, 2);
lean_dec(v_unused_3442_);
v_unused_3443_ = lean_ctor_get(v___x_3352_, 1);
lean_dec(v_unused_3443_);
v_unused_3444_ = lean_ctor_get(v___x_3352_, 0);
lean_dec(v_unused_3444_);
v___x_3369_ = v___x_3352_;
v_isShared_3370_ = v_isSharedCheck_3439_;
goto v_resetjp_3368_;
}
else
{
lean_dec(v___x_3352_);
v___x_3369_ = lean_box(0);
v_isShared_3370_ = v_isSharedCheck_3439_;
goto v_resetjp_3368_;
}
v_resetjp_3368_:
{
if (lean_obj_tag(v_l_3357_) == 0)
{
if (lean_obj_tag(v_r_3358_) == 0)
{
lean_object* v_size_3371_; lean_object* v_size_3372_; lean_object* v_k_3373_; lean_object* v_v_3374_; lean_object* v_l_3375_; lean_object* v_r_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; uint8_t v___x_3379_; 
v_size_3371_ = lean_ctor_get(v_l_3357_, 0);
v_size_3372_ = lean_ctor_get(v_r_3358_, 0);
v_k_3373_ = lean_ctor_get(v_r_3358_, 1);
v_v_3374_ = lean_ctor_get(v_r_3358_, 2);
v_l_3375_ = lean_ctor_get(v_r_3358_, 3);
v_r_3376_ = lean_ctor_get(v_r_3358_, 4);
v___x_3377_ = lean_unsigned_to_nat(2u);
v___x_3378_ = lean_nat_mul(v___x_3377_, v_size_3371_);
v___x_3379_ = lean_nat_dec_lt(v_size_3372_, v___x_3378_);
lean_dec(v___x_3378_);
if (v___x_3379_ == 0)
{
lean_object* v___x_3381_; uint8_t v_isShared_3382_; uint8_t v_isSharedCheck_3409_; 
lean_inc(v_r_3376_);
lean_inc(v_l_3375_);
lean_inc(v_v_3374_);
lean_inc(v_k_3373_);
v_isSharedCheck_3409_ = !lean_is_exclusive(v_r_3358_);
if (v_isSharedCheck_3409_ == 0)
{
lean_object* v_unused_3410_; lean_object* v_unused_3411_; lean_object* v_unused_3412_; lean_object* v_unused_3413_; lean_object* v_unused_3414_; 
v_unused_3410_ = lean_ctor_get(v_r_3358_, 4);
lean_dec(v_unused_3410_);
v_unused_3411_ = lean_ctor_get(v_r_3358_, 3);
lean_dec(v_unused_3411_);
v_unused_3412_ = lean_ctor_get(v_r_3358_, 2);
lean_dec(v_unused_3412_);
v_unused_3413_ = lean_ctor_get(v_r_3358_, 1);
lean_dec(v_unused_3413_);
v_unused_3414_ = lean_ctor_get(v_r_3358_, 0);
lean_dec(v_unused_3414_);
v___x_3381_ = v_r_3358_;
v_isShared_3382_ = v_isSharedCheck_3409_;
goto v_resetjp_3380_;
}
else
{
lean_dec(v_r_3358_);
v___x_3381_ = lean_box(0);
v_isShared_3382_ = v_isSharedCheck_3409_;
goto v_resetjp_3380_;
}
v_resetjp_3380_:
{
lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___y_3387_; lean_object* v___y_3388_; lean_object* v___y_3389_; lean_object* v___x_3397_; lean_object* v___y_3399_; 
v___x_3383_ = lean_unsigned_to_nat(1u);
v___x_3384_ = lean_nat_add(v___x_3383_, v_size_3354_);
lean_dec(v_size_3354_);
v___x_3385_ = lean_nat_add(v___x_3384_, v_size_3353_);
lean_dec(v___x_3384_);
v___x_3397_ = lean_nat_add(v___x_3383_, v_size_3371_);
if (lean_obj_tag(v_l_3375_) == 0)
{
lean_object* v_size_3407_; 
v_size_3407_ = lean_ctor_get(v_l_3375_, 0);
lean_inc(v_size_3407_);
v___y_3399_ = v_size_3407_;
goto v___jp_3398_;
}
else
{
lean_object* v___x_3408_; 
v___x_3408_ = lean_unsigned_to_nat(0u);
v___y_3399_ = v___x_3408_;
goto v___jp_3398_;
}
v___jp_3386_:
{
lean_object* v___x_3390_; lean_object* v___x_3392_; 
v___x_3390_ = lean_nat_add(v___y_3387_, v___y_3389_);
lean_dec(v___y_3389_);
lean_dec(v___y_3387_);
if (v_isShared_3382_ == 0)
{
lean_ctor_set(v___x_3381_, 4, v_r_3347_);
lean_ctor_set(v___x_3381_, 3, v_r_3376_);
lean_ctor_set(v___x_3381_, 2, v_v_3345_);
lean_ctor_set(v___x_3381_, 1, v_k_3344_);
lean_ctor_set(v___x_3381_, 0, v___x_3390_);
v___x_3392_ = v___x_3381_;
goto v_reusejp_3391_;
}
else
{
lean_object* v_reuseFailAlloc_3396_; 
v_reuseFailAlloc_3396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3396_, 0, v___x_3390_);
lean_ctor_set(v_reuseFailAlloc_3396_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3396_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3396_, 3, v_r_3376_);
lean_ctor_set(v_reuseFailAlloc_3396_, 4, v_r_3347_);
v___x_3392_ = v_reuseFailAlloc_3396_;
goto v_reusejp_3391_;
}
v_reusejp_3391_:
{
lean_object* v___x_3394_; 
if (v_isShared_3370_ == 0)
{
lean_ctor_set(v___x_3369_, 4, v___x_3392_);
lean_ctor_set(v___x_3369_, 3, v___y_3388_);
lean_ctor_set(v___x_3369_, 2, v_v_3374_);
lean_ctor_set(v___x_3369_, 1, v_k_3373_);
lean_ctor_set(v___x_3369_, 0, v___x_3385_);
v___x_3394_ = v___x_3369_;
goto v_reusejp_3393_;
}
else
{
lean_object* v_reuseFailAlloc_3395_; 
v_reuseFailAlloc_3395_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3395_, 0, v___x_3385_);
lean_ctor_set(v_reuseFailAlloc_3395_, 1, v_k_3373_);
lean_ctor_set(v_reuseFailAlloc_3395_, 2, v_v_3374_);
lean_ctor_set(v_reuseFailAlloc_3395_, 3, v___y_3388_);
lean_ctor_set(v_reuseFailAlloc_3395_, 4, v___x_3392_);
v___x_3394_ = v_reuseFailAlloc_3395_;
goto v_reusejp_3393_;
}
v_reusejp_3393_:
{
return v___x_3394_;
}
}
}
v___jp_3398_:
{
lean_object* v___x_3400_; lean_object* v___x_3402_; 
v___x_3400_ = lean_nat_add(v___x_3397_, v___y_3399_);
lean_dec(v___y_3399_);
lean_dec(v___x_3397_);
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 4, v_l_3375_);
lean_ctor_set(v___x_3349_, 3, v_l_3357_);
lean_ctor_set(v___x_3349_, 2, v_v_3356_);
lean_ctor_set(v___x_3349_, 1, v_k_3355_);
lean_ctor_set(v___x_3349_, 0, v___x_3400_);
v___x_3402_ = v___x_3349_;
goto v_reusejp_3401_;
}
else
{
lean_object* v_reuseFailAlloc_3406_; 
v_reuseFailAlloc_3406_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3406_, 0, v___x_3400_);
lean_ctor_set(v_reuseFailAlloc_3406_, 1, v_k_3355_);
lean_ctor_set(v_reuseFailAlloc_3406_, 2, v_v_3356_);
lean_ctor_set(v_reuseFailAlloc_3406_, 3, v_l_3357_);
lean_ctor_set(v_reuseFailAlloc_3406_, 4, v_l_3375_);
v___x_3402_ = v_reuseFailAlloc_3406_;
goto v_reusejp_3401_;
}
v_reusejp_3401_:
{
lean_object* v___x_3403_; 
v___x_3403_ = lean_nat_add(v___x_3383_, v_size_3353_);
if (lean_obj_tag(v_r_3376_) == 0)
{
lean_object* v_size_3404_; 
v_size_3404_ = lean_ctor_get(v_r_3376_, 0);
lean_inc(v_size_3404_);
v___y_3387_ = v___x_3403_;
v___y_3388_ = v___x_3402_;
v___y_3389_ = v_size_3404_;
goto v___jp_3386_;
}
else
{
lean_object* v___x_3405_; 
v___x_3405_ = lean_unsigned_to_nat(0u);
v___y_3387_ = v___x_3403_;
v___y_3388_ = v___x_3402_;
v___y_3389_ = v___x_3405_;
goto v___jp_3386_;
}
}
}
}
}
else
{
lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3421_; 
lean_del_object(v___x_3349_);
v___x_3415_ = lean_unsigned_to_nat(1u);
v___x_3416_ = lean_nat_add(v___x_3415_, v_size_3354_);
lean_dec(v_size_3354_);
v___x_3417_ = lean_nat_add(v___x_3416_, v_size_3353_);
lean_dec(v___x_3416_);
v___x_3418_ = lean_nat_add(v___x_3415_, v_size_3353_);
v___x_3419_ = lean_nat_add(v___x_3418_, v_size_3372_);
lean_dec(v___x_3418_);
lean_inc_ref(v_r_3347_);
if (v_isShared_3370_ == 0)
{
lean_ctor_set(v___x_3369_, 4, v_r_3347_);
lean_ctor_set(v___x_3369_, 3, v_r_3358_);
lean_ctor_set(v___x_3369_, 2, v_v_3345_);
lean_ctor_set(v___x_3369_, 1, v_k_3344_);
lean_ctor_set(v___x_3369_, 0, v___x_3419_);
v___x_3421_ = v___x_3369_;
goto v_reusejp_3420_;
}
else
{
lean_object* v_reuseFailAlloc_3434_; 
v_reuseFailAlloc_3434_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3434_, 0, v___x_3419_);
lean_ctor_set(v_reuseFailAlloc_3434_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3434_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3434_, 3, v_r_3358_);
lean_ctor_set(v_reuseFailAlloc_3434_, 4, v_r_3347_);
v___x_3421_ = v_reuseFailAlloc_3434_;
goto v_reusejp_3420_;
}
v_reusejp_3420_:
{
lean_object* v___x_3423_; uint8_t v_isShared_3424_; uint8_t v_isSharedCheck_3428_; 
v_isSharedCheck_3428_ = !lean_is_exclusive(v_r_3347_);
if (v_isSharedCheck_3428_ == 0)
{
lean_object* v_unused_3429_; lean_object* v_unused_3430_; lean_object* v_unused_3431_; lean_object* v_unused_3432_; lean_object* v_unused_3433_; 
v_unused_3429_ = lean_ctor_get(v_r_3347_, 4);
lean_dec(v_unused_3429_);
v_unused_3430_ = lean_ctor_get(v_r_3347_, 3);
lean_dec(v_unused_3430_);
v_unused_3431_ = lean_ctor_get(v_r_3347_, 2);
lean_dec(v_unused_3431_);
v_unused_3432_ = lean_ctor_get(v_r_3347_, 1);
lean_dec(v_unused_3432_);
v_unused_3433_ = lean_ctor_get(v_r_3347_, 0);
lean_dec(v_unused_3433_);
v___x_3423_ = v_r_3347_;
v_isShared_3424_ = v_isSharedCheck_3428_;
goto v_resetjp_3422_;
}
else
{
lean_dec(v_r_3347_);
v___x_3423_ = lean_box(0);
v_isShared_3424_ = v_isSharedCheck_3428_;
goto v_resetjp_3422_;
}
v_resetjp_3422_:
{
lean_object* v___x_3426_; 
if (v_isShared_3424_ == 0)
{
lean_ctor_set(v___x_3423_, 4, v___x_3421_);
lean_ctor_set(v___x_3423_, 3, v_l_3357_);
lean_ctor_set(v___x_3423_, 2, v_v_3356_);
lean_ctor_set(v___x_3423_, 1, v_k_3355_);
lean_ctor_set(v___x_3423_, 0, v___x_3417_);
v___x_3426_ = v___x_3423_;
goto v_reusejp_3425_;
}
else
{
lean_object* v_reuseFailAlloc_3427_; 
v_reuseFailAlloc_3427_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3427_, 0, v___x_3417_);
lean_ctor_set(v_reuseFailAlloc_3427_, 1, v_k_3355_);
lean_ctor_set(v_reuseFailAlloc_3427_, 2, v_v_3356_);
lean_ctor_set(v_reuseFailAlloc_3427_, 3, v_l_3357_);
lean_ctor_set(v_reuseFailAlloc_3427_, 4, v___x_3421_);
v___x_3426_ = v_reuseFailAlloc_3427_;
goto v_reusejp_3425_;
}
v_reusejp_3425_:
{
return v___x_3426_;
}
}
}
}
}
else
{
lean_object* v___x_3435_; lean_object* v___x_3436_; 
lean_dec_ref_known(v_l_3357_, 5);
lean_del_object(v___x_3369_);
lean_dec(v_v_3356_);
lean_dec(v_k_3355_);
lean_dec(v_size_3354_);
lean_dec_ref_known(v_r_3347_, 5);
lean_del_object(v___x_3349_);
lean_dec(v_v_3345_);
lean_dec(v_k_3344_);
v___x_3435_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3);
v___x_3436_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3435_);
return v___x_3436_;
}
}
else
{
lean_object* v___x_3437_; lean_object* v___x_3438_; 
lean_del_object(v___x_3369_);
lean_dec(v_r_3358_);
lean_dec(v_v_3356_);
lean_dec(v_k_3355_);
lean_dec(v_size_3354_);
lean_dec_ref_known(v_r_3347_, 5);
lean_del_object(v___x_3349_);
lean_dec(v_v_3345_);
lean_dec(v_k_3344_);
v___x_3437_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4);
v___x_3438_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3437_);
return v___x_3438_;
}
}
}
}
else
{
lean_object* v_size_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3449_; 
v_size_3445_ = lean_ctor_get(v_r_3347_, 0);
v___x_3446_ = lean_unsigned_to_nat(1u);
v___x_3447_ = lean_nat_add(v___x_3446_, v_size_3445_);
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 3, v___x_3352_);
lean_ctor_set(v___x_3349_, 0, v___x_3447_);
v___x_3449_ = v___x_3349_;
goto v_reusejp_3448_;
}
else
{
lean_object* v_reuseFailAlloc_3450_; 
v_reuseFailAlloc_3450_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3450_, 0, v___x_3447_);
lean_ctor_set(v_reuseFailAlloc_3450_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3450_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3450_, 3, v___x_3352_);
lean_ctor_set(v_reuseFailAlloc_3450_, 4, v_r_3347_);
v___x_3449_ = v_reuseFailAlloc_3450_;
goto v_reusejp_3448_;
}
v_reusejp_3448_:
{
return v___x_3449_;
}
}
}
else
{
if (lean_obj_tag(v___x_3352_) == 0)
{
lean_object* v_l_3451_; 
v_l_3451_ = lean_ctor_get(v___x_3352_, 3);
if (lean_obj_tag(v_l_3451_) == 0)
{
lean_object* v_r_3452_; 
lean_inc_ref(v_l_3451_);
v_r_3452_ = lean_ctor_get(v___x_3352_, 4);
lean_inc(v_r_3452_);
if (lean_obj_tag(v_r_3452_) == 0)
{
lean_object* v_size_3453_; lean_object* v_k_3454_; lean_object* v_v_3455_; lean_object* v___x_3457_; uint8_t v_isShared_3458_; uint8_t v_isSharedCheck_3469_; 
v_size_3453_ = lean_ctor_get(v___x_3352_, 0);
v_k_3454_ = lean_ctor_get(v___x_3352_, 1);
v_v_3455_ = lean_ctor_get(v___x_3352_, 2);
v_isSharedCheck_3469_ = !lean_is_exclusive(v___x_3352_);
if (v_isSharedCheck_3469_ == 0)
{
lean_object* v_unused_3470_; lean_object* v_unused_3471_; 
v_unused_3470_ = lean_ctor_get(v___x_3352_, 4);
lean_dec(v_unused_3470_);
v_unused_3471_ = lean_ctor_get(v___x_3352_, 3);
lean_dec(v_unused_3471_);
v___x_3457_ = v___x_3352_;
v_isShared_3458_ = v_isSharedCheck_3469_;
goto v_resetjp_3456_;
}
else
{
lean_inc(v_v_3455_);
lean_inc(v_k_3454_);
lean_inc(v_size_3453_);
lean_dec(v___x_3352_);
v___x_3457_ = lean_box(0);
v_isShared_3458_ = v_isSharedCheck_3469_;
goto v_resetjp_3456_;
}
v_resetjp_3456_:
{
lean_object* v_size_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3464_; 
v_size_3459_ = lean_ctor_get(v_r_3452_, 0);
v___x_3460_ = lean_unsigned_to_nat(1u);
v___x_3461_ = lean_nat_add(v___x_3460_, v_size_3453_);
lean_dec(v_size_3453_);
v___x_3462_ = lean_nat_add(v___x_3460_, v_size_3459_);
if (v_isShared_3458_ == 0)
{
lean_ctor_set(v___x_3457_, 4, v_r_3347_);
lean_ctor_set(v___x_3457_, 3, v_r_3452_);
lean_ctor_set(v___x_3457_, 2, v_v_3345_);
lean_ctor_set(v___x_3457_, 1, v_k_3344_);
lean_ctor_set(v___x_3457_, 0, v___x_3462_);
v___x_3464_ = v___x_3457_;
goto v_reusejp_3463_;
}
else
{
lean_object* v_reuseFailAlloc_3468_; 
v_reuseFailAlloc_3468_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3468_, 0, v___x_3462_);
lean_ctor_set(v_reuseFailAlloc_3468_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3468_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3468_, 3, v_r_3452_);
lean_ctor_set(v_reuseFailAlloc_3468_, 4, v_r_3347_);
v___x_3464_ = v_reuseFailAlloc_3468_;
goto v_reusejp_3463_;
}
v_reusejp_3463_:
{
lean_object* v___x_3466_; 
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 4, v___x_3464_);
lean_ctor_set(v___x_3349_, 3, v_l_3451_);
lean_ctor_set(v___x_3349_, 2, v_v_3455_);
lean_ctor_set(v___x_3349_, 1, v_k_3454_);
lean_ctor_set(v___x_3349_, 0, v___x_3461_);
v___x_3466_ = v___x_3349_;
goto v_reusejp_3465_;
}
else
{
lean_object* v_reuseFailAlloc_3467_; 
v_reuseFailAlloc_3467_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3467_, 0, v___x_3461_);
lean_ctor_set(v_reuseFailAlloc_3467_, 1, v_k_3454_);
lean_ctor_set(v_reuseFailAlloc_3467_, 2, v_v_3455_);
lean_ctor_set(v_reuseFailAlloc_3467_, 3, v_l_3451_);
lean_ctor_set(v_reuseFailAlloc_3467_, 4, v___x_3464_);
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
else
{
lean_object* v_k_3472_; lean_object* v_v_3473_; lean_object* v___x_3475_; uint8_t v_isShared_3476_; uint8_t v_isSharedCheck_3485_; 
v_k_3472_ = lean_ctor_get(v___x_3352_, 1);
v_v_3473_ = lean_ctor_get(v___x_3352_, 2);
v_isSharedCheck_3485_ = !lean_is_exclusive(v___x_3352_);
if (v_isSharedCheck_3485_ == 0)
{
lean_object* v_unused_3486_; lean_object* v_unused_3487_; lean_object* v_unused_3488_; 
v_unused_3486_ = lean_ctor_get(v___x_3352_, 4);
lean_dec(v_unused_3486_);
v_unused_3487_ = lean_ctor_get(v___x_3352_, 3);
lean_dec(v_unused_3487_);
v_unused_3488_ = lean_ctor_get(v___x_3352_, 0);
lean_dec(v_unused_3488_);
v___x_3475_ = v___x_3352_;
v_isShared_3476_ = v_isSharedCheck_3485_;
goto v_resetjp_3474_;
}
else
{
lean_inc(v_v_3473_);
lean_inc(v_k_3472_);
lean_dec(v___x_3352_);
v___x_3475_ = lean_box(0);
v_isShared_3476_ = v_isSharedCheck_3485_;
goto v_resetjp_3474_;
}
v_resetjp_3474_:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3480_; 
v___x_3477_ = lean_unsigned_to_nat(3u);
v___x_3478_ = lean_unsigned_to_nat(1u);
if (v_isShared_3476_ == 0)
{
lean_ctor_set(v___x_3475_, 3, v_r_3452_);
lean_ctor_set(v___x_3475_, 2, v_v_3345_);
lean_ctor_set(v___x_3475_, 1, v_k_3344_);
lean_ctor_set(v___x_3475_, 0, v___x_3478_);
v___x_3480_ = v___x_3475_;
goto v_reusejp_3479_;
}
else
{
lean_object* v_reuseFailAlloc_3484_; 
v_reuseFailAlloc_3484_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3484_, 0, v___x_3478_);
lean_ctor_set(v_reuseFailAlloc_3484_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3484_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3484_, 3, v_r_3452_);
lean_ctor_set(v_reuseFailAlloc_3484_, 4, v_r_3452_);
v___x_3480_ = v_reuseFailAlloc_3484_;
goto v_reusejp_3479_;
}
v_reusejp_3479_:
{
lean_object* v___x_3482_; 
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 4, v___x_3480_);
lean_ctor_set(v___x_3349_, 3, v_l_3451_);
lean_ctor_set(v___x_3349_, 2, v_v_3473_);
lean_ctor_set(v___x_3349_, 1, v_k_3472_);
lean_ctor_set(v___x_3349_, 0, v___x_3477_);
v___x_3482_ = v___x_3349_;
goto v_reusejp_3481_;
}
else
{
lean_object* v_reuseFailAlloc_3483_; 
v_reuseFailAlloc_3483_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3483_, 0, v___x_3477_);
lean_ctor_set(v_reuseFailAlloc_3483_, 1, v_k_3472_);
lean_ctor_set(v_reuseFailAlloc_3483_, 2, v_v_3473_);
lean_ctor_set(v_reuseFailAlloc_3483_, 3, v_l_3451_);
lean_ctor_set(v_reuseFailAlloc_3483_, 4, v___x_3480_);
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
}
else
{
lean_object* v_r_3489_; 
v_r_3489_ = lean_ctor_get(v___x_3352_, 4);
lean_inc(v_r_3489_);
if (lean_obj_tag(v_r_3489_) == 0)
{
lean_object* v_k_3490_; lean_object* v_v_3491_; lean_object* v___x_3493_; uint8_t v_isShared_3494_; uint8_t v_isSharedCheck_3515_; 
lean_inc(v_l_3451_);
v_k_3490_ = lean_ctor_get(v___x_3352_, 1);
v_v_3491_ = lean_ctor_get(v___x_3352_, 2);
v_isSharedCheck_3515_ = !lean_is_exclusive(v___x_3352_);
if (v_isSharedCheck_3515_ == 0)
{
lean_object* v_unused_3516_; lean_object* v_unused_3517_; lean_object* v_unused_3518_; 
v_unused_3516_ = lean_ctor_get(v___x_3352_, 4);
lean_dec(v_unused_3516_);
v_unused_3517_ = lean_ctor_get(v___x_3352_, 3);
lean_dec(v_unused_3517_);
v_unused_3518_ = lean_ctor_get(v___x_3352_, 0);
lean_dec(v_unused_3518_);
v___x_3493_ = v___x_3352_;
v_isShared_3494_ = v_isSharedCheck_3515_;
goto v_resetjp_3492_;
}
else
{
lean_inc(v_v_3491_);
lean_inc(v_k_3490_);
lean_dec(v___x_3352_);
v___x_3493_ = lean_box(0);
v_isShared_3494_ = v_isSharedCheck_3515_;
goto v_resetjp_3492_;
}
v_resetjp_3492_:
{
lean_object* v_k_3495_; lean_object* v_v_3496_; lean_object* v___x_3498_; uint8_t v_isShared_3499_; uint8_t v_isSharedCheck_3511_; 
v_k_3495_ = lean_ctor_get(v_r_3489_, 1);
v_v_3496_ = lean_ctor_get(v_r_3489_, 2);
v_isSharedCheck_3511_ = !lean_is_exclusive(v_r_3489_);
if (v_isSharedCheck_3511_ == 0)
{
lean_object* v_unused_3512_; lean_object* v_unused_3513_; lean_object* v_unused_3514_; 
v_unused_3512_ = lean_ctor_get(v_r_3489_, 4);
lean_dec(v_unused_3512_);
v_unused_3513_ = lean_ctor_get(v_r_3489_, 3);
lean_dec(v_unused_3513_);
v_unused_3514_ = lean_ctor_get(v_r_3489_, 0);
lean_dec(v_unused_3514_);
v___x_3498_ = v_r_3489_;
v_isShared_3499_ = v_isSharedCheck_3511_;
goto v_resetjp_3497_;
}
else
{
lean_inc(v_v_3496_);
lean_inc(v_k_3495_);
lean_dec(v_r_3489_);
v___x_3498_ = lean_box(0);
v_isShared_3499_ = v_isSharedCheck_3511_;
goto v_resetjp_3497_;
}
v_resetjp_3497_:
{
lean_object* v___x_3500_; lean_object* v___x_3501_; lean_object* v___x_3503_; 
v___x_3500_ = lean_unsigned_to_nat(3u);
v___x_3501_ = lean_unsigned_to_nat(1u);
if (v_isShared_3499_ == 0)
{
lean_ctor_set(v___x_3498_, 4, v_l_3451_);
lean_ctor_set(v___x_3498_, 3, v_l_3451_);
lean_ctor_set(v___x_3498_, 2, v_v_3491_);
lean_ctor_set(v___x_3498_, 1, v_k_3490_);
lean_ctor_set(v___x_3498_, 0, v___x_3501_);
v___x_3503_ = v___x_3498_;
goto v_reusejp_3502_;
}
else
{
lean_object* v_reuseFailAlloc_3510_; 
v_reuseFailAlloc_3510_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3510_, 0, v___x_3501_);
lean_ctor_set(v_reuseFailAlloc_3510_, 1, v_k_3490_);
lean_ctor_set(v_reuseFailAlloc_3510_, 2, v_v_3491_);
lean_ctor_set(v_reuseFailAlloc_3510_, 3, v_l_3451_);
lean_ctor_set(v_reuseFailAlloc_3510_, 4, v_l_3451_);
v___x_3503_ = v_reuseFailAlloc_3510_;
goto v_reusejp_3502_;
}
v_reusejp_3502_:
{
lean_object* v___x_3505_; 
if (v_isShared_3494_ == 0)
{
lean_ctor_set(v___x_3493_, 4, v_l_3451_);
lean_ctor_set(v___x_3493_, 2, v_v_3345_);
lean_ctor_set(v___x_3493_, 1, v_k_3344_);
lean_ctor_set(v___x_3493_, 0, v___x_3501_);
v___x_3505_ = v___x_3493_;
goto v_reusejp_3504_;
}
else
{
lean_object* v_reuseFailAlloc_3509_; 
v_reuseFailAlloc_3509_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3509_, 0, v___x_3501_);
lean_ctor_set(v_reuseFailAlloc_3509_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3509_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3509_, 3, v_l_3451_);
lean_ctor_set(v_reuseFailAlloc_3509_, 4, v_l_3451_);
v___x_3505_ = v_reuseFailAlloc_3509_;
goto v_reusejp_3504_;
}
v_reusejp_3504_:
{
lean_object* v___x_3507_; 
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 4, v___x_3505_);
lean_ctor_set(v___x_3349_, 3, v___x_3503_);
lean_ctor_set(v___x_3349_, 2, v_v_3496_);
lean_ctor_set(v___x_3349_, 1, v_k_3495_);
lean_ctor_set(v___x_3349_, 0, v___x_3500_);
v___x_3507_ = v___x_3349_;
goto v_reusejp_3506_;
}
else
{
lean_object* v_reuseFailAlloc_3508_; 
v_reuseFailAlloc_3508_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3508_, 0, v___x_3500_);
lean_ctor_set(v_reuseFailAlloc_3508_, 1, v_k_3495_);
lean_ctor_set(v_reuseFailAlloc_3508_, 2, v_v_3496_);
lean_ctor_set(v_reuseFailAlloc_3508_, 3, v___x_3503_);
lean_ctor_set(v_reuseFailAlloc_3508_, 4, v___x_3505_);
v___x_3507_ = v_reuseFailAlloc_3508_;
goto v_reusejp_3506_;
}
v_reusejp_3506_:
{
return v___x_3507_;
}
}
}
}
}
}
else
{
lean_object* v___x_3519_; lean_object* v___x_3521_; 
v___x_3519_ = lean_unsigned_to_nat(2u);
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 4, v_r_3489_);
lean_ctor_set(v___x_3349_, 3, v___x_3352_);
lean_ctor_set(v___x_3349_, 0, v___x_3519_);
v___x_3521_ = v___x_3349_;
goto v_reusejp_3520_;
}
else
{
lean_object* v_reuseFailAlloc_3522_; 
v_reuseFailAlloc_3522_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3522_, 0, v___x_3519_);
lean_ctor_set(v_reuseFailAlloc_3522_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3522_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3522_, 3, v___x_3352_);
lean_ctor_set(v_reuseFailAlloc_3522_, 4, v_r_3489_);
v___x_3521_ = v_reuseFailAlloc_3522_;
goto v_reusejp_3520_;
}
v_reusejp_3520_:
{
return v___x_3521_;
}
}
}
}
else
{
lean_object* v___x_3523_; lean_object* v___x_3525_; 
v___x_3523_ = lean_unsigned_to_nat(1u);
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 4, v___x_3352_);
lean_ctor_set(v___x_3349_, 3, v___x_3352_);
lean_ctor_set(v___x_3349_, 0, v___x_3523_);
v___x_3525_ = v___x_3349_;
goto v_reusejp_3524_;
}
else
{
lean_object* v_reuseFailAlloc_3526_; 
v_reuseFailAlloc_3526_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3526_, 0, v___x_3523_);
lean_ctor_set(v_reuseFailAlloc_3526_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3526_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3526_, 3, v___x_3352_);
lean_ctor_set(v_reuseFailAlloc_3526_, 4, v___x_3352_);
v___x_3525_ = v_reuseFailAlloc_3526_;
goto v_reusejp_3524_;
}
v_reusejp_3524_:
{
return v___x_3525_;
}
}
}
}
case 1:
{
lean_object* v___x_3528_; 
lean_dec(v_v_3345_);
lean_dec(v_k_3344_);
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 2, v_v_3341_);
lean_ctor_set(v___x_3349_, 1, v_k_3340_);
v___x_3528_ = v___x_3349_;
goto v_reusejp_3527_;
}
else
{
lean_object* v_reuseFailAlloc_3529_; 
v_reuseFailAlloc_3529_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3529_, 0, v_size_3343_);
lean_ctor_set(v_reuseFailAlloc_3529_, 1, v_k_3340_);
lean_ctor_set(v_reuseFailAlloc_3529_, 2, v_v_3341_);
lean_ctor_set(v_reuseFailAlloc_3529_, 3, v_l_3346_);
lean_ctor_set(v_reuseFailAlloc_3529_, 4, v_r_3347_);
v___x_3528_ = v_reuseFailAlloc_3529_;
goto v_reusejp_3527_;
}
v_reusejp_3527_:
{
return v___x_3528_;
}
}
default: 
{
lean_object* v___x_3530_; 
lean_dec(v_size_3343_);
v___x_3530_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_3340_, v_v_3341_, v_r_3347_);
if (lean_obj_tag(v_l_3346_) == 0)
{
if (lean_obj_tag(v___x_3530_) == 0)
{
lean_object* v_size_3531_; lean_object* v_size_3532_; lean_object* v_k_3533_; lean_object* v_v_3534_; lean_object* v_l_3535_; lean_object* v_r_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; uint8_t v___x_3539_; 
v_size_3531_ = lean_ctor_get(v_l_3346_, 0);
v_size_3532_ = lean_ctor_get(v___x_3530_, 0);
v_k_3533_ = lean_ctor_get(v___x_3530_, 1);
v_v_3534_ = lean_ctor_get(v___x_3530_, 2);
v_l_3535_ = lean_ctor_get(v___x_3530_, 3);
lean_inc(v_l_3535_);
v_r_3536_ = lean_ctor_get(v___x_3530_, 4);
v___x_3537_ = lean_unsigned_to_nat(3u);
v___x_3538_ = lean_nat_mul(v___x_3537_, v_size_3531_);
v___x_3539_ = lean_nat_dec_lt(v___x_3538_, v_size_3532_);
lean_dec(v___x_3538_);
if (v___x_3539_ == 0)
{
lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3544_; 
lean_dec(v_l_3535_);
v___x_3540_ = lean_unsigned_to_nat(1u);
v___x_3541_ = lean_nat_add(v___x_3540_, v_size_3531_);
v___x_3542_ = lean_nat_add(v___x_3541_, v_size_3532_);
lean_dec(v___x_3541_);
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 4, v___x_3530_);
lean_ctor_set(v___x_3349_, 0, v___x_3542_);
v___x_3544_ = v___x_3349_;
goto v_reusejp_3543_;
}
else
{
lean_object* v_reuseFailAlloc_3545_; 
v_reuseFailAlloc_3545_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3545_, 0, v___x_3542_);
lean_ctor_set(v_reuseFailAlloc_3545_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3545_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3545_, 3, v_l_3346_);
lean_ctor_set(v_reuseFailAlloc_3545_, 4, v___x_3530_);
v___x_3544_ = v_reuseFailAlloc_3545_;
goto v_reusejp_3543_;
}
v_reusejp_3543_:
{
return v___x_3544_;
}
}
else
{
lean_object* v___x_3547_; uint8_t v_isShared_3548_; uint8_t v_isSharedCheck_3615_; 
lean_inc(v_r_3536_);
lean_inc(v_v_3534_);
lean_inc(v_k_3533_);
lean_inc(v_size_3532_);
v_isSharedCheck_3615_ = !lean_is_exclusive(v___x_3530_);
if (v_isSharedCheck_3615_ == 0)
{
lean_object* v_unused_3616_; lean_object* v_unused_3617_; lean_object* v_unused_3618_; lean_object* v_unused_3619_; lean_object* v_unused_3620_; 
v_unused_3616_ = lean_ctor_get(v___x_3530_, 4);
lean_dec(v_unused_3616_);
v_unused_3617_ = lean_ctor_get(v___x_3530_, 3);
lean_dec(v_unused_3617_);
v_unused_3618_ = lean_ctor_get(v___x_3530_, 2);
lean_dec(v_unused_3618_);
v_unused_3619_ = lean_ctor_get(v___x_3530_, 1);
lean_dec(v_unused_3619_);
v_unused_3620_ = lean_ctor_get(v___x_3530_, 0);
lean_dec(v_unused_3620_);
v___x_3547_ = v___x_3530_;
v_isShared_3548_ = v_isSharedCheck_3615_;
goto v_resetjp_3546_;
}
else
{
lean_dec(v___x_3530_);
v___x_3547_ = lean_box(0);
v_isShared_3548_ = v_isSharedCheck_3615_;
goto v_resetjp_3546_;
}
v_resetjp_3546_:
{
if (lean_obj_tag(v_l_3535_) == 0)
{
if (lean_obj_tag(v_r_3536_) == 0)
{
lean_object* v_size_3549_; lean_object* v_k_3550_; lean_object* v_v_3551_; lean_object* v_l_3552_; lean_object* v_r_3553_; lean_object* v_size_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; uint8_t v___x_3557_; 
v_size_3549_ = lean_ctor_get(v_l_3535_, 0);
v_k_3550_ = lean_ctor_get(v_l_3535_, 1);
v_v_3551_ = lean_ctor_get(v_l_3535_, 2);
v_l_3552_ = lean_ctor_get(v_l_3535_, 3);
v_r_3553_ = lean_ctor_get(v_l_3535_, 4);
v_size_3554_ = lean_ctor_get(v_r_3536_, 0);
v___x_3555_ = lean_unsigned_to_nat(2u);
v___x_3556_ = lean_nat_mul(v___x_3555_, v_size_3554_);
v___x_3557_ = lean_nat_dec_lt(v_size_3549_, v___x_3556_);
lean_dec(v___x_3556_);
if (v___x_3557_ == 0)
{
lean_object* v___x_3559_; uint8_t v_isShared_3560_; uint8_t v_isSharedCheck_3586_; 
lean_inc(v_r_3553_);
lean_inc(v_l_3552_);
lean_inc(v_v_3551_);
lean_inc(v_k_3550_);
v_isSharedCheck_3586_ = !lean_is_exclusive(v_l_3535_);
if (v_isSharedCheck_3586_ == 0)
{
lean_object* v_unused_3587_; lean_object* v_unused_3588_; lean_object* v_unused_3589_; lean_object* v_unused_3590_; lean_object* v_unused_3591_; 
v_unused_3587_ = lean_ctor_get(v_l_3535_, 4);
lean_dec(v_unused_3587_);
v_unused_3588_ = lean_ctor_get(v_l_3535_, 3);
lean_dec(v_unused_3588_);
v_unused_3589_ = lean_ctor_get(v_l_3535_, 2);
lean_dec(v_unused_3589_);
v_unused_3590_ = lean_ctor_get(v_l_3535_, 1);
lean_dec(v_unused_3590_);
v_unused_3591_ = lean_ctor_get(v_l_3535_, 0);
lean_dec(v_unused_3591_);
v___x_3559_ = v_l_3535_;
v_isShared_3560_ = v_isSharedCheck_3586_;
goto v_resetjp_3558_;
}
else
{
lean_dec(v_l_3535_);
v___x_3559_ = lean_box(0);
v_isShared_3560_ = v_isSharedCheck_3586_;
goto v_resetjp_3558_;
}
v_resetjp_3558_:
{
lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___y_3565_; lean_object* v___y_3566_; lean_object* v___y_3567_; lean_object* v___y_3576_; 
v___x_3561_ = lean_unsigned_to_nat(1u);
v___x_3562_ = lean_nat_add(v___x_3561_, v_size_3531_);
v___x_3563_ = lean_nat_add(v___x_3562_, v_size_3532_);
lean_dec(v_size_3532_);
if (lean_obj_tag(v_l_3552_) == 0)
{
lean_object* v_size_3584_; 
v_size_3584_ = lean_ctor_get(v_l_3552_, 0);
lean_inc(v_size_3584_);
v___y_3576_ = v_size_3584_;
goto v___jp_3575_;
}
else
{
lean_object* v___x_3585_; 
v___x_3585_ = lean_unsigned_to_nat(0u);
v___y_3576_ = v___x_3585_;
goto v___jp_3575_;
}
v___jp_3564_:
{
lean_object* v___x_3568_; lean_object* v___x_3570_; 
v___x_3568_ = lean_nat_add(v___y_3565_, v___y_3567_);
lean_dec(v___y_3567_);
lean_dec(v___y_3565_);
if (v_isShared_3560_ == 0)
{
lean_ctor_set(v___x_3559_, 4, v_r_3536_);
lean_ctor_set(v___x_3559_, 3, v_r_3553_);
lean_ctor_set(v___x_3559_, 2, v_v_3534_);
lean_ctor_set(v___x_3559_, 1, v_k_3533_);
lean_ctor_set(v___x_3559_, 0, v___x_3568_);
v___x_3570_ = v___x_3559_;
goto v_reusejp_3569_;
}
else
{
lean_object* v_reuseFailAlloc_3574_; 
v_reuseFailAlloc_3574_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3574_, 0, v___x_3568_);
lean_ctor_set(v_reuseFailAlloc_3574_, 1, v_k_3533_);
lean_ctor_set(v_reuseFailAlloc_3574_, 2, v_v_3534_);
lean_ctor_set(v_reuseFailAlloc_3574_, 3, v_r_3553_);
lean_ctor_set(v_reuseFailAlloc_3574_, 4, v_r_3536_);
v___x_3570_ = v_reuseFailAlloc_3574_;
goto v_reusejp_3569_;
}
v_reusejp_3569_:
{
lean_object* v___x_3572_; 
if (v_isShared_3548_ == 0)
{
lean_ctor_set(v___x_3547_, 4, v___x_3570_);
lean_ctor_set(v___x_3547_, 3, v___y_3566_);
lean_ctor_set(v___x_3547_, 2, v_v_3551_);
lean_ctor_set(v___x_3547_, 1, v_k_3550_);
lean_ctor_set(v___x_3547_, 0, v___x_3563_);
v___x_3572_ = v___x_3547_;
goto v_reusejp_3571_;
}
else
{
lean_object* v_reuseFailAlloc_3573_; 
v_reuseFailAlloc_3573_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3573_, 0, v___x_3563_);
lean_ctor_set(v_reuseFailAlloc_3573_, 1, v_k_3550_);
lean_ctor_set(v_reuseFailAlloc_3573_, 2, v_v_3551_);
lean_ctor_set(v_reuseFailAlloc_3573_, 3, v___y_3566_);
lean_ctor_set(v_reuseFailAlloc_3573_, 4, v___x_3570_);
v___x_3572_ = v_reuseFailAlloc_3573_;
goto v_reusejp_3571_;
}
v_reusejp_3571_:
{
return v___x_3572_;
}
}
}
v___jp_3575_:
{
lean_object* v___x_3577_; lean_object* v___x_3579_; 
v___x_3577_ = lean_nat_add(v___x_3562_, v___y_3576_);
lean_dec(v___y_3576_);
lean_dec(v___x_3562_);
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 4, v_l_3552_);
lean_ctor_set(v___x_3349_, 0, v___x_3577_);
v___x_3579_ = v___x_3349_;
goto v_reusejp_3578_;
}
else
{
lean_object* v_reuseFailAlloc_3583_; 
v_reuseFailAlloc_3583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3583_, 0, v___x_3577_);
lean_ctor_set(v_reuseFailAlloc_3583_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3583_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3583_, 3, v_l_3346_);
lean_ctor_set(v_reuseFailAlloc_3583_, 4, v_l_3552_);
v___x_3579_ = v_reuseFailAlloc_3583_;
goto v_reusejp_3578_;
}
v_reusejp_3578_:
{
lean_object* v___x_3580_; 
v___x_3580_ = lean_nat_add(v___x_3561_, v_size_3554_);
if (lean_obj_tag(v_r_3553_) == 0)
{
lean_object* v_size_3581_; 
v_size_3581_ = lean_ctor_get(v_r_3553_, 0);
lean_inc(v_size_3581_);
v___y_3565_ = v___x_3580_;
v___y_3566_ = v___x_3579_;
v___y_3567_ = v_size_3581_;
goto v___jp_3564_;
}
else
{
lean_object* v___x_3582_; 
v___x_3582_ = lean_unsigned_to_nat(0u);
v___y_3565_ = v___x_3580_;
v___y_3566_ = v___x_3579_;
v___y_3567_ = v___x_3582_;
goto v___jp_3564_;
}
}
}
}
}
else
{
lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3597_; 
lean_del_object(v___x_3349_);
v___x_3592_ = lean_unsigned_to_nat(1u);
v___x_3593_ = lean_nat_add(v___x_3592_, v_size_3531_);
v___x_3594_ = lean_nat_add(v___x_3593_, v_size_3532_);
lean_dec(v_size_3532_);
v___x_3595_ = lean_nat_add(v___x_3593_, v_size_3549_);
lean_dec(v___x_3593_);
lean_inc_ref(v_l_3346_);
if (v_isShared_3548_ == 0)
{
lean_ctor_set(v___x_3547_, 4, v_l_3535_);
lean_ctor_set(v___x_3547_, 3, v_l_3346_);
lean_ctor_set(v___x_3547_, 2, v_v_3345_);
lean_ctor_set(v___x_3547_, 1, v_k_3344_);
lean_ctor_set(v___x_3547_, 0, v___x_3595_);
v___x_3597_ = v___x_3547_;
goto v_reusejp_3596_;
}
else
{
lean_object* v_reuseFailAlloc_3610_; 
v_reuseFailAlloc_3610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3610_, 0, v___x_3595_);
lean_ctor_set(v_reuseFailAlloc_3610_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3610_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3610_, 3, v_l_3346_);
lean_ctor_set(v_reuseFailAlloc_3610_, 4, v_l_3535_);
v___x_3597_ = v_reuseFailAlloc_3610_;
goto v_reusejp_3596_;
}
v_reusejp_3596_:
{
lean_object* v___x_3599_; uint8_t v_isShared_3600_; uint8_t v_isSharedCheck_3604_; 
v_isSharedCheck_3604_ = !lean_is_exclusive(v_l_3346_);
if (v_isSharedCheck_3604_ == 0)
{
lean_object* v_unused_3605_; lean_object* v_unused_3606_; lean_object* v_unused_3607_; lean_object* v_unused_3608_; lean_object* v_unused_3609_; 
v_unused_3605_ = lean_ctor_get(v_l_3346_, 4);
lean_dec(v_unused_3605_);
v_unused_3606_ = lean_ctor_get(v_l_3346_, 3);
lean_dec(v_unused_3606_);
v_unused_3607_ = lean_ctor_get(v_l_3346_, 2);
lean_dec(v_unused_3607_);
v_unused_3608_ = lean_ctor_get(v_l_3346_, 1);
lean_dec(v_unused_3608_);
v_unused_3609_ = lean_ctor_get(v_l_3346_, 0);
lean_dec(v_unused_3609_);
v___x_3599_ = v_l_3346_;
v_isShared_3600_ = v_isSharedCheck_3604_;
goto v_resetjp_3598_;
}
else
{
lean_dec(v_l_3346_);
v___x_3599_ = lean_box(0);
v_isShared_3600_ = v_isSharedCheck_3604_;
goto v_resetjp_3598_;
}
v_resetjp_3598_:
{
lean_object* v___x_3602_; 
if (v_isShared_3600_ == 0)
{
lean_ctor_set(v___x_3599_, 4, v_r_3536_);
lean_ctor_set(v___x_3599_, 3, v___x_3597_);
lean_ctor_set(v___x_3599_, 2, v_v_3534_);
lean_ctor_set(v___x_3599_, 1, v_k_3533_);
lean_ctor_set(v___x_3599_, 0, v___x_3594_);
v___x_3602_ = v___x_3599_;
goto v_reusejp_3601_;
}
else
{
lean_object* v_reuseFailAlloc_3603_; 
v_reuseFailAlloc_3603_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3603_, 0, v___x_3594_);
lean_ctor_set(v_reuseFailAlloc_3603_, 1, v_k_3533_);
lean_ctor_set(v_reuseFailAlloc_3603_, 2, v_v_3534_);
lean_ctor_set(v_reuseFailAlloc_3603_, 3, v___x_3597_);
lean_ctor_set(v_reuseFailAlloc_3603_, 4, v_r_3536_);
v___x_3602_ = v_reuseFailAlloc_3603_;
goto v_reusejp_3601_;
}
v_reusejp_3601_:
{
return v___x_3602_;
}
}
}
}
}
else
{
lean_object* v___x_3611_; lean_object* v___x_3612_; 
lean_dec_ref_known(v_l_3535_, 5);
lean_del_object(v___x_3547_);
lean_dec(v_v_3534_);
lean_dec(v_k_3533_);
lean_dec(v_size_3532_);
lean_dec_ref_known(v_l_3346_, 5);
lean_del_object(v___x_3349_);
lean_dec(v_v_3345_);
lean_dec(v_k_3344_);
v___x_3611_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7);
v___x_3612_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3611_);
return v___x_3612_;
}
}
else
{
lean_object* v___x_3613_; lean_object* v___x_3614_; 
lean_del_object(v___x_3547_);
lean_dec(v_r_3536_);
lean_dec(v_v_3534_);
lean_dec(v_k_3533_);
lean_dec(v_size_3532_);
lean_dec_ref_known(v_l_3346_, 5);
lean_del_object(v___x_3349_);
lean_dec(v_v_3345_);
lean_dec(v_k_3344_);
v___x_3613_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8);
v___x_3614_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3613_);
return v___x_3614_;
}
}
}
}
else
{
lean_object* v_size_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3625_; 
v_size_3621_ = lean_ctor_get(v_l_3346_, 0);
v___x_3622_ = lean_unsigned_to_nat(1u);
v___x_3623_ = lean_nat_add(v___x_3622_, v_size_3621_);
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 4, v___x_3530_);
lean_ctor_set(v___x_3349_, 0, v___x_3623_);
v___x_3625_ = v___x_3349_;
goto v_reusejp_3624_;
}
else
{
lean_object* v_reuseFailAlloc_3626_; 
v_reuseFailAlloc_3626_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3626_, 0, v___x_3623_);
lean_ctor_set(v_reuseFailAlloc_3626_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3626_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3626_, 3, v_l_3346_);
lean_ctor_set(v_reuseFailAlloc_3626_, 4, v___x_3530_);
v___x_3625_ = v_reuseFailAlloc_3626_;
goto v_reusejp_3624_;
}
v_reusejp_3624_:
{
return v___x_3625_;
}
}
}
else
{
if (lean_obj_tag(v___x_3530_) == 0)
{
lean_object* v_l_3627_; 
v_l_3627_ = lean_ctor_get(v___x_3530_, 3);
lean_inc(v_l_3627_);
if (lean_obj_tag(v_l_3627_) == 0)
{
lean_object* v_r_3628_; 
v_r_3628_ = lean_ctor_get(v___x_3530_, 4);
lean_inc(v_r_3628_);
if (lean_obj_tag(v_r_3628_) == 0)
{
lean_object* v_size_3629_; lean_object* v_k_3630_; lean_object* v_v_3631_; lean_object* v___x_3633_; uint8_t v_isShared_3634_; uint8_t v_isSharedCheck_3645_; 
v_size_3629_ = lean_ctor_get(v___x_3530_, 0);
v_k_3630_ = lean_ctor_get(v___x_3530_, 1);
v_v_3631_ = lean_ctor_get(v___x_3530_, 2);
v_isSharedCheck_3645_ = !lean_is_exclusive(v___x_3530_);
if (v_isSharedCheck_3645_ == 0)
{
lean_object* v_unused_3646_; lean_object* v_unused_3647_; 
v_unused_3646_ = lean_ctor_get(v___x_3530_, 4);
lean_dec(v_unused_3646_);
v_unused_3647_ = lean_ctor_get(v___x_3530_, 3);
lean_dec(v_unused_3647_);
v___x_3633_ = v___x_3530_;
v_isShared_3634_ = v_isSharedCheck_3645_;
goto v_resetjp_3632_;
}
else
{
lean_inc(v_v_3631_);
lean_inc(v_k_3630_);
lean_inc(v_size_3629_);
lean_dec(v___x_3530_);
v___x_3633_ = lean_box(0);
v_isShared_3634_ = v_isSharedCheck_3645_;
goto v_resetjp_3632_;
}
v_resetjp_3632_:
{
lean_object* v_size_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3640_; 
v_size_3635_ = lean_ctor_get(v_l_3627_, 0);
v___x_3636_ = lean_unsigned_to_nat(1u);
v___x_3637_ = lean_nat_add(v___x_3636_, v_size_3629_);
lean_dec(v_size_3629_);
v___x_3638_ = lean_nat_add(v___x_3636_, v_size_3635_);
if (v_isShared_3634_ == 0)
{
lean_ctor_set(v___x_3633_, 4, v_l_3627_);
lean_ctor_set(v___x_3633_, 3, v_l_3346_);
lean_ctor_set(v___x_3633_, 2, v_v_3345_);
lean_ctor_set(v___x_3633_, 1, v_k_3344_);
lean_ctor_set(v___x_3633_, 0, v___x_3638_);
v___x_3640_ = v___x_3633_;
goto v_reusejp_3639_;
}
else
{
lean_object* v_reuseFailAlloc_3644_; 
v_reuseFailAlloc_3644_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3644_, 0, v___x_3638_);
lean_ctor_set(v_reuseFailAlloc_3644_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3644_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3644_, 3, v_l_3346_);
lean_ctor_set(v_reuseFailAlloc_3644_, 4, v_l_3627_);
v___x_3640_ = v_reuseFailAlloc_3644_;
goto v_reusejp_3639_;
}
v_reusejp_3639_:
{
lean_object* v___x_3642_; 
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 4, v_r_3628_);
lean_ctor_set(v___x_3349_, 3, v___x_3640_);
lean_ctor_set(v___x_3349_, 2, v_v_3631_);
lean_ctor_set(v___x_3349_, 1, v_k_3630_);
lean_ctor_set(v___x_3349_, 0, v___x_3637_);
v___x_3642_ = v___x_3349_;
goto v_reusejp_3641_;
}
else
{
lean_object* v_reuseFailAlloc_3643_; 
v_reuseFailAlloc_3643_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3643_, 0, v___x_3637_);
lean_ctor_set(v_reuseFailAlloc_3643_, 1, v_k_3630_);
lean_ctor_set(v_reuseFailAlloc_3643_, 2, v_v_3631_);
lean_ctor_set(v_reuseFailAlloc_3643_, 3, v___x_3640_);
lean_ctor_set(v_reuseFailAlloc_3643_, 4, v_r_3628_);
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
else
{
lean_object* v_k_3648_; lean_object* v_v_3649_; lean_object* v___x_3651_; uint8_t v_isShared_3652_; uint8_t v_isSharedCheck_3673_; 
v_k_3648_ = lean_ctor_get(v___x_3530_, 1);
v_v_3649_ = lean_ctor_get(v___x_3530_, 2);
v_isSharedCheck_3673_ = !lean_is_exclusive(v___x_3530_);
if (v_isSharedCheck_3673_ == 0)
{
lean_object* v_unused_3674_; lean_object* v_unused_3675_; lean_object* v_unused_3676_; 
v_unused_3674_ = lean_ctor_get(v___x_3530_, 4);
lean_dec(v_unused_3674_);
v_unused_3675_ = lean_ctor_get(v___x_3530_, 3);
lean_dec(v_unused_3675_);
v_unused_3676_ = lean_ctor_get(v___x_3530_, 0);
lean_dec(v_unused_3676_);
v___x_3651_ = v___x_3530_;
v_isShared_3652_ = v_isSharedCheck_3673_;
goto v_resetjp_3650_;
}
else
{
lean_inc(v_v_3649_);
lean_inc(v_k_3648_);
lean_dec(v___x_3530_);
v___x_3651_ = lean_box(0);
v_isShared_3652_ = v_isSharedCheck_3673_;
goto v_resetjp_3650_;
}
v_resetjp_3650_:
{
lean_object* v_k_3653_; lean_object* v_v_3654_; lean_object* v___x_3656_; uint8_t v_isShared_3657_; uint8_t v_isSharedCheck_3669_; 
v_k_3653_ = lean_ctor_get(v_l_3627_, 1);
v_v_3654_ = lean_ctor_get(v_l_3627_, 2);
v_isSharedCheck_3669_ = !lean_is_exclusive(v_l_3627_);
if (v_isSharedCheck_3669_ == 0)
{
lean_object* v_unused_3670_; lean_object* v_unused_3671_; lean_object* v_unused_3672_; 
v_unused_3670_ = lean_ctor_get(v_l_3627_, 4);
lean_dec(v_unused_3670_);
v_unused_3671_ = lean_ctor_get(v_l_3627_, 3);
lean_dec(v_unused_3671_);
v_unused_3672_ = lean_ctor_get(v_l_3627_, 0);
lean_dec(v_unused_3672_);
v___x_3656_ = v_l_3627_;
v_isShared_3657_ = v_isSharedCheck_3669_;
goto v_resetjp_3655_;
}
else
{
lean_inc(v_v_3654_);
lean_inc(v_k_3653_);
lean_dec(v_l_3627_);
v___x_3656_ = lean_box(0);
v_isShared_3657_ = v_isSharedCheck_3669_;
goto v_resetjp_3655_;
}
v_resetjp_3655_:
{
lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3661_; 
v___x_3658_ = lean_unsigned_to_nat(3u);
v___x_3659_ = lean_unsigned_to_nat(1u);
if (v_isShared_3657_ == 0)
{
lean_ctor_set(v___x_3656_, 4, v_r_3628_);
lean_ctor_set(v___x_3656_, 3, v_r_3628_);
lean_ctor_set(v___x_3656_, 2, v_v_3345_);
lean_ctor_set(v___x_3656_, 1, v_k_3344_);
lean_ctor_set(v___x_3656_, 0, v___x_3659_);
v___x_3661_ = v___x_3656_;
goto v_reusejp_3660_;
}
else
{
lean_object* v_reuseFailAlloc_3668_; 
v_reuseFailAlloc_3668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3668_, 0, v___x_3659_);
lean_ctor_set(v_reuseFailAlloc_3668_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3668_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3668_, 3, v_r_3628_);
lean_ctor_set(v_reuseFailAlloc_3668_, 4, v_r_3628_);
v___x_3661_ = v_reuseFailAlloc_3668_;
goto v_reusejp_3660_;
}
v_reusejp_3660_:
{
lean_object* v___x_3663_; 
if (v_isShared_3652_ == 0)
{
lean_ctor_set(v___x_3651_, 3, v_r_3628_);
lean_ctor_set(v___x_3651_, 0, v___x_3659_);
v___x_3663_ = v___x_3651_;
goto v_reusejp_3662_;
}
else
{
lean_object* v_reuseFailAlloc_3667_; 
v_reuseFailAlloc_3667_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3667_, 0, v___x_3659_);
lean_ctor_set(v_reuseFailAlloc_3667_, 1, v_k_3648_);
lean_ctor_set(v_reuseFailAlloc_3667_, 2, v_v_3649_);
lean_ctor_set(v_reuseFailAlloc_3667_, 3, v_r_3628_);
lean_ctor_set(v_reuseFailAlloc_3667_, 4, v_r_3628_);
v___x_3663_ = v_reuseFailAlloc_3667_;
goto v_reusejp_3662_;
}
v_reusejp_3662_:
{
lean_object* v___x_3665_; 
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 4, v___x_3663_);
lean_ctor_set(v___x_3349_, 3, v___x_3661_);
lean_ctor_set(v___x_3349_, 2, v_v_3654_);
lean_ctor_set(v___x_3349_, 1, v_k_3653_);
lean_ctor_set(v___x_3349_, 0, v___x_3658_);
v___x_3665_ = v___x_3349_;
goto v_reusejp_3664_;
}
else
{
lean_object* v_reuseFailAlloc_3666_; 
v_reuseFailAlloc_3666_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3666_, 0, v___x_3658_);
lean_ctor_set(v_reuseFailAlloc_3666_, 1, v_k_3653_);
lean_ctor_set(v_reuseFailAlloc_3666_, 2, v_v_3654_);
lean_ctor_set(v_reuseFailAlloc_3666_, 3, v___x_3661_);
lean_ctor_set(v_reuseFailAlloc_3666_, 4, v___x_3663_);
v___x_3665_ = v_reuseFailAlloc_3666_;
goto v_reusejp_3664_;
}
v_reusejp_3664_:
{
return v___x_3665_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_3677_; 
v_r_3677_ = lean_ctor_get(v___x_3530_, 4);
lean_inc(v_r_3677_);
if (lean_obj_tag(v_r_3677_) == 0)
{
lean_object* v_k_3678_; lean_object* v_v_3679_; lean_object* v___x_3681_; uint8_t v_isShared_3682_; uint8_t v_isSharedCheck_3691_; 
v_k_3678_ = lean_ctor_get(v___x_3530_, 1);
v_v_3679_ = lean_ctor_get(v___x_3530_, 2);
v_isSharedCheck_3691_ = !lean_is_exclusive(v___x_3530_);
if (v_isSharedCheck_3691_ == 0)
{
lean_object* v_unused_3692_; lean_object* v_unused_3693_; lean_object* v_unused_3694_; 
v_unused_3692_ = lean_ctor_get(v___x_3530_, 4);
lean_dec(v_unused_3692_);
v_unused_3693_ = lean_ctor_get(v___x_3530_, 3);
lean_dec(v_unused_3693_);
v_unused_3694_ = lean_ctor_get(v___x_3530_, 0);
lean_dec(v_unused_3694_);
v___x_3681_ = v___x_3530_;
v_isShared_3682_ = v_isSharedCheck_3691_;
goto v_resetjp_3680_;
}
else
{
lean_inc(v_v_3679_);
lean_inc(v_k_3678_);
lean_dec(v___x_3530_);
v___x_3681_ = lean_box(0);
v_isShared_3682_ = v_isSharedCheck_3691_;
goto v_resetjp_3680_;
}
v_resetjp_3680_:
{
lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3686_; 
v___x_3683_ = lean_unsigned_to_nat(3u);
v___x_3684_ = lean_unsigned_to_nat(1u);
if (v_isShared_3682_ == 0)
{
lean_ctor_set(v___x_3681_, 4, v_l_3627_);
lean_ctor_set(v___x_3681_, 2, v_v_3345_);
lean_ctor_set(v___x_3681_, 1, v_k_3344_);
lean_ctor_set(v___x_3681_, 0, v___x_3684_);
v___x_3686_ = v___x_3681_;
goto v_reusejp_3685_;
}
else
{
lean_object* v_reuseFailAlloc_3690_; 
v_reuseFailAlloc_3690_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3690_, 0, v___x_3684_);
lean_ctor_set(v_reuseFailAlloc_3690_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3690_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3690_, 3, v_l_3627_);
lean_ctor_set(v_reuseFailAlloc_3690_, 4, v_l_3627_);
v___x_3686_ = v_reuseFailAlloc_3690_;
goto v_reusejp_3685_;
}
v_reusejp_3685_:
{
lean_object* v___x_3688_; 
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 4, v_r_3677_);
lean_ctor_set(v___x_3349_, 3, v___x_3686_);
lean_ctor_set(v___x_3349_, 2, v_v_3679_);
lean_ctor_set(v___x_3349_, 1, v_k_3678_);
lean_ctor_set(v___x_3349_, 0, v___x_3683_);
v___x_3688_ = v___x_3349_;
goto v_reusejp_3687_;
}
else
{
lean_object* v_reuseFailAlloc_3689_; 
v_reuseFailAlloc_3689_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3689_, 0, v___x_3683_);
lean_ctor_set(v_reuseFailAlloc_3689_, 1, v_k_3678_);
lean_ctor_set(v_reuseFailAlloc_3689_, 2, v_v_3679_);
lean_ctor_set(v_reuseFailAlloc_3689_, 3, v___x_3686_);
lean_ctor_set(v_reuseFailAlloc_3689_, 4, v_r_3677_);
v___x_3688_ = v_reuseFailAlloc_3689_;
goto v_reusejp_3687_;
}
v_reusejp_3687_:
{
return v___x_3688_;
}
}
}
}
else
{
lean_object* v___x_3695_; lean_object* v___x_3697_; 
v___x_3695_ = lean_unsigned_to_nat(2u);
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 4, v___x_3530_);
lean_ctor_set(v___x_3349_, 3, v_r_3677_);
lean_ctor_set(v___x_3349_, 0, v___x_3695_);
v___x_3697_ = v___x_3349_;
goto v_reusejp_3696_;
}
else
{
lean_object* v_reuseFailAlloc_3698_; 
v_reuseFailAlloc_3698_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3698_, 0, v___x_3695_);
lean_ctor_set(v_reuseFailAlloc_3698_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3698_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3698_, 3, v_r_3677_);
lean_ctor_set(v_reuseFailAlloc_3698_, 4, v___x_3530_);
v___x_3697_ = v_reuseFailAlloc_3698_;
goto v_reusejp_3696_;
}
v_reusejp_3696_:
{
return v___x_3697_;
}
}
}
}
else
{
lean_object* v___x_3699_; lean_object* v___x_3701_; 
v___x_3699_ = lean_unsigned_to_nat(1u);
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 4, v___x_3530_);
lean_ctor_set(v___x_3349_, 3, v___x_3530_);
lean_ctor_set(v___x_3349_, 0, v___x_3699_);
v___x_3701_ = v___x_3349_;
goto v_reusejp_3700_;
}
else
{
lean_object* v_reuseFailAlloc_3702_; 
v_reuseFailAlloc_3702_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3702_, 0, v___x_3699_);
lean_ctor_set(v_reuseFailAlloc_3702_, 1, v_k_3344_);
lean_ctor_set(v_reuseFailAlloc_3702_, 2, v_v_3345_);
lean_ctor_set(v_reuseFailAlloc_3702_, 3, v___x_3530_);
lean_ctor_set(v_reuseFailAlloc_3702_, 4, v___x_3530_);
v___x_3701_ = v_reuseFailAlloc_3702_;
goto v_reusejp_3700_;
}
v_reusejp_3700_:
{
return v___x_3701_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_3704_; lean_object* v___x_3705_; 
v___x_3704_ = lean_unsigned_to_nat(1u);
v___x_3705_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3705_, 0, v___x_3704_);
lean_ctor_set(v___x_3705_, 1, v_k_3340_);
lean_ctor_set(v___x_3705_, 2, v_v_3341_);
lean_ctor_set(v___x_3705_, 3, v_t_3342_);
lean_ctor_set(v___x_3705_, 4, v_t_3342_);
return v___x_3705_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(lean_object* v_init_3706_, lean_object* v_x_3707_){
_start:
{
if (lean_obj_tag(v_x_3707_) == 0)
{
lean_object* v_k_3708_; lean_object* v_v_3709_; lean_object* v_l_3710_; lean_object* v_r_3711_; lean_object* v___x_3712_; uint8_t v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; 
v_k_3708_ = lean_ctor_get(v_x_3707_, 1);
lean_inc(v_k_3708_);
v_v_3709_ = lean_ctor_get(v_x_3707_, 2);
lean_inc(v_v_3709_);
v_l_3710_ = lean_ctor_get(v_x_3707_, 3);
lean_inc(v_l_3710_);
v_r_3711_ = lean_ctor_get(v_x_3707_, 4);
lean_inc(v_r_3711_);
lean_dec_ref_known(v_x_3707_, 5);
v___x_3712_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v_init_3706_, v_l_3710_);
v___x_3713_ = 1;
v___x_3714_ = l_Lean_Name_toString(v_k_3708_, v___x_3713_);
v___x_3715_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3715_, 0, v_v_3709_);
v___x_3716_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v___x_3714_, v___x_3715_, v___x_3712_);
v_init_3706_ = v___x_3716_;
v_x_3707_ = v_r_3711_;
goto _start;
}
else
{
return v_init_3706_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4(lean_object* v_m_3718_){
_start:
{
lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; 
v___x_3719_ = lean_box(1);
v___x_3720_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v___x_3719_, v_m_3718_);
v___x_3721_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_3721_, 0, v___x_3720_);
return v___x_3721_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0(lean_object* v_baseName_3724_, lean_object* v_ws_3725_, lean_object* v___x_3726_, lean_object* v_dep_3727_, lean_object* v___y_3728_, lean_object* v___y_3729_){
_start:
{
lean_object* v_name_3731_; lean_object* v_opts_3732_; uint8_t v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; uint8_t v___x_3737_; lean_object* v___x_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; uint8_t v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; 
v_name_3731_ = lean_ctor_get(v_dep_3727_, 0);
v_opts_3732_ = lean_ctor_get(v_dep_3727_, 4);
v___x_3733_ = 0;
v___x_3734_ = l_Lean_Name_toString(v_baseName_3724_, v___x_3733_);
v___x_3735_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__0));
v___x_3736_ = lean_string_append(v___x_3734_, v___x_3735_);
v___x_3737_ = 1;
lean_inc(v_name_3731_);
v___x_3738_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3731_, v___x_3737_);
v___x_3739_ = lean_string_append(v___x_3736_, v___x_3738_);
lean_dec_ref(v___x_3738_);
v___x_3740_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__1));
v___x_3741_ = lean_string_append(v___x_3739_, v___x_3740_);
lean_inc(v_opts_3732_);
v___x_3742_ = l_Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4(v_opts_3732_);
v___x_3743_ = lean_unsigned_to_nat(80u);
v___x_3744_ = l_Lean_Json_pretty(v___x_3742_, v___x_3743_);
v___x_3745_ = lean_string_append(v___x_3741_, v___x_3744_);
lean_dec_ref(v___x_3744_);
v___x_3746_ = 0;
v___x_3747_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3747_, 0, v___x_3745_);
lean_ctor_set_uint8(v___x_3747_, sizeof(void*)*1, v___x_3746_);
lean_inc_ref(v___y_3729_);
v___x_3748_ = lean_apply_2(v___y_3729_, v___x_3747_, lean_box(0));
v___x_3749_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_3725_, v___x_3726_, v_dep_3727_, v___y_3728_, v___y_3729_);
return v___x_3749_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed(lean_object* v_baseName_3750_, lean_object* v_ws_3751_, lean_object* v___x_3752_, lean_object* v_dep_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_){
_start:
{
lean_object* v_res_3757_; 
v_res_3757_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0(v_baseName_3750_, v_ws_3751_, v___x_3752_, v_dep_3753_, v___y_3754_, v___y_3755_);
lean_dec_ref(v___y_3755_);
return v_res_3757_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0(lean_object* v___x_3758_, lean_object* v_x_3759_){
_start:
{
lean_object* v_baseName_3760_; lean_object* v_name_3761_; uint8_t v___x_3762_; 
v_baseName_3760_ = lean_ctor_get(v_x_3759_, 1);
v_name_3761_ = lean_ctor_get(v___x_3758_, 0);
v___x_3762_ = lean_name_eq(v_baseName_3760_, v_name_3761_);
return v___x_3762_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed(lean_object* v___x_3763_, lean_object* v_x_3764_){
_start:
{
uint8_t v_res_3765_; lean_object* v_r_3766_; 
v_res_3765_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0(v___x_3763_, v_x_3764_);
lean_dec_ref(v_x_3764_);
lean_dec_ref(v___x_3763_);
v_r_3766_ = lean_box(v_res_3765_);
return v_r_3766_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(lean_object* v_pkg_3767_, lean_object* v_leanOpts_3768_, uint8_t v_reconfigure_3769_, lean_object* v_as_3770_, size_t v_i_3771_, size_t v_stop_3772_, lean_object* v_b_3773_, lean_object* v___y_3774_, lean_object* v___y_3775_){
_start:
{
uint8_t v___x_3777_; 
v___x_3777_ = lean_usize_dec_eq(v_i_3771_, v_stop_3772_);
if (v___x_3777_ == 0)
{
lean_object* v_ws_3778_; lean_object* v_depIdxs_3779_; lean_object* v___x_3781_; uint8_t v_isShared_3782_; uint8_t v_isSharedCheck_3876_; 
v_ws_3778_ = lean_ctor_get(v_b_3773_, 0);
v_depIdxs_3779_ = lean_ctor_get(v_b_3773_, 1);
v_isSharedCheck_3876_ = !lean_is_exclusive(v_b_3773_);
if (v_isSharedCheck_3876_ == 0)
{
v___x_3781_ = v_b_3773_;
v_isShared_3782_ = v_isSharedCheck_3876_;
goto v_resetjp_3780_;
}
else
{
lean_inc(v_depIdxs_3779_);
lean_inc(v_ws_3778_);
lean_dec(v_b_3773_);
v___x_3781_ = lean_box(0);
v_isShared_3782_ = v_isSharedCheck_3876_;
goto v_resetjp_3780_;
}
v_resetjp_3780_:
{
lean_object* v_packages_3783_; size_t v___x_3784_; size_t v___x_3785_; lean_object* v___x_3786_; lean_object* v___f_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; 
v_packages_3783_ = lean_ctor_get(v_ws_3778_, 4);
v___x_3784_ = ((size_t)1ULL);
v___x_3785_ = lean_usize_sub(v_i_3771_, v___x_3784_);
v___x_3786_ = lean_array_uget_borrowed(v_as_3770_, v___x_3785_);
lean_inc(v___x_3786_);
v___f_3787_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3787_, 0, v___x_3786_);
v___x_3788_ = lean_unsigned_to_nat(0u);
v___x_3789_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_3787_, v_packages_3783_, v___x_3788_);
if (lean_obj_tag(v___x_3789_) == 0)
{
lean_object* v_baseName_3790_; lean_object* v_name_3791_; lean_object* v_opts_3792_; uint8_t v___x_3793_; 
v_baseName_3790_ = lean_ctor_get(v_pkg_3767_, 1);
v_name_3791_ = lean_ctor_get(v___x_3786_, 0);
v_opts_3792_ = lean_ctor_get(v___x_3786_, 4);
v___x_3793_ = lean_name_eq(v_baseName_3790_, v_name_3791_);
if (v___x_3793_ == 0)
{
lean_object* v___x_3794_; 
lean_inc_ref(v___y_3775_);
lean_inc_ref(v_ws_3778_);
lean_inc(v___x_3786_);
lean_inc_ref(v_pkg_3767_);
v___x_3794_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(v_pkg_3767_, v___x_3786_, v_ws_3778_, v___y_3774_, v___y_3775_);
if (lean_obj_tag(v___x_3794_) == 0)
{
lean_object* v_a_3795_; lean_object* v___x_3797_; uint8_t v_isShared_3798_; uint8_t v_isSharedCheck_3853_; 
v_a_3795_ = lean_ctor_get(v___x_3794_, 0);
v_isSharedCheck_3853_ = !lean_is_exclusive(v___x_3794_);
if (v_isSharedCheck_3853_ == 0)
{
v___x_3797_ = v___x_3794_;
v_isShared_3798_ = v_isSharedCheck_3853_;
goto v_resetjp_3796_;
}
else
{
lean_inc(v_a_3795_);
lean_dec(v___x_3794_);
v___x_3797_ = lean_box(0);
v_isShared_3798_ = v_isSharedCheck_3853_;
goto v_resetjp_3796_;
}
v_resetjp_3796_:
{
lean_object* v_fst_3799_; lean_object* v_snd_3800_; lean_object* v___x_3801_; lean_object* v_wsIdx_3802_; lean_object* v___x_3803_; 
v_fst_3799_ = lean_ctor_get(v_a_3795_, 0);
lean_inc(v_fst_3799_);
v_snd_3800_ = lean_ctor_get(v_a_3795_, 1);
lean_inc(v_snd_3800_);
lean_dec(v_a_3795_);
v___x_3801_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_3802_ = lean_array_get_size(v_packages_3783_);
lean_inc_ref(v_leanOpts_3768_);
lean_inc(v_opts_3792_);
v___x_3803_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_3778_, v_fst_3799_, v_opts_3792_, v_leanOpts_3768_, v_reconfigure_3769_, v___x_3801_);
if (lean_obj_tag(v___x_3803_) == 0)
{
lean_object* v_a_3804_; lean_object* v_a_3805_; lean_object* v___x_3806_; lean_object* v___x_3808_; 
lean_del_object(v___x_3797_);
v_a_3804_ = lean_ctor_get(v___x_3803_, 0);
lean_inc(v_a_3804_);
v_a_3805_ = lean_ctor_get(v___x_3803_, 1);
lean_inc(v_a_3805_);
lean_dec_ref_known(v___x_3803_, 2);
v___x_3806_ = lean_array_push(v_depIdxs_3779_, v_wsIdx_3802_);
if (v_isShared_3782_ == 0)
{
lean_ctor_set(v___x_3781_, 1, v___x_3806_);
lean_ctor_set(v___x_3781_, 0, v_a_3804_);
v___x_3808_ = v___x_3781_;
goto v_reusejp_3807_;
}
else
{
lean_object* v_reuseFailAlloc_3825_; 
v_reuseFailAlloc_3825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3825_, 0, v_a_3804_);
lean_ctor_set(v_reuseFailAlloc_3825_, 1, v___x_3806_);
v___x_3808_ = v_reuseFailAlloc_3825_;
goto v_reusejp_3807_;
}
v_reusejp_3807_:
{
lean_object* v___x_3809_; uint8_t v___x_3810_; 
v___x_3809_ = lean_array_get_size(v_a_3805_);
v___x_3810_ = lean_nat_dec_lt(v___x_3788_, v___x_3809_);
if (v___x_3810_ == 0)
{
lean_dec(v_a_3805_);
v_i_3771_ = v___x_3785_;
v_b_3773_ = v___x_3808_;
v___y_3774_ = v_snd_3800_;
goto _start;
}
else
{
lean_object* v___x_3812_; size_t v___x_3813_; size_t v___x_3814_; lean_object* v___x_3815_; 
v___x_3812_ = lean_box(0);
v___x_3813_ = ((size_t)0ULL);
v___x_3814_ = lean_usize_of_nat(v___x_3809_);
v___x_3815_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3805_, v___x_3813_, v___x_3814_, v___x_3812_, v___y_3775_);
lean_dec(v_a_3805_);
if (lean_obj_tag(v___x_3815_) == 0)
{
lean_dec_ref_known(v___x_3815_, 1);
v_i_3771_ = v___x_3785_;
v_b_3773_ = v___x_3808_;
v___y_3774_ = v_snd_3800_;
goto _start;
}
else
{
lean_object* v_a_3817_; lean_object* v___x_3819_; uint8_t v_isShared_3820_; uint8_t v_isSharedCheck_3824_; 
lean_dec_ref(v___x_3808_);
lean_dec(v_snd_3800_);
lean_dec_ref(v_leanOpts_3768_);
lean_dec_ref(v_pkg_3767_);
v_a_3817_ = lean_ctor_get(v___x_3815_, 0);
v_isSharedCheck_3824_ = !lean_is_exclusive(v___x_3815_);
if (v_isSharedCheck_3824_ == 0)
{
v___x_3819_ = v___x_3815_;
v_isShared_3820_ = v_isSharedCheck_3824_;
goto v_resetjp_3818_;
}
else
{
lean_inc(v_a_3817_);
lean_dec(v___x_3815_);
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
}
}
else
{
lean_object* v_a_3826_; lean_object* v___x_3827_; uint8_t v___x_3828_; 
lean_dec(v_snd_3800_);
lean_del_object(v___x_3781_);
lean_dec_ref(v_depIdxs_3779_);
lean_dec_ref(v_leanOpts_3768_);
lean_dec_ref(v_pkg_3767_);
v_a_3826_ = lean_ctor_get(v___x_3803_, 1);
lean_inc(v_a_3826_);
lean_dec_ref_known(v___x_3803_, 2);
v___x_3827_ = lean_array_get_size(v_a_3826_);
v___x_3828_ = lean_nat_dec_lt(v___x_3788_, v___x_3827_);
if (v___x_3828_ == 0)
{
lean_object* v___x_3829_; lean_object* v___x_3831_; 
lean_dec(v_a_3826_);
v___x_3829_ = lean_box(0);
if (v_isShared_3798_ == 0)
{
lean_ctor_set_tag(v___x_3797_, 1);
lean_ctor_set(v___x_3797_, 0, v___x_3829_);
v___x_3831_ = v___x_3797_;
goto v_reusejp_3830_;
}
else
{
lean_object* v_reuseFailAlloc_3832_; 
v_reuseFailAlloc_3832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3832_, 0, v___x_3829_);
v___x_3831_ = v_reuseFailAlloc_3832_;
goto v_reusejp_3830_;
}
v_reusejp_3830_:
{
return v___x_3831_;
}
}
else
{
lean_object* v___x_3833_; size_t v___x_3834_; size_t v___x_3835_; lean_object* v___x_3836_; 
lean_del_object(v___x_3797_);
v___x_3833_ = lean_box(0);
v___x_3834_ = ((size_t)0ULL);
v___x_3835_ = lean_usize_of_nat(v___x_3827_);
v___x_3836_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3826_, v___x_3834_, v___x_3835_, v___x_3833_, v___y_3775_);
lean_dec(v_a_3826_);
if (lean_obj_tag(v___x_3836_) == 0)
{
lean_object* v___x_3838_; uint8_t v_isShared_3839_; uint8_t v_isSharedCheck_3843_; 
v_isSharedCheck_3843_ = !lean_is_exclusive(v___x_3836_);
if (v_isSharedCheck_3843_ == 0)
{
lean_object* v_unused_3844_; 
v_unused_3844_ = lean_ctor_get(v___x_3836_, 0);
lean_dec(v_unused_3844_);
v___x_3838_ = v___x_3836_;
v_isShared_3839_ = v_isSharedCheck_3843_;
goto v_resetjp_3837_;
}
else
{
lean_dec(v___x_3836_);
v___x_3838_ = lean_box(0);
v_isShared_3839_ = v_isSharedCheck_3843_;
goto v_resetjp_3837_;
}
v_resetjp_3837_:
{
lean_object* v___x_3841_; 
if (v_isShared_3839_ == 0)
{
lean_ctor_set_tag(v___x_3838_, 1);
lean_ctor_set(v___x_3838_, 0, v___x_3833_);
v___x_3841_ = v___x_3838_;
goto v_reusejp_3840_;
}
else
{
lean_object* v_reuseFailAlloc_3842_; 
v_reuseFailAlloc_3842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3842_, 0, v___x_3833_);
v___x_3841_ = v_reuseFailAlloc_3842_;
goto v_reusejp_3840_;
}
v_reusejp_3840_:
{
return v___x_3841_;
}
}
}
else
{
lean_object* v_a_3845_; lean_object* v___x_3847_; uint8_t v_isShared_3848_; uint8_t v_isSharedCheck_3852_; 
v_a_3845_ = lean_ctor_get(v___x_3836_, 0);
v_isSharedCheck_3852_ = !lean_is_exclusive(v___x_3836_);
if (v_isSharedCheck_3852_ == 0)
{
v___x_3847_ = v___x_3836_;
v_isShared_3848_ = v_isSharedCheck_3852_;
goto v_resetjp_3846_;
}
else
{
lean_inc(v_a_3845_);
lean_dec(v___x_3836_);
v___x_3847_ = lean_box(0);
v_isShared_3848_ = v_isSharedCheck_3852_;
goto v_resetjp_3846_;
}
v_resetjp_3846_:
{
lean_object* v___x_3850_; 
if (v_isShared_3848_ == 0)
{
v___x_3850_ = v___x_3847_;
goto v_reusejp_3849_;
}
else
{
lean_object* v_reuseFailAlloc_3851_; 
v_reuseFailAlloc_3851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3851_, 0, v_a_3845_);
v___x_3850_ = v_reuseFailAlloc_3851_;
goto v_reusejp_3849_;
}
v_reusejp_3849_:
{
return v___x_3850_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3854_; lean_object* v___x_3856_; uint8_t v_isShared_3857_; uint8_t v_isSharedCheck_3861_; 
lean_del_object(v___x_3781_);
lean_dec_ref(v_depIdxs_3779_);
lean_dec_ref(v_ws_3778_);
lean_dec_ref(v_leanOpts_3768_);
lean_dec_ref(v_pkg_3767_);
v_a_3854_ = lean_ctor_get(v___x_3794_, 0);
v_isSharedCheck_3861_ = !lean_is_exclusive(v___x_3794_);
if (v_isSharedCheck_3861_ == 0)
{
v___x_3856_ = v___x_3794_;
v_isShared_3857_ = v_isSharedCheck_3861_;
goto v_resetjp_3855_;
}
else
{
lean_inc(v_a_3854_);
lean_dec(v___x_3794_);
v___x_3856_ = lean_box(0);
v_isShared_3857_ = v_isSharedCheck_3861_;
goto v_resetjp_3855_;
}
v_resetjp_3855_:
{
lean_object* v___x_3859_; 
if (v_isShared_3857_ == 0)
{
v___x_3859_ = v___x_3856_;
goto v_reusejp_3858_;
}
else
{
lean_object* v_reuseFailAlloc_3860_; 
v_reuseFailAlloc_3860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3860_, 0, v_a_3854_);
v___x_3859_ = v_reuseFailAlloc_3860_;
goto v_reusejp_3858_;
}
v_reusejp_3858_:
{
return v___x_3859_;
}
}
}
}
else
{
lean_object* v___x_3862_; lean_object* v___x_3863_; lean_object* v___x_3864_; uint8_t v___x_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; 
lean_inc(v_baseName_3790_);
lean_del_object(v___x_3781_);
lean_dec_ref(v_depIdxs_3779_);
lean_dec_ref(v_ws_3778_);
lean_dec(v___y_3774_);
lean_dec_ref(v_leanOpts_3768_);
lean_dec_ref(v_pkg_3767_);
v___x_3862_ = l_Lean_Name_toString(v_baseName_3790_, v___x_3777_);
v___x_3863_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_3864_ = lean_string_append(v___x_3862_, v___x_3863_);
v___x_3865_ = 3;
v___x_3866_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3866_, 0, v___x_3864_);
lean_ctor_set_uint8(v___x_3866_, sizeof(void*)*1, v___x_3865_);
lean_inc_ref(v___y_3775_);
v___x_3867_ = lean_apply_2(v___y_3775_, v___x_3866_, lean_box(0));
v___x_3868_ = lean_box(0);
v___x_3869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3869_, 0, v___x_3868_);
return v___x_3869_;
}
}
else
{
lean_object* v_val_3870_; lean_object* v___x_3871_; lean_object* v___x_3873_; 
v_val_3870_ = lean_ctor_get(v___x_3789_, 0);
lean_inc(v_val_3870_);
lean_dec_ref_known(v___x_3789_, 1);
v___x_3871_ = lean_array_push(v_depIdxs_3779_, v_val_3870_);
if (v_isShared_3782_ == 0)
{
lean_ctor_set(v___x_3781_, 1, v___x_3871_);
v___x_3873_ = v___x_3781_;
goto v_reusejp_3872_;
}
else
{
lean_object* v_reuseFailAlloc_3875_; 
v_reuseFailAlloc_3875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3875_, 0, v_ws_3778_);
lean_ctor_set(v_reuseFailAlloc_3875_, 1, v___x_3871_);
v___x_3873_ = v_reuseFailAlloc_3875_;
goto v_reusejp_3872_;
}
v_reusejp_3872_:
{
v_i_3771_ = v___x_3785_;
v_b_3773_ = v___x_3873_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3877_; lean_object* v___x_3878_; 
lean_dec_ref(v_leanOpts_3768_);
lean_dec_ref(v_pkg_3767_);
v___x_3877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3877_, 0, v_b_3773_);
lean_ctor_set(v___x_3877_, 1, v___y_3774_);
v___x_3878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3878_, 0, v___x_3877_);
return v___x_3878_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___boxed(lean_object* v_pkg_3879_, lean_object* v_leanOpts_3880_, lean_object* v_reconfigure_3881_, lean_object* v_as_3882_, lean_object* v_i_3883_, lean_object* v_stop_3884_, lean_object* v_b_3885_, lean_object* v___y_3886_, lean_object* v___y_3887_, lean_object* v___y_3888_){
_start:
{
uint8_t v_reconfigure_boxed_3889_; size_t v_i_boxed_3890_; size_t v_stop_boxed_3891_; lean_object* v_res_3892_; 
v_reconfigure_boxed_3889_ = lean_unbox(v_reconfigure_3881_);
v_i_boxed_3890_ = lean_unbox_usize(v_i_3883_);
lean_dec(v_i_3883_);
v_stop_boxed_3891_ = lean_unbox_usize(v_stop_3884_);
lean_dec(v_stop_3884_);
v_res_3892_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3879_, v_leanOpts_3880_, v_reconfigure_boxed_3889_, v_as_3882_, v_i_boxed_3890_, v_stop_boxed_3891_, v_b_3885_, v___y_3886_, v___y_3887_);
lean_dec_ref(v___y_3887_);
lean_dec_ref(v_as_3882_);
return v_res_3892_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(lean_object* v_leanOpts_3893_, uint8_t v_reconfigure_3894_, lean_object* v_ws_3895_, lean_object* v_i_3896_, lean_object* v_next_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_){
_start:
{
lean_object* v_packages_3901_; lean_object* v_pkg_3902_; lean_object* v_ws_3904_; lean_object* v_depIdxs_3905_; lean_object* v___y_3906_; lean_object* v___y_3907_; lean_object* v_____x_3918_; lean_object* v___y_3919_; lean_object* v___y_3920_; lean_object* v_depConfigs_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v_s_3926_; lean_object* v___x_3927_; uint8_t v___x_3928_; 
v_packages_3901_ = lean_ctor_get(v_ws_3895_, 4);
v_pkg_3902_ = lean_array_fget(v_packages_3901_, v_i_3896_);
lean_dec(v_i_3896_);
v_depConfigs_3923_ = lean_ctor_get(v_pkg_3902_, 12);
v___x_3924_ = lean_array_get_size(v_depConfigs_3923_);
v___x_3925_ = lean_mk_empty_array_with_capacity(v___x_3924_);
lean_inc_ref(v___x_3925_);
lean_inc_ref(v_ws_3895_);
v_s_3926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_3926_, 0, v_ws_3895_);
lean_ctor_set(v_s_3926_, 1, v___x_3925_);
v___x_3927_ = lean_unsigned_to_nat(0u);
v___x_3928_ = lean_nat_dec_le(v___x_3924_, v___x_3924_);
if (v___x_3928_ == 0)
{
uint8_t v___x_3929_; 
v___x_3929_ = lean_nat_dec_lt(v___x_3927_, v___x_3924_);
if (v___x_3929_ == 0)
{
lean_object* v_ws_3930_; lean_object* v_packages_3931_; lean_object* v___x_3932_; uint8_t v___x_3933_; 
lean_dec_ref_known(v_s_3926_, 2);
v_ws_3930_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_3895_, v_pkg_3902_, v___x_3925_);
v_packages_3931_ = lean_ctor_get(v_ws_3930_, 4);
v___x_3932_ = lean_array_get_size(v_packages_3931_);
v___x_3933_ = lean_nat_dec_lt(v_next_3897_, v___x_3932_);
if (v___x_3933_ == 0)
{
lean_object* v___x_3934_; lean_object* v___x_3935_; 
lean_dec(v_next_3897_);
lean_dec_ref(v_leanOpts_3893_);
v___x_3934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3934_, 0, v_ws_3930_);
lean_ctor_set(v___x_3934_, 1, v___y_3898_);
v___x_3935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3935_, 0, v___x_3934_);
return v___x_3935_;
}
else
{
lean_object* v___x_3936_; lean_object* v___x_3937_; 
v___x_3936_ = lean_unsigned_to_nat(1u);
v___x_3937_ = lean_nat_add(v_next_3897_, v___x_3936_);
v_ws_3895_ = v_ws_3930_;
v_i_3896_ = v_next_3897_;
v_next_3897_ = v___x_3937_;
goto _start;
}
}
else
{
size_t v___x_3939_; size_t v___x_3940_; lean_object* v___x_3941_; 
lean_dec_ref(v___x_3925_);
lean_dec_ref(v_ws_3895_);
v___x_3939_ = lean_usize_of_nat(v___x_3924_);
v___x_3940_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_3893_);
lean_inc(v_pkg_3902_);
v___x_3941_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3902_, v_leanOpts_3893_, v_reconfigure_3894_, v_depConfigs_3923_, v___x_3939_, v___x_3940_, v_s_3926_, v___y_3898_, v___y_3899_);
if (lean_obj_tag(v___x_3941_) == 0)
{
lean_object* v_a_3942_; lean_object* v_fst_3943_; lean_object* v_snd_3944_; 
v_a_3942_ = lean_ctor_get(v___x_3941_, 0);
lean_inc(v_a_3942_);
lean_dec_ref_known(v___x_3941_, 1);
v_fst_3943_ = lean_ctor_get(v_a_3942_, 0);
lean_inc(v_fst_3943_);
v_snd_3944_ = lean_ctor_get(v_a_3942_, 1);
lean_inc(v_snd_3944_);
lean_dec(v_a_3942_);
v_____x_3918_ = v_fst_3943_;
v___y_3919_ = v_snd_3944_;
v___y_3920_ = v___y_3899_;
goto v___jp_3917_;
}
else
{
lean_object* v_a_3945_; lean_object* v___x_3947_; uint8_t v_isShared_3948_; uint8_t v_isSharedCheck_3952_; 
lean_dec(v_pkg_3902_);
lean_dec(v_next_3897_);
lean_dec_ref(v_leanOpts_3893_);
v_a_3945_ = lean_ctor_get(v___x_3941_, 0);
v_isSharedCheck_3952_ = !lean_is_exclusive(v___x_3941_);
if (v_isSharedCheck_3952_ == 0)
{
v___x_3947_ = v___x_3941_;
v_isShared_3948_ = v_isSharedCheck_3952_;
goto v_resetjp_3946_;
}
else
{
lean_inc(v_a_3945_);
lean_dec(v___x_3941_);
v___x_3947_ = lean_box(0);
v_isShared_3948_ = v_isSharedCheck_3952_;
goto v_resetjp_3946_;
}
v_resetjp_3946_:
{
lean_object* v___x_3950_; 
if (v_isShared_3948_ == 0)
{
v___x_3950_ = v___x_3947_;
goto v_reusejp_3949_;
}
else
{
lean_object* v_reuseFailAlloc_3951_; 
v_reuseFailAlloc_3951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3951_, 0, v_a_3945_);
v___x_3950_ = v_reuseFailAlloc_3951_;
goto v_reusejp_3949_;
}
v_reusejp_3949_:
{
return v___x_3950_;
}
}
}
}
}
else
{
uint8_t v___x_3953_; 
v___x_3953_ = lean_nat_dec_lt(v___x_3927_, v___x_3924_);
if (v___x_3953_ == 0)
{
lean_dec_ref_known(v_s_3926_, 2);
v_ws_3904_ = v_ws_3895_;
v_depIdxs_3905_ = v___x_3925_;
v___y_3906_ = v___y_3898_;
v___y_3907_ = v___y_3899_;
goto v___jp_3903_;
}
else
{
size_t v___x_3954_; size_t v___x_3955_; lean_object* v___x_3956_; 
lean_dec_ref(v___x_3925_);
lean_dec_ref(v_ws_3895_);
v___x_3954_ = lean_usize_of_nat(v___x_3924_);
v___x_3955_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_3893_);
lean_inc(v_pkg_3902_);
v___x_3956_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3902_, v_leanOpts_3893_, v_reconfigure_3894_, v_depConfigs_3923_, v___x_3954_, v___x_3955_, v_s_3926_, v___y_3898_, v___y_3899_);
if (lean_obj_tag(v___x_3956_) == 0)
{
lean_object* v_a_3957_; lean_object* v_fst_3958_; lean_object* v_snd_3959_; 
v_a_3957_ = lean_ctor_get(v___x_3956_, 0);
lean_inc(v_a_3957_);
lean_dec_ref_known(v___x_3956_, 1);
v_fst_3958_ = lean_ctor_get(v_a_3957_, 0);
lean_inc(v_fst_3958_);
v_snd_3959_ = lean_ctor_get(v_a_3957_, 1);
lean_inc(v_snd_3959_);
lean_dec(v_a_3957_);
v_____x_3918_ = v_fst_3958_;
v___y_3919_ = v_snd_3959_;
v___y_3920_ = v___y_3899_;
goto v___jp_3917_;
}
else
{
lean_object* v_a_3960_; lean_object* v___x_3962_; uint8_t v_isShared_3963_; uint8_t v_isSharedCheck_3967_; 
lean_dec(v_pkg_3902_);
lean_dec(v_next_3897_);
lean_dec_ref(v_leanOpts_3893_);
v_a_3960_ = lean_ctor_get(v___x_3956_, 0);
v_isSharedCheck_3967_ = !lean_is_exclusive(v___x_3956_);
if (v_isSharedCheck_3967_ == 0)
{
v___x_3962_ = v___x_3956_;
v_isShared_3963_ = v_isSharedCheck_3967_;
goto v_resetjp_3961_;
}
else
{
lean_inc(v_a_3960_);
lean_dec(v___x_3956_);
v___x_3962_ = lean_box(0);
v_isShared_3963_ = v_isSharedCheck_3967_;
goto v_resetjp_3961_;
}
v_resetjp_3961_:
{
lean_object* v___x_3965_; 
if (v_isShared_3963_ == 0)
{
v___x_3965_ = v___x_3962_;
goto v_reusejp_3964_;
}
else
{
lean_object* v_reuseFailAlloc_3966_; 
v_reuseFailAlloc_3966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3966_, 0, v_a_3960_);
v___x_3965_ = v_reuseFailAlloc_3966_;
goto v_reusejp_3964_;
}
v_reusejp_3964_:
{
return v___x_3965_;
}
}
}
}
}
v___jp_3903_:
{
lean_object* v_ws_3908_; lean_object* v_packages_3909_; lean_object* v___x_3910_; uint8_t v___x_3911_; 
v_ws_3908_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_3904_, v_pkg_3902_, v_depIdxs_3905_);
v_packages_3909_ = lean_ctor_get(v_ws_3908_, 4);
v___x_3910_ = lean_array_get_size(v_packages_3909_);
v___x_3911_ = lean_nat_dec_lt(v_next_3897_, v___x_3910_);
if (v___x_3911_ == 0)
{
lean_object* v___x_3912_; lean_object* v___x_3913_; 
lean_dec(v_next_3897_);
lean_dec_ref(v_leanOpts_3893_);
v___x_3912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3912_, 0, v_ws_3908_);
lean_ctor_set(v___x_3912_, 1, v___y_3906_);
v___x_3913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3913_, 0, v___x_3912_);
return v___x_3913_;
}
else
{
lean_object* v___x_3914_; lean_object* v___x_3915_; 
v___x_3914_ = lean_unsigned_to_nat(1u);
v___x_3915_ = lean_nat_add(v_next_3897_, v___x_3914_);
v_ws_3895_ = v_ws_3908_;
v_i_3896_ = v_next_3897_;
v_next_3897_ = v___x_3915_;
v___y_3898_ = v___y_3906_;
v___y_3899_ = v___y_3907_;
goto _start;
}
}
v___jp_3917_:
{
lean_object* v_ws_3921_; lean_object* v_depIdxs_3922_; 
v_ws_3921_ = lean_ctor_get(v_____x_3918_, 0);
lean_inc_ref(v_ws_3921_);
v_depIdxs_3922_ = lean_ctor_get(v_____x_3918_, 1);
lean_inc_ref(v_depIdxs_3922_);
lean_dec_ref(v_____x_3918_);
v_ws_3904_ = v_ws_3921_;
v_depIdxs_3905_ = v_depIdxs_3922_;
v___y_3906_ = v___y_3919_;
v___y_3907_ = v___y_3920_;
goto v___jp_3903_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg___boxed(lean_object* v_leanOpts_3968_, lean_object* v_reconfigure_3969_, lean_object* v_ws_3970_, lean_object* v_i_3971_, lean_object* v_next_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_){
_start:
{
uint8_t v_reconfigure_boxed_3976_; lean_object* v_res_3977_; 
v_reconfigure_boxed_3976_ = lean_unbox(v_reconfigure_3969_);
v_res_3977_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_3968_, v_reconfigure_boxed_3976_, v_ws_3970_, v_i_3971_, v_next_3972_, v___y_3973_, v___y_3974_);
lean_dec_ref(v___y_3974_);
return v_res_3977_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(lean_object* v_n_3978_, lean_object* v_f_3979_, lean_object* v_xs_3980_, lean_object* v_k_3981_, lean_object* v_acc_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_){
_start:
{
uint8_t v___x_3986_; 
v___x_3986_ = lean_nat_dec_lt(v_k_3981_, v_n_3978_);
if (v___x_3986_ == 0)
{
lean_object* v___x_3987_; lean_object* v___x_3988_; 
lean_dec(v_k_3981_);
lean_dec_ref(v_f_3979_);
v___x_3987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3987_, 0, v_acc_3982_);
lean_ctor_set(v___x_3987_, 1, v___y_3983_);
v___x_3988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3988_, 0, v___x_3987_);
return v___x_3988_;
}
else
{
lean_object* v___x_3989_; lean_object* v___x_3990_; 
v___x_3989_ = lean_array_fget_borrowed(v_xs_3980_, v_k_3981_);
lean_inc_ref(v_f_3979_);
lean_inc_ref(v___y_3984_);
lean_inc(v___x_3989_);
v___x_3990_ = lean_apply_4(v_f_3979_, v___x_3989_, v___y_3983_, v___y_3984_, lean_box(0));
if (lean_obj_tag(v___x_3990_) == 0)
{
lean_object* v_a_3991_; lean_object* v_fst_3992_; lean_object* v_snd_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; 
v_a_3991_ = lean_ctor_get(v___x_3990_, 0);
lean_inc(v_a_3991_);
lean_dec_ref_known(v___x_3990_, 1);
v_fst_3992_ = lean_ctor_get(v_a_3991_, 0);
lean_inc(v_fst_3992_);
v_snd_3993_ = lean_ctor_get(v_a_3991_, 1);
lean_inc(v_snd_3993_);
lean_dec(v_a_3991_);
v___x_3994_ = lean_unsigned_to_nat(1u);
v___x_3995_ = lean_nat_add(v_k_3981_, v___x_3994_);
lean_dec(v_k_3981_);
v___x_3996_ = lean_array_push(v_acc_3982_, v_fst_3992_);
v_k_3981_ = v___x_3995_;
v_acc_3982_ = v___x_3996_;
v___y_3983_ = v_snd_3993_;
goto _start;
}
else
{
lean_object* v_a_3998_; lean_object* v___x_4000_; uint8_t v_isShared_4001_; uint8_t v_isSharedCheck_4005_; 
lean_dec_ref(v_acc_3982_);
lean_dec(v_k_3981_);
lean_dec_ref(v_f_3979_);
v_a_3998_ = lean_ctor_get(v___x_3990_, 0);
v_isSharedCheck_4005_ = !lean_is_exclusive(v___x_3990_);
if (v_isSharedCheck_4005_ == 0)
{
v___x_4000_ = v___x_3990_;
v_isShared_4001_ = v_isSharedCheck_4005_;
goto v_resetjp_3999_;
}
else
{
lean_inc(v_a_3998_);
lean_dec(v___x_3990_);
v___x_4000_ = lean_box(0);
v_isShared_4001_ = v_isSharedCheck_4005_;
goto v_resetjp_3999_;
}
v_resetjp_3999_:
{
lean_object* v___x_4003_; 
if (v_isShared_4001_ == 0)
{
v___x_4003_ = v___x_4000_;
goto v_reusejp_4002_;
}
else
{
lean_object* v_reuseFailAlloc_4004_; 
v_reuseFailAlloc_4004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4004_, 0, v_a_3998_);
v___x_4003_ = v_reuseFailAlloc_4004_;
goto v_reusejp_4002_;
}
v_reusejp_4002_:
{
return v___x_4003_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg___boxed(lean_object* v_n_4006_, lean_object* v_f_4007_, lean_object* v_xs_4008_, lean_object* v_k_4009_, lean_object* v_acc_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_){
_start:
{
lean_object* v_res_4014_; 
v_res_4014_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v_n_4006_, v_f_4007_, v_xs_4008_, v_k_4009_, v_acc_4010_, v___y_4011_, v___y_4012_);
lean_dec_ref(v___y_4012_);
lean_dec_ref(v_xs_4008_);
lean_dec(v_n_4006_);
return v_res_4014_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(lean_object* v_upperBound_4015_, lean_object* v_fst_4016_, lean_object* v___x_4017_, lean_object* v_leanOpts_4018_, lean_object* v_a_4019_, lean_object* v_b_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_){
_start:
{
lean_object* v_fst_4025_; lean_object* v_snd_4026_; uint8_t v___x_4030_; 
v___x_4030_ = lean_nat_dec_lt(v_a_4019_, v_upperBound_4015_);
if (v___x_4030_ == 0)
{
lean_object* v___x_4031_; lean_object* v___x_4032_; 
lean_dec(v_a_4019_);
lean_dec_ref(v_leanOpts_4018_);
v___x_4031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4031_, 0, v_b_4020_);
lean_ctor_set(v___x_4031_, 1, v___y_4021_);
v___x_4032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4032_, 0, v___x_4031_);
return v___x_4032_;
}
else
{
lean_object* v___x_4033_; lean_object* v___x_4034_; 
v___x_4033_ = lean_array_fget_borrowed(v_fst_4016_, v_a_4019_);
lean_inc(v___x_4033_);
v___x_4034_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v___x_4033_, v___y_4021_, v___y_4022_);
if (lean_obj_tag(v___x_4034_) == 0)
{
lean_object* v_a_4035_; lean_object* v___x_4037_; uint8_t v_isShared_4038_; uint8_t v_isSharedCheck_4088_; 
v_a_4035_ = lean_ctor_get(v___x_4034_, 0);
v_isSharedCheck_4088_ = !lean_is_exclusive(v___x_4034_);
if (v_isSharedCheck_4088_ == 0)
{
v___x_4037_ = v___x_4034_;
v_isShared_4038_ = v_isSharedCheck_4088_;
goto v_resetjp_4036_;
}
else
{
lean_inc(v_a_4035_);
lean_dec(v___x_4034_);
v___x_4037_ = lean_box(0);
v_isShared_4038_ = v_isSharedCheck_4088_;
goto v_resetjp_4036_;
}
v_resetjp_4036_:
{
lean_object* v_snd_4039_; lean_object* v___x_4040_; lean_object* v_opts_4041_; lean_object* v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; 
v_snd_4039_ = lean_ctor_get(v_a_4035_, 1);
lean_inc(v_snd_4039_);
lean_dec(v_a_4035_);
v___x_4040_ = lean_array_fget_borrowed(v___x_4017_, v_a_4019_);
v_opts_4041_ = lean_ctor_get(v___x_4040_, 4);
v___x_4042_ = lean_unsigned_to_nat(0u);
v___x_4043_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v_leanOpts_4018_);
lean_inc(v_opts_4041_);
lean_inc(v___x_4033_);
v___x_4044_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_b_4020_, v___x_4033_, v_opts_4041_, v_leanOpts_4018_, v___x_4030_, v___x_4043_);
if (lean_obj_tag(v___x_4044_) == 0)
{
lean_object* v_a_4045_; lean_object* v_a_4046_; lean_object* v___x_4047_; uint8_t v___x_4048_; 
lean_del_object(v___x_4037_);
v_a_4045_ = lean_ctor_get(v___x_4044_, 0);
lean_inc(v_a_4045_);
v_a_4046_ = lean_ctor_get(v___x_4044_, 1);
lean_inc(v_a_4046_);
lean_dec_ref_known(v___x_4044_, 2);
v___x_4047_ = lean_array_get_size(v_a_4046_);
v___x_4048_ = lean_nat_dec_lt(v___x_4042_, v___x_4047_);
if (v___x_4048_ == 0)
{
lean_dec(v_a_4046_);
v_fst_4025_ = v_a_4045_;
v_snd_4026_ = v_snd_4039_;
goto v___jp_4024_;
}
else
{
lean_object* v___x_4049_; size_t v___x_4050_; size_t v___x_4051_; lean_object* v___x_4052_; 
v___x_4049_ = lean_box(0);
v___x_4050_ = ((size_t)0ULL);
v___x_4051_ = lean_usize_of_nat(v___x_4047_);
v___x_4052_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4046_, v___x_4050_, v___x_4051_, v___x_4049_, v___y_4022_);
lean_dec(v_a_4046_);
if (lean_obj_tag(v___x_4052_) == 0)
{
lean_dec_ref_known(v___x_4052_, 1);
v_fst_4025_ = v_a_4045_;
v_snd_4026_ = v_snd_4039_;
goto v___jp_4024_;
}
else
{
lean_object* v_a_4053_; lean_object* v___x_4055_; uint8_t v_isShared_4056_; uint8_t v_isSharedCheck_4060_; 
lean_dec(v_a_4045_);
lean_dec(v_snd_4039_);
lean_dec(v_a_4019_);
lean_dec_ref(v_leanOpts_4018_);
v_a_4053_ = lean_ctor_get(v___x_4052_, 0);
v_isSharedCheck_4060_ = !lean_is_exclusive(v___x_4052_);
if (v_isSharedCheck_4060_ == 0)
{
v___x_4055_ = v___x_4052_;
v_isShared_4056_ = v_isSharedCheck_4060_;
goto v_resetjp_4054_;
}
else
{
lean_inc(v_a_4053_);
lean_dec(v___x_4052_);
v___x_4055_ = lean_box(0);
v_isShared_4056_ = v_isSharedCheck_4060_;
goto v_resetjp_4054_;
}
v_resetjp_4054_:
{
lean_object* v___x_4058_; 
if (v_isShared_4056_ == 0)
{
v___x_4058_ = v___x_4055_;
goto v_reusejp_4057_;
}
else
{
lean_object* v_reuseFailAlloc_4059_; 
v_reuseFailAlloc_4059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4059_, 0, v_a_4053_);
v___x_4058_ = v_reuseFailAlloc_4059_;
goto v_reusejp_4057_;
}
v_reusejp_4057_:
{
return v___x_4058_;
}
}
}
}
}
else
{
lean_object* v_a_4061_; lean_object* v___x_4062_; uint8_t v___x_4063_; 
lean_dec(v_snd_4039_);
lean_dec(v_a_4019_);
lean_dec_ref(v_leanOpts_4018_);
v_a_4061_ = lean_ctor_get(v___x_4044_, 1);
lean_inc(v_a_4061_);
lean_dec_ref_known(v___x_4044_, 2);
v___x_4062_ = lean_array_get_size(v_a_4061_);
v___x_4063_ = lean_nat_dec_lt(v___x_4042_, v___x_4062_);
if (v___x_4063_ == 0)
{
lean_object* v___x_4064_; lean_object* v___x_4066_; 
lean_dec(v_a_4061_);
v___x_4064_ = lean_box(0);
if (v_isShared_4038_ == 0)
{
lean_ctor_set_tag(v___x_4037_, 1);
lean_ctor_set(v___x_4037_, 0, v___x_4064_);
v___x_4066_ = v___x_4037_;
goto v_reusejp_4065_;
}
else
{
lean_object* v_reuseFailAlloc_4067_; 
v_reuseFailAlloc_4067_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4067_, 0, v___x_4064_);
v___x_4066_ = v_reuseFailAlloc_4067_;
goto v_reusejp_4065_;
}
v_reusejp_4065_:
{
return v___x_4066_;
}
}
else
{
lean_object* v___x_4068_; size_t v___x_4069_; size_t v___x_4070_; lean_object* v___x_4071_; 
lean_del_object(v___x_4037_);
v___x_4068_ = lean_box(0);
v___x_4069_ = ((size_t)0ULL);
v___x_4070_ = lean_usize_of_nat(v___x_4062_);
v___x_4071_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4061_, v___x_4069_, v___x_4070_, v___x_4068_, v___y_4022_);
lean_dec(v_a_4061_);
if (lean_obj_tag(v___x_4071_) == 0)
{
lean_object* v___x_4073_; uint8_t v_isShared_4074_; uint8_t v_isSharedCheck_4078_; 
v_isSharedCheck_4078_ = !lean_is_exclusive(v___x_4071_);
if (v_isSharedCheck_4078_ == 0)
{
lean_object* v_unused_4079_; 
v_unused_4079_ = lean_ctor_get(v___x_4071_, 0);
lean_dec(v_unused_4079_);
v___x_4073_ = v___x_4071_;
v_isShared_4074_ = v_isSharedCheck_4078_;
goto v_resetjp_4072_;
}
else
{
lean_dec(v___x_4071_);
v___x_4073_ = lean_box(0);
v_isShared_4074_ = v_isSharedCheck_4078_;
goto v_resetjp_4072_;
}
v_resetjp_4072_:
{
lean_object* v___x_4076_; 
if (v_isShared_4074_ == 0)
{
lean_ctor_set_tag(v___x_4073_, 1);
lean_ctor_set(v___x_4073_, 0, v___x_4068_);
v___x_4076_ = v___x_4073_;
goto v_reusejp_4075_;
}
else
{
lean_object* v_reuseFailAlloc_4077_; 
v_reuseFailAlloc_4077_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4077_, 0, v___x_4068_);
v___x_4076_ = v_reuseFailAlloc_4077_;
goto v_reusejp_4075_;
}
v_reusejp_4075_:
{
return v___x_4076_;
}
}
}
else
{
lean_object* v_a_4080_; lean_object* v___x_4082_; uint8_t v_isShared_4083_; uint8_t v_isSharedCheck_4087_; 
v_a_4080_ = lean_ctor_get(v___x_4071_, 0);
v_isSharedCheck_4087_ = !lean_is_exclusive(v___x_4071_);
if (v_isSharedCheck_4087_ == 0)
{
v___x_4082_ = v___x_4071_;
v_isShared_4083_ = v_isSharedCheck_4087_;
goto v_resetjp_4081_;
}
else
{
lean_inc(v_a_4080_);
lean_dec(v___x_4071_);
v___x_4082_ = lean_box(0);
v_isShared_4083_ = v_isSharedCheck_4087_;
goto v_resetjp_4081_;
}
v_resetjp_4081_:
{
lean_object* v___x_4085_; 
if (v_isShared_4083_ == 0)
{
v___x_4085_ = v___x_4082_;
goto v_reusejp_4084_;
}
else
{
lean_object* v_reuseFailAlloc_4086_; 
v_reuseFailAlloc_4086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4086_, 0, v_a_4080_);
v___x_4085_ = v_reuseFailAlloc_4086_;
goto v_reusejp_4084_;
}
v_reusejp_4084_:
{
return v___x_4085_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4089_; lean_object* v___x_4091_; uint8_t v_isShared_4092_; uint8_t v_isSharedCheck_4096_; 
lean_dec_ref(v_b_4020_);
lean_dec(v_a_4019_);
lean_dec_ref(v_leanOpts_4018_);
v_a_4089_ = lean_ctor_get(v___x_4034_, 0);
v_isSharedCheck_4096_ = !lean_is_exclusive(v___x_4034_);
if (v_isSharedCheck_4096_ == 0)
{
v___x_4091_ = v___x_4034_;
v_isShared_4092_ = v_isSharedCheck_4096_;
goto v_resetjp_4090_;
}
else
{
lean_inc(v_a_4089_);
lean_dec(v___x_4034_);
v___x_4091_ = lean_box(0);
v_isShared_4092_ = v_isSharedCheck_4096_;
goto v_resetjp_4090_;
}
v_resetjp_4090_:
{
lean_object* v___x_4094_; 
if (v_isShared_4092_ == 0)
{
v___x_4094_ = v___x_4091_;
goto v_reusejp_4093_;
}
else
{
lean_object* v_reuseFailAlloc_4095_; 
v_reuseFailAlloc_4095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4095_, 0, v_a_4089_);
v___x_4094_ = v_reuseFailAlloc_4095_;
goto v_reusejp_4093_;
}
v_reusejp_4093_:
{
return v___x_4094_;
}
}
}
}
v___jp_4024_:
{
lean_object* v___x_4027_; lean_object* v___x_4028_; 
v___x_4027_ = lean_unsigned_to_nat(1u);
v___x_4028_ = lean_nat_add(v_a_4019_, v___x_4027_);
lean_dec(v_a_4019_);
v_a_4019_ = v___x_4028_;
v_b_4020_ = v_fst_4025_;
v___y_4021_ = v_snd_4026_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg___boxed(lean_object* v_upperBound_4097_, lean_object* v_fst_4098_, lean_object* v___x_4099_, lean_object* v_leanOpts_4100_, lean_object* v_a_4101_, lean_object* v_b_4102_, lean_object* v___y_4103_, lean_object* v___y_4104_, lean_object* v___y_4105_){
_start:
{
lean_object* v_res_4106_; 
v_res_4106_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v_upperBound_4097_, v_fst_4098_, v___x_4099_, v_leanOpts_4100_, v_a_4101_, v_b_4102_, v___y_4103_, v___y_4104_);
lean_dec_ref(v___y_4104_);
lean_dec_ref(v___x_4099_);
lean_dec_ref(v_fst_4098_);
lean_dec(v_upperBound_4097_);
return v_res_4106_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(lean_object* v_a_4107_, lean_object* v_b_4108_){
_start:
{
lean_object* v_next_4109_; 
v_next_4109_ = lean_ctor_get(v_a_4107_, 0);
lean_inc(v_next_4109_);
if (lean_obj_tag(v_next_4109_) == 0)
{
lean_dec_ref(v_a_4107_);
return v_b_4108_;
}
else
{
lean_object* v_upperBound_4110_; lean_object* v___x_4112_; uint8_t v_isShared_4113_; uint8_t v_isSharedCheck_4130_; 
v_upperBound_4110_ = lean_ctor_get(v_a_4107_, 1);
v_isSharedCheck_4130_ = !lean_is_exclusive(v_a_4107_);
if (v_isSharedCheck_4130_ == 0)
{
lean_object* v_unused_4131_; 
v_unused_4131_ = lean_ctor_get(v_a_4107_, 0);
lean_dec(v_unused_4131_);
v___x_4112_ = v_a_4107_;
v_isShared_4113_ = v_isSharedCheck_4130_;
goto v_resetjp_4111_;
}
else
{
lean_inc(v_upperBound_4110_);
lean_dec(v_a_4107_);
v___x_4112_ = lean_box(0);
v_isShared_4113_ = v_isSharedCheck_4130_;
goto v_resetjp_4111_;
}
v_resetjp_4111_:
{
lean_object* v_val_4114_; lean_object* v___x_4116_; uint8_t v_isShared_4117_; uint8_t v_isSharedCheck_4129_; 
v_val_4114_ = lean_ctor_get(v_next_4109_, 0);
v_isSharedCheck_4129_ = !lean_is_exclusive(v_next_4109_);
if (v_isSharedCheck_4129_ == 0)
{
v___x_4116_ = v_next_4109_;
v_isShared_4117_ = v_isSharedCheck_4129_;
goto v_resetjp_4115_;
}
else
{
lean_inc(v_val_4114_);
lean_dec(v_next_4109_);
v___x_4116_ = lean_box(0);
v_isShared_4117_ = v_isSharedCheck_4129_;
goto v_resetjp_4115_;
}
v_resetjp_4115_:
{
uint8_t v___x_4118_; 
v___x_4118_ = lean_nat_dec_lt(v_val_4114_, v_upperBound_4110_);
if (v___x_4118_ == 0)
{
lean_del_object(v___x_4116_);
lean_dec(v_val_4114_);
lean_del_object(v___x_4112_);
lean_dec(v_upperBound_4110_);
return v_b_4108_;
}
else
{
lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___x_4122_; 
v___x_4119_ = lean_unsigned_to_nat(1u);
v___x_4120_ = lean_nat_add(v_val_4114_, v___x_4119_);
if (v_isShared_4117_ == 0)
{
lean_ctor_set(v___x_4116_, 0, v___x_4120_);
v___x_4122_ = v___x_4116_;
goto v_reusejp_4121_;
}
else
{
lean_object* v_reuseFailAlloc_4128_; 
v_reuseFailAlloc_4128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4128_, 0, v___x_4120_);
v___x_4122_ = v_reuseFailAlloc_4128_;
goto v_reusejp_4121_;
}
v_reusejp_4121_:
{
lean_object* v___x_4124_; 
if (v_isShared_4113_ == 0)
{
lean_ctor_set(v___x_4112_, 0, v___x_4122_);
v___x_4124_ = v___x_4112_;
goto v_reusejp_4123_;
}
else
{
lean_object* v_reuseFailAlloc_4127_; 
v_reuseFailAlloc_4127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4127_, 0, v___x_4122_);
lean_ctor_set(v_reuseFailAlloc_4127_, 1, v_upperBound_4110_);
v___x_4124_ = v_reuseFailAlloc_4127_;
goto v_reusejp_4123_;
}
v_reusejp_4123_:
{
lean_object* v___x_4125_; 
v___x_4125_ = lean_array_push(v_b_4108_, v_val_4114_);
v_a_4107_ = v___x_4124_;
v_b_4108_ = v___x_4125_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore(lean_object* v_ws_4134_, lean_object* v_toUpdate_4135_, lean_object* v_leanOpts_4136_, uint8_t v_updateToolchain_4137_, lean_object* v_a_4138_){
_start:
{
lean_object* v___x_4140_; lean_object* v___x_4141_; 
v___x_4140_ = lean_box(1);
v___x_4141_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_4138_, v_ws_4134_, v_toUpdate_4135_, v___x_4140_);
if (lean_obj_tag(v___x_4141_) == 0)
{
lean_object* v_a_4142_; lean_object* v_snd_4143_; lean_object* v_packages_4144_; lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v_baseName_4147_; lean_object* v_depConfigs_4148_; lean_object* v___f_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___x_4153_; 
v_a_4142_ = lean_ctor_get(v___x_4141_, 0);
lean_inc(v_a_4142_);
lean_dec_ref_known(v___x_4141_, 1);
v_snd_4143_ = lean_ctor_get(v_a_4142_, 1);
lean_inc(v_snd_4143_);
lean_dec(v_a_4142_);
v_packages_4144_ = lean_ctor_get(v_ws_4134_, 4);
v___x_4145_ = lean_unsigned_to_nat(0u);
v___x_4146_ = lean_array_fget_borrowed(v_packages_4144_, v___x_4145_);
v_baseName_4147_ = lean_ctor_get(v___x_4146_, 1);
v_depConfigs_4148_ = lean_ctor_get(v___x_4146_, 12);
lean_inc(v___x_4146_);
lean_inc_ref(v_ws_4134_);
lean_inc(v_baseName_4147_);
v___f_4149_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed), 7, 3);
lean_closure_set(v___f_4149_, 0, v_baseName_4147_);
lean_closure_set(v___f_4149_, 1, v_ws_4134_);
lean_closure_set(v___f_4149_, 2, v___x_4146_);
v___x_4150_ = lean_array_get_size(v_depConfigs_4148_);
lean_inc_ref(v_depConfigs_4148_);
v___x_4151_ = l_Array_reverse___redArg(v_depConfigs_4148_);
v___x_4152_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0));
v___x_4153_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v___x_4150_, v___f_4149_, v___x_4151_, v___x_4145_, v___x_4152_, v_snd_4143_, v_a_4138_);
if (lean_obj_tag(v___x_4153_) == 0)
{
lean_object* v_a_4154_; lean_object* v_fst_4155_; lean_object* v_snd_4156_; lean_object* v___x_4158_; uint8_t v_isShared_4159_; uint8_t v_isSharedCheck_4231_; 
v_a_4154_ = lean_ctor_get(v___x_4153_, 0);
lean_inc(v_a_4154_);
lean_dec_ref_known(v___x_4153_, 1);
v_fst_4155_ = lean_ctor_get(v_a_4154_, 0);
v_snd_4156_ = lean_ctor_get(v_a_4154_, 1);
v_isSharedCheck_4231_ = !lean_is_exclusive(v_a_4154_);
if (v_isSharedCheck_4231_ == 0)
{
v___x_4158_ = v_a_4154_;
v_isShared_4159_ = v_isSharedCheck_4231_;
goto v_resetjp_4157_;
}
else
{
lean_inc(v_snd_4156_);
lean_inc(v_fst_4155_);
lean_dec(v_a_4154_);
v___x_4158_ = lean_box(0);
v_isShared_4159_ = v_isSharedCheck_4231_;
goto v_resetjp_4157_;
}
v_resetjp_4157_:
{
lean_object* v___y_4161_; 
if (v_updateToolchain_4137_ == 0)
{
v___y_4161_ = v_a_4138_;
goto v___jp_4160_;
}
else
{
lean_object* v___x_4222_; 
lean_inc_ref(v_ws_4134_);
v___x_4222_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_4138_, v_ws_4134_, v_fst_4155_);
if (lean_obj_tag(v___x_4222_) == 0)
{
lean_dec_ref_known(v___x_4222_, 1);
v___y_4161_ = v_a_4138_;
goto v___jp_4160_;
}
else
{
lean_object* v_a_4223_; lean_object* v___x_4225_; uint8_t v_isShared_4226_; uint8_t v_isSharedCheck_4230_; 
lean_del_object(v___x_4158_);
lean_dec(v_snd_4156_);
lean_dec(v_fst_4155_);
lean_dec_ref(v___x_4151_);
lean_dec_ref(v_leanOpts_4136_);
lean_dec_ref(v_ws_4134_);
v_a_4223_ = lean_ctor_get(v___x_4222_, 0);
v_isSharedCheck_4230_ = !lean_is_exclusive(v___x_4222_);
if (v_isSharedCheck_4230_ == 0)
{
v___x_4225_ = v___x_4222_;
v_isShared_4226_ = v_isSharedCheck_4230_;
goto v_resetjp_4224_;
}
else
{
lean_inc(v_a_4223_);
lean_dec(v___x_4222_);
v___x_4225_ = lean_box(0);
v_isShared_4226_ = v_isSharedCheck_4230_;
goto v_resetjp_4224_;
}
v_resetjp_4224_:
{
lean_object* v___x_4228_; 
if (v_isShared_4226_ == 0)
{
v___x_4228_ = v___x_4225_;
goto v_reusejp_4227_;
}
else
{
lean_object* v_reuseFailAlloc_4229_; 
v_reuseFailAlloc_4229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4229_, 0, v_a_4223_);
v___x_4228_ = v_reuseFailAlloc_4229_;
goto v_reusejp_4227_;
}
v_reusejp_4227_:
{
return v___x_4228_;
}
}
}
}
v___jp_4160_:
{
lean_object* v___x_4162_; lean_object* v___x_4163_; 
v___x_4162_ = lean_array_get_size(v_packages_4144_);
lean_inc_ref(v_leanOpts_4136_);
v___x_4163_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v___x_4150_, v_fst_4155_, v___x_4151_, v_leanOpts_4136_, v___x_4145_, v_ws_4134_, v_snd_4156_, v___y_4161_);
lean_dec_ref(v___x_4151_);
lean_dec(v_fst_4155_);
if (lean_obj_tag(v___x_4163_) == 0)
{
lean_object* v_a_4164_; lean_object* v___x_4166_; uint8_t v_isShared_4167_; uint8_t v_isSharedCheck_4213_; 
v_a_4164_ = lean_ctor_get(v___x_4163_, 0);
v_isSharedCheck_4213_ = !lean_is_exclusive(v___x_4163_);
if (v_isSharedCheck_4213_ == 0)
{
v___x_4166_ = v___x_4163_;
v_isShared_4167_ = v_isSharedCheck_4213_;
goto v_resetjp_4165_;
}
else
{
lean_inc(v_a_4164_);
lean_dec(v___x_4163_);
v___x_4166_ = lean_box(0);
v_isShared_4167_ = v_isSharedCheck_4213_;
goto v_resetjp_4165_;
}
v_resetjp_4165_:
{
lean_object* v_fst_4168_; lean_object* v_snd_4169_; lean_object* v___x_4171_; uint8_t v_isShared_4172_; uint8_t v_isSharedCheck_4212_; 
v_fst_4168_ = lean_ctor_get(v_a_4164_, 0);
v_snd_4169_ = lean_ctor_get(v_a_4164_, 1);
v_isSharedCheck_4212_ = !lean_is_exclusive(v_a_4164_);
if (v_isSharedCheck_4212_ == 0)
{
v___x_4171_ = v_a_4164_;
v_isShared_4172_ = v_isSharedCheck_4212_;
goto v_resetjp_4170_;
}
else
{
lean_inc(v_snd_4169_);
lean_inc(v_fst_4168_);
lean_dec(v_a_4164_);
v___x_4171_ = lean_box(0);
v_isShared_4172_ = v_isSharedCheck_4212_;
goto v_resetjp_4170_;
}
v_resetjp_4170_:
{
lean_object* v_packages_4173_; lean_object* v___x_4174_; lean_object* v___x_4175_; lean_object* v___x_4176_; lean_object* v___x_4178_; 
v_packages_4173_ = lean_ctor_get(v_fst_4168_, 4);
v___x_4174_ = lean_array_get_size(v_packages_4173_);
v___x_4175_ = lean_array_fget(v_packages_4173_, v___x_4145_);
v___x_4176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4176_, 0, v___x_4162_);
if (v_isShared_4159_ == 0)
{
lean_ctor_set(v___x_4158_, 1, v___x_4174_);
lean_ctor_set(v___x_4158_, 0, v___x_4176_);
v___x_4178_ = v___x_4158_;
goto v_reusejp_4177_;
}
else
{
lean_object* v_reuseFailAlloc_4211_; 
v_reuseFailAlloc_4211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4211_, 0, v___x_4176_);
lean_ctor_set(v_reuseFailAlloc_4211_, 1, v___x_4174_);
v___x_4178_ = v_reuseFailAlloc_4211_;
goto v_reusejp_4177_;
}
v_reusejp_4177_:
{
lean_object* v___x_4179_; lean_object* v___x_4180_; uint8_t v___x_4181_; 
v___x_4179_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v___x_4178_, v___x_4152_);
v___x_4180_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_fst_4168_, v___x_4175_, v___x_4179_);
v___x_4181_ = lean_nat_dec_eq(v___x_4162_, v___x_4174_);
if (v___x_4181_ == 0)
{
uint8_t v___x_4182_; lean_object* v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; 
lean_del_object(v___x_4171_);
lean_del_object(v___x_4166_);
v___x_4182_ = 1;
v___x_4183_ = lean_unsigned_to_nat(1u);
v___x_4184_ = lean_nat_add(v___x_4162_, v___x_4183_);
v___x_4185_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_4136_, v___x_4182_, v___x_4180_, v___x_4162_, v___x_4184_, v_snd_4169_, v___y_4161_);
if (lean_obj_tag(v___x_4185_) == 0)
{
lean_object* v_a_4186_; lean_object* v___x_4188_; uint8_t v_isShared_4189_; uint8_t v_isSharedCheck_4203_; 
v_a_4186_ = lean_ctor_get(v___x_4185_, 0);
v_isSharedCheck_4203_ = !lean_is_exclusive(v___x_4185_);
if (v_isSharedCheck_4203_ == 0)
{
v___x_4188_ = v___x_4185_;
v_isShared_4189_ = v_isSharedCheck_4203_;
goto v_resetjp_4187_;
}
else
{
lean_inc(v_a_4186_);
lean_dec(v___x_4185_);
v___x_4188_ = lean_box(0);
v_isShared_4189_ = v_isSharedCheck_4203_;
goto v_resetjp_4187_;
}
v_resetjp_4187_:
{
lean_object* v_fst_4190_; lean_object* v_snd_4191_; lean_object* v___x_4193_; uint8_t v_isShared_4194_; uint8_t v_isSharedCheck_4202_; 
v_fst_4190_ = lean_ctor_get(v_a_4186_, 0);
v_snd_4191_ = lean_ctor_get(v_a_4186_, 1);
v_isSharedCheck_4202_ = !lean_is_exclusive(v_a_4186_);
if (v_isSharedCheck_4202_ == 0)
{
v___x_4193_ = v_a_4186_;
v_isShared_4194_ = v_isSharedCheck_4202_;
goto v_resetjp_4192_;
}
else
{
lean_inc(v_snd_4191_);
lean_inc(v_fst_4190_);
lean_dec(v_a_4186_);
v___x_4193_ = lean_box(0);
v_isShared_4194_ = v_isSharedCheck_4202_;
goto v_resetjp_4192_;
}
v_resetjp_4192_:
{
lean_object* v___x_4195_; lean_object* v___x_4197_; 
v___x_4195_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v_fst_4190_);
if (v_isShared_4194_ == 0)
{
lean_ctor_set(v___x_4193_, 0, v___x_4195_);
v___x_4197_ = v___x_4193_;
goto v_reusejp_4196_;
}
else
{
lean_object* v_reuseFailAlloc_4201_; 
v_reuseFailAlloc_4201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4201_, 0, v___x_4195_);
lean_ctor_set(v_reuseFailAlloc_4201_, 1, v_snd_4191_);
v___x_4197_ = v_reuseFailAlloc_4201_;
goto v_reusejp_4196_;
}
v_reusejp_4196_:
{
lean_object* v___x_4199_; 
if (v_isShared_4189_ == 0)
{
lean_ctor_set(v___x_4188_, 0, v___x_4197_);
v___x_4199_ = v___x_4188_;
goto v_reusejp_4198_;
}
else
{
lean_object* v_reuseFailAlloc_4200_; 
v_reuseFailAlloc_4200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4200_, 0, v___x_4197_);
v___x_4199_ = v_reuseFailAlloc_4200_;
goto v_reusejp_4198_;
}
v_reusejp_4198_:
{
return v___x_4199_;
}
}
}
}
}
else
{
return v___x_4185_;
}
}
else
{
lean_object* v___x_4204_; lean_object* v___x_4206_; 
lean_dec_ref(v_leanOpts_4136_);
v___x_4204_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v___x_4180_);
if (v_isShared_4172_ == 0)
{
lean_ctor_set(v___x_4171_, 0, v___x_4204_);
v___x_4206_ = v___x_4171_;
goto v_reusejp_4205_;
}
else
{
lean_object* v_reuseFailAlloc_4210_; 
v_reuseFailAlloc_4210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4210_, 0, v___x_4204_);
lean_ctor_set(v_reuseFailAlloc_4210_, 1, v_snd_4169_);
v___x_4206_ = v_reuseFailAlloc_4210_;
goto v_reusejp_4205_;
}
v_reusejp_4205_:
{
lean_object* v___x_4208_; 
if (v_isShared_4167_ == 0)
{
lean_ctor_set(v___x_4166_, 0, v___x_4206_);
v___x_4208_ = v___x_4166_;
goto v_reusejp_4207_;
}
else
{
lean_object* v_reuseFailAlloc_4209_; 
v_reuseFailAlloc_4209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4209_, 0, v___x_4206_);
v___x_4208_ = v_reuseFailAlloc_4209_;
goto v_reusejp_4207_;
}
v_reusejp_4207_:
{
return v___x_4208_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4214_; lean_object* v___x_4216_; uint8_t v_isShared_4217_; uint8_t v_isSharedCheck_4221_; 
lean_del_object(v___x_4158_);
lean_dec_ref(v_leanOpts_4136_);
v_a_4214_ = lean_ctor_get(v___x_4163_, 0);
v_isSharedCheck_4221_ = !lean_is_exclusive(v___x_4163_);
if (v_isSharedCheck_4221_ == 0)
{
v___x_4216_ = v___x_4163_;
v_isShared_4217_ = v_isSharedCheck_4221_;
goto v_resetjp_4215_;
}
else
{
lean_inc(v_a_4214_);
lean_dec(v___x_4163_);
v___x_4216_ = lean_box(0);
v_isShared_4217_ = v_isSharedCheck_4221_;
goto v_resetjp_4215_;
}
v_resetjp_4215_:
{
lean_object* v___x_4219_; 
if (v_isShared_4217_ == 0)
{
v___x_4219_ = v___x_4216_;
goto v_reusejp_4218_;
}
else
{
lean_object* v_reuseFailAlloc_4220_; 
v_reuseFailAlloc_4220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4220_, 0, v_a_4214_);
v___x_4219_ = v_reuseFailAlloc_4220_;
goto v_reusejp_4218_;
}
v_reusejp_4218_:
{
return v___x_4219_;
}
}
}
}
}
}
else
{
lean_object* v_a_4232_; lean_object* v___x_4234_; uint8_t v_isShared_4235_; uint8_t v_isSharedCheck_4239_; 
lean_dec_ref(v___x_4151_);
lean_dec_ref(v_leanOpts_4136_);
lean_dec_ref(v_ws_4134_);
v_a_4232_ = lean_ctor_get(v___x_4153_, 0);
v_isSharedCheck_4239_ = !lean_is_exclusive(v___x_4153_);
if (v_isSharedCheck_4239_ == 0)
{
v___x_4234_ = v___x_4153_;
v_isShared_4235_ = v_isSharedCheck_4239_;
goto v_resetjp_4233_;
}
else
{
lean_inc(v_a_4232_);
lean_dec(v___x_4153_);
v___x_4234_ = lean_box(0);
v_isShared_4235_ = v_isSharedCheck_4239_;
goto v_resetjp_4233_;
}
v_resetjp_4233_:
{
lean_object* v___x_4237_; 
if (v_isShared_4235_ == 0)
{
v___x_4237_ = v___x_4234_;
goto v_reusejp_4236_;
}
else
{
lean_object* v_reuseFailAlloc_4238_; 
v_reuseFailAlloc_4238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4238_, 0, v_a_4232_);
v___x_4237_ = v_reuseFailAlloc_4238_;
goto v_reusejp_4236_;
}
v_reusejp_4236_:
{
return v___x_4237_;
}
}
}
}
else
{
lean_object* v_a_4240_; lean_object* v___x_4242_; uint8_t v_isShared_4243_; uint8_t v_isSharedCheck_4247_; 
lean_dec_ref(v_leanOpts_4136_);
lean_dec_ref(v_ws_4134_);
v_a_4240_ = lean_ctor_get(v___x_4141_, 0);
v_isSharedCheck_4247_ = !lean_is_exclusive(v___x_4141_);
if (v_isSharedCheck_4247_ == 0)
{
v___x_4242_ = v___x_4141_;
v_isShared_4243_ = v_isSharedCheck_4247_;
goto v_resetjp_4241_;
}
else
{
lean_inc(v_a_4240_);
lean_dec(v___x_4141_);
v___x_4242_ = lean_box(0);
v_isShared_4243_ = v_isSharedCheck_4247_;
goto v_resetjp_4241_;
}
v_resetjp_4241_:
{
lean_object* v___x_4245_; 
if (v_isShared_4243_ == 0)
{
v___x_4245_ = v___x_4242_;
goto v_reusejp_4244_;
}
else
{
lean_object* v_reuseFailAlloc_4246_; 
v_reuseFailAlloc_4246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4246_, 0, v_a_4240_);
v___x_4245_ = v_reuseFailAlloc_4246_;
goto v_reusejp_4244_;
}
v_reusejp_4244_:
{
return v___x_4245_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___boxed(lean_object* v_ws_4248_, lean_object* v_toUpdate_4249_, lean_object* v_leanOpts_4250_, lean_object* v_updateToolchain_4251_, lean_object* v_a_4252_, lean_object* v_a_4253_){
_start:
{
uint8_t v_updateToolchain_boxed_4254_; lean_object* v_res_4255_; 
v_updateToolchain_boxed_4254_ = lean_unbox(v_updateToolchain_4251_);
v_res_4255_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore(v_ws_4248_, v_toUpdate_4249_, v_leanOpts_4250_, v_updateToolchain_boxed_4254_, v_a_4252_);
lean_dec_ref(v_a_4252_);
return v_res_4255_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5(lean_object* v_00_u03b1_4256_, lean_object* v_00_u03b2_4257_, lean_object* v_n_4258_, lean_object* v_f_4259_, lean_object* v_xs_4260_, lean_object* v_k_4261_, lean_object* v_h_4262_, lean_object* v_acc_4263_, lean_object* v___y_4264_, lean_object* v___y_4265_){
_start:
{
lean_object* v___x_4267_; 
v___x_4267_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v_n_4258_, v_f_4259_, v_xs_4260_, v_k_4261_, v_acc_4263_, v___y_4264_, v___y_4265_);
return v___x_4267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___boxed(lean_object* v_00_u03b1_4268_, lean_object* v_00_u03b2_4269_, lean_object* v_n_4270_, lean_object* v_f_4271_, lean_object* v_xs_4272_, lean_object* v_k_4273_, lean_object* v_h_4274_, lean_object* v_acc_4275_, lean_object* v___y_4276_, lean_object* v___y_4277_, lean_object* v___y_4278_){
_start:
{
lean_object* v_res_4279_; 
v_res_4279_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5(v_00_u03b1_4268_, v_00_u03b2_4269_, v_n_4270_, v_f_4271_, v_xs_4272_, v_k_4273_, v_h_4274_, v_acc_4275_, v___y_4276_, v___y_4277_);
lean_dec_ref(v___y_4277_);
lean_dec_ref(v_xs_4272_);
lean_dec(v_n_4270_);
return v_res_4279_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6(lean_object* v_inst_4280_, lean_object* v_R_4281_, lean_object* v_a_4282_, lean_object* v_b_4283_){
_start:
{
lean_object* v___x_4284_; 
v___x_4284_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v_a_4282_, v_b_4283_);
return v___x_4284_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7(lean_object* v_leanOpts_4285_, uint8_t v_reconfigure_4286_, lean_object* v_ws_4287_, lean_object* v_i_4288_, lean_object* v_i__lt_4289_, lean_object* v_next_4290_, lean_object* v_lt__next_4291_, lean_object* v___y_4292_, lean_object* v___y_4293_){
_start:
{
lean_object* v___x_4295_; 
v___x_4295_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_4285_, v_reconfigure_4286_, v_ws_4287_, v_i_4288_, v_next_4290_, v___y_4292_, v___y_4293_);
return v___x_4295_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___boxed(lean_object* v_leanOpts_4296_, lean_object* v_reconfigure_4297_, lean_object* v_ws_4298_, lean_object* v_i_4299_, lean_object* v_i__lt_4300_, lean_object* v_next_4301_, lean_object* v_lt__next_4302_, lean_object* v___y_4303_, lean_object* v___y_4304_, lean_object* v___y_4305_){
_start:
{
uint8_t v_reconfigure_boxed_4306_; lean_object* v_res_4307_; 
v_reconfigure_boxed_4306_ = lean_unbox(v_reconfigure_4297_);
v_res_4307_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7(v_leanOpts_4296_, v_reconfigure_boxed_4306_, v_ws_4298_, v_i_4299_, v_i__lt_4300_, v_next_4301_, v_lt__next_4302_, v___y_4303_, v___y_4304_);
lean_dec_ref(v___y_4304_);
return v_res_4307_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8(lean_object* v_upperBound_4308_, lean_object* v_fst_4309_, lean_object* v___x_4310_, lean_object* v_leanOpts_4311_, lean_object* v_inst_4312_, lean_object* v_R_4313_, lean_object* v_a_4314_, lean_object* v_b_4315_, lean_object* v_c_4316_, lean_object* v___y_4317_, lean_object* v___y_4318_){
_start:
{
lean_object* v___x_4320_; 
v___x_4320_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v_upperBound_4308_, v_fst_4309_, v___x_4310_, v_leanOpts_4311_, v_a_4314_, v_b_4315_, v___y_4317_, v___y_4318_);
return v___x_4320_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___boxed(lean_object* v_upperBound_4321_, lean_object* v_fst_4322_, lean_object* v___x_4323_, lean_object* v_leanOpts_4324_, lean_object* v_inst_4325_, lean_object* v_R_4326_, lean_object* v_a_4327_, lean_object* v_b_4328_, lean_object* v_c_4329_, lean_object* v___y_4330_, lean_object* v___y_4331_, lean_object* v___y_4332_){
_start:
{
lean_object* v_res_4333_; 
v_res_4333_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8(v_upperBound_4321_, v_fst_4322_, v___x_4323_, v_leanOpts_4324_, v_inst_4325_, v_R_4326_, v_a_4327_, v_b_4328_, v_c_4329_, v___y_4330_, v___y_4331_);
lean_dec_ref(v___y_4331_);
lean_dec_ref(v___x_4323_);
lean_dec_ref(v_fst_4322_);
lean_dec(v_upperBound_4321_);
return v_res_4333_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6(lean_object* v_00_u03b2_4334_, lean_object* v_msg_4335_){
_start:
{
lean_object* v___x_4336_; 
v___x_4336_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v_msg_4335_);
return v___x_4336_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4(lean_object* v_00_u03b2_4337_, lean_object* v_k_4338_, lean_object* v_v_4339_, lean_object* v_t_4340_){
_start:
{
lean_object* v___x_4341_; 
v___x_4341_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_4338_, v_v_4339_, v_t_4340_);
return v___x_4341_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5(lean_object* v_init_4342_, lean_object* v_t_4343_){
_start:
{
lean_object* v___x_4344_; 
v___x_4344_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v_init_4342_, v_t_4343_);
return v___x_4344_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9(lean_object* v_pkg_4345_, lean_object* v_leanOpts_4346_, uint8_t v_reconfigure_4347_, lean_object* v_start_4348_, lean_object* v_as_4349_, size_t v_i_4350_, size_t v_stop_4351_, lean_object* v_b_4352_, lean_object* v___y_4353_, lean_object* v___y_4354_){
_start:
{
lean_object* v___x_4356_; 
v___x_4356_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_4345_, v_leanOpts_4346_, v_reconfigure_4347_, v_as_4349_, v_i_4350_, v_stop_4351_, v_b_4352_, v___y_4353_, v___y_4354_);
return v___x_4356_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___boxed(lean_object* v_pkg_4357_, lean_object* v_leanOpts_4358_, lean_object* v_reconfigure_4359_, lean_object* v_start_4360_, lean_object* v_as_4361_, lean_object* v_i_4362_, lean_object* v_stop_4363_, lean_object* v_b_4364_, lean_object* v___y_4365_, lean_object* v___y_4366_, lean_object* v___y_4367_){
_start:
{
uint8_t v_reconfigure_boxed_4368_; size_t v_i_boxed_4369_; size_t v_stop_boxed_4370_; lean_object* v_res_4371_; 
v_reconfigure_boxed_4368_ = lean_unbox(v_reconfigure_4359_);
v_i_boxed_4369_ = lean_unbox_usize(v_i_4362_);
lean_dec(v_i_4362_);
v_stop_boxed_4370_ = lean_unbox_usize(v_stop_4363_);
lean_dec(v_stop_4363_);
v_res_4371_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9(v_pkg_4357_, v_leanOpts_4358_, v_reconfigure_boxed_4368_, v_start_4360_, v_as_4361_, v_i_boxed_4369_, v_stop_boxed_4370_, v_b_4364_, v___y_4365_, v___y_4366_);
lean_dec_ref(v___y_4366_);
lean_dec_ref(v_as_4361_);
lean_dec(v_start_4360_);
return v_res_4371_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(lean_object* v_entries_4372_, lean_object* v_as_4373_, size_t v_i_4374_, size_t v_stop_4375_, lean_object* v_b_4376_){
_start:
{
lean_object* v___y_4378_; uint8_t v___x_4382_; 
v___x_4382_ = lean_usize_dec_eq(v_i_4374_, v_stop_4375_);
if (v___x_4382_ == 0)
{
lean_object* v___x_4383_; lean_object* v_baseName_4384_; lean_object* v_relConfigFile_4385_; lean_object* v_relManifestFile_4386_; lean_object* v___x_4387_; 
v___x_4383_ = lean_array_uget_borrowed(v_as_4373_, v_i_4374_);
v_baseName_4384_ = lean_ctor_get(v___x_4383_, 1);
v_relConfigFile_4385_ = lean_ctor_get(v___x_4383_, 8);
v_relManifestFile_4386_ = lean_ctor_get(v___x_4383_, 9);
v___x_4387_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_entries_4372_, v_baseName_4384_);
if (lean_obj_tag(v___x_4387_) == 0)
{
v___y_4378_ = v_b_4376_;
goto v___jp_4377_;
}
else
{
lean_object* v_val_4388_; lean_object* v___x_4390_; uint8_t v_isShared_4391_; uint8_t v_isSharedCheck_4409_; 
v_val_4388_ = lean_ctor_get(v___x_4387_, 0);
v_isSharedCheck_4409_ = !lean_is_exclusive(v___x_4387_);
if (v_isSharedCheck_4409_ == 0)
{
v___x_4390_ = v___x_4387_;
v_isShared_4391_ = v_isSharedCheck_4409_;
goto v_resetjp_4389_;
}
else
{
lean_inc(v_val_4388_);
lean_dec(v___x_4387_);
v___x_4390_ = lean_box(0);
v_isShared_4391_ = v_isSharedCheck_4409_;
goto v_resetjp_4389_;
}
v_resetjp_4389_:
{
lean_object* v_name_4392_; lean_object* v_scope_4393_; uint8_t v_inherited_4394_; lean_object* v_src_4395_; lean_object* v___x_4397_; uint8_t v_isShared_4398_; uint8_t v_isSharedCheck_4406_; 
v_name_4392_ = lean_ctor_get(v_val_4388_, 0);
v_scope_4393_ = lean_ctor_get(v_val_4388_, 1);
v_inherited_4394_ = lean_ctor_get_uint8(v_val_4388_, sizeof(void*)*5);
v_src_4395_ = lean_ctor_get(v_val_4388_, 4);
v_isSharedCheck_4406_ = !lean_is_exclusive(v_val_4388_);
if (v_isSharedCheck_4406_ == 0)
{
lean_object* v_unused_4407_; lean_object* v_unused_4408_; 
v_unused_4407_ = lean_ctor_get(v_val_4388_, 3);
lean_dec(v_unused_4407_);
v_unused_4408_ = lean_ctor_get(v_val_4388_, 2);
lean_dec(v_unused_4408_);
v___x_4397_ = v_val_4388_;
v_isShared_4398_ = v_isSharedCheck_4406_;
goto v_resetjp_4396_;
}
else
{
lean_inc(v_src_4395_);
lean_inc(v_scope_4393_);
lean_inc(v_name_4392_);
lean_dec(v_val_4388_);
v___x_4397_ = lean_box(0);
v_isShared_4398_ = v_isSharedCheck_4406_;
goto v_resetjp_4396_;
}
v_resetjp_4396_:
{
lean_object* v___x_4400_; 
lean_inc_ref(v_relManifestFile_4386_);
if (v_isShared_4391_ == 0)
{
lean_ctor_set(v___x_4390_, 0, v_relManifestFile_4386_);
v___x_4400_ = v___x_4390_;
goto v_reusejp_4399_;
}
else
{
lean_object* v_reuseFailAlloc_4405_; 
v_reuseFailAlloc_4405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4405_, 0, v_relManifestFile_4386_);
v___x_4400_ = v_reuseFailAlloc_4405_;
goto v_reusejp_4399_;
}
v_reusejp_4399_:
{
lean_object* v___x_4402_; 
lean_inc_ref(v_relConfigFile_4385_);
if (v_isShared_4398_ == 0)
{
lean_ctor_set(v___x_4397_, 3, v___x_4400_);
lean_ctor_set(v___x_4397_, 2, v_relConfigFile_4385_);
v___x_4402_ = v___x_4397_;
goto v_reusejp_4401_;
}
else
{
lean_object* v_reuseFailAlloc_4404_; 
v_reuseFailAlloc_4404_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4404_, 0, v_name_4392_);
lean_ctor_set(v_reuseFailAlloc_4404_, 1, v_scope_4393_);
lean_ctor_set(v_reuseFailAlloc_4404_, 2, v_relConfigFile_4385_);
lean_ctor_set(v_reuseFailAlloc_4404_, 3, v___x_4400_);
lean_ctor_set(v_reuseFailAlloc_4404_, 4, v_src_4395_);
lean_ctor_set_uint8(v_reuseFailAlloc_4404_, sizeof(void*)*5, v_inherited_4394_);
v___x_4402_ = v_reuseFailAlloc_4404_;
goto v_reusejp_4401_;
}
v_reusejp_4401_:
{
lean_object* v___x_4403_; 
v___x_4403_ = lean_array_push(v_b_4376_, v___x_4402_);
v___y_4378_ = v___x_4403_;
goto v___jp_4377_;
}
}
}
}
}
}
else
{
return v_b_4376_;
}
v___jp_4377_:
{
size_t v___x_4379_; size_t v___x_4380_; 
v___x_4379_ = ((size_t)1ULL);
v___x_4380_ = lean_usize_add(v_i_4374_, v___x_4379_);
v_i_4374_ = v___x_4380_;
v_b_4376_ = v___y_4378_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0___boxed(lean_object* v_entries_4410_, lean_object* v_as_4411_, lean_object* v_i_4412_, lean_object* v_stop_4413_, lean_object* v_b_4414_){
_start:
{
size_t v_i_boxed_4415_; size_t v_stop_boxed_4416_; lean_object* v_res_4417_; 
v_i_boxed_4415_ = lean_unbox_usize(v_i_4412_);
lean_dec(v_i_4412_);
v_stop_boxed_4416_ = lean_unbox_usize(v_stop_4413_);
lean_dec(v_stop_4413_);
v_res_4417_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(v_entries_4410_, v_as_4411_, v_i_boxed_4415_, v_stop_boxed_4416_, v_b_4414_);
lean_dec_ref(v_as_4411_);
lean_dec(v_entries_4410_);
return v_res_4417_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(lean_object* v_ws_4418_, lean_object* v_entries_4419_){
_start:
{
lean_object* v_packages_4421_; lean_object* v___y_4423_; lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v___x_4440_; uint8_t v___x_4441_; 
v_packages_4421_ = lean_ctor_get(v_ws_4418_, 4);
v___x_4438_ = lean_unsigned_to_nat(0u);
v___x_4439_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_4440_ = lean_array_get_size(v_packages_4421_);
v___x_4441_ = lean_nat_dec_lt(v___x_4438_, v___x_4440_);
if (v___x_4441_ == 0)
{
v___y_4423_ = v___x_4439_;
goto v___jp_4422_;
}
else
{
size_t v___x_4442_; size_t v___x_4443_; lean_object* v___x_4444_; 
v___x_4442_ = ((size_t)0ULL);
v___x_4443_ = lean_usize_of_nat(v___x_4440_);
v___x_4444_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(v_entries_4419_, v_packages_4421_, v___x_4442_, v___x_4443_, v___x_4439_);
v___y_4423_ = v___x_4444_;
goto v___jp_4422_;
}
v___jp_4422_:
{
lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v_config_4426_; lean_object* v_baseName_4427_; lean_object* v_dir_4428_; lean_object* v_relManifestFile_4429_; lean_object* v_toWorkspaceConfig_4430_; uint8_t v_fixedToolchain_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; lean_object* v_manifest_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; 
v___x_4424_ = lean_unsigned_to_nat(0u);
v___x_4425_ = lean_array_fget_borrowed(v_packages_4421_, v___x_4424_);
v_config_4426_ = lean_ctor_get(v___x_4425_, 6);
v_baseName_4427_ = lean_ctor_get(v___x_4425_, 1);
v_dir_4428_ = lean_ctor_get(v___x_4425_, 4);
v_relManifestFile_4429_ = lean_ctor_get(v___x_4425_, 9);
v_toWorkspaceConfig_4430_ = lean_ctor_get(v_config_4426_, 0);
v_fixedToolchain_4431_ = lean_ctor_get_uint8(v_config_4426_, sizeof(void*)*29 + 6);
v___x_4432_ = l_Lake_defaultLakeDir;
lean_inc_ref(v_toWorkspaceConfig_4430_);
v___x_4433_ = l_System_FilePath_normalize(v_toWorkspaceConfig_4430_);
v___x_4434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4434_, 0, v___x_4433_);
lean_inc(v_baseName_4427_);
v_manifest_4435_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_manifest_4435_, 0, v_baseName_4427_);
lean_ctor_set(v_manifest_4435_, 1, v___x_4432_);
lean_ctor_set(v_manifest_4435_, 2, v___x_4434_);
lean_ctor_set(v_manifest_4435_, 3, v___y_4423_);
lean_ctor_set_uint8(v_manifest_4435_, sizeof(void*)*4, v_fixedToolchain_4431_);
lean_inc_ref(v_relManifestFile_4429_);
lean_inc_ref(v_dir_4428_);
v___x_4436_ = l_Lake_joinRelative(v_dir_4428_, v_relManifestFile_4429_);
v___x_4437_ = l_Lake_Manifest_save(v_manifest_4435_, v___x_4436_);
lean_dec_ref(v___x_4436_);
return v___x_4437_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest___boxed(lean_object* v_ws_4445_, lean_object* v_entries_4446_, lean_object* v_a_4447_){
_start:
{
lean_object* v_res_4448_; 
v_res_4448_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(v_ws_4445_, v_entries_4446_);
lean_dec(v_entries_4446_);
lean_dec_ref(v_ws_4445_);
return v_res_4448_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(lean_object* v_pkg_4449_, lean_object* v_as_4450_, size_t v_i_4451_, size_t v_stop_4452_, lean_object* v_b_4453_, lean_object* v___y_4454_, lean_object* v___y_4455_){
_start:
{
lean_object* v_a_4458_; uint8_t v___x_4462_; 
v___x_4462_ = lean_usize_dec_eq(v_i_4451_, v_stop_4452_);
if (v___x_4462_ == 0)
{
lean_object* v___x_4463_; lean_object* v___x_4464_; lean_object* v___x_6568__overap_4465_; lean_object* v___x_4466_; 
v___x_4463_ = lean_unsigned_to_nat(0u);
v___x_4464_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_6568__overap_4465_ = lean_array_uget_borrowed(v_as_4450_, v_i_4451_);
lean_inc(v___x_6568__overap_4465_);
lean_inc(v___y_4454_);
lean_inc_ref(v_pkg_4449_);
v___x_4466_ = lean_apply_4(v___x_6568__overap_4465_, v_pkg_4449_, v___y_4454_, v___x_4464_, lean_box(0));
if (lean_obj_tag(v___x_4466_) == 0)
{
lean_object* v_a_4467_; lean_object* v_a_4468_; lean_object* v___x_4469_; uint8_t v___x_4470_; 
v_a_4467_ = lean_ctor_get(v___x_4466_, 0);
lean_inc(v_a_4467_);
v_a_4468_ = lean_ctor_get(v___x_4466_, 1);
lean_inc(v_a_4468_);
lean_dec_ref_known(v___x_4466_, 2);
v___x_4469_ = lean_array_get_size(v_a_4468_);
v___x_4470_ = lean_nat_dec_lt(v___x_4463_, v___x_4469_);
if (v___x_4470_ == 0)
{
lean_dec(v_a_4468_);
v_a_4458_ = v_a_4467_;
goto v___jp_4457_;
}
else
{
lean_object* v___x_4471_; size_t v___x_4472_; size_t v___x_4473_; lean_object* v___x_4474_; 
v___x_4471_ = lean_box(0);
v___x_4472_ = ((size_t)0ULL);
v___x_4473_ = lean_usize_of_nat(v___x_4469_);
v___x_4474_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4468_, v___x_4472_, v___x_4473_, v___x_4471_, v___y_4455_);
lean_dec(v_a_4468_);
if (lean_obj_tag(v___x_4474_) == 0)
{
lean_dec_ref_known(v___x_4474_, 1);
v_a_4458_ = v_a_4467_;
goto v___jp_4457_;
}
else
{
lean_dec(v_a_4467_);
lean_dec_ref(v_pkg_4449_);
return v___x_4474_;
}
}
}
else
{
lean_object* v_a_4475_; lean_object* v___x_4476_; uint8_t v___x_4477_; 
lean_dec_ref(v_pkg_4449_);
v_a_4475_ = lean_ctor_get(v___x_4466_, 1);
lean_inc(v_a_4475_);
lean_dec_ref_known(v___x_4466_, 2);
v___x_4476_ = lean_array_get_size(v_a_4475_);
v___x_4477_ = lean_nat_dec_lt(v___x_4463_, v___x_4476_);
if (v___x_4477_ == 0)
{
lean_object* v___x_4478_; lean_object* v___x_4479_; 
lean_dec(v_a_4475_);
v___x_4478_ = lean_box(0);
v___x_4479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4479_, 0, v___x_4478_);
return v___x_4479_;
}
else
{
lean_object* v___x_4480_; size_t v___x_4481_; size_t v___x_4482_; lean_object* v___x_4483_; 
v___x_4480_ = lean_box(0);
v___x_4481_ = ((size_t)0ULL);
v___x_4482_ = lean_usize_of_nat(v___x_4476_);
v___x_4483_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4475_, v___x_4481_, v___x_4482_, v___x_4480_, v___y_4455_);
lean_dec(v_a_4475_);
if (lean_obj_tag(v___x_4483_) == 0)
{
lean_object* v___x_4485_; uint8_t v_isShared_4486_; uint8_t v_isSharedCheck_4490_; 
v_isSharedCheck_4490_ = !lean_is_exclusive(v___x_4483_);
if (v_isSharedCheck_4490_ == 0)
{
lean_object* v_unused_4491_; 
v_unused_4491_ = lean_ctor_get(v___x_4483_, 0);
lean_dec(v_unused_4491_);
v___x_4485_ = v___x_4483_;
v_isShared_4486_ = v_isSharedCheck_4490_;
goto v_resetjp_4484_;
}
else
{
lean_dec(v___x_4483_);
v___x_4485_ = lean_box(0);
v_isShared_4486_ = v_isSharedCheck_4490_;
goto v_resetjp_4484_;
}
v_resetjp_4484_:
{
lean_object* v___x_4488_; 
if (v_isShared_4486_ == 0)
{
lean_ctor_set_tag(v___x_4485_, 1);
lean_ctor_set(v___x_4485_, 0, v___x_4480_);
v___x_4488_ = v___x_4485_;
goto v_reusejp_4487_;
}
else
{
lean_object* v_reuseFailAlloc_4489_; 
v_reuseFailAlloc_4489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4489_, 0, v___x_4480_);
v___x_4488_ = v_reuseFailAlloc_4489_;
goto v_reusejp_4487_;
}
v_reusejp_4487_:
{
return v___x_4488_;
}
}
}
else
{
return v___x_4483_;
}
}
}
}
else
{
lean_object* v___x_4492_; 
lean_dec_ref(v_pkg_4449_);
v___x_4492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4492_, 0, v_b_4453_);
return v___x_4492_;
}
v___jp_4457_:
{
size_t v___x_4459_; size_t v___x_4460_; 
v___x_4459_ = ((size_t)1ULL);
v___x_4460_ = lean_usize_add(v_i_4451_, v___x_4459_);
v_i_4451_ = v___x_4460_;
v_b_4453_ = v_a_4458_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0___boxed(lean_object* v_pkg_4493_, lean_object* v_as_4494_, lean_object* v_i_4495_, lean_object* v_stop_4496_, lean_object* v_b_4497_, lean_object* v___y_4498_, lean_object* v___y_4499_, lean_object* v___y_4500_){
_start:
{
size_t v_i_boxed_4501_; size_t v_stop_boxed_4502_; lean_object* v_res_4503_; 
v_i_boxed_4501_ = lean_unbox_usize(v_i_4495_);
lean_dec(v_i_4495_);
v_stop_boxed_4502_ = lean_unbox_usize(v_stop_4496_);
lean_dec(v_stop_4496_);
v_res_4503_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(v_pkg_4493_, v_as_4494_, v_i_boxed_4501_, v_stop_boxed_4502_, v_b_4497_, v___y_4498_, v___y_4499_);
lean_dec_ref(v___y_4499_);
lean_dec(v___y_4498_);
lean_dec_ref(v_as_4494_);
return v_res_4503_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(lean_object* v_pkg_4505_, lean_object* v_a_4506_, lean_object* v_a_4507_){
_start:
{
lean_object* v_baseName_4509_; lean_object* v_postUpdateHooks_4510_; lean_object* v___x_4511_; lean_object* v___x_4512_; uint8_t v___x_4513_; 
v_baseName_4509_ = lean_ctor_get(v_pkg_4505_, 1);
v_postUpdateHooks_4510_ = lean_ctor_get(v_pkg_4505_, 21);
lean_inc_ref(v_postUpdateHooks_4510_);
v___x_4511_ = lean_array_get_size(v_postUpdateHooks_4510_);
v___x_4512_ = lean_unsigned_to_nat(0u);
v___x_4513_ = lean_nat_dec_eq(v___x_4511_, v___x_4512_);
if (v___x_4513_ == 0)
{
lean_object* v___x_4514_; lean_object* v___x_4515_; lean_object* v___x_4516_; uint8_t v___x_4517_; lean_object* v___x_4518_; lean_object* v___x_4519_; lean_object* v___x_4520_; uint8_t v___x_4521_; 
lean_inc(v_baseName_4509_);
v___x_4514_ = l_Lean_Name_toString(v_baseName_4509_, v___x_4513_);
v___x_4515_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___closed__0));
v___x_4516_ = lean_string_append(v___x_4514_, v___x_4515_);
v___x_4517_ = 1;
v___x_4518_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4518_, 0, v___x_4516_);
lean_ctor_set_uint8(v___x_4518_, sizeof(void*)*1, v___x_4517_);
lean_inc_ref(v_a_4507_);
v___x_4519_ = lean_apply_2(v_a_4507_, v___x_4518_, lean_box(0));
v___x_4520_ = lean_box(0);
v___x_4521_ = lean_nat_dec_lt(v___x_4512_, v___x_4511_);
if (v___x_4521_ == 0)
{
lean_object* v___x_4522_; 
lean_dec_ref(v_postUpdateHooks_4510_);
lean_dec_ref(v_pkg_4505_);
v___x_4522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4522_, 0, v___x_4520_);
return v___x_4522_;
}
else
{
size_t v___x_4523_; size_t v___x_4524_; lean_object* v___x_4525_; 
v___x_4523_ = ((size_t)0ULL);
v___x_4524_ = lean_usize_of_nat(v___x_4511_);
v___x_4525_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(v_pkg_4505_, v_postUpdateHooks_4510_, v___x_4523_, v___x_4524_, v___x_4520_, v_a_4506_, v_a_4507_);
lean_dec_ref(v_postUpdateHooks_4510_);
return v___x_4525_;
}
}
else
{
lean_object* v___x_4526_; lean_object* v___x_4527_; 
lean_dec_ref(v_postUpdateHooks_4510_);
lean_dec_ref(v_pkg_4505_);
v___x_4526_ = lean_box(0);
v___x_4527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4527_, 0, v___x_4526_);
return v___x_4527_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___boxed(lean_object* v_pkg_4528_, lean_object* v_a_4529_, lean_object* v_a_4530_, lean_object* v_a_4531_){
_start:
{
lean_object* v_res_4532_; 
v_res_4532_ = l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(v_pkg_4528_, v_a_4529_, v_a_4530_);
lean_dec_ref(v_a_4530_);
lean_dec(v_a_4529_);
return v_res_4532_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(lean_object* v_a_4533_, lean_object* v_ws_4534_, lean_object* v_toUpdate_4535_, lean_object* v_leanOpts_4536_, uint8_t v_updateToolchain_4537_){
_start:
{
lean_object* v___x_4539_; lean_object* v___x_4540_; 
v___x_4539_ = lean_box(1);
v___x_4540_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_4533_, v_ws_4534_, v_toUpdate_4535_, v___x_4539_);
if (lean_obj_tag(v___x_4540_) == 0)
{
lean_object* v_a_4541_; lean_object* v_snd_4542_; lean_object* v_packages_4543_; lean_object* v___x_4544_; lean_object* v___x_4545_; lean_object* v_baseName_4546_; lean_object* v_depConfigs_4547_; lean_object* v___f_4548_; lean_object* v___x_4549_; lean_object* v___x_4550_; lean_object* v___x_4551_; lean_object* v___x_4552_; 
v_a_4541_ = lean_ctor_get(v___x_4540_, 0);
lean_inc(v_a_4541_);
lean_dec_ref_known(v___x_4540_, 1);
v_snd_4542_ = lean_ctor_get(v_a_4541_, 1);
lean_inc(v_snd_4542_);
lean_dec(v_a_4541_);
v_packages_4543_ = lean_ctor_get(v_ws_4534_, 4);
v___x_4544_ = lean_unsigned_to_nat(0u);
v___x_4545_ = lean_array_fget_borrowed(v_packages_4543_, v___x_4544_);
v_baseName_4546_ = lean_ctor_get(v___x_4545_, 1);
v_depConfigs_4547_ = lean_ctor_get(v___x_4545_, 12);
lean_inc(v___x_4545_);
lean_inc_ref(v_ws_4534_);
lean_inc(v_baseName_4546_);
v___f_4548_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed), 7, 3);
lean_closure_set(v___f_4548_, 0, v_baseName_4546_);
lean_closure_set(v___f_4548_, 1, v_ws_4534_);
lean_closure_set(v___f_4548_, 2, v___x_4545_);
v___x_4549_ = lean_array_get_size(v_depConfigs_4547_);
lean_inc_ref(v_depConfigs_4547_);
v___x_4550_ = l_Array_reverse___redArg(v_depConfigs_4547_);
v___x_4551_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0));
v___x_4552_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v___x_4549_, v___f_4548_, v___x_4550_, v___x_4544_, v___x_4551_, v_snd_4542_, v_a_4533_);
if (lean_obj_tag(v___x_4552_) == 0)
{
lean_object* v_a_4553_; lean_object* v_fst_4554_; lean_object* v_snd_4555_; lean_object* v___x_4557_; uint8_t v_isShared_4558_; uint8_t v_isSharedCheck_4630_; 
v_a_4553_ = lean_ctor_get(v___x_4552_, 0);
lean_inc(v_a_4553_);
lean_dec_ref_known(v___x_4552_, 1);
v_fst_4554_ = lean_ctor_get(v_a_4553_, 0);
v_snd_4555_ = lean_ctor_get(v_a_4553_, 1);
v_isSharedCheck_4630_ = !lean_is_exclusive(v_a_4553_);
if (v_isSharedCheck_4630_ == 0)
{
v___x_4557_ = v_a_4553_;
v_isShared_4558_ = v_isSharedCheck_4630_;
goto v_resetjp_4556_;
}
else
{
lean_inc(v_snd_4555_);
lean_inc(v_fst_4554_);
lean_dec(v_a_4553_);
v___x_4557_ = lean_box(0);
v_isShared_4558_ = v_isSharedCheck_4630_;
goto v_resetjp_4556_;
}
v_resetjp_4556_:
{
lean_object* v___y_4560_; 
if (v_updateToolchain_4537_ == 0)
{
v___y_4560_ = v_a_4533_;
goto v___jp_4559_;
}
else
{
lean_object* v___x_4621_; 
lean_inc_ref(v_ws_4534_);
v___x_4621_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_4533_, v_ws_4534_, v_fst_4554_);
if (lean_obj_tag(v___x_4621_) == 0)
{
lean_dec_ref_known(v___x_4621_, 1);
v___y_4560_ = v_a_4533_;
goto v___jp_4559_;
}
else
{
lean_object* v_a_4622_; lean_object* v___x_4624_; uint8_t v_isShared_4625_; uint8_t v_isSharedCheck_4629_; 
lean_del_object(v___x_4557_);
lean_dec(v_snd_4555_);
lean_dec(v_fst_4554_);
lean_dec_ref(v___x_4550_);
lean_dec_ref(v_leanOpts_4536_);
lean_dec_ref(v_ws_4534_);
v_a_4622_ = lean_ctor_get(v___x_4621_, 0);
v_isSharedCheck_4629_ = !lean_is_exclusive(v___x_4621_);
if (v_isSharedCheck_4629_ == 0)
{
v___x_4624_ = v___x_4621_;
v_isShared_4625_ = v_isSharedCheck_4629_;
goto v_resetjp_4623_;
}
else
{
lean_inc(v_a_4622_);
lean_dec(v___x_4621_);
v___x_4624_ = lean_box(0);
v_isShared_4625_ = v_isSharedCheck_4629_;
goto v_resetjp_4623_;
}
v_resetjp_4623_:
{
lean_object* v___x_4627_; 
if (v_isShared_4625_ == 0)
{
v___x_4627_ = v___x_4624_;
goto v_reusejp_4626_;
}
else
{
lean_object* v_reuseFailAlloc_4628_; 
v_reuseFailAlloc_4628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4628_, 0, v_a_4622_);
v___x_4627_ = v_reuseFailAlloc_4628_;
goto v_reusejp_4626_;
}
v_reusejp_4626_:
{
return v___x_4627_;
}
}
}
}
v___jp_4559_:
{
lean_object* v___x_4561_; lean_object* v___x_4562_; 
v___x_4561_ = lean_array_get_size(v_packages_4543_);
lean_inc_ref(v_leanOpts_4536_);
v___x_4562_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v___x_4549_, v_fst_4554_, v___x_4550_, v_leanOpts_4536_, v___x_4544_, v_ws_4534_, v_snd_4555_, v___y_4560_);
lean_dec_ref(v___x_4550_);
lean_dec(v_fst_4554_);
if (lean_obj_tag(v___x_4562_) == 0)
{
lean_object* v_a_4563_; lean_object* v___x_4565_; uint8_t v_isShared_4566_; uint8_t v_isSharedCheck_4612_; 
v_a_4563_ = lean_ctor_get(v___x_4562_, 0);
v_isSharedCheck_4612_ = !lean_is_exclusive(v___x_4562_);
if (v_isSharedCheck_4612_ == 0)
{
v___x_4565_ = v___x_4562_;
v_isShared_4566_ = v_isSharedCheck_4612_;
goto v_resetjp_4564_;
}
else
{
lean_inc(v_a_4563_);
lean_dec(v___x_4562_);
v___x_4565_ = lean_box(0);
v_isShared_4566_ = v_isSharedCheck_4612_;
goto v_resetjp_4564_;
}
v_resetjp_4564_:
{
lean_object* v_fst_4567_; lean_object* v_snd_4568_; lean_object* v___x_4570_; uint8_t v_isShared_4571_; uint8_t v_isSharedCheck_4611_; 
v_fst_4567_ = lean_ctor_get(v_a_4563_, 0);
v_snd_4568_ = lean_ctor_get(v_a_4563_, 1);
v_isSharedCheck_4611_ = !lean_is_exclusive(v_a_4563_);
if (v_isSharedCheck_4611_ == 0)
{
v___x_4570_ = v_a_4563_;
v_isShared_4571_ = v_isSharedCheck_4611_;
goto v_resetjp_4569_;
}
else
{
lean_inc(v_snd_4568_);
lean_inc(v_fst_4567_);
lean_dec(v_a_4563_);
v___x_4570_ = lean_box(0);
v_isShared_4571_ = v_isSharedCheck_4611_;
goto v_resetjp_4569_;
}
v_resetjp_4569_:
{
lean_object* v_packages_4572_; lean_object* v___x_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4577_; 
v_packages_4572_ = lean_ctor_get(v_fst_4567_, 4);
v___x_4573_ = lean_array_get_size(v_packages_4572_);
v___x_4574_ = lean_array_fget(v_packages_4572_, v___x_4544_);
v___x_4575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4575_, 0, v___x_4561_);
if (v_isShared_4558_ == 0)
{
lean_ctor_set(v___x_4557_, 1, v___x_4573_);
lean_ctor_set(v___x_4557_, 0, v___x_4575_);
v___x_4577_ = v___x_4557_;
goto v_reusejp_4576_;
}
else
{
lean_object* v_reuseFailAlloc_4610_; 
v_reuseFailAlloc_4610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4610_, 0, v___x_4575_);
lean_ctor_set(v_reuseFailAlloc_4610_, 1, v___x_4573_);
v___x_4577_ = v_reuseFailAlloc_4610_;
goto v_reusejp_4576_;
}
v_reusejp_4576_:
{
lean_object* v___x_4578_; lean_object* v___x_4579_; uint8_t v___x_4580_; 
v___x_4578_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v___x_4577_, v___x_4551_);
v___x_4579_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_fst_4567_, v___x_4574_, v___x_4578_);
v___x_4580_ = lean_nat_dec_eq(v___x_4561_, v___x_4573_);
if (v___x_4580_ == 0)
{
uint8_t v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4583_; lean_object* v___x_4584_; 
lean_del_object(v___x_4570_);
lean_del_object(v___x_4565_);
v___x_4581_ = 1;
v___x_4582_ = lean_unsigned_to_nat(1u);
v___x_4583_ = lean_nat_add(v___x_4561_, v___x_4582_);
v___x_4584_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_4536_, v___x_4581_, v___x_4579_, v___x_4561_, v___x_4583_, v_snd_4568_, v___y_4560_);
if (lean_obj_tag(v___x_4584_) == 0)
{
lean_object* v_a_4585_; lean_object* v___x_4587_; uint8_t v_isShared_4588_; uint8_t v_isSharedCheck_4602_; 
v_a_4585_ = lean_ctor_get(v___x_4584_, 0);
v_isSharedCheck_4602_ = !lean_is_exclusive(v___x_4584_);
if (v_isSharedCheck_4602_ == 0)
{
v___x_4587_ = v___x_4584_;
v_isShared_4588_ = v_isSharedCheck_4602_;
goto v_resetjp_4586_;
}
else
{
lean_inc(v_a_4585_);
lean_dec(v___x_4584_);
v___x_4587_ = lean_box(0);
v_isShared_4588_ = v_isSharedCheck_4602_;
goto v_resetjp_4586_;
}
v_resetjp_4586_:
{
lean_object* v_fst_4589_; lean_object* v_snd_4590_; lean_object* v___x_4592_; uint8_t v_isShared_4593_; uint8_t v_isSharedCheck_4601_; 
v_fst_4589_ = lean_ctor_get(v_a_4585_, 0);
v_snd_4590_ = lean_ctor_get(v_a_4585_, 1);
v_isSharedCheck_4601_ = !lean_is_exclusive(v_a_4585_);
if (v_isSharedCheck_4601_ == 0)
{
v___x_4592_ = v_a_4585_;
v_isShared_4593_ = v_isSharedCheck_4601_;
goto v_resetjp_4591_;
}
else
{
lean_inc(v_snd_4590_);
lean_inc(v_fst_4589_);
lean_dec(v_a_4585_);
v___x_4592_ = lean_box(0);
v_isShared_4593_ = v_isSharedCheck_4601_;
goto v_resetjp_4591_;
}
v_resetjp_4591_:
{
lean_object* v___x_4594_; lean_object* v___x_4596_; 
v___x_4594_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v_fst_4589_);
if (v_isShared_4593_ == 0)
{
lean_ctor_set(v___x_4592_, 0, v___x_4594_);
v___x_4596_ = v___x_4592_;
goto v_reusejp_4595_;
}
else
{
lean_object* v_reuseFailAlloc_4600_; 
v_reuseFailAlloc_4600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4600_, 0, v___x_4594_);
lean_ctor_set(v_reuseFailAlloc_4600_, 1, v_snd_4590_);
v___x_4596_ = v_reuseFailAlloc_4600_;
goto v_reusejp_4595_;
}
v_reusejp_4595_:
{
lean_object* v___x_4598_; 
if (v_isShared_4588_ == 0)
{
lean_ctor_set(v___x_4587_, 0, v___x_4596_);
v___x_4598_ = v___x_4587_;
goto v_reusejp_4597_;
}
else
{
lean_object* v_reuseFailAlloc_4599_; 
v_reuseFailAlloc_4599_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4599_, 0, v___x_4596_);
v___x_4598_ = v_reuseFailAlloc_4599_;
goto v_reusejp_4597_;
}
v_reusejp_4597_:
{
return v___x_4598_;
}
}
}
}
}
else
{
return v___x_4584_;
}
}
else
{
lean_object* v___x_4603_; lean_object* v___x_4605_; 
lean_dec_ref(v_leanOpts_4536_);
v___x_4603_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v___x_4579_);
if (v_isShared_4571_ == 0)
{
lean_ctor_set(v___x_4570_, 0, v___x_4603_);
v___x_4605_ = v___x_4570_;
goto v_reusejp_4604_;
}
else
{
lean_object* v_reuseFailAlloc_4609_; 
v_reuseFailAlloc_4609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4609_, 0, v___x_4603_);
lean_ctor_set(v_reuseFailAlloc_4609_, 1, v_snd_4568_);
v___x_4605_ = v_reuseFailAlloc_4609_;
goto v_reusejp_4604_;
}
v_reusejp_4604_:
{
lean_object* v___x_4607_; 
if (v_isShared_4566_ == 0)
{
lean_ctor_set(v___x_4565_, 0, v___x_4605_);
v___x_4607_ = v___x_4565_;
goto v_reusejp_4606_;
}
else
{
lean_object* v_reuseFailAlloc_4608_; 
v_reuseFailAlloc_4608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4608_, 0, v___x_4605_);
v___x_4607_ = v_reuseFailAlloc_4608_;
goto v_reusejp_4606_;
}
v_reusejp_4606_:
{
return v___x_4607_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4613_; lean_object* v___x_4615_; uint8_t v_isShared_4616_; uint8_t v_isSharedCheck_4620_; 
lean_del_object(v___x_4557_);
lean_dec_ref(v_leanOpts_4536_);
v_a_4613_ = lean_ctor_get(v___x_4562_, 0);
v_isSharedCheck_4620_ = !lean_is_exclusive(v___x_4562_);
if (v_isSharedCheck_4620_ == 0)
{
v___x_4615_ = v___x_4562_;
v_isShared_4616_ = v_isSharedCheck_4620_;
goto v_resetjp_4614_;
}
else
{
lean_inc(v_a_4613_);
lean_dec(v___x_4562_);
v___x_4615_ = lean_box(0);
v_isShared_4616_ = v_isSharedCheck_4620_;
goto v_resetjp_4614_;
}
v_resetjp_4614_:
{
lean_object* v___x_4618_; 
if (v_isShared_4616_ == 0)
{
v___x_4618_ = v___x_4615_;
goto v_reusejp_4617_;
}
else
{
lean_object* v_reuseFailAlloc_4619_; 
v_reuseFailAlloc_4619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4619_, 0, v_a_4613_);
v___x_4618_ = v_reuseFailAlloc_4619_;
goto v_reusejp_4617_;
}
v_reusejp_4617_:
{
return v___x_4618_;
}
}
}
}
}
}
else
{
lean_object* v_a_4631_; lean_object* v___x_4633_; uint8_t v_isShared_4634_; uint8_t v_isSharedCheck_4638_; 
lean_dec_ref(v___x_4550_);
lean_dec_ref(v_leanOpts_4536_);
lean_dec_ref(v_ws_4534_);
v_a_4631_ = lean_ctor_get(v___x_4552_, 0);
v_isSharedCheck_4638_ = !lean_is_exclusive(v___x_4552_);
if (v_isSharedCheck_4638_ == 0)
{
v___x_4633_ = v___x_4552_;
v_isShared_4634_ = v_isSharedCheck_4638_;
goto v_resetjp_4632_;
}
else
{
lean_inc(v_a_4631_);
lean_dec(v___x_4552_);
v___x_4633_ = lean_box(0);
v_isShared_4634_ = v_isSharedCheck_4638_;
goto v_resetjp_4632_;
}
v_resetjp_4632_:
{
lean_object* v___x_4636_; 
if (v_isShared_4634_ == 0)
{
v___x_4636_ = v___x_4633_;
goto v_reusejp_4635_;
}
else
{
lean_object* v_reuseFailAlloc_4637_; 
v_reuseFailAlloc_4637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4637_, 0, v_a_4631_);
v___x_4636_ = v_reuseFailAlloc_4637_;
goto v_reusejp_4635_;
}
v_reusejp_4635_:
{
return v___x_4636_;
}
}
}
}
else
{
lean_object* v_a_4639_; lean_object* v___x_4641_; uint8_t v_isShared_4642_; uint8_t v_isSharedCheck_4646_; 
lean_dec_ref(v_leanOpts_4536_);
lean_dec_ref(v_ws_4534_);
v_a_4639_ = lean_ctor_get(v___x_4540_, 0);
v_isSharedCheck_4646_ = !lean_is_exclusive(v___x_4540_);
if (v_isSharedCheck_4646_ == 0)
{
v___x_4641_ = v___x_4540_;
v_isShared_4642_ = v_isSharedCheck_4646_;
goto v_resetjp_4640_;
}
else
{
lean_inc(v_a_4639_);
lean_dec(v___x_4540_);
v___x_4641_ = lean_box(0);
v_isShared_4642_ = v_isSharedCheck_4646_;
goto v_resetjp_4640_;
}
v_resetjp_4640_:
{
lean_object* v___x_4644_; 
if (v_isShared_4642_ == 0)
{
v___x_4644_ = v___x_4641_;
goto v_reusejp_4643_;
}
else
{
lean_object* v_reuseFailAlloc_4645_; 
v_reuseFailAlloc_4645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4645_, 0, v_a_4639_);
v___x_4644_ = v_reuseFailAlloc_4645_;
goto v_reusejp_4643_;
}
v_reusejp_4643_:
{
return v___x_4644_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0___boxed(lean_object* v_a_4647_, lean_object* v_ws_4648_, lean_object* v_toUpdate_4649_, lean_object* v_leanOpts_4650_, lean_object* v_updateToolchain_4651_, lean_object* v_a_4652_){
_start:
{
uint8_t v_updateToolchain_boxed_4653_; lean_object* v_res_4654_; 
v_updateToolchain_boxed_4653_ = lean_unbox(v_updateToolchain_4651_);
v_res_4654_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(v_a_4647_, v_ws_4648_, v_toUpdate_4649_, v_leanOpts_4650_, v_updateToolchain_boxed_4653_);
lean_dec_ref(v_a_4647_);
return v_res_4654_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(lean_object* v_as_4655_, size_t v_i_4656_, size_t v_stop_4657_, lean_object* v_b_4658_, lean_object* v___y_4659_, lean_object* v___y_4660_){
_start:
{
uint8_t v___x_4662_; 
v___x_4662_ = lean_usize_dec_eq(v_i_4656_, v_stop_4657_);
if (v___x_4662_ == 0)
{
lean_object* v___x_4663_; lean_object* v___x_4664_; 
v___x_4663_ = lean_array_uget_borrowed(v_as_4655_, v_i_4656_);
lean_inc(v___x_4663_);
v___x_4664_ = l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(v___x_4663_, v___y_4659_, v___y_4660_);
if (lean_obj_tag(v___x_4664_) == 0)
{
lean_object* v_a_4665_; size_t v___x_4666_; size_t v___x_4667_; 
v_a_4665_ = lean_ctor_get(v___x_4664_, 0);
lean_inc(v_a_4665_);
lean_dec_ref_known(v___x_4664_, 1);
v___x_4666_ = ((size_t)1ULL);
v___x_4667_ = lean_usize_add(v_i_4656_, v___x_4666_);
v_i_4656_ = v___x_4667_;
v_b_4658_ = v_a_4665_;
goto _start;
}
else
{
return v___x_4664_;
}
}
else
{
lean_object* v___x_4669_; 
v___x_4669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4669_, 0, v_b_4658_);
return v___x_4669_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1___boxed(lean_object* v_as_4670_, lean_object* v_i_4671_, lean_object* v_stop_4672_, lean_object* v_b_4673_, lean_object* v___y_4674_, lean_object* v___y_4675_, lean_object* v___y_4676_){
_start:
{
size_t v_i_boxed_4677_; size_t v_stop_boxed_4678_; lean_object* v_res_4679_; 
v_i_boxed_4677_ = lean_unbox_usize(v_i_4671_);
lean_dec(v_i_4671_);
v_stop_boxed_4678_ = lean_unbox_usize(v_stop_4672_);
lean_dec(v_stop_4672_);
v_res_4679_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(v_as_4670_, v_i_boxed_4677_, v_stop_boxed_4678_, v_b_4673_, v___y_4674_, v___y_4675_);
lean_dec_ref(v___y_4675_);
lean_dec(v___y_4674_);
lean_dec_ref(v_as_4670_);
return v_res_4679_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_updateAndMaterialize(lean_object* v_ws_4680_, lean_object* v_toUpdate_4681_, lean_object* v_leanOpts_4682_, uint8_t v_updateToolchain_4683_, lean_object* v_a_4684_){
_start:
{
lean_object* v___x_4686_; 
v___x_4686_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(v_a_4684_, v_ws_4680_, v_toUpdate_4681_, v_leanOpts_4682_, v_updateToolchain_4683_);
if (lean_obj_tag(v___x_4686_) == 0)
{
lean_object* v_a_4687_; lean_object* v_fst_4688_; lean_object* v_snd_4689_; lean_object* v___x_4690_; 
v_a_4687_ = lean_ctor_get(v___x_4686_, 0);
lean_inc(v_a_4687_);
lean_dec_ref_known(v___x_4686_, 1);
v_fst_4688_ = lean_ctor_get(v_a_4687_, 0);
lean_inc(v_fst_4688_);
v_snd_4689_ = lean_ctor_get(v_a_4687_, 1);
lean_inc(v_snd_4689_);
lean_dec(v_a_4687_);
v___x_4690_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(v_fst_4688_, v_snd_4689_);
lean_dec(v_snd_4689_);
if (lean_obj_tag(v___x_4690_) == 0)
{
lean_object* v___x_4692_; uint8_t v_isShared_4693_; uint8_t v_isSharedCheck_4721_; 
v_isSharedCheck_4721_ = !lean_is_exclusive(v___x_4690_);
if (v_isSharedCheck_4721_ == 0)
{
lean_object* v_unused_4722_; 
v_unused_4722_ = lean_ctor_get(v___x_4690_, 0);
lean_dec(v_unused_4722_);
v___x_4692_ = v___x_4690_;
v_isShared_4693_ = v_isSharedCheck_4721_;
goto v_resetjp_4691_;
}
else
{
lean_dec(v___x_4690_);
v___x_4692_ = lean_box(0);
v_isShared_4693_ = v_isSharedCheck_4721_;
goto v_resetjp_4691_;
}
v_resetjp_4691_:
{
lean_object* v_packages_4694_; lean_object* v___x_4695_; lean_object* v___x_4696_; uint8_t v___x_4697_; 
v_packages_4694_ = lean_ctor_get(v_fst_4688_, 4);
v___x_4695_ = lean_unsigned_to_nat(0u);
v___x_4696_ = lean_array_get_size(v_packages_4694_);
v___x_4697_ = lean_nat_dec_lt(v___x_4695_, v___x_4696_);
if (v___x_4697_ == 0)
{
lean_object* v___x_4699_; 
if (v_isShared_4693_ == 0)
{
lean_ctor_set(v___x_4692_, 0, v_fst_4688_);
v___x_4699_ = v___x_4692_;
goto v_reusejp_4698_;
}
else
{
lean_object* v_reuseFailAlloc_4700_; 
v_reuseFailAlloc_4700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4700_, 0, v_fst_4688_);
v___x_4699_ = v_reuseFailAlloc_4700_;
goto v_reusejp_4698_;
}
v_reusejp_4698_:
{
return v___x_4699_;
}
}
else
{
lean_object* v___x_4701_; size_t v___x_4702_; size_t v___x_4703_; lean_object* v___x_4704_; 
lean_del_object(v___x_4692_);
v___x_4701_ = lean_box(0);
v___x_4702_ = ((size_t)0ULL);
v___x_4703_ = lean_usize_of_nat(v___x_4696_);
v___x_4704_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(v_packages_4694_, v___x_4702_, v___x_4703_, v___x_4701_, v_fst_4688_, v_a_4684_);
if (lean_obj_tag(v___x_4704_) == 0)
{
lean_object* v___x_4706_; uint8_t v_isShared_4707_; uint8_t v_isSharedCheck_4711_; 
v_isSharedCheck_4711_ = !lean_is_exclusive(v___x_4704_);
if (v_isSharedCheck_4711_ == 0)
{
lean_object* v_unused_4712_; 
v_unused_4712_ = lean_ctor_get(v___x_4704_, 0);
lean_dec(v_unused_4712_);
v___x_4706_ = v___x_4704_;
v_isShared_4707_ = v_isSharedCheck_4711_;
goto v_resetjp_4705_;
}
else
{
lean_dec(v___x_4704_);
v___x_4706_ = lean_box(0);
v_isShared_4707_ = v_isSharedCheck_4711_;
goto v_resetjp_4705_;
}
v_resetjp_4705_:
{
lean_object* v___x_4709_; 
if (v_isShared_4707_ == 0)
{
lean_ctor_set(v___x_4706_, 0, v_fst_4688_);
v___x_4709_ = v___x_4706_;
goto v_reusejp_4708_;
}
else
{
lean_object* v_reuseFailAlloc_4710_; 
v_reuseFailAlloc_4710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4710_, 0, v_fst_4688_);
v___x_4709_ = v_reuseFailAlloc_4710_;
goto v_reusejp_4708_;
}
v_reusejp_4708_:
{
return v___x_4709_;
}
}
}
else
{
lean_object* v_a_4713_; lean_object* v___x_4715_; uint8_t v_isShared_4716_; uint8_t v_isSharedCheck_4720_; 
lean_dec(v_fst_4688_);
v_a_4713_ = lean_ctor_get(v___x_4704_, 0);
v_isSharedCheck_4720_ = !lean_is_exclusive(v___x_4704_);
if (v_isSharedCheck_4720_ == 0)
{
v___x_4715_ = v___x_4704_;
v_isShared_4716_ = v_isSharedCheck_4720_;
goto v_resetjp_4714_;
}
else
{
lean_inc(v_a_4713_);
lean_dec(v___x_4704_);
v___x_4715_ = lean_box(0);
v_isShared_4716_ = v_isSharedCheck_4720_;
goto v_resetjp_4714_;
}
v_resetjp_4714_:
{
lean_object* v___x_4718_; 
if (v_isShared_4716_ == 0)
{
v___x_4718_ = v___x_4715_;
goto v_reusejp_4717_;
}
else
{
lean_object* v_reuseFailAlloc_4719_; 
v_reuseFailAlloc_4719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4719_, 0, v_a_4713_);
v___x_4718_ = v_reuseFailAlloc_4719_;
goto v_reusejp_4717_;
}
v_reusejp_4717_:
{
return v___x_4718_;
}
}
}
}
}
}
else
{
lean_object* v_a_4723_; lean_object* v___x_4725_; uint8_t v_isShared_4726_; uint8_t v_isSharedCheck_4735_; 
lean_dec(v_fst_4688_);
v_a_4723_ = lean_ctor_get(v___x_4690_, 0);
v_isSharedCheck_4735_ = !lean_is_exclusive(v___x_4690_);
if (v_isSharedCheck_4735_ == 0)
{
v___x_4725_ = v___x_4690_;
v_isShared_4726_ = v_isSharedCheck_4735_;
goto v_resetjp_4724_;
}
else
{
lean_inc(v_a_4723_);
lean_dec(v___x_4690_);
v___x_4725_ = lean_box(0);
v_isShared_4726_ = v_isSharedCheck_4735_;
goto v_resetjp_4724_;
}
v_resetjp_4724_:
{
lean_object* v___x_4727_; uint8_t v___x_4728_; lean_object* v___x_4729_; lean_object* v___x_4730_; lean_object* v___x_4731_; lean_object* v___x_4733_; 
v___x_4727_ = lean_io_error_to_string(v_a_4723_);
v___x_4728_ = 3;
v___x_4729_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4729_, 0, v___x_4727_);
lean_ctor_set_uint8(v___x_4729_, sizeof(void*)*1, v___x_4728_);
lean_inc_ref(v_a_4684_);
v___x_4730_ = lean_apply_2(v_a_4684_, v___x_4729_, lean_box(0));
v___x_4731_ = lean_box(0);
if (v_isShared_4726_ == 0)
{
lean_ctor_set(v___x_4725_, 0, v___x_4731_);
v___x_4733_ = v___x_4725_;
goto v_reusejp_4732_;
}
else
{
lean_object* v_reuseFailAlloc_4734_; 
v_reuseFailAlloc_4734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4734_, 0, v___x_4731_);
v___x_4733_ = v_reuseFailAlloc_4734_;
goto v_reusejp_4732_;
}
v_reusejp_4732_:
{
return v___x_4733_;
}
}
}
}
else
{
lean_object* v_a_4736_; lean_object* v___x_4738_; uint8_t v_isShared_4739_; uint8_t v_isSharedCheck_4743_; 
v_a_4736_ = lean_ctor_get(v___x_4686_, 0);
v_isSharedCheck_4743_ = !lean_is_exclusive(v___x_4686_);
if (v_isSharedCheck_4743_ == 0)
{
v___x_4738_ = v___x_4686_;
v_isShared_4739_ = v_isSharedCheck_4743_;
goto v_resetjp_4737_;
}
else
{
lean_inc(v_a_4736_);
lean_dec(v___x_4686_);
v___x_4738_ = lean_box(0);
v_isShared_4739_ = v_isSharedCheck_4743_;
goto v_resetjp_4737_;
}
v_resetjp_4737_:
{
lean_object* v___x_4741_; 
if (v_isShared_4739_ == 0)
{
v___x_4741_ = v___x_4738_;
goto v_reusejp_4740_;
}
else
{
lean_object* v_reuseFailAlloc_4742_; 
v_reuseFailAlloc_4742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4742_, 0, v_a_4736_);
v___x_4741_ = v_reuseFailAlloc_4742_;
goto v_reusejp_4740_;
}
v_reusejp_4740_:
{
return v___x_4741_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_updateAndMaterialize___boxed(lean_object* v_ws_4744_, lean_object* v_toUpdate_4745_, lean_object* v_leanOpts_4746_, lean_object* v_updateToolchain_4747_, lean_object* v_a_4748_, lean_object* v_a_4749_){
_start:
{
uint8_t v_updateToolchain_boxed_4750_; lean_object* v_res_4751_; 
v_updateToolchain_boxed_4750_ = lean_unbox(v_updateToolchain_4747_);
v_res_4751_ = l_Lake_Workspace_updateAndMaterialize(v_ws_4744_, v_toUpdate_4745_, v_leanOpts_4746_, v_updateToolchain_boxed_4750_, v_a_4748_);
lean_dec_ref(v_a_4748_);
return v_res_4751_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(lean_object* v_name_4756_, lean_object* v_what_4757_, lean_object* v___y_4758_){
_start:
{
lean_object* v___x_4760_; lean_object* v___x_4761_; lean_object* v___x_4762_; lean_object* v___x_4763_; uint8_t v___x_4764_; lean_object* v___x_4765_; lean_object* v___x_4766_; lean_object* v___x_4767_; lean_object* v___x_4768_; lean_object* v___x_4769_; lean_object* v___x_4770_; lean_object* v___x_4771_; uint8_t v___x_4772_; lean_object* v___x_4773_; lean_object* v___x_4774_; lean_object* v___x_4775_; 
v___x_4760_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__0));
v___x_4761_ = lean_string_append(v___x_4760_, v_what_4757_);
v___x_4762_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__1));
v___x_4763_ = lean_string_append(v___x_4761_, v___x_4762_);
v___x_4764_ = 1;
v___x_4765_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4756_, v___x_4764_);
v___x_4766_ = lean_string_append(v___x_4763_, v___x_4765_);
v___x_4767_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__2));
v___x_4768_ = lean_string_append(v___x_4766_, v___x_4767_);
v___x_4769_ = lean_string_append(v___x_4768_, v___x_4765_);
lean_dec_ref(v___x_4765_);
v___x_4770_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__3));
v___x_4771_ = lean_string_append(v___x_4769_, v___x_4770_);
v___x_4772_ = 2;
v___x_4773_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4773_, 0, v___x_4771_);
lean_ctor_set_uint8(v___x_4773_, sizeof(void*)*1, v___x_4772_);
lean_inc_ref(v___y_4758_);
v___x_4774_ = lean_apply_2(v___y_4758_, v___x_4773_, lean_box(0));
v___x_4775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4775_, 0, v___x_4774_);
return v___x_4775_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___boxed(lean_object* v_name_4776_, lean_object* v_what_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_){
_start:
{
lean_object* v_res_4780_; 
v_res_4780_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4776_, v_what_4777_, v___y_4778_);
lean_dec_ref(v___y_4778_);
lean_dec_ref(v_what_4777_);
return v_res_4780_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(lean_object* v_pkgEntries_4784_, lean_object* v_as_4785_, size_t v_i_4786_, size_t v_stop_4787_, lean_object* v_b_4788_, lean_object* v___y_4789_){
_start:
{
lean_object* v_a_4792_; lean_object* v___y_4797_; uint8_t v___x_4799_; 
v___x_4799_ = lean_usize_dec_eq(v_i_4786_, v_stop_4787_);
if (v___x_4799_ == 0)
{
lean_object* v___x_4800_; lean_object* v_src_x3f_4801_; 
v___x_4800_ = lean_array_uget_borrowed(v_as_4785_, v_i_4786_);
v_src_x3f_4801_ = lean_ctor_get(v___x_4800_, 3);
if (lean_obj_tag(v_src_x3f_4801_) == 0)
{
lean_object* v___x_4802_; 
v___x_4802_ = lean_box(0);
v_a_4792_ = v___x_4802_;
goto v___jp_4791_;
}
else
{
lean_object* v_name_4803_; lean_object* v_val_4804_; lean_object* v___x_4805_; 
v_name_4803_ = lean_ctor_get(v___x_4800_, 0);
v_val_4804_ = lean_ctor_get(v_src_x3f_4801_, 0);
v___x_4805_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_pkgEntries_4784_, v_name_4803_);
if (lean_obj_tag(v___x_4805_) == 0)
{
lean_object* v___x_4806_; 
v___x_4806_ = lean_box(0);
v_a_4792_ = v___x_4806_;
goto v___jp_4791_;
}
else
{
lean_object* v_val_4807_; lean_object* v___y_4809_; 
v_val_4807_ = lean_ctor_get(v___x_4805_, 0);
lean_inc(v_val_4807_);
lean_dec_ref_known(v___x_4805_, 1);
if (lean_obj_tag(v_val_4804_) == 0)
{
lean_object* v_src_4812_; 
v_src_4812_ = lean_ctor_get(v_val_4807_, 4);
lean_inc_ref(v_src_4812_);
lean_dec(v_val_4807_);
if (lean_obj_tag(v_src_4812_) == 0)
{
lean_object* v___x_4813_; 
lean_dec_ref_known(v_src_4812_, 1);
v___x_4813_ = lean_box(0);
v_a_4792_ = v___x_4813_;
goto v___jp_4791_;
}
else
{
lean_dec_ref_known(v_src_4812_, 4);
v___y_4809_ = v___y_4789_;
goto v___jp_4808_;
}
}
else
{
lean_object* v_src_4814_; 
v_src_4814_ = lean_ctor_get(v_val_4807_, 4);
lean_inc_ref(v_src_4814_);
lean_dec(v_val_4807_);
if (lean_obj_tag(v_src_4814_) == 0)
{
lean_dec_ref_known(v_src_4814_, 1);
v___y_4809_ = v___y_4789_;
goto v___jp_4808_;
}
else
{
lean_object* v_url_4815_; lean_object* v_rev_4816_; lean_object* v_url_4817_; lean_object* v_inputRev_x3f_4818_; lean_object* v___y_4820_; uint8_t v___x_4826_; 
v_url_4815_ = lean_ctor_get(v_val_4804_, 0);
v_rev_4816_ = lean_ctor_get(v_val_4804_, 1);
v_url_4817_ = lean_ctor_get(v_src_4814_, 0);
lean_inc_ref(v_url_4817_);
v_inputRev_x3f_4818_ = lean_ctor_get(v_src_4814_, 2);
lean_inc(v_inputRev_x3f_4818_);
lean_dec_ref_known(v_src_4814_, 4);
v___x_4826_ = lean_string_dec_eq(v_url_4815_, v_url_4817_);
lean_dec_ref(v_url_4817_);
if (v___x_4826_ == 0)
{
lean_object* v___x_4827_; lean_object* v___x_4828_; 
v___x_4827_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__2));
lean_inc(v_name_4803_);
v___x_4828_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4803_, v___x_4827_, v___y_4789_);
if (lean_obj_tag(v___x_4828_) == 0)
{
lean_dec_ref_known(v___x_4828_, 1);
v___y_4820_ = v___y_4789_;
goto v___jp_4819_;
}
else
{
lean_dec(v_inputRev_x3f_4818_);
return v___x_4828_;
}
}
else
{
v___y_4820_ = v___y_4789_;
goto v___jp_4819_;
}
v___jp_4819_:
{
lean_object* v___x_4821_; uint8_t v___x_4822_; 
v___x_4821_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
lean_inc(v_rev_4816_);
v___x_4822_ = l_Option_instDecidableEq___redArg(v___x_4821_, v_rev_4816_, v_inputRev_x3f_4818_);
if (v___x_4822_ == 0)
{
lean_object* v___x_4823_; lean_object* v___x_4824_; 
v___x_4823_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__1));
lean_inc(v_name_4803_);
v___x_4824_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4803_, v___x_4823_, v___y_4820_);
v___y_4797_ = v___x_4824_;
goto v___jp_4796_;
}
else
{
lean_object* v___x_4825_; 
v___x_4825_ = lean_box(0);
v_a_4792_ = v___x_4825_;
goto v___jp_4791_;
}
}
}
}
v___jp_4808_:
{
lean_object* v___x_4810_; lean_object* v___x_4811_; 
v___x_4810_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__0));
lean_inc(v_name_4803_);
v___x_4811_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4803_, v___x_4810_, v___y_4809_);
v___y_4797_ = v___x_4811_;
goto v___jp_4796_;
}
}
}
}
else
{
lean_object* v___x_4829_; 
v___x_4829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4829_, 0, v_b_4788_);
return v___x_4829_;
}
v___jp_4791_:
{
size_t v___x_4793_; size_t v___x_4794_; 
v___x_4793_ = ((size_t)1ULL);
v___x_4794_ = lean_usize_add(v_i_4786_, v___x_4793_);
v_i_4786_ = v___x_4794_;
v_b_4788_ = v_a_4792_;
goto _start;
}
v___jp_4796_:
{
if (lean_obj_tag(v___y_4797_) == 0)
{
lean_object* v_a_4798_; 
v_a_4798_ = lean_ctor_get(v___y_4797_, 0);
lean_inc(v_a_4798_);
lean_dec_ref_known(v___y_4797_, 1);
v_a_4792_ = v_a_4798_;
goto v___jp_4791_;
}
else
{
return v___y_4797_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___boxed(lean_object* v_pkgEntries_4830_, lean_object* v_as_4831_, lean_object* v_i_4832_, lean_object* v_stop_4833_, lean_object* v_b_4834_, lean_object* v___y_4835_, lean_object* v___y_4836_){
_start:
{
size_t v_i_boxed_4837_; size_t v_stop_boxed_4838_; lean_object* v_res_4839_; 
v_i_boxed_4837_ = lean_unbox_usize(v_i_4832_);
lean_dec(v_i_4832_);
v_stop_boxed_4838_ = lean_unbox_usize(v_stop_4833_);
lean_dec(v_stop_4833_);
v_res_4839_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(v_pkgEntries_4830_, v_as_4831_, v_i_boxed_4837_, v_stop_boxed_4838_, v_b_4834_, v___y_4835_);
lean_dec_ref(v___y_4835_);
lean_dec_ref(v_as_4831_);
lean_dec(v_pkgEntries_4830_);
return v_res_4839_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_validateManifest(lean_object* v_pkgEntries_4840_, lean_object* v_deps_4841_, lean_object* v_a_4842_){
_start:
{
lean_object* v___x_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; uint8_t v___x_4847_; 
v___x_4844_ = lean_unsigned_to_nat(0u);
v___x_4845_ = lean_array_get_size(v_deps_4841_);
v___x_4846_ = lean_box(0);
v___x_4847_ = lean_nat_dec_lt(v___x_4844_, v___x_4845_);
if (v___x_4847_ == 0)
{
lean_object* v___x_4848_; 
v___x_4848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4848_, 0, v___x_4846_);
return v___x_4848_;
}
else
{
size_t v___x_4849_; size_t v___x_4850_; lean_object* v___x_4851_; 
v___x_4849_ = ((size_t)0ULL);
v___x_4850_ = lean_usize_of_nat(v___x_4845_);
v___x_4851_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(v_pkgEntries_4840_, v_deps_4841_, v___x_4849_, v___x_4850_, v___x_4846_, v_a_4842_);
return v___x_4851_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_validateManifest___boxed(lean_object* v_pkgEntries_4852_, lean_object* v_deps_4853_, lean_object* v_a_4854_, lean_object* v_a_4855_){
_start:
{
lean_object* v_res_4856_; 
v_res_4856_ = l___private_Lake_Load_Resolve_0__Lake_validateManifest(v_pkgEntries_4852_, v_deps_4853_, v_a_4854_);
lean_dec_ref(v_a_4854_);
lean_dec_ref(v_deps_4853_);
lean_dec(v_pkgEntries_4852_);
return v_res_4856_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(lean_object* v_x_4857_, lean_object* v_x_4858_){
_start:
{
if (lean_obj_tag(v_x_4857_) == 0)
{
if (lean_obj_tag(v_x_4858_) == 0)
{
uint8_t v___x_4859_; 
v___x_4859_ = 1;
return v___x_4859_;
}
else
{
uint8_t v___x_4860_; 
v___x_4860_ = 0;
return v___x_4860_;
}
}
else
{
if (lean_obj_tag(v_x_4858_) == 0)
{
uint8_t v___x_4861_; 
v___x_4861_ = 0;
return v___x_4861_;
}
else
{
lean_object* v_val_4862_; lean_object* v_val_4863_; uint8_t v___x_4864_; 
v_val_4862_ = lean_ctor_get(v_x_4857_, 0);
v_val_4863_ = lean_ctor_get(v_x_4858_, 0);
v___x_4864_ = lean_string_dec_eq(v_val_4862_, v_val_4863_);
return v___x_4864_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2___boxed(lean_object* v_x_4865_, lean_object* v_x_4866_){
_start:
{
uint8_t v_res_4867_; lean_object* v_r_4868_; 
v_res_4867_ = l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(v_x_4865_, v_x_4866_);
lean_dec(v_x_4866_);
lean_dec(v_x_4865_);
v_r_4868_ = lean_box(v_res_4867_);
return v_r_4868_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(lean_object* v_pkg_4874_, lean_object* v___y_4875_, lean_object* v___y_4876_, lean_object* v_leanOpts_4877_, uint8_t v_reconfigure_4878_, lean_object* v_as_4879_, size_t v_i_4880_, size_t v_stop_4881_, lean_object* v_b_4882_, lean_object* v___y_4883_){
_start:
{
uint8_t v___x_4885_; 
v___x_4885_ = lean_usize_dec_eq(v_i_4880_, v_stop_4881_);
if (v___x_4885_ == 0)
{
lean_object* v_ws_4886_; lean_object* v_depIdxs_4887_; lean_object* v___x_4889_; uint8_t v_isShared_4890_; uint8_t v_isSharedCheck_5017_; 
v_ws_4886_ = lean_ctor_get(v_b_4882_, 0);
v_depIdxs_4887_ = lean_ctor_get(v_b_4882_, 1);
v_isSharedCheck_5017_ = !lean_is_exclusive(v_b_4882_);
if (v_isSharedCheck_5017_ == 0)
{
v___x_4889_ = v_b_4882_;
v_isShared_4890_ = v_isSharedCheck_5017_;
goto v_resetjp_4888_;
}
else
{
lean_inc(v_depIdxs_4887_);
lean_inc(v_ws_4886_);
lean_dec(v_b_4882_);
v___x_4889_ = lean_box(0);
v_isShared_4890_ = v_isSharedCheck_5017_;
goto v_resetjp_4888_;
}
v_resetjp_4888_:
{
lean_object* v_lakeEnv_4891_; lean_object* v_packages_4892_; size_t v___x_4893_; size_t v___x_4894_; lean_object* v___x_4895_; lean_object* v___f_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; 
v_lakeEnv_4891_ = lean_ctor_get(v_ws_4886_, 0);
v_packages_4892_ = lean_ctor_get(v_ws_4886_, 4);
v___x_4893_ = ((size_t)1ULL);
v___x_4894_ = lean_usize_sub(v_i_4880_, v___x_4893_);
v___x_4895_ = lean_array_uget_borrowed(v_as_4879_, v___x_4894_);
lean_inc(v___x_4895_);
v___f_4896_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4896_, 0, v___x_4895_);
v___x_4897_ = lean_unsigned_to_nat(0u);
v___x_4898_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_4896_, v_packages_4892_, v___x_4897_);
if (lean_obj_tag(v___x_4898_) == 0)
{
lean_object* v_wsIdx_4899_; lean_object* v_baseName_4900_; lean_object* v_name_4901_; lean_object* v_opts_4902_; uint8_t v___x_4903_; 
v_wsIdx_4899_ = lean_ctor_get(v_pkg_4874_, 0);
v_baseName_4900_ = lean_ctor_get(v_pkg_4874_, 1);
v_name_4901_ = lean_ctor_get(v___x_4895_, 0);
v_opts_4902_ = lean_ctor_get(v___x_4895_, 4);
v___x_4903_ = lean_name_eq(v_baseName_4900_, v_name_4901_);
if (v___x_4903_ == 0)
{
lean_object* v___x_4904_; 
v___x_4904_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___y_4875_, v_name_4901_);
if (lean_obj_tag(v___x_4904_) == 0)
{
uint8_t v___x_4905_; 
lean_inc(v_baseName_4900_);
lean_inc(v_wsIdx_4899_);
lean_del_object(v___x_4889_);
lean_dec_ref(v_depIdxs_4887_);
lean_dec_ref(v_ws_4886_);
lean_dec_ref(v_leanOpts_4877_);
lean_dec_ref(v___y_4876_);
lean_dec_ref(v_pkg_4874_);
v___x_4905_ = lean_nat_dec_eq(v_wsIdx_4899_, v___x_4897_);
lean_dec(v_wsIdx_4899_);
if (v___x_4905_ == 0)
{
lean_object* v___x_4906_; uint8_t v___x_4907_; lean_object* v___x_4908_; lean_object* v___x_4909_; lean_object* v___x_4910_; lean_object* v___x_4911_; lean_object* v___x_4912_; lean_object* v___x_4913_; lean_object* v___x_4914_; lean_object* v___x_4915_; uint8_t v___x_4916_; lean_object* v___x_4917_; lean_object* v___x_4918_; lean_object* v___x_4919_; lean_object* v___x_4920_; 
v___x_4906_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
v___x_4907_ = 1;
lean_inc(v_name_4901_);
v___x_4908_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4901_, v___x_4907_);
v___x_4909_ = lean_string_append(v___x_4906_, v___x_4908_);
lean_dec_ref(v___x_4908_);
v___x_4910_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__1));
v___x_4911_ = lean_string_append(v___x_4909_, v___x_4910_);
v___x_4912_ = l_Lean_Name_toString(v_baseName_4900_, v___x_4905_);
v___x_4913_ = lean_string_append(v___x_4911_, v___x_4912_);
lean_dec_ref(v___x_4912_);
v___x_4914_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__2));
v___x_4915_ = lean_string_append(v___x_4913_, v___x_4914_);
v___x_4916_ = 3;
v___x_4917_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4917_, 0, v___x_4915_);
lean_ctor_set_uint8(v___x_4917_, sizeof(void*)*1, v___x_4916_);
lean_inc_ref(v___y_4883_);
v___x_4918_ = lean_apply_2(v___y_4883_, v___x_4917_, lean_box(0));
v___x_4919_ = lean_box(0);
v___x_4920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4920_, 0, v___x_4919_);
return v___x_4920_;
}
else
{
lean_object* v___x_4921_; lean_object* v___x_4922_; lean_object* v___x_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___x_4928_; uint8_t v___x_4929_; lean_object* v___x_4930_; lean_object* v___x_4931_; lean_object* v___x_4932_; lean_object* v___x_4933_; 
lean_dec(v_baseName_4900_);
v___x_4921_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
lean_inc(v_name_4901_);
v___x_4922_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4901_, v___x_4905_);
v___x_4923_ = lean_string_append(v___x_4921_, v___x_4922_);
v___x_4924_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__3));
v___x_4925_ = lean_string_append(v___x_4923_, v___x_4924_);
v___x_4926_ = lean_string_append(v___x_4925_, v___x_4922_);
lean_dec_ref(v___x_4922_);
v___x_4927_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__4));
v___x_4928_ = lean_string_append(v___x_4926_, v___x_4927_);
v___x_4929_ = 3;
v___x_4930_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4930_, 0, v___x_4928_);
lean_ctor_set_uint8(v___x_4930_, sizeof(void*)*1, v___x_4929_);
lean_inc_ref(v___y_4883_);
v___x_4931_ = lean_apply_2(v___y_4883_, v___x_4930_, lean_box(0));
v___x_4932_ = lean_box(0);
v___x_4933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4933_, 0, v___x_4932_);
return v___x_4933_;
}
}
else
{
lean_object* v_val_4934_; lean_object* v___x_4935_; lean_object* v_dir_4936_; lean_object* v___x_4937_; 
v_val_4934_ = lean_ctor_get(v___x_4904_, 0);
lean_inc(v_val_4934_);
lean_dec_ref_known(v___x_4904_, 1);
v___x_4935_ = lean_array_fget_borrowed(v_packages_4892_, v___x_4897_);
v_dir_4936_ = lean_ctor_get(v___x_4935_, 4);
lean_inc_ref(v___y_4876_);
lean_inc_ref(v_dir_4936_);
v___x_4937_ = l_Lake_PackageEntry_materialize(v_val_4934_, v_lakeEnv_4891_, v_dir_4936_, v___y_4876_, v___y_4883_);
if (lean_obj_tag(v___x_4937_) == 0)
{
lean_object* v_a_4938_; lean_object* v___x_4940_; uint8_t v_isShared_4941_; uint8_t v_isSharedCheck_4994_; 
v_a_4938_ = lean_ctor_get(v___x_4937_, 0);
v_isSharedCheck_4994_ = !lean_is_exclusive(v___x_4937_);
if (v_isSharedCheck_4994_ == 0)
{
v___x_4940_ = v___x_4937_;
v_isShared_4941_ = v_isSharedCheck_4994_;
goto v_resetjp_4939_;
}
else
{
lean_inc(v_a_4938_);
lean_dec(v___x_4937_);
v___x_4940_ = lean_box(0);
v_isShared_4941_ = v_isSharedCheck_4994_;
goto v_resetjp_4939_;
}
v_resetjp_4939_:
{
lean_object* v___x_4942_; lean_object* v_wsIdx_4943_; lean_object* v___x_4944_; 
v___x_4942_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_4943_ = lean_array_get_size(v_packages_4892_);
lean_inc_ref(v_leanOpts_4877_);
lean_inc(v_opts_4902_);
v___x_4944_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_4886_, v_a_4938_, v_opts_4902_, v_leanOpts_4877_, v_reconfigure_4878_, v___x_4942_);
if (lean_obj_tag(v___x_4944_) == 0)
{
lean_object* v_a_4945_; lean_object* v_a_4946_; lean_object* v___x_4947_; lean_object* v___x_4949_; 
lean_del_object(v___x_4940_);
v_a_4945_ = lean_ctor_get(v___x_4944_, 0);
lean_inc(v_a_4945_);
v_a_4946_ = lean_ctor_get(v___x_4944_, 1);
lean_inc(v_a_4946_);
lean_dec_ref_known(v___x_4944_, 2);
v___x_4947_ = lean_array_push(v_depIdxs_4887_, v_wsIdx_4943_);
if (v_isShared_4890_ == 0)
{
lean_ctor_set(v___x_4889_, 1, v___x_4947_);
lean_ctor_set(v___x_4889_, 0, v_a_4945_);
v___x_4949_ = v___x_4889_;
goto v_reusejp_4948_;
}
else
{
lean_object* v_reuseFailAlloc_4966_; 
v_reuseFailAlloc_4966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4966_, 0, v_a_4945_);
lean_ctor_set(v_reuseFailAlloc_4966_, 1, v___x_4947_);
v___x_4949_ = v_reuseFailAlloc_4966_;
goto v_reusejp_4948_;
}
v_reusejp_4948_:
{
lean_object* v___x_4950_; uint8_t v___x_4951_; 
v___x_4950_ = lean_array_get_size(v_a_4946_);
v___x_4951_ = lean_nat_dec_lt(v___x_4897_, v___x_4950_);
if (v___x_4951_ == 0)
{
lean_dec(v_a_4946_);
v_i_4880_ = v___x_4894_;
v_b_4882_ = v___x_4949_;
goto _start;
}
else
{
lean_object* v___x_4953_; size_t v___x_4954_; size_t v___x_4955_; lean_object* v___x_4956_; 
v___x_4953_ = lean_box(0);
v___x_4954_ = ((size_t)0ULL);
v___x_4955_ = lean_usize_of_nat(v___x_4950_);
v___x_4956_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4946_, v___x_4954_, v___x_4955_, v___x_4953_, v___y_4883_);
lean_dec(v_a_4946_);
if (lean_obj_tag(v___x_4956_) == 0)
{
lean_dec_ref_known(v___x_4956_, 1);
v_i_4880_ = v___x_4894_;
v_b_4882_ = v___x_4949_;
goto _start;
}
else
{
lean_object* v_a_4958_; lean_object* v___x_4960_; uint8_t v_isShared_4961_; uint8_t v_isSharedCheck_4965_; 
lean_dec_ref(v___x_4949_);
lean_dec_ref(v_leanOpts_4877_);
lean_dec_ref(v___y_4876_);
lean_dec_ref(v_pkg_4874_);
v_a_4958_ = lean_ctor_get(v___x_4956_, 0);
v_isSharedCheck_4965_ = !lean_is_exclusive(v___x_4956_);
if (v_isSharedCheck_4965_ == 0)
{
v___x_4960_ = v___x_4956_;
v_isShared_4961_ = v_isSharedCheck_4965_;
goto v_resetjp_4959_;
}
else
{
lean_inc(v_a_4958_);
lean_dec(v___x_4956_);
v___x_4960_ = lean_box(0);
v_isShared_4961_ = v_isSharedCheck_4965_;
goto v_resetjp_4959_;
}
v_resetjp_4959_:
{
lean_object* v___x_4963_; 
if (v_isShared_4961_ == 0)
{
v___x_4963_ = v___x_4960_;
goto v_reusejp_4962_;
}
else
{
lean_object* v_reuseFailAlloc_4964_; 
v_reuseFailAlloc_4964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4964_, 0, v_a_4958_);
v___x_4963_ = v_reuseFailAlloc_4964_;
goto v_reusejp_4962_;
}
v_reusejp_4962_:
{
return v___x_4963_;
}
}
}
}
}
}
else
{
lean_object* v_a_4967_; lean_object* v___x_4968_; uint8_t v___x_4969_; 
lean_del_object(v___x_4889_);
lean_dec_ref(v_depIdxs_4887_);
lean_dec_ref(v_leanOpts_4877_);
lean_dec_ref(v___y_4876_);
lean_dec_ref(v_pkg_4874_);
v_a_4967_ = lean_ctor_get(v___x_4944_, 1);
lean_inc(v_a_4967_);
lean_dec_ref_known(v___x_4944_, 2);
v___x_4968_ = lean_array_get_size(v_a_4967_);
v___x_4969_ = lean_nat_dec_lt(v___x_4897_, v___x_4968_);
if (v___x_4969_ == 0)
{
lean_object* v___x_4970_; lean_object* v___x_4972_; 
lean_dec(v_a_4967_);
v___x_4970_ = lean_box(0);
if (v_isShared_4941_ == 0)
{
lean_ctor_set_tag(v___x_4940_, 1);
lean_ctor_set(v___x_4940_, 0, v___x_4970_);
v___x_4972_ = v___x_4940_;
goto v_reusejp_4971_;
}
else
{
lean_object* v_reuseFailAlloc_4973_; 
v_reuseFailAlloc_4973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4973_, 0, v___x_4970_);
v___x_4972_ = v_reuseFailAlloc_4973_;
goto v_reusejp_4971_;
}
v_reusejp_4971_:
{
return v___x_4972_;
}
}
else
{
lean_object* v___x_4974_; size_t v___x_4975_; size_t v___x_4976_; lean_object* v___x_4977_; 
lean_del_object(v___x_4940_);
v___x_4974_ = lean_box(0);
v___x_4975_ = ((size_t)0ULL);
v___x_4976_ = lean_usize_of_nat(v___x_4968_);
v___x_4977_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4967_, v___x_4975_, v___x_4976_, v___x_4974_, v___y_4883_);
lean_dec(v_a_4967_);
if (lean_obj_tag(v___x_4977_) == 0)
{
lean_object* v___x_4979_; uint8_t v_isShared_4980_; uint8_t v_isSharedCheck_4984_; 
v_isSharedCheck_4984_ = !lean_is_exclusive(v___x_4977_);
if (v_isSharedCheck_4984_ == 0)
{
lean_object* v_unused_4985_; 
v_unused_4985_ = lean_ctor_get(v___x_4977_, 0);
lean_dec(v_unused_4985_);
v___x_4979_ = v___x_4977_;
v_isShared_4980_ = v_isSharedCheck_4984_;
goto v_resetjp_4978_;
}
else
{
lean_dec(v___x_4977_);
v___x_4979_ = lean_box(0);
v_isShared_4980_ = v_isSharedCheck_4984_;
goto v_resetjp_4978_;
}
v_resetjp_4978_:
{
lean_object* v___x_4982_; 
if (v_isShared_4980_ == 0)
{
lean_ctor_set_tag(v___x_4979_, 1);
lean_ctor_set(v___x_4979_, 0, v___x_4974_);
v___x_4982_ = v___x_4979_;
goto v_reusejp_4981_;
}
else
{
lean_object* v_reuseFailAlloc_4983_; 
v_reuseFailAlloc_4983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4983_, 0, v___x_4974_);
v___x_4982_ = v_reuseFailAlloc_4983_;
goto v_reusejp_4981_;
}
v_reusejp_4981_:
{
return v___x_4982_;
}
}
}
else
{
lean_object* v_a_4986_; lean_object* v___x_4988_; uint8_t v_isShared_4989_; uint8_t v_isSharedCheck_4993_; 
v_a_4986_ = lean_ctor_get(v___x_4977_, 0);
v_isSharedCheck_4993_ = !lean_is_exclusive(v___x_4977_);
if (v_isSharedCheck_4993_ == 0)
{
v___x_4988_ = v___x_4977_;
v_isShared_4989_ = v_isSharedCheck_4993_;
goto v_resetjp_4987_;
}
else
{
lean_inc(v_a_4986_);
lean_dec(v___x_4977_);
v___x_4988_ = lean_box(0);
v_isShared_4989_ = v_isSharedCheck_4993_;
goto v_resetjp_4987_;
}
v_resetjp_4987_:
{
lean_object* v___x_4991_; 
if (v_isShared_4989_ == 0)
{
v___x_4991_ = v___x_4988_;
goto v_reusejp_4990_;
}
else
{
lean_object* v_reuseFailAlloc_4992_; 
v_reuseFailAlloc_4992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4992_, 0, v_a_4986_);
v___x_4991_ = v_reuseFailAlloc_4992_;
goto v_reusejp_4990_;
}
v_reusejp_4990_:
{
return v___x_4991_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4995_; lean_object* v___x_4997_; uint8_t v_isShared_4998_; uint8_t v_isSharedCheck_5002_; 
lean_del_object(v___x_4889_);
lean_dec_ref(v_depIdxs_4887_);
lean_dec_ref(v_ws_4886_);
lean_dec_ref(v_leanOpts_4877_);
lean_dec_ref(v___y_4876_);
lean_dec_ref(v_pkg_4874_);
v_a_4995_ = lean_ctor_get(v___x_4937_, 0);
v_isSharedCheck_5002_ = !lean_is_exclusive(v___x_4937_);
if (v_isSharedCheck_5002_ == 0)
{
v___x_4997_ = v___x_4937_;
v_isShared_4998_ = v_isSharedCheck_5002_;
goto v_resetjp_4996_;
}
else
{
lean_inc(v_a_4995_);
lean_dec(v___x_4937_);
v___x_4997_ = lean_box(0);
v_isShared_4998_ = v_isSharedCheck_5002_;
goto v_resetjp_4996_;
}
v_resetjp_4996_:
{
lean_object* v___x_5000_; 
if (v_isShared_4998_ == 0)
{
v___x_5000_ = v___x_4997_;
goto v_reusejp_4999_;
}
else
{
lean_object* v_reuseFailAlloc_5001_; 
v_reuseFailAlloc_5001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5001_, 0, v_a_4995_);
v___x_5000_ = v_reuseFailAlloc_5001_;
goto v_reusejp_4999_;
}
v_reusejp_4999_:
{
return v___x_5000_;
}
}
}
}
}
else
{
lean_object* v___x_5003_; lean_object* v___x_5004_; lean_object* v___x_5005_; uint8_t v___x_5006_; lean_object* v___x_5007_; lean_object* v___x_5008_; lean_object* v___x_5009_; lean_object* v___x_5010_; 
lean_inc(v_baseName_4900_);
lean_del_object(v___x_4889_);
lean_dec_ref(v_depIdxs_4887_);
lean_dec_ref(v_ws_4886_);
lean_dec_ref(v_leanOpts_4877_);
lean_dec_ref(v___y_4876_);
lean_dec_ref(v_pkg_4874_);
v___x_5003_ = l_Lean_Name_toString(v_baseName_4900_, v___x_4885_);
v___x_5004_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_5005_ = lean_string_append(v___x_5003_, v___x_5004_);
v___x_5006_ = 3;
v___x_5007_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5007_, 0, v___x_5005_);
lean_ctor_set_uint8(v___x_5007_, sizeof(void*)*1, v___x_5006_);
lean_inc_ref(v___y_4883_);
v___x_5008_ = lean_apply_2(v___y_4883_, v___x_5007_, lean_box(0));
v___x_5009_ = lean_box(0);
v___x_5010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5010_, 0, v___x_5009_);
return v___x_5010_;
}
}
else
{
lean_object* v_val_5011_; lean_object* v___x_5012_; lean_object* v___x_5014_; 
v_val_5011_ = lean_ctor_get(v___x_4898_, 0);
lean_inc(v_val_5011_);
lean_dec_ref_known(v___x_4898_, 1);
v___x_5012_ = lean_array_push(v_depIdxs_4887_, v_val_5011_);
if (v_isShared_4890_ == 0)
{
lean_ctor_set(v___x_4889_, 1, v___x_5012_);
v___x_5014_ = v___x_4889_;
goto v_reusejp_5013_;
}
else
{
lean_object* v_reuseFailAlloc_5016_; 
v_reuseFailAlloc_5016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5016_, 0, v_ws_4886_);
lean_ctor_set(v_reuseFailAlloc_5016_, 1, v___x_5012_);
v___x_5014_ = v_reuseFailAlloc_5016_;
goto v_reusejp_5013_;
}
v_reusejp_5013_:
{
v_i_4880_ = v___x_4894_;
v_b_4882_ = v___x_5014_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_5018_; 
lean_dec_ref(v_leanOpts_4877_);
lean_dec_ref(v___y_4876_);
lean_dec_ref(v_pkg_4874_);
v___x_5018_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5018_, 0, v_b_4882_);
return v___x_5018_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_pkg_5019_, lean_object* v___y_5020_, lean_object* v___y_5021_, lean_object* v_leanOpts_5022_, lean_object* v_reconfigure_5023_, lean_object* v_as_5024_, lean_object* v_i_5025_, lean_object* v_stop_5026_, lean_object* v_b_5027_, lean_object* v___y_5028_, lean_object* v___y_5029_){
_start:
{
uint8_t v_reconfigure_boxed_5030_; size_t v_i_boxed_5031_; size_t v_stop_boxed_5032_; lean_object* v_res_5033_; 
v_reconfigure_boxed_5030_ = lean_unbox(v_reconfigure_5023_);
v_i_boxed_5031_ = lean_unbox_usize(v_i_5025_);
lean_dec(v_i_5025_);
v_stop_boxed_5032_ = lean_unbox_usize(v_stop_5026_);
lean_dec(v_stop_5026_);
v_res_5033_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_5019_, v___y_5020_, v___y_5021_, v_leanOpts_5022_, v_reconfigure_boxed_5030_, v_as_5024_, v_i_boxed_5031_, v_stop_boxed_5032_, v_b_5027_, v___y_5028_);
lean_dec_ref(v___y_5028_);
lean_dec_ref(v_as_5024_);
lean_dec(v___y_5020_);
return v_res_5033_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(lean_object* v_pkg_5034_, lean_object* v___y_5035_, lean_object* v___y_5036_, lean_object* v_leanOpts_5037_, uint8_t v_reconfigure_5038_, lean_object* v_start_5039_, lean_object* v_as_5040_, size_t v_i_5041_, size_t v_stop_5042_, lean_object* v_b_5043_, lean_object* v___y_5044_){
_start:
{
uint8_t v___x_5046_; 
v___x_5046_ = lean_usize_dec_eq(v_i_5041_, v_stop_5042_);
if (v___x_5046_ == 0)
{
lean_object* v_ws_5047_; lean_object* v_depIdxs_5048_; lean_object* v___x_5050_; uint8_t v_isShared_5051_; uint8_t v_isSharedCheck_5178_; 
v_ws_5047_ = lean_ctor_get(v_b_5043_, 0);
v_depIdxs_5048_ = lean_ctor_get(v_b_5043_, 1);
v_isSharedCheck_5178_ = !lean_is_exclusive(v_b_5043_);
if (v_isSharedCheck_5178_ == 0)
{
v___x_5050_ = v_b_5043_;
v_isShared_5051_ = v_isSharedCheck_5178_;
goto v_resetjp_5049_;
}
else
{
lean_inc(v_depIdxs_5048_);
lean_inc(v_ws_5047_);
lean_dec(v_b_5043_);
v___x_5050_ = lean_box(0);
v_isShared_5051_ = v_isSharedCheck_5178_;
goto v_resetjp_5049_;
}
v_resetjp_5049_:
{
lean_object* v_lakeEnv_5052_; lean_object* v_packages_5053_; size_t v___x_5054_; size_t v___x_5055_; lean_object* v___x_5056_; lean_object* v___f_5057_; lean_object* v___x_5058_; lean_object* v___x_5059_; 
v_lakeEnv_5052_ = lean_ctor_get(v_ws_5047_, 0);
v_packages_5053_ = lean_ctor_get(v_ws_5047_, 4);
v___x_5054_ = ((size_t)1ULL);
v___x_5055_ = lean_usize_sub(v_i_5041_, v___x_5054_);
v___x_5056_ = lean_array_uget_borrowed(v_as_5040_, v___x_5055_);
lean_inc(v___x_5056_);
v___f_5057_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5057_, 0, v___x_5056_);
v___x_5058_ = lean_unsigned_to_nat(0u);
v___x_5059_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_5057_, v_packages_5053_, v___x_5058_);
if (lean_obj_tag(v___x_5059_) == 0)
{
lean_object* v_wsIdx_5060_; lean_object* v_baseName_5061_; lean_object* v_name_5062_; lean_object* v_opts_5063_; uint8_t v___x_5064_; 
v_wsIdx_5060_ = lean_ctor_get(v_pkg_5034_, 0);
v_baseName_5061_ = lean_ctor_get(v_pkg_5034_, 1);
v_name_5062_ = lean_ctor_get(v___x_5056_, 0);
v_opts_5063_ = lean_ctor_get(v___x_5056_, 4);
v___x_5064_ = lean_name_eq(v_baseName_5061_, v_name_5062_);
if (v___x_5064_ == 0)
{
lean_object* v___x_5065_; 
v___x_5065_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___y_5035_, v_name_5062_);
if (lean_obj_tag(v___x_5065_) == 0)
{
uint8_t v___x_5066_; 
lean_inc(v_baseName_5061_);
lean_inc(v_wsIdx_5060_);
lean_del_object(v___x_5050_);
lean_dec_ref(v_depIdxs_5048_);
lean_dec_ref(v_ws_5047_);
lean_dec_ref(v_leanOpts_5037_);
lean_dec_ref(v___y_5036_);
lean_dec_ref(v_pkg_5034_);
v___x_5066_ = lean_nat_dec_eq(v_wsIdx_5060_, v___x_5058_);
lean_dec(v_wsIdx_5060_);
if (v___x_5066_ == 0)
{
lean_object* v___x_5067_; uint8_t v___x_5068_; lean_object* v___x_5069_; lean_object* v___x_5070_; lean_object* v___x_5071_; lean_object* v___x_5072_; lean_object* v___x_5073_; lean_object* v___x_5074_; lean_object* v___x_5075_; lean_object* v___x_5076_; uint8_t v___x_5077_; lean_object* v___x_5078_; lean_object* v___x_5079_; lean_object* v___x_5080_; lean_object* v___x_5081_; 
v___x_5067_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
v___x_5068_ = 1;
lean_inc(v_name_5062_);
v___x_5069_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_5062_, v___x_5068_);
v___x_5070_ = lean_string_append(v___x_5067_, v___x_5069_);
lean_dec_ref(v___x_5069_);
v___x_5071_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__1));
v___x_5072_ = lean_string_append(v___x_5070_, v___x_5071_);
v___x_5073_ = l_Lean_Name_toString(v_baseName_5061_, v___x_5066_);
v___x_5074_ = lean_string_append(v___x_5072_, v___x_5073_);
lean_dec_ref(v___x_5073_);
v___x_5075_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__2));
v___x_5076_ = lean_string_append(v___x_5074_, v___x_5075_);
v___x_5077_ = 3;
v___x_5078_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5078_, 0, v___x_5076_);
lean_ctor_set_uint8(v___x_5078_, sizeof(void*)*1, v___x_5077_);
lean_inc_ref(v___y_5044_);
v___x_5079_ = lean_apply_2(v___y_5044_, v___x_5078_, lean_box(0));
v___x_5080_ = lean_box(0);
v___x_5081_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5081_, 0, v___x_5080_);
return v___x_5081_;
}
else
{
lean_object* v___x_5082_; lean_object* v___x_5083_; lean_object* v___x_5084_; lean_object* v___x_5085_; lean_object* v___x_5086_; lean_object* v___x_5087_; lean_object* v___x_5088_; lean_object* v___x_5089_; uint8_t v___x_5090_; lean_object* v___x_5091_; lean_object* v___x_5092_; lean_object* v___x_5093_; lean_object* v___x_5094_; 
lean_dec(v_baseName_5061_);
v___x_5082_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
lean_inc(v_name_5062_);
v___x_5083_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_5062_, v___x_5066_);
v___x_5084_ = lean_string_append(v___x_5082_, v___x_5083_);
v___x_5085_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__3));
v___x_5086_ = lean_string_append(v___x_5084_, v___x_5085_);
v___x_5087_ = lean_string_append(v___x_5086_, v___x_5083_);
lean_dec_ref(v___x_5083_);
v___x_5088_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__4));
v___x_5089_ = lean_string_append(v___x_5087_, v___x_5088_);
v___x_5090_ = 3;
v___x_5091_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5091_, 0, v___x_5089_);
lean_ctor_set_uint8(v___x_5091_, sizeof(void*)*1, v___x_5090_);
lean_inc_ref(v___y_5044_);
v___x_5092_ = lean_apply_2(v___y_5044_, v___x_5091_, lean_box(0));
v___x_5093_ = lean_box(0);
v___x_5094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5094_, 0, v___x_5093_);
return v___x_5094_;
}
}
else
{
lean_object* v_val_5095_; lean_object* v___x_5096_; lean_object* v_dir_5097_; lean_object* v___x_5098_; 
v_val_5095_ = lean_ctor_get(v___x_5065_, 0);
lean_inc(v_val_5095_);
lean_dec_ref_known(v___x_5065_, 1);
v___x_5096_ = lean_array_fget_borrowed(v_packages_5053_, v___x_5058_);
v_dir_5097_ = lean_ctor_get(v___x_5096_, 4);
lean_inc_ref(v___y_5036_);
lean_inc_ref(v_dir_5097_);
v___x_5098_ = l_Lake_PackageEntry_materialize(v_val_5095_, v_lakeEnv_5052_, v_dir_5097_, v___y_5036_, v___y_5044_);
if (lean_obj_tag(v___x_5098_) == 0)
{
lean_object* v_a_5099_; lean_object* v___x_5101_; uint8_t v_isShared_5102_; uint8_t v_isSharedCheck_5155_; 
v_a_5099_ = lean_ctor_get(v___x_5098_, 0);
v_isSharedCheck_5155_ = !lean_is_exclusive(v___x_5098_);
if (v_isSharedCheck_5155_ == 0)
{
v___x_5101_ = v___x_5098_;
v_isShared_5102_ = v_isSharedCheck_5155_;
goto v_resetjp_5100_;
}
else
{
lean_inc(v_a_5099_);
lean_dec(v___x_5098_);
v___x_5101_ = lean_box(0);
v_isShared_5102_ = v_isSharedCheck_5155_;
goto v_resetjp_5100_;
}
v_resetjp_5100_:
{
lean_object* v___x_5103_; lean_object* v_wsIdx_5104_; lean_object* v___x_5105_; 
v___x_5103_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_5104_ = lean_array_get_size(v_packages_5053_);
lean_inc_ref(v_leanOpts_5037_);
lean_inc(v_opts_5063_);
v___x_5105_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_5047_, v_a_5099_, v_opts_5063_, v_leanOpts_5037_, v_reconfigure_5038_, v___x_5103_);
if (lean_obj_tag(v___x_5105_) == 0)
{
lean_object* v_a_5106_; lean_object* v_a_5107_; lean_object* v___x_5108_; lean_object* v___x_5110_; 
lean_del_object(v___x_5101_);
v_a_5106_ = lean_ctor_get(v___x_5105_, 0);
lean_inc(v_a_5106_);
v_a_5107_ = lean_ctor_get(v___x_5105_, 1);
lean_inc(v_a_5107_);
lean_dec_ref_known(v___x_5105_, 2);
v___x_5108_ = lean_array_push(v_depIdxs_5048_, v_wsIdx_5104_);
if (v_isShared_5051_ == 0)
{
lean_ctor_set(v___x_5050_, 1, v___x_5108_);
lean_ctor_set(v___x_5050_, 0, v_a_5106_);
v___x_5110_ = v___x_5050_;
goto v_reusejp_5109_;
}
else
{
lean_object* v_reuseFailAlloc_5127_; 
v_reuseFailAlloc_5127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5127_, 0, v_a_5106_);
lean_ctor_set(v_reuseFailAlloc_5127_, 1, v___x_5108_);
v___x_5110_ = v_reuseFailAlloc_5127_;
goto v_reusejp_5109_;
}
v_reusejp_5109_:
{
lean_object* v___x_5111_; uint8_t v___x_5112_; 
v___x_5111_ = lean_array_get_size(v_a_5107_);
v___x_5112_ = lean_nat_dec_lt(v___x_5058_, v___x_5111_);
if (v___x_5112_ == 0)
{
lean_object* v___x_5113_; 
lean_dec(v_a_5107_);
v___x_5113_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_5034_, v___y_5035_, v___y_5036_, v_leanOpts_5037_, v_reconfigure_5038_, v_as_5040_, v___x_5055_, v_stop_5042_, v___x_5110_, v___y_5044_);
return v___x_5113_;
}
else
{
lean_object* v___x_5114_; size_t v___x_5115_; size_t v___x_5116_; lean_object* v___x_5117_; 
v___x_5114_ = lean_box(0);
v___x_5115_ = ((size_t)0ULL);
v___x_5116_ = lean_usize_of_nat(v___x_5111_);
v___x_5117_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_5107_, v___x_5115_, v___x_5116_, v___x_5114_, v___y_5044_);
lean_dec(v_a_5107_);
if (lean_obj_tag(v___x_5117_) == 0)
{
lean_object* v___x_5118_; 
lean_dec_ref_known(v___x_5117_, 1);
v___x_5118_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_5034_, v___y_5035_, v___y_5036_, v_leanOpts_5037_, v_reconfigure_5038_, v_as_5040_, v___x_5055_, v_stop_5042_, v___x_5110_, v___y_5044_);
return v___x_5118_;
}
else
{
lean_object* v_a_5119_; lean_object* v___x_5121_; uint8_t v_isShared_5122_; uint8_t v_isSharedCheck_5126_; 
lean_dec_ref(v___x_5110_);
lean_dec_ref(v_leanOpts_5037_);
lean_dec_ref(v___y_5036_);
lean_dec_ref(v_pkg_5034_);
v_a_5119_ = lean_ctor_get(v___x_5117_, 0);
v_isSharedCheck_5126_ = !lean_is_exclusive(v___x_5117_);
if (v_isSharedCheck_5126_ == 0)
{
v___x_5121_ = v___x_5117_;
v_isShared_5122_ = v_isSharedCheck_5126_;
goto v_resetjp_5120_;
}
else
{
lean_inc(v_a_5119_);
lean_dec(v___x_5117_);
v___x_5121_ = lean_box(0);
v_isShared_5122_ = v_isSharedCheck_5126_;
goto v_resetjp_5120_;
}
v_resetjp_5120_:
{
lean_object* v___x_5124_; 
if (v_isShared_5122_ == 0)
{
v___x_5124_ = v___x_5121_;
goto v_reusejp_5123_;
}
else
{
lean_object* v_reuseFailAlloc_5125_; 
v_reuseFailAlloc_5125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5125_, 0, v_a_5119_);
v___x_5124_ = v_reuseFailAlloc_5125_;
goto v_reusejp_5123_;
}
v_reusejp_5123_:
{
return v___x_5124_;
}
}
}
}
}
}
else
{
lean_object* v_a_5128_; lean_object* v___x_5129_; uint8_t v___x_5130_; 
lean_del_object(v___x_5050_);
lean_dec_ref(v_depIdxs_5048_);
lean_dec_ref(v_leanOpts_5037_);
lean_dec_ref(v___y_5036_);
lean_dec_ref(v_pkg_5034_);
v_a_5128_ = lean_ctor_get(v___x_5105_, 1);
lean_inc(v_a_5128_);
lean_dec_ref_known(v___x_5105_, 2);
v___x_5129_ = lean_array_get_size(v_a_5128_);
v___x_5130_ = lean_nat_dec_lt(v___x_5058_, v___x_5129_);
if (v___x_5130_ == 0)
{
lean_object* v___x_5131_; lean_object* v___x_5133_; 
lean_dec(v_a_5128_);
v___x_5131_ = lean_box(0);
if (v_isShared_5102_ == 0)
{
lean_ctor_set_tag(v___x_5101_, 1);
lean_ctor_set(v___x_5101_, 0, v___x_5131_);
v___x_5133_ = v___x_5101_;
goto v_reusejp_5132_;
}
else
{
lean_object* v_reuseFailAlloc_5134_; 
v_reuseFailAlloc_5134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5134_, 0, v___x_5131_);
v___x_5133_ = v_reuseFailAlloc_5134_;
goto v_reusejp_5132_;
}
v_reusejp_5132_:
{
return v___x_5133_;
}
}
else
{
lean_object* v___x_5135_; size_t v___x_5136_; size_t v___x_5137_; lean_object* v___x_5138_; 
lean_del_object(v___x_5101_);
v___x_5135_ = lean_box(0);
v___x_5136_ = ((size_t)0ULL);
v___x_5137_ = lean_usize_of_nat(v___x_5129_);
v___x_5138_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_5128_, v___x_5136_, v___x_5137_, v___x_5135_, v___y_5044_);
lean_dec(v_a_5128_);
if (lean_obj_tag(v___x_5138_) == 0)
{
lean_object* v___x_5140_; uint8_t v_isShared_5141_; uint8_t v_isSharedCheck_5145_; 
v_isSharedCheck_5145_ = !lean_is_exclusive(v___x_5138_);
if (v_isSharedCheck_5145_ == 0)
{
lean_object* v_unused_5146_; 
v_unused_5146_ = lean_ctor_get(v___x_5138_, 0);
lean_dec(v_unused_5146_);
v___x_5140_ = v___x_5138_;
v_isShared_5141_ = v_isSharedCheck_5145_;
goto v_resetjp_5139_;
}
else
{
lean_dec(v___x_5138_);
v___x_5140_ = lean_box(0);
v_isShared_5141_ = v_isSharedCheck_5145_;
goto v_resetjp_5139_;
}
v_resetjp_5139_:
{
lean_object* v___x_5143_; 
if (v_isShared_5141_ == 0)
{
lean_ctor_set_tag(v___x_5140_, 1);
lean_ctor_set(v___x_5140_, 0, v___x_5135_);
v___x_5143_ = v___x_5140_;
goto v_reusejp_5142_;
}
else
{
lean_object* v_reuseFailAlloc_5144_; 
v_reuseFailAlloc_5144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5144_, 0, v___x_5135_);
v___x_5143_ = v_reuseFailAlloc_5144_;
goto v_reusejp_5142_;
}
v_reusejp_5142_:
{
return v___x_5143_;
}
}
}
else
{
lean_object* v_a_5147_; lean_object* v___x_5149_; uint8_t v_isShared_5150_; uint8_t v_isSharedCheck_5154_; 
v_a_5147_ = lean_ctor_get(v___x_5138_, 0);
v_isSharedCheck_5154_ = !lean_is_exclusive(v___x_5138_);
if (v_isSharedCheck_5154_ == 0)
{
v___x_5149_ = v___x_5138_;
v_isShared_5150_ = v_isSharedCheck_5154_;
goto v_resetjp_5148_;
}
else
{
lean_inc(v_a_5147_);
lean_dec(v___x_5138_);
v___x_5149_ = lean_box(0);
v_isShared_5150_ = v_isSharedCheck_5154_;
goto v_resetjp_5148_;
}
v_resetjp_5148_:
{
lean_object* v___x_5152_; 
if (v_isShared_5150_ == 0)
{
v___x_5152_ = v___x_5149_;
goto v_reusejp_5151_;
}
else
{
lean_object* v_reuseFailAlloc_5153_; 
v_reuseFailAlloc_5153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5153_, 0, v_a_5147_);
v___x_5152_ = v_reuseFailAlloc_5153_;
goto v_reusejp_5151_;
}
v_reusejp_5151_:
{
return v___x_5152_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5156_; lean_object* v___x_5158_; uint8_t v_isShared_5159_; uint8_t v_isSharedCheck_5163_; 
lean_del_object(v___x_5050_);
lean_dec_ref(v_depIdxs_5048_);
lean_dec_ref(v_ws_5047_);
lean_dec_ref(v_leanOpts_5037_);
lean_dec_ref(v___y_5036_);
lean_dec_ref(v_pkg_5034_);
v_a_5156_ = lean_ctor_get(v___x_5098_, 0);
v_isSharedCheck_5163_ = !lean_is_exclusive(v___x_5098_);
if (v_isSharedCheck_5163_ == 0)
{
v___x_5158_ = v___x_5098_;
v_isShared_5159_ = v_isSharedCheck_5163_;
goto v_resetjp_5157_;
}
else
{
lean_inc(v_a_5156_);
lean_dec(v___x_5098_);
v___x_5158_ = lean_box(0);
v_isShared_5159_ = v_isSharedCheck_5163_;
goto v_resetjp_5157_;
}
v_resetjp_5157_:
{
lean_object* v___x_5161_; 
if (v_isShared_5159_ == 0)
{
v___x_5161_ = v___x_5158_;
goto v_reusejp_5160_;
}
else
{
lean_object* v_reuseFailAlloc_5162_; 
v_reuseFailAlloc_5162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5162_, 0, v_a_5156_);
v___x_5161_ = v_reuseFailAlloc_5162_;
goto v_reusejp_5160_;
}
v_reusejp_5160_:
{
return v___x_5161_;
}
}
}
}
}
else
{
lean_object* v___x_5164_; lean_object* v___x_5165_; lean_object* v___x_5166_; uint8_t v___x_5167_; lean_object* v___x_5168_; lean_object* v___x_5169_; lean_object* v___x_5170_; lean_object* v___x_5171_; 
lean_inc(v_baseName_5061_);
lean_del_object(v___x_5050_);
lean_dec_ref(v_depIdxs_5048_);
lean_dec_ref(v_ws_5047_);
lean_dec_ref(v_leanOpts_5037_);
lean_dec_ref(v___y_5036_);
lean_dec_ref(v_pkg_5034_);
v___x_5164_ = l_Lean_Name_toString(v_baseName_5061_, v___x_5046_);
v___x_5165_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_5166_ = lean_string_append(v___x_5164_, v___x_5165_);
v___x_5167_ = 3;
v___x_5168_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5168_, 0, v___x_5166_);
lean_ctor_set_uint8(v___x_5168_, sizeof(void*)*1, v___x_5167_);
lean_inc_ref(v___y_5044_);
v___x_5169_ = lean_apply_2(v___y_5044_, v___x_5168_, lean_box(0));
v___x_5170_ = lean_box(0);
v___x_5171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5171_, 0, v___x_5170_);
return v___x_5171_;
}
}
else
{
lean_object* v_val_5172_; lean_object* v___x_5173_; lean_object* v___x_5175_; 
v_val_5172_ = lean_ctor_get(v___x_5059_, 0);
lean_inc(v_val_5172_);
lean_dec_ref_known(v___x_5059_, 1);
v___x_5173_ = lean_array_push(v_depIdxs_5048_, v_val_5172_);
if (v_isShared_5051_ == 0)
{
lean_ctor_set(v___x_5050_, 1, v___x_5173_);
v___x_5175_ = v___x_5050_;
goto v_reusejp_5174_;
}
else
{
lean_object* v_reuseFailAlloc_5177_; 
v_reuseFailAlloc_5177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5177_, 0, v_ws_5047_);
lean_ctor_set(v_reuseFailAlloc_5177_, 1, v___x_5173_);
v___x_5175_ = v_reuseFailAlloc_5177_;
goto v_reusejp_5174_;
}
v_reusejp_5174_:
{
lean_object* v___x_5176_; 
v___x_5176_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_5034_, v___y_5035_, v___y_5036_, v_leanOpts_5037_, v_reconfigure_5038_, v_as_5040_, v___x_5055_, v_stop_5042_, v___x_5175_, v___y_5044_);
return v___x_5176_;
}
}
}
}
else
{
lean_object* v___x_5179_; 
lean_dec_ref(v_leanOpts_5037_);
lean_dec_ref(v___y_5036_);
lean_dec_ref(v_pkg_5034_);
v___x_5179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5179_, 0, v_b_5043_);
return v___x_5179_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0___boxed(lean_object* v_pkg_5180_, lean_object* v___y_5181_, lean_object* v___y_5182_, lean_object* v_leanOpts_5183_, lean_object* v_reconfigure_5184_, lean_object* v_start_5185_, lean_object* v_as_5186_, lean_object* v_i_5187_, lean_object* v_stop_5188_, lean_object* v_b_5189_, lean_object* v___y_5190_, lean_object* v___y_5191_){
_start:
{
uint8_t v_reconfigure_boxed_5192_; size_t v_i_boxed_5193_; size_t v_stop_boxed_5194_; lean_object* v_res_5195_; 
v_reconfigure_boxed_5192_ = lean_unbox(v_reconfigure_5184_);
v_i_boxed_5193_ = lean_unbox_usize(v_i_5187_);
lean_dec(v_i_5187_);
v_stop_boxed_5194_ = lean_unbox_usize(v_stop_5188_);
lean_dec(v_stop_5188_);
v_res_5195_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_pkg_5180_, v___y_5181_, v___y_5182_, v_leanOpts_5183_, v_reconfigure_boxed_5192_, v_start_5185_, v_as_5186_, v_i_boxed_5193_, v_stop_boxed_5194_, v_b_5189_, v___y_5190_);
lean_dec_ref(v___y_5190_);
lean_dec_ref(v_as_5186_);
lean_dec(v_start_5185_);
lean_dec(v___y_5181_);
return v_res_5195_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(lean_object* v___y_5196_, lean_object* v___y_5197_, lean_object* v_leanOpts_5198_, uint8_t v_reconfigure_5199_, lean_object* v_ws_5200_, lean_object* v_i_5201_, lean_object* v_next_5202_, lean_object* v___y_5203_){
_start:
{
lean_object* v_packages_5205_; lean_object* v_pkg_5206_; lean_object* v_ws_5208_; lean_object* v_depIdxs_5209_; lean_object* v___y_5210_; lean_object* v_____x_5220_; lean_object* v___y_5221_; lean_object* v_depConfigs_5224_; lean_object* v_start_5225_; lean_object* v___x_5226_; lean_object* v___x_5227_; lean_object* v_s_5228_; lean_object* v___x_5229_; uint8_t v___x_5230_; 
v_packages_5205_ = lean_ctor_get(v_ws_5200_, 4);
v_pkg_5206_ = lean_array_fget(v_packages_5205_, v_i_5201_);
lean_dec(v_i_5201_);
v_depConfigs_5224_ = lean_ctor_get(v_pkg_5206_, 12);
v_start_5225_ = lean_array_get_size(v_packages_5205_);
v___x_5226_ = lean_array_get_size(v_depConfigs_5224_);
v___x_5227_ = lean_mk_empty_array_with_capacity(v___x_5226_);
lean_inc_ref(v___x_5227_);
lean_inc_ref(v_ws_5200_);
v_s_5228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_5228_, 0, v_ws_5200_);
lean_ctor_set(v_s_5228_, 1, v___x_5227_);
v___x_5229_ = lean_unsigned_to_nat(0u);
v___x_5230_ = lean_nat_dec_le(v___x_5226_, v___x_5226_);
if (v___x_5230_ == 0)
{
uint8_t v___x_5231_; 
v___x_5231_ = lean_nat_dec_lt(v___x_5229_, v___x_5226_);
if (v___x_5231_ == 0)
{
lean_object* v_ws_5232_; lean_object* v_packages_5233_; lean_object* v___x_5234_; uint8_t v___x_5235_; 
lean_dec_ref_known(v_s_5228_, 2);
v_ws_5232_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_5200_, v_pkg_5206_, v___x_5227_);
v_packages_5233_ = lean_ctor_get(v_ws_5232_, 4);
v___x_5234_ = lean_array_get_size(v_packages_5233_);
v___x_5235_ = lean_nat_dec_lt(v_next_5202_, v___x_5234_);
if (v___x_5235_ == 0)
{
lean_object* v___x_5236_; 
lean_dec(v_next_5202_);
lean_dec_ref(v_leanOpts_5198_);
lean_dec_ref(v___y_5197_);
v___x_5236_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5236_, 0, v_ws_5232_);
return v___x_5236_;
}
else
{
lean_object* v___x_5237_; lean_object* v___x_5238_; 
v___x_5237_ = lean_unsigned_to_nat(1u);
v___x_5238_ = lean_nat_add(v_next_5202_, v___x_5237_);
v_ws_5200_ = v_ws_5232_;
v_i_5201_ = v_next_5202_;
v_next_5202_ = v___x_5238_;
goto _start;
}
}
else
{
size_t v___x_5240_; size_t v___x_5241_; lean_object* v___x_5242_; 
lean_dec_ref(v___x_5227_);
lean_dec_ref(v_ws_5200_);
v___x_5240_ = lean_usize_of_nat(v___x_5226_);
v___x_5241_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_5198_);
lean_inc_ref(v___y_5197_);
lean_inc(v_pkg_5206_);
v___x_5242_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_pkg_5206_, v___y_5196_, v___y_5197_, v_leanOpts_5198_, v_reconfigure_5199_, v_start_5225_, v_depConfigs_5224_, v___x_5240_, v___x_5241_, v_s_5228_, v___y_5203_);
if (lean_obj_tag(v___x_5242_) == 0)
{
lean_object* v_a_5243_; 
v_a_5243_ = lean_ctor_get(v___x_5242_, 0);
lean_inc(v_a_5243_);
lean_dec_ref_known(v___x_5242_, 1);
v_____x_5220_ = v_a_5243_;
v___y_5221_ = v___y_5203_;
goto v___jp_5219_;
}
else
{
lean_object* v_a_5244_; lean_object* v___x_5246_; uint8_t v_isShared_5247_; uint8_t v_isSharedCheck_5251_; 
lean_dec(v_pkg_5206_);
lean_dec(v_next_5202_);
lean_dec_ref(v_leanOpts_5198_);
lean_dec_ref(v___y_5197_);
v_a_5244_ = lean_ctor_get(v___x_5242_, 0);
v_isSharedCheck_5251_ = !lean_is_exclusive(v___x_5242_);
if (v_isSharedCheck_5251_ == 0)
{
v___x_5246_ = v___x_5242_;
v_isShared_5247_ = v_isSharedCheck_5251_;
goto v_resetjp_5245_;
}
else
{
lean_inc(v_a_5244_);
lean_dec(v___x_5242_);
v___x_5246_ = lean_box(0);
v_isShared_5247_ = v_isSharedCheck_5251_;
goto v_resetjp_5245_;
}
v_resetjp_5245_:
{
lean_object* v___x_5249_; 
if (v_isShared_5247_ == 0)
{
v___x_5249_ = v___x_5246_;
goto v_reusejp_5248_;
}
else
{
lean_object* v_reuseFailAlloc_5250_; 
v_reuseFailAlloc_5250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5250_, 0, v_a_5244_);
v___x_5249_ = v_reuseFailAlloc_5250_;
goto v_reusejp_5248_;
}
v_reusejp_5248_:
{
return v___x_5249_;
}
}
}
}
}
else
{
uint8_t v___x_5252_; 
v___x_5252_ = lean_nat_dec_lt(v___x_5229_, v___x_5226_);
if (v___x_5252_ == 0)
{
lean_dec_ref_known(v_s_5228_, 2);
v_ws_5208_ = v_ws_5200_;
v_depIdxs_5209_ = v___x_5227_;
v___y_5210_ = v___y_5203_;
goto v___jp_5207_;
}
else
{
size_t v___x_5253_; size_t v___x_5254_; lean_object* v___x_5255_; 
lean_dec_ref(v___x_5227_);
lean_dec_ref(v_ws_5200_);
v___x_5253_ = lean_usize_of_nat(v___x_5226_);
v___x_5254_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_5198_);
lean_inc_ref(v___y_5197_);
lean_inc(v_pkg_5206_);
v___x_5255_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_pkg_5206_, v___y_5196_, v___y_5197_, v_leanOpts_5198_, v_reconfigure_5199_, v_start_5225_, v_depConfigs_5224_, v___x_5253_, v___x_5254_, v_s_5228_, v___y_5203_);
if (lean_obj_tag(v___x_5255_) == 0)
{
lean_object* v_a_5256_; 
v_a_5256_ = lean_ctor_get(v___x_5255_, 0);
lean_inc(v_a_5256_);
lean_dec_ref_known(v___x_5255_, 1);
v_____x_5220_ = v_a_5256_;
v___y_5221_ = v___y_5203_;
goto v___jp_5219_;
}
else
{
lean_object* v_a_5257_; lean_object* v___x_5259_; uint8_t v_isShared_5260_; uint8_t v_isSharedCheck_5264_; 
lean_dec(v_pkg_5206_);
lean_dec(v_next_5202_);
lean_dec_ref(v_leanOpts_5198_);
lean_dec_ref(v___y_5197_);
v_a_5257_ = lean_ctor_get(v___x_5255_, 0);
v_isSharedCheck_5264_ = !lean_is_exclusive(v___x_5255_);
if (v_isSharedCheck_5264_ == 0)
{
v___x_5259_ = v___x_5255_;
v_isShared_5260_ = v_isSharedCheck_5264_;
goto v_resetjp_5258_;
}
else
{
lean_inc(v_a_5257_);
lean_dec(v___x_5255_);
v___x_5259_ = lean_box(0);
v_isShared_5260_ = v_isSharedCheck_5264_;
goto v_resetjp_5258_;
}
v_resetjp_5258_:
{
lean_object* v___x_5262_; 
if (v_isShared_5260_ == 0)
{
v___x_5262_ = v___x_5259_;
goto v_reusejp_5261_;
}
else
{
lean_object* v_reuseFailAlloc_5263_; 
v_reuseFailAlloc_5263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5263_, 0, v_a_5257_);
v___x_5262_ = v_reuseFailAlloc_5263_;
goto v_reusejp_5261_;
}
v_reusejp_5261_:
{
return v___x_5262_;
}
}
}
}
}
v___jp_5207_:
{
lean_object* v_ws_5211_; lean_object* v_packages_5212_; lean_object* v___x_5213_; uint8_t v___x_5214_; 
v_ws_5211_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_5208_, v_pkg_5206_, v_depIdxs_5209_);
v_packages_5212_ = lean_ctor_get(v_ws_5211_, 4);
v___x_5213_ = lean_array_get_size(v_packages_5212_);
v___x_5214_ = lean_nat_dec_lt(v_next_5202_, v___x_5213_);
if (v___x_5214_ == 0)
{
lean_object* v___x_5215_; 
lean_dec(v_next_5202_);
lean_dec_ref(v_leanOpts_5198_);
lean_dec_ref(v___y_5197_);
v___x_5215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5215_, 0, v_ws_5211_);
return v___x_5215_;
}
else
{
lean_object* v___x_5216_; lean_object* v___x_5217_; 
v___x_5216_ = lean_unsigned_to_nat(1u);
v___x_5217_ = lean_nat_add(v_next_5202_, v___x_5216_);
v_ws_5200_ = v_ws_5211_;
v_i_5201_ = v_next_5202_;
v_next_5202_ = v___x_5217_;
v___y_5203_ = v___y_5210_;
goto _start;
}
}
v___jp_5219_:
{
lean_object* v_ws_5222_; lean_object* v_depIdxs_5223_; 
v_ws_5222_ = lean_ctor_get(v_____x_5220_, 0);
lean_inc_ref(v_ws_5222_);
v_depIdxs_5223_ = lean_ctor_get(v_____x_5220_, 1);
lean_inc_ref(v_depIdxs_5223_);
lean_dec_ref(v_____x_5220_);
v_ws_5208_ = v_ws_5222_;
v_depIdxs_5209_ = v_depIdxs_5223_;
v___y_5210_ = v___y_5221_;
goto v___jp_5207_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg___boxed(lean_object* v___y_5265_, lean_object* v___y_5266_, lean_object* v_leanOpts_5267_, lean_object* v_reconfigure_5268_, lean_object* v_ws_5269_, lean_object* v_i_5270_, lean_object* v_next_5271_, lean_object* v___y_5272_, lean_object* v___y_5273_){
_start:
{
uint8_t v_reconfigure_boxed_5274_; lean_object* v_res_5275_; 
v_reconfigure_boxed_5274_ = lean_unbox(v_reconfigure_5268_);
v_res_5275_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_5265_, v___y_5266_, v_leanOpts_5267_, v_reconfigure_boxed_5274_, v_ws_5269_, v_i_5270_, v_next_5271_, v___y_5272_);
lean_dec_ref(v___y_5272_);
lean_dec(v___y_5265_);
return v_res_5275_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(lean_object* v_as_5276_, size_t v_i_5277_, size_t v_stop_5278_, lean_object* v_b_5279_){
_start:
{
uint8_t v___x_5280_; 
v___x_5280_ = lean_usize_dec_eq(v_i_5277_, v_stop_5278_);
if (v___x_5280_ == 0)
{
lean_object* v___x_5281_; lean_object* v_name_5282_; lean_object* v___x_5283_; size_t v___x_5284_; size_t v___x_5285_; 
v___x_5281_ = lean_array_uget_borrowed(v_as_5276_, v_i_5277_);
v_name_5282_ = lean_ctor_get(v___x_5281_, 0);
lean_inc(v___x_5281_);
lean_inc(v_name_5282_);
v___x_5283_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_5282_, v___x_5281_, v_b_5279_);
v___x_5284_ = ((size_t)1ULL);
v___x_5285_ = lean_usize_add(v_i_5277_, v___x_5284_);
v_i_5277_ = v___x_5285_;
v_b_5279_ = v___x_5283_;
goto _start;
}
else
{
return v_b_5279_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2___boxed(lean_object* v_as_5287_, lean_object* v_i_5288_, lean_object* v_stop_5289_, lean_object* v_b_5290_){
_start:
{
size_t v_i_boxed_5291_; size_t v_stop_boxed_5292_; lean_object* v_res_5293_; 
v_i_boxed_5291_ = lean_unbox_usize(v_i_5288_);
lean_dec(v_i_5288_);
v_stop_boxed_5292_ = lean_unbox_usize(v_stop_5289_);
lean_dec(v_stop_5289_);
v_res_5293_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(v_as_5287_, v_i_boxed_5291_, v_stop_boxed_5292_, v_b_5290_);
lean_dec_ref(v_as_5287_);
return v_res_5293_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(lean_object* v_as_5294_, size_t v_i_5295_, size_t v_stop_5296_, lean_object* v_b_5297_){
_start:
{
uint8_t v___x_5298_; 
v___x_5298_ = lean_usize_dec_eq(v_i_5295_, v_stop_5296_);
if (v___x_5298_ == 0)
{
lean_object* v___x_5299_; lean_object* v_name_5300_; lean_object* v___x_5301_; size_t v___x_5302_; size_t v___x_5303_; lean_object* v___x_5304_; 
v___x_5299_ = lean_array_uget_borrowed(v_as_5294_, v_i_5295_);
v_name_5300_ = lean_ctor_get(v___x_5299_, 0);
lean_inc(v___x_5299_);
lean_inc(v_name_5300_);
v___x_5301_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_5300_, v___x_5299_, v_b_5297_);
v___x_5302_ = ((size_t)1ULL);
v___x_5303_ = lean_usize_add(v_i_5295_, v___x_5302_);
v___x_5304_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(v_as_5294_, v___x_5303_, v_stop_5296_, v___x_5301_);
return v___x_5304_;
}
else
{
return v_b_5297_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1___boxed(lean_object* v_as_5305_, lean_object* v_i_5306_, lean_object* v_stop_5307_, lean_object* v_b_5308_){
_start:
{
size_t v_i_boxed_5309_; size_t v_stop_boxed_5310_; lean_object* v_res_5311_; 
v_i_boxed_5309_ = lean_unbox_usize(v_i_5306_);
lean_dec(v_i_5306_);
v_stop_boxed_5310_ = lean_unbox_usize(v_stop_5307_);
lean_dec(v_stop_5307_);
v_res_5311_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_as_5305_, v_i_boxed_5309_, v_stop_boxed_5310_, v_b_5308_);
lean_dec_ref(v_as_5305_);
return v_res_5311_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_materializeDeps(lean_object* v_ws_5321_, lean_object* v_manifest_5322_, lean_object* v_leanOpts_5323_, uint8_t v_reconfigure_5324_, lean_object* v_overrides_5325_, lean_object* v_a_5326_){
_start:
{
lean_object* v___y_5329_; lean_object* v___y_5330_; lean_object* v___y_5331_; lean_object* v___y_5332_; lean_object* v___y_5333_; lean_object* v___y_5346_; lean_object* v___y_5347_; lean_object* v___y_5348_; lean_object* v___y_5349_; lean_object* v___y_5350_; lean_object* v___y_5351_; lean_object* v___y_5352_; lean_object* v___y_5360_; lean_object* v___y_5361_; lean_object* v___y_5362_; lean_object* v___y_5363_; lean_object* v___y_5364_; lean_object* v___y_5365_; lean_object* v___y_5366_; lean_object* v___y_5373_; lean_object* v___y_5374_; lean_object* v___y_5375_; lean_object* v___y_5376_; lean_object* v_packagesDir_x3f_5415_; lean_object* v_packages_5416_; lean_object* v___y_5418_; lean_object* v___y_5419_; lean_object* v___y_5428_; lean_object* v___x_5436_; lean_object* v___x_5437_; uint8_t v___x_5438_; 
v_packagesDir_x3f_5415_ = lean_ctor_get(v_manifest_5322_, 2);
lean_inc(v_packagesDir_x3f_5415_);
v_packages_5416_ = lean_ctor_get(v_manifest_5322_, 3);
lean_inc_ref(v_packages_5416_);
lean_dec_ref(v_manifest_5322_);
v___x_5436_ = lean_array_get_size(v_packages_5416_);
v___x_5437_ = lean_unsigned_to_nat(0u);
v___x_5438_ = lean_nat_dec_eq(v___x_5436_, v___x_5437_);
if (v___x_5438_ == 0)
{
lean_object* v_packages_5439_; lean_object* v___x_5440_; lean_object* v_config_5441_; lean_object* v_toWorkspaceConfig_5442_; lean_object* v___x_5443_; lean_object* v___x_5444_; lean_object* v___x_5445_; uint8_t v___x_5446_; 
v_packages_5439_ = lean_ctor_get(v_ws_5321_, 4);
v___x_5440_ = lean_array_fget_borrowed(v_packages_5439_, v___x_5437_);
v_config_5441_ = lean_ctor_get(v___x_5440_, 6);
v_toWorkspaceConfig_5442_ = lean_ctor_get(v_config_5441_, 0);
lean_inc_ref(v_toWorkspaceConfig_5442_);
v___x_5443_ = l_System_FilePath_normalize(v_toWorkspaceConfig_5442_);
v___x_5444_ = l_Lake_mkRelPathString(v___x_5443_);
v___x_5445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5445_, 0, v___x_5444_);
v___x_5446_ = l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(v_packagesDir_x3f_5415_, v___x_5445_);
lean_dec_ref_known(v___x_5445_, 1);
if (v___x_5446_ == 0)
{
lean_object* v___x_5447_; lean_object* v___x_5448_; 
v___x_5447_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__4));
lean_inc_ref(v_a_5326_);
v___x_5448_ = lean_apply_2(v_a_5326_, v___x_5447_, lean_box(0));
v___y_5428_ = v_a_5326_;
goto v___jp_5427_;
}
else
{
v___y_5428_ = v_a_5326_;
goto v___jp_5427_;
}
}
else
{
v___y_5428_ = v_a_5326_;
goto v___jp_5427_;
}
v___jp_5328_:
{
lean_object* v___x_5334_; lean_object* v___x_5335_; 
v___x_5334_ = lean_array_get_size(v___y_5332_);
lean_dec_ref(v___y_5332_);
v___x_5335_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_5333_, v___y_5329_, v_leanOpts_5323_, v_reconfigure_5324_, v_ws_5321_, v___y_5330_, v___x_5334_, v___y_5331_);
lean_dec(v___y_5333_);
if (lean_obj_tag(v___x_5335_) == 0)
{
lean_object* v_a_5336_; lean_object* v___x_5338_; uint8_t v_isShared_5339_; uint8_t v_isSharedCheck_5344_; 
v_a_5336_ = lean_ctor_get(v___x_5335_, 0);
v_isSharedCheck_5344_ = !lean_is_exclusive(v___x_5335_);
if (v_isSharedCheck_5344_ == 0)
{
v___x_5338_ = v___x_5335_;
v_isShared_5339_ = v_isSharedCheck_5344_;
goto v_resetjp_5337_;
}
else
{
lean_inc(v_a_5336_);
lean_dec(v___x_5335_);
v___x_5338_ = lean_box(0);
v_isShared_5339_ = v_isSharedCheck_5344_;
goto v_resetjp_5337_;
}
v_resetjp_5337_:
{
lean_object* v___x_5340_; lean_object* v___x_5342_; 
v___x_5340_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v_a_5336_);
if (v_isShared_5339_ == 0)
{
lean_ctor_set(v___x_5338_, 0, v___x_5340_);
v___x_5342_ = v___x_5338_;
goto v_reusejp_5341_;
}
else
{
lean_object* v_reuseFailAlloc_5343_; 
v_reuseFailAlloc_5343_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5343_, 0, v___x_5340_);
v___x_5342_ = v_reuseFailAlloc_5343_;
goto v_reusejp_5341_;
}
v_reusejp_5341_:
{
return v___x_5342_;
}
}
}
else
{
return v___x_5335_;
}
}
v___jp_5345_:
{
if (lean_obj_tag(v___y_5352_) == 0)
{
lean_dec_ref(v___y_5346_);
v___y_5329_ = v___y_5348_;
v___y_5330_ = v___y_5349_;
v___y_5331_ = v___y_5350_;
v___y_5332_ = v___y_5351_;
v___y_5333_ = v___y_5352_;
goto v___jp_5328_;
}
else
{
lean_object* v___x_5353_; uint8_t v___x_5354_; 
v___x_5353_ = lean_array_get_size(v___y_5346_);
lean_dec_ref(v___y_5346_);
v___x_5354_ = lean_nat_dec_eq(v___x_5353_, v___y_5347_);
if (v___x_5354_ == 0)
{
lean_object* v___x_5355_; lean_object* v___x_5356_; lean_object* v___x_5357_; lean_object* v___x_5358_; 
lean_dec_ref(v___y_5351_);
lean_dec(v___y_5349_);
lean_dec_ref(v___y_5348_);
lean_dec_ref(v_leanOpts_5323_);
lean_dec_ref(v_ws_5321_);
v___x_5355_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__1));
lean_inc_ref(v___y_5350_);
v___x_5356_ = lean_apply_2(v___y_5350_, v___x_5355_, lean_box(0));
v___x_5357_ = lean_box(0);
v___x_5358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5358_, 0, v___x_5357_);
return v___x_5358_;
}
else
{
v___y_5329_ = v___y_5348_;
v___y_5330_ = v___y_5349_;
v___y_5331_ = v___y_5350_;
v___y_5332_ = v___y_5351_;
v___y_5333_ = v___y_5352_;
goto v___jp_5328_;
}
}
}
v___jp_5359_:
{
lean_object* v___x_5367_; uint8_t v___x_5368_; 
v___x_5367_ = lean_array_get_size(v_overrides_5325_);
v___x_5368_ = lean_nat_dec_lt(v___y_5361_, v___x_5367_);
if (v___x_5368_ == 0)
{
v___y_5346_ = v___y_5360_;
v___y_5347_ = v___y_5361_;
v___y_5348_ = v___y_5362_;
v___y_5349_ = v___y_5363_;
v___y_5350_ = v___y_5364_;
v___y_5351_ = v___y_5365_;
v___y_5352_ = v___y_5366_;
goto v___jp_5345_;
}
else
{
size_t v___x_5369_; size_t v___x_5370_; lean_object* v___x_5371_; 
v___x_5369_ = ((size_t)0ULL);
v___x_5370_ = lean_usize_of_nat(v___x_5367_);
v___x_5371_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_overrides_5325_, v___x_5369_, v___x_5370_, v___y_5366_);
v___y_5346_ = v___y_5360_;
v___y_5347_ = v___y_5361_;
v___y_5348_ = v___y_5362_;
v___y_5349_ = v___y_5363_;
v___y_5350_ = v___y_5364_;
v___y_5351_ = v___y_5365_;
v___y_5352_ = v___x_5371_;
goto v___jp_5345_;
}
}
v___jp_5372_:
{
lean_object* v_packages_5377_; lean_object* v___x_5378_; lean_object* v_wsIdx_5379_; lean_object* v_dir_5380_; lean_object* v_depConfigs_5381_; lean_object* v___x_5382_; 
v_packages_5377_ = lean_ctor_get(v_ws_5321_, 4);
v___x_5378_ = lean_array_fget_borrowed(v_packages_5377_, v___y_5373_);
v_wsIdx_5379_ = lean_ctor_get(v___x_5378_, 0);
v_dir_5380_ = lean_ctor_get(v___x_5378_, 4);
v_depConfigs_5381_ = lean_ctor_get(v___x_5378_, 12);
v___x_5382_ = l___private_Lake_Load_Resolve_0__Lake_validateManifest(v___y_5376_, v_depConfigs_5381_, v___y_5375_);
if (lean_obj_tag(v___x_5382_) == 0)
{
lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; lean_object* v___x_5387_; 
lean_dec_ref_known(v___x_5382_, 1);
v___x_5383_ = l_Lake_defaultLakeDir;
lean_inc_ref(v_dir_5380_);
v___x_5384_ = l_Lake_joinRelative(v_dir_5380_, v___x_5383_);
v___x_5385_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__2));
v___x_5386_ = l_Lake_joinRelative(v___x_5384_, v___x_5385_);
v___x_5387_ = l_Lake_Manifest_tryLoadEntries(v___x_5386_);
if (lean_obj_tag(v___x_5387_) == 0)
{
lean_object* v_a_5388_; lean_object* v___x_5389_; uint8_t v___x_5390_; 
v_a_5388_ = lean_ctor_get(v___x_5387_, 0);
lean_inc(v_a_5388_);
lean_dec_ref_known(v___x_5387_, 1);
v___x_5389_ = lean_array_get_size(v_a_5388_);
v___x_5390_ = lean_nat_dec_lt(v___y_5373_, v___x_5389_);
if (v___x_5390_ == 0)
{
lean_dec(v_a_5388_);
lean_inc_ref(v_packages_5377_);
lean_inc(v_wsIdx_5379_);
lean_inc_ref(v_depConfigs_5381_);
v___y_5360_ = v_depConfigs_5381_;
v___y_5361_ = v___y_5373_;
v___y_5362_ = v___y_5374_;
v___y_5363_ = v_wsIdx_5379_;
v___y_5364_ = v___y_5375_;
v___y_5365_ = v_packages_5377_;
v___y_5366_ = v___y_5376_;
goto v___jp_5359_;
}
else
{
size_t v___x_5391_; size_t v___x_5392_; lean_object* v___x_5393_; 
v___x_5391_ = ((size_t)0ULL);
v___x_5392_ = lean_usize_of_nat(v___x_5389_);
v___x_5393_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_a_5388_, v___x_5391_, v___x_5392_, v___y_5376_);
lean_dec(v_a_5388_);
lean_inc_ref(v_packages_5377_);
lean_inc(v_wsIdx_5379_);
lean_inc_ref(v_depConfigs_5381_);
v___y_5360_ = v_depConfigs_5381_;
v___y_5361_ = v___y_5373_;
v___y_5362_ = v___y_5374_;
v___y_5363_ = v_wsIdx_5379_;
v___y_5364_ = v___y_5375_;
v___y_5365_ = v_packages_5377_;
v___y_5366_ = v___x_5393_;
goto v___jp_5359_;
}
}
else
{
lean_object* v_a_5394_; lean_object* v___x_5396_; uint8_t v_isShared_5397_; uint8_t v_isSharedCheck_5406_; 
lean_dec(v___y_5376_);
lean_dec_ref(v___y_5374_);
lean_dec_ref(v_leanOpts_5323_);
lean_dec_ref(v_ws_5321_);
v_a_5394_ = lean_ctor_get(v___x_5387_, 0);
v_isSharedCheck_5406_ = !lean_is_exclusive(v___x_5387_);
if (v_isSharedCheck_5406_ == 0)
{
v___x_5396_ = v___x_5387_;
v_isShared_5397_ = v_isSharedCheck_5406_;
goto v_resetjp_5395_;
}
else
{
lean_inc(v_a_5394_);
lean_dec(v___x_5387_);
v___x_5396_ = lean_box(0);
v_isShared_5397_ = v_isSharedCheck_5406_;
goto v_resetjp_5395_;
}
v_resetjp_5395_:
{
lean_object* v___x_5398_; uint8_t v___x_5399_; lean_object* v___x_5400_; lean_object* v___x_5401_; lean_object* v___x_5402_; lean_object* v___x_5404_; 
v___x_5398_ = lean_io_error_to_string(v_a_5394_);
v___x_5399_ = 3;
v___x_5400_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5400_, 0, v___x_5398_);
lean_ctor_set_uint8(v___x_5400_, sizeof(void*)*1, v___x_5399_);
lean_inc_ref(v___y_5375_);
v___x_5401_ = lean_apply_2(v___y_5375_, v___x_5400_, lean_box(0));
v___x_5402_ = lean_box(0);
if (v_isShared_5397_ == 0)
{
lean_ctor_set(v___x_5396_, 0, v___x_5402_);
v___x_5404_ = v___x_5396_;
goto v_reusejp_5403_;
}
else
{
lean_object* v_reuseFailAlloc_5405_; 
v_reuseFailAlloc_5405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5405_, 0, v___x_5402_);
v___x_5404_ = v_reuseFailAlloc_5405_;
goto v_reusejp_5403_;
}
v_reusejp_5403_:
{
return v___x_5404_;
}
}
}
}
else
{
lean_object* v_a_5407_; lean_object* v___x_5409_; uint8_t v_isShared_5410_; uint8_t v_isSharedCheck_5414_; 
lean_dec(v___y_5376_);
lean_dec_ref(v___y_5374_);
lean_dec_ref(v_leanOpts_5323_);
lean_dec_ref(v_ws_5321_);
v_a_5407_ = lean_ctor_get(v___x_5382_, 0);
v_isSharedCheck_5414_ = !lean_is_exclusive(v___x_5382_);
if (v_isSharedCheck_5414_ == 0)
{
v___x_5409_ = v___x_5382_;
v_isShared_5410_ = v_isSharedCheck_5414_;
goto v_resetjp_5408_;
}
else
{
lean_inc(v_a_5407_);
lean_dec(v___x_5382_);
v___x_5409_ = lean_box(0);
v_isShared_5410_ = v_isSharedCheck_5414_;
goto v_resetjp_5408_;
}
v_resetjp_5408_:
{
lean_object* v___x_5412_; 
if (v_isShared_5410_ == 0)
{
v___x_5412_ = v___x_5409_;
goto v_reusejp_5411_;
}
else
{
lean_object* v_reuseFailAlloc_5413_; 
v_reuseFailAlloc_5413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5413_, 0, v_a_5407_);
v___x_5412_ = v_reuseFailAlloc_5413_;
goto v_reusejp_5411_;
}
v_reusejp_5411_:
{
return v___x_5412_;
}
}
}
}
v___jp_5417_:
{
lean_object* v_pkgEntries_5420_; lean_object* v___x_5421_; lean_object* v___x_5422_; uint8_t v___x_5423_; 
v_pkgEntries_5420_ = lean_box(1);
v___x_5421_ = lean_unsigned_to_nat(0u);
v___x_5422_ = lean_array_get_size(v_packages_5416_);
v___x_5423_ = lean_nat_dec_lt(v___x_5421_, v___x_5422_);
if (v___x_5423_ == 0)
{
lean_dec_ref(v_packages_5416_);
v___y_5373_ = v___x_5421_;
v___y_5374_ = v___y_5419_;
v___y_5375_ = v___y_5418_;
v___y_5376_ = v_pkgEntries_5420_;
goto v___jp_5372_;
}
else
{
size_t v___x_5424_; size_t v___x_5425_; lean_object* v___x_5426_; 
v___x_5424_ = ((size_t)0ULL);
v___x_5425_ = lean_usize_of_nat(v___x_5422_);
v___x_5426_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_packages_5416_, v___x_5424_, v___x_5425_, v_pkgEntries_5420_);
lean_dec_ref(v_packages_5416_);
v___y_5373_ = v___x_5421_;
v___y_5374_ = v___y_5419_;
v___y_5375_ = v___y_5418_;
v___y_5376_ = v___x_5426_;
goto v___jp_5372_;
}
}
v___jp_5427_:
{
if (lean_obj_tag(v_packagesDir_x3f_5415_) == 0)
{
lean_object* v_packages_5429_; lean_object* v___x_5430_; lean_object* v___x_5431_; lean_object* v_config_5432_; lean_object* v_toWorkspaceConfig_5433_; lean_object* v___x_5434_; 
v_packages_5429_ = lean_ctor_get(v_ws_5321_, 4);
v___x_5430_ = lean_unsigned_to_nat(0u);
v___x_5431_ = lean_array_fget_borrowed(v_packages_5429_, v___x_5430_);
v_config_5432_ = lean_ctor_get(v___x_5431_, 6);
v_toWorkspaceConfig_5433_ = lean_ctor_get(v_config_5432_, 0);
lean_inc_ref(v_toWorkspaceConfig_5433_);
v___x_5434_ = l_System_FilePath_normalize(v_toWorkspaceConfig_5433_);
v___y_5418_ = v___y_5428_;
v___y_5419_ = v___x_5434_;
goto v___jp_5417_;
}
else
{
lean_object* v_val_5435_; 
v_val_5435_ = lean_ctor_get(v_packagesDir_x3f_5415_, 0);
lean_inc(v_val_5435_);
lean_dec_ref_known(v_packagesDir_x3f_5415_, 1);
v___y_5418_ = v___y_5428_;
v___y_5419_ = v_val_5435_;
goto v___jp_5417_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_materializeDeps___boxed(lean_object* v_ws_5449_, lean_object* v_manifest_5450_, lean_object* v_leanOpts_5451_, lean_object* v_reconfigure_5452_, lean_object* v_overrides_5453_, lean_object* v_a_5454_, lean_object* v_a_5455_){
_start:
{
uint8_t v_reconfigure_boxed_5456_; lean_object* v_res_5457_; 
v_reconfigure_boxed_5456_ = lean_unbox(v_reconfigure_5452_);
v_res_5457_ = l_Lake_Workspace_materializeDeps(v_ws_5449_, v_manifest_5450_, v_leanOpts_5451_, v_reconfigure_boxed_5456_, v_overrides_5453_, v_a_5454_);
lean_dec_ref(v_a_5454_);
lean_dec_ref(v_overrides_5453_);
return v_res_5457_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0(lean_object* v___y_5458_, lean_object* v___y_5459_, lean_object* v_leanOpts_5460_, uint8_t v_reconfigure_5461_, lean_object* v_ws_5462_, lean_object* v_i_5463_, lean_object* v_i__lt_5464_, lean_object* v_next_5465_, lean_object* v_lt__next_5466_, lean_object* v___y_5467_){
_start:
{
lean_object* v___x_5469_; 
v___x_5469_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_5458_, v___y_5459_, v_leanOpts_5460_, v_reconfigure_5461_, v_ws_5462_, v_i_5463_, v_next_5465_, v___y_5467_);
return v___x_5469_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___boxed(lean_object* v___y_5470_, lean_object* v___y_5471_, lean_object* v_leanOpts_5472_, lean_object* v_reconfigure_5473_, lean_object* v_ws_5474_, lean_object* v_i_5475_, lean_object* v_i__lt_5476_, lean_object* v_next_5477_, lean_object* v_lt__next_5478_, lean_object* v___y_5479_, lean_object* v___y_5480_){
_start:
{
uint8_t v_reconfigure_boxed_5481_; lean_object* v_res_5482_; 
v_reconfigure_boxed_5481_ = lean_unbox(v_reconfigure_5473_);
v_res_5482_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0(v___y_5470_, v___y_5471_, v_leanOpts_5472_, v_reconfigure_boxed_5481_, v_ws_5474_, v_i_5475_, v_i__lt_5476_, v_next_5477_, v_lt__next_5478_, v___y_5479_);
lean_dec_ref(v___y_5479_);
lean_dec(v___y_5470_);
return v_res_5482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2(lean_object* v_pkg_5483_, lean_object* v___y_5484_, lean_object* v___y_5485_, lean_object* v_leanOpts_5486_, uint8_t v_reconfigure_5487_, lean_object* v_start_5488_, lean_object* v_as_5489_, size_t v_i_5490_, size_t v_stop_5491_, lean_object* v_b_5492_, lean_object* v___y_5493_){
_start:
{
lean_object* v___x_5495_; 
v___x_5495_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_5483_, v___y_5484_, v___y_5485_, v_leanOpts_5486_, v_reconfigure_5487_, v_as_5489_, v_i_5490_, v_stop_5491_, v_b_5492_, v___y_5493_);
return v___x_5495_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___boxed(lean_object* v_pkg_5496_, lean_object* v___y_5497_, lean_object* v___y_5498_, lean_object* v_leanOpts_5499_, lean_object* v_reconfigure_5500_, lean_object* v_start_5501_, lean_object* v_as_5502_, lean_object* v_i_5503_, lean_object* v_stop_5504_, lean_object* v_b_5505_, lean_object* v___y_5506_, lean_object* v___y_5507_){
_start:
{
uint8_t v_reconfigure_boxed_5508_; size_t v_i_boxed_5509_; size_t v_stop_boxed_5510_; lean_object* v_res_5511_; 
v_reconfigure_boxed_5508_ = lean_unbox(v_reconfigure_5500_);
v_i_boxed_5509_ = lean_unbox_usize(v_i_5503_);
lean_dec(v_i_5503_);
v_stop_boxed_5510_ = lean_unbox_usize(v_stop_5504_);
lean_dec(v_stop_5504_);
v_res_5511_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2(v_pkg_5496_, v___y_5497_, v___y_5498_, v_leanOpts_5499_, v_reconfigure_boxed_5508_, v_start_5501_, v_as_5502_, v_i_boxed_5509_, v_stop_boxed_5510_, v_b_5505_, v___y_5506_);
lean_dec_ref(v___y_5506_);
lean_dec_ref(v_as_5502_);
lean_dec(v_start_5501_);
lean_dec(v___y_5497_);
return v_res_5511_;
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
l___private_Lake_Load_Resolve_0__Lake_restartCode = _init_l___private_Lake_Load_Resolve_0__Lake_restartCode();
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
