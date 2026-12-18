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
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__6_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__6_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__6_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__4_splitter___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__4_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__4_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__6_splitter___redArg(lean_object* v_x_1088_, lean_object* v_h__1_1089_){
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
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__6_splitter(lean_object* v_ws_1093_, lean_object* v_motive_1094_, lean_object* v_x_1095_, lean_object* v_h__1_1096_){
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
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__6_splitter___boxed(lean_object* v_ws_1100_, lean_object* v_motive_1101_, lean_object* v_x_1102_, lean_object* v_h__1_1103_){
_start:
{
lean_object* v_res_1104_; 
v_res_1104_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__6_splitter(v_ws_1100_, v_motive_1101_, v_x_1102_, v_h__1_1103_);
lean_dec_ref(v_ws_1100_);
return v_res_1104_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__4_splitter___redArg(lean_object* v_h__1_1105_){
_start:
{
lean_object* v___x_1106_; 
v___x_1106_ = lean_apply_1(v_h__1_1105_, lean_box(0));
return v___x_1106_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__4_splitter(lean_object* v_ws_1107_, lean_object* v_motive_1108_, lean_object* v_x_1109_, lean_object* v_h__1_1110_){
_start:
{
lean_object* v___x_1111_; 
v___x_1111_ = lean_apply_1(v_h__1_1110_, lean_box(0));
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__4_splitter___boxed(lean_object* v_ws_1112_, lean_object* v_motive_1113_, lean_object* v_x_1114_, lean_object* v_h__1_1115_){
_start:
{
lean_object* v_res_1116_; 
v_res_1116_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go_match__4_splitter(v_ws_1112_, v_motive_1113_, v_x_1114_, v_h__1_1115_);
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
lean_object* v___y_1412_; lean_object* v___y_1417_; lean_object* v_fst_1418_; lean_object* v_snd_1419_; lean_object* v_packages_1438_; lean_object* v___x_1439_; lean_object* v___y_1441_; lean_object* v___y_1442_; lean_object* v___y_1443_; lean_object* v_val_1444_; lean_object* v___y_1460_; lean_object* v___y_1461_; lean_object* v___y_1462_; lean_object* v_a_1463_; lean_object* v___x_1465_; lean_object* v_baseName_1466_; lean_object* v_dir_1467_; lean_object* v_config_1468_; lean_object* v_relManifestFile_1469_; lean_object* v_depConfigs_1470_; lean_object* v___y_1472_; lean_object* v___y_1473_; lean_object* v___y_1474_; uint8_t v_fst_1475_; lean_object* v_snd_1476_; lean_object* v_packagesDir_x3f_1507_; lean_object* v___y_1508_; lean_object* v___y_1509_; uint8_t v___x_1530_; lean_object* v_rootName_1531_; lean_object* v_fst_1533_; lean_object* v_snd_1534_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v_val_1601_; lean_object* v___x_1615_; 
v_packages_1438_ = lean_ctor_get(v_ws_1406_, 4);
v___x_1439_ = lean_unsigned_to_nat(0u);
v___x_1465_ = lean_array_fget_borrowed(v_packages_1438_, v___x_1439_);
v_baseName_1466_ = lean_ctor_get(v___x_1465_, 1);
v_dir_1467_ = lean_ctor_get(v___x_1465_, 4);
v_config_1468_ = lean_ctor_get(v___x_1465_, 6);
v_relManifestFile_1469_ = lean_ctor_get(v___x_1465_, 9);
v_depConfigs_1470_ = lean_ctor_get(v___x_1465_, 12);
v___x_1530_ = 0;
lean_inc(v_baseName_1466_);
v_rootName_1531_ = l_Lean_Name_toString(v_baseName_1466_, v___x_1530_);
lean_inc_ref(v_relManifestFile_1469_);
lean_inc_ref(v_dir_1467_);
v___x_1598_ = l_Lake_joinRelative(v_dir_1467_, v_relManifestFile_1469_);
v___x_1599_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_1615_ = l_Lake_Manifest_load(v___x_1598_);
if (lean_obj_tag(v___x_1615_) == 0)
{
lean_object* v_a_1616_; lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1623_; 
v_a_1616_ = lean_ctor_get(v___x_1615_, 0);
v_isSharedCheck_1623_ = !lean_is_exclusive(v___x_1615_);
if (v_isSharedCheck_1623_ == 0)
{
v___x_1618_ = v___x_1615_;
v_isShared_1619_ = v_isSharedCheck_1623_;
goto v_resetjp_1617_;
}
else
{
lean_inc(v_a_1616_);
lean_dec(v___x_1615_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1623_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
lean_object* v___x_1621_; 
if (v_isShared_1619_ == 0)
{
lean_ctor_set_tag(v___x_1618_, 1);
v___x_1621_ = v___x_1618_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v_a_1616_);
v___x_1621_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
v_val_1601_ = v___x_1621_;
goto v___jp_1600_;
}
}
}
else
{
lean_object* v_a_1624_; lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1631_; 
v_a_1624_ = lean_ctor_get(v___x_1615_, 0);
v_isSharedCheck_1631_ = !lean_is_exclusive(v___x_1615_);
if (v_isSharedCheck_1631_ == 0)
{
v___x_1626_ = v___x_1615_;
v_isShared_1627_ = v_isSharedCheck_1631_;
goto v_resetjp_1625_;
}
else
{
lean_inc(v_a_1624_);
lean_dec(v___x_1615_);
v___x_1626_ = lean_box(0);
v_isShared_1627_ = v_isSharedCheck_1631_;
goto v_resetjp_1625_;
}
v_resetjp_1625_:
{
lean_object* v___x_1629_; 
if (v_isShared_1627_ == 0)
{
lean_ctor_set_tag(v___x_1626_, 0);
v___x_1629_ = v___x_1626_;
goto v_reusejp_1628_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v_a_1624_);
v___x_1629_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1628_;
}
v_reusejp_1628_:
{
v_val_1601_ = v___x_1629_;
goto v___jp_1600_;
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
lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; 
lean_dec_ref(v_fst_1418_);
v___x_1435_ = lean_box(0);
v___x_1436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1436_, 0, v___x_1435_);
lean_ctor_set(v___x_1436_, 1, v_snd_1419_);
v___x_1437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1437_, 0, v___x_1436_);
return v___x_1437_;
}
}
v___jp_1440_:
{
lean_object* v___x_1445_; uint8_t v___x_1446_; 
v___x_1445_ = lean_array_get_size(v___y_1442_);
v___x_1446_ = lean_nat_dec_lt(v___x_1439_, v___x_1445_);
if (v___x_1446_ == 0)
{
v___y_1417_ = v___y_1443_;
v_fst_1418_ = v_val_1444_;
v_snd_1419_ = v___y_1441_;
goto v___jp_1416_;
}
else
{
lean_object* v___x_1447_; size_t v___x_1448_; size_t v___x_1449_; lean_object* v___x_1450_; 
v___x_1447_ = lean_box(0);
v___x_1448_ = ((size_t)0ULL);
v___x_1449_ = lean_usize_of_nat(v___x_1445_);
v___x_1450_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_1442_, v___x_1448_, v___x_1449_, v___x_1447_, v___y_1443_);
if (lean_obj_tag(v___x_1450_) == 0)
{
lean_dec_ref_known(v___x_1450_, 1);
v___y_1417_ = v___y_1443_;
v_fst_1418_ = v_val_1444_;
v_snd_1419_ = v___y_1441_;
goto v___jp_1416_;
}
else
{
lean_object* v_a_1451_; lean_object* v___x_1453_; uint8_t v_isShared_1454_; uint8_t v_isSharedCheck_1458_; 
lean_dec_ref(v_val_1444_);
lean_dec(v___y_1441_);
v_a_1451_ = lean_ctor_get(v___x_1450_, 0);
v_isSharedCheck_1458_ = !lean_is_exclusive(v___x_1450_);
if (v_isSharedCheck_1458_ == 0)
{
v___x_1453_ = v___x_1450_;
v_isShared_1454_ = v_isSharedCheck_1458_;
goto v_resetjp_1452_;
}
else
{
lean_inc(v_a_1451_);
lean_dec(v___x_1450_);
v___x_1453_ = lean_box(0);
v_isShared_1454_ = v_isSharedCheck_1458_;
goto v_resetjp_1452_;
}
v_resetjp_1452_:
{
lean_object* v___x_1456_; 
if (v_isShared_1454_ == 0)
{
v___x_1456_ = v___x_1453_;
goto v_reusejp_1455_;
}
else
{
lean_object* v_reuseFailAlloc_1457_; 
v_reuseFailAlloc_1457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1457_, 0, v_a_1451_);
v___x_1456_ = v_reuseFailAlloc_1457_;
goto v_reusejp_1455_;
}
v_reusejp_1455_:
{
return v___x_1456_;
}
}
}
}
}
v___jp_1459_:
{
lean_object* v___x_1464_; 
v___x_1464_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1464_, 0, v_a_1463_);
v___y_1441_ = v___y_1460_;
v___y_1442_ = v___y_1461_;
v___y_1443_ = v___y_1462_;
v_val_1444_ = v___x_1464_;
goto v___jp_1440_;
}
v___jp_1471_:
{
lean_object* v_toWorkspaceConfig_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; uint8_t v___x_1481_; 
v_toWorkspaceConfig_1477_ = lean_ctor_get(v_config_1468_, 0);
v___x_1478_ = l_System_FilePath_normalize(v___y_1472_);
lean_inc_ref(v_toWorkspaceConfig_1477_);
v___x_1479_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1477_);
lean_inc_ref(v___x_1479_);
v___x_1480_ = l_System_FilePath_normalize(v___x_1479_);
v___x_1481_ = lean_string_dec_eq(v___x_1478_, v___x_1480_);
lean_dec_ref(v___x_1480_);
lean_dec_ref(v___x_1478_);
if (v___x_1481_ == 0)
{
if (v_fst_1475_ == 0)
{
lean_dec_ref(v___x_1479_);
lean_dec_ref(v___y_1473_);
v___y_1412_ = v_snd_1476_;
goto v___jp_1411_;
}
else
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; uint8_t v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; 
v___x_1482_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__1));
v___x_1483_ = lean_string_append(v___x_1482_, v___y_1473_);
v___x_1484_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__2));
v___x_1485_ = lean_string_append(v___x_1483_, v___x_1484_);
lean_inc_ref(v_dir_1467_);
v___x_1486_ = l_Lake_joinRelative(v_dir_1467_, v___x_1479_);
v___x_1487_ = lean_string_append(v___x_1485_, v___x_1486_);
v___x_1488_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_1489_ = lean_string_append(v___x_1487_, v___x_1488_);
v___x_1490_ = 1;
v___x_1491_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1491_, 0, v___x_1489_);
lean_ctor_set_uint8(v___x_1491_, sizeof(void*)*1, v___x_1490_);
lean_inc_ref(v___y_1474_);
v___x_1492_ = lean_apply_2(v___y_1474_, v___x_1491_, lean_box(0));
v___x_1493_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___x_1486_);
v___x_1494_ = l_Lake_createParentDirs(v___x_1486_);
if (lean_obj_tag(v___x_1494_) == 0)
{
lean_object* v___x_1495_; 
lean_dec_ref_known(v___x_1494_, 1);
v___x_1495_ = lean_io_rename(v___y_1473_, v___x_1486_);
lean_dec_ref(v___x_1486_);
lean_dec_ref(v___y_1473_);
if (lean_obj_tag(v___x_1495_) == 0)
{
lean_object* v_a_1496_; lean_object* v___x_1498_; uint8_t v_isShared_1499_; uint8_t v_isSharedCheck_1503_; 
v_a_1496_ = lean_ctor_get(v___x_1495_, 0);
v_isSharedCheck_1503_ = !lean_is_exclusive(v___x_1495_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1498_ = v___x_1495_;
v_isShared_1499_ = v_isSharedCheck_1503_;
goto v_resetjp_1497_;
}
else
{
lean_inc(v_a_1496_);
lean_dec(v___x_1495_);
v___x_1498_ = lean_box(0);
v_isShared_1499_ = v_isSharedCheck_1503_;
goto v_resetjp_1497_;
}
v_resetjp_1497_:
{
lean_object* v___x_1501_; 
if (v_isShared_1499_ == 0)
{
lean_ctor_set_tag(v___x_1498_, 1);
v___x_1501_ = v___x_1498_;
goto v_reusejp_1500_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v_a_1496_);
v___x_1501_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1500_;
}
v_reusejp_1500_:
{
v___y_1441_ = v_snd_1476_;
v___y_1442_ = v___x_1493_;
v___y_1443_ = v___y_1474_;
v_val_1444_ = v___x_1501_;
goto v___jp_1440_;
}
}
}
else
{
lean_object* v_a_1504_; 
v_a_1504_ = lean_ctor_get(v___x_1495_, 0);
lean_inc(v_a_1504_);
lean_dec_ref_known(v___x_1495_, 1);
v___y_1460_ = v_snd_1476_;
v___y_1461_ = v___x_1493_;
v___y_1462_ = v___y_1474_;
v_a_1463_ = v_a_1504_;
goto v___jp_1459_;
}
}
else
{
lean_object* v_a_1505_; 
lean_dec_ref(v___x_1486_);
lean_dec_ref(v___y_1473_);
v_a_1505_ = lean_ctor_get(v___x_1494_, 0);
lean_inc(v_a_1505_);
lean_dec_ref_known(v___x_1494_, 1);
v___y_1460_ = v_snd_1476_;
v___y_1461_ = v___x_1493_;
v___y_1462_ = v___y_1474_;
v_a_1463_ = v_a_1505_;
goto v___jp_1459_;
}
}
}
else
{
lean_dec_ref(v___x_1479_);
lean_dec_ref(v___y_1473_);
v___y_1412_ = v_snd_1476_;
goto v___jp_1411_;
}
}
v___jp_1506_:
{
if (lean_obj_tag(v_packagesDir_x3f_1507_) == 1)
{
lean_object* v_val_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; uint8_t v___x_1513_; uint8_t v___x_1514_; 
v_val_1510_ = lean_ctor_get(v_packagesDir_x3f_1507_, 0);
lean_inc_n(v_val_1510_, 2);
lean_dec_ref_known(v_packagesDir_x3f_1507_, 1);
lean_inc_ref(v_dir_1467_);
v___x_1511_ = l_Lake_joinRelative(v_dir_1467_, v_val_1510_);
v___x_1512_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_1513_ = l_System_FilePath_pathExists(v___x_1511_);
v___x_1514_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_1514_ == 0)
{
v___y_1472_ = v_val_1510_;
v___y_1473_ = v___x_1511_;
v___y_1474_ = v___y_1509_;
v_fst_1475_ = v___x_1513_;
v_snd_1476_ = v___y_1508_;
goto v___jp_1471_;
}
else
{
lean_object* v___x_1515_; size_t v___x_1516_; size_t v___x_1517_; lean_object* v___x_1518_; 
v___x_1515_ = lean_box(0);
v___x_1516_ = ((size_t)0ULL);
v___x_1517_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_1518_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_1512_, v___x_1516_, v___x_1517_, v___x_1515_, v___y_1509_);
if (lean_obj_tag(v___x_1518_) == 0)
{
lean_dec_ref_known(v___x_1518_, 1);
v___y_1472_ = v_val_1510_;
v___y_1473_ = v___x_1511_;
v___y_1474_ = v___y_1509_;
v_fst_1475_ = v___x_1513_;
v_snd_1476_ = v___y_1508_;
goto v___jp_1471_;
}
else
{
lean_object* v_a_1519_; lean_object* v___x_1521_; uint8_t v_isShared_1522_; uint8_t v_isSharedCheck_1526_; 
lean_dec_ref(v___x_1511_);
lean_dec(v_val_1510_);
lean_dec(v___y_1508_);
v_a_1519_ = lean_ctor_get(v___x_1518_, 0);
v_isSharedCheck_1526_ = !lean_is_exclusive(v___x_1518_);
if (v_isSharedCheck_1526_ == 0)
{
v___x_1521_ = v___x_1518_;
v_isShared_1522_ = v_isSharedCheck_1526_;
goto v_resetjp_1520_;
}
else
{
lean_inc(v_a_1519_);
lean_dec(v___x_1518_);
v___x_1521_ = lean_box(0);
v_isShared_1522_ = v_isSharedCheck_1526_;
goto v_resetjp_1520_;
}
v_resetjp_1520_:
{
lean_object* v___x_1524_; 
if (v_isShared_1522_ == 0)
{
v___x_1524_ = v___x_1521_;
goto v_reusejp_1523_;
}
else
{
lean_object* v_reuseFailAlloc_1525_; 
v_reuseFailAlloc_1525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1525_, 0, v_a_1519_);
v___x_1524_ = v_reuseFailAlloc_1525_;
goto v_reusejp_1523_;
}
v_reusejp_1523_:
{
return v___x_1524_;
}
}
}
}
}
else
{
lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; 
lean_dec(v_packagesDir_x3f_1507_);
v___x_1527_ = lean_box(0);
v___x_1528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1527_);
lean_ctor_set(v___x_1528_, 1, v___y_1508_);
v___x_1529_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1529_, 0, v___x_1528_);
return v___x_1529_;
}
}
v___jp_1532_:
{
if (lean_obj_tag(v_fst_1533_) == 0)
{
lean_object* v_a_1535_; lean_object* v___x_1537_; uint8_t v_isShared_1538_; uint8_t v_isSharedCheck_1582_; 
v_a_1535_ = lean_ctor_get(v_fst_1533_, 0);
v_isSharedCheck_1582_ = !lean_is_exclusive(v_fst_1533_);
if (v_isSharedCheck_1582_ == 0)
{
v___x_1537_ = v_fst_1533_;
v_isShared_1538_ = v_isSharedCheck_1582_;
goto v_resetjp_1536_;
}
else
{
lean_inc(v_a_1535_);
lean_dec(v_fst_1533_);
v___x_1537_ = lean_box(0);
v_isShared_1538_ = v_isSharedCheck_1582_;
goto v_resetjp_1536_;
}
v_resetjp_1536_:
{
if (lean_obj_tag(v_a_1535_) == 11)
{
lean_object* v___x_1539_; lean_object* v___x_1540_; 
lean_dec_ref_known(v_a_1535_, 2);
lean_del_object(v___x_1537_);
v___x_1539_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_1540_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_1407_, v_depConfigs_1470_, v___x_1439_, v___x_1539_, v_snd_1534_, v_a_1409_);
if (lean_obj_tag(v___x_1540_) == 0)
{
lean_object* v_a_1541_; lean_object* v___x_1543_; uint8_t v_isShared_1544_; uint8_t v_isSharedCheck_1562_; 
v_a_1541_ = lean_ctor_get(v___x_1540_, 0);
v_isSharedCheck_1562_ = !lean_is_exclusive(v___x_1540_);
if (v_isSharedCheck_1562_ == 0)
{
v___x_1543_ = v___x_1540_;
v_isShared_1544_ = v_isSharedCheck_1562_;
goto v_resetjp_1542_;
}
else
{
lean_inc(v_a_1541_);
lean_dec(v___x_1540_);
v___x_1543_ = lean_box(0);
v_isShared_1544_ = v_isSharedCheck_1562_;
goto v_resetjp_1542_;
}
v_resetjp_1542_:
{
lean_object* v_snd_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1560_; 
v_snd_1545_ = lean_ctor_get(v_a_1541_, 1);
v_isSharedCheck_1560_ = !lean_is_exclusive(v_a_1541_);
if (v_isSharedCheck_1560_ == 0)
{
lean_object* v_unused_1561_; 
v_unused_1561_ = lean_ctor_get(v_a_1541_, 0);
lean_dec(v_unused_1561_);
v___x_1547_ = v_a_1541_;
v_isShared_1548_ = v_isSharedCheck_1560_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_snd_1545_);
lean_dec(v_a_1541_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1560_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; uint8_t v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1555_; 
v___x_1549_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__8));
v___x_1550_ = lean_string_append(v_rootName_1531_, v___x_1549_);
v___x_1551_ = 1;
v___x_1552_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1552_, 0, v___x_1550_);
lean_ctor_set_uint8(v___x_1552_, sizeof(void*)*1, v___x_1551_);
lean_inc_ref(v_a_1409_);
v___x_1553_ = lean_apply_2(v_a_1409_, v___x_1552_, lean_box(0));
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 0, v___x_1553_);
v___x_1555_ = v___x_1547_;
goto v_reusejp_1554_;
}
else
{
lean_object* v_reuseFailAlloc_1559_; 
v_reuseFailAlloc_1559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1559_, 0, v___x_1553_);
lean_ctor_set(v_reuseFailAlloc_1559_, 1, v_snd_1545_);
v___x_1555_ = v_reuseFailAlloc_1559_;
goto v_reusejp_1554_;
}
v_reusejp_1554_:
{
lean_object* v___x_1557_; 
if (v_isShared_1544_ == 0)
{
lean_ctor_set(v___x_1543_, 0, v___x_1555_);
v___x_1557_ = v___x_1543_;
goto v_reusejp_1556_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v___x_1555_);
v___x_1557_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1556_;
}
v_reusejp_1556_:
{
return v___x_1557_;
}
}
}
}
}
else
{
lean_dec_ref(v_rootName_1531_);
return v___x_1540_;
}
}
else
{
if (lean_obj_tag(v_toUpdate_1407_) == 0)
{
lean_object* v___x_1563_; uint8_t v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1569_; 
lean_dec_ref_known(v_toUpdate_1407_, 5);
lean_dec(v_snd_1534_);
lean_dec_ref(v_rootName_1531_);
v___x_1563_ = lean_io_error_to_string(v_a_1535_);
v___x_1564_ = 3;
v___x_1565_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1565_, 0, v___x_1563_);
lean_ctor_set_uint8(v___x_1565_, sizeof(void*)*1, v___x_1564_);
lean_inc_ref(v_a_1409_);
v___x_1566_ = lean_apply_2(v_a_1409_, v___x_1565_, lean_box(0));
v___x_1567_ = lean_box(0);
if (v_isShared_1538_ == 0)
{
lean_ctor_set_tag(v___x_1537_, 1);
lean_ctor_set(v___x_1537_, 0, v___x_1567_);
v___x_1569_ = v___x_1537_;
goto v_reusejp_1568_;
}
else
{
lean_object* v_reuseFailAlloc_1570_; 
v_reuseFailAlloc_1570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1570_, 0, v___x_1567_);
v___x_1569_ = v_reuseFailAlloc_1570_;
goto v_reusejp_1568_;
}
v_reusejp_1568_:
{
return v___x_1569_;
}
}
else
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; uint8_t v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1580_; 
v___x_1571_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__9));
v___x_1572_ = lean_string_append(v_rootName_1531_, v___x_1571_);
v___x_1573_ = lean_io_error_to_string(v_a_1535_);
v___x_1574_ = lean_string_append(v___x_1572_, v___x_1573_);
lean_dec_ref(v___x_1573_);
v___x_1575_ = 2;
v___x_1576_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1576_, 0, v___x_1574_);
lean_ctor_set_uint8(v___x_1576_, sizeof(void*)*1, v___x_1575_);
lean_inc_ref(v_a_1409_);
v___x_1577_ = lean_apply_2(v_a_1409_, v___x_1576_, lean_box(0));
v___x_1578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1578_, 0, v___x_1577_);
lean_ctor_set(v___x_1578_, 1, v_snd_1534_);
if (v_isShared_1538_ == 0)
{
lean_ctor_set(v___x_1537_, 0, v___x_1578_);
v___x_1580_ = v___x_1537_;
goto v_reusejp_1579_;
}
else
{
lean_object* v_reuseFailAlloc_1581_; 
v_reuseFailAlloc_1581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1581_, 0, v___x_1578_);
v___x_1580_ = v_reuseFailAlloc_1581_;
goto v_reusejp_1579_;
}
v_reusejp_1579_:
{
return v___x_1580_;
}
}
}
}
}
else
{
lean_object* v_a_1583_; lean_object* v_packagesDir_x3f_1584_; lean_object* v_packages_1585_; lean_object* v___x_1586_; 
lean_dec_ref(v_rootName_1531_);
v_a_1583_ = lean_ctor_get(v_fst_1533_, 0);
lean_inc(v_a_1583_);
lean_dec_ref_known(v_fst_1533_, 1);
v_packagesDir_x3f_1584_ = lean_ctor_get(v_a_1583_, 2);
lean_inc(v_packagesDir_x3f_1584_);
v_packages_1585_ = lean_ctor_get(v_a_1583_, 3);
lean_inc_ref(v_packages_1585_);
lean_dec(v_a_1583_);
lean_inc(v_toUpdate_1407_);
v___x_1586_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_1407_, v_depConfigs_1470_, v___x_1439_, v_packages_1585_, v_snd_1534_, v_a_1409_);
if (lean_obj_tag(v___x_1586_) == 0)
{
lean_object* v_a_1587_; 
v_a_1587_ = lean_ctor_get(v___x_1586_, 0);
lean_inc(v_a_1587_);
lean_dec_ref_known(v___x_1586_, 1);
if (lean_obj_tag(v_toUpdate_1407_) == 0)
{
lean_object* v_snd_1588_; lean_object* v___x_1589_; uint8_t v___x_1590_; 
v_snd_1588_ = lean_ctor_get(v_a_1587_, 1);
lean_inc(v_snd_1588_);
lean_dec(v_a_1587_);
v___x_1589_ = lean_array_get_size(v_packages_1585_);
v___x_1590_ = lean_nat_dec_lt(v___x_1439_, v___x_1589_);
if (v___x_1590_ == 0)
{
lean_dec_ref_known(v_toUpdate_1407_, 5);
lean_dec_ref(v_packages_1585_);
v_packagesDir_x3f_1507_ = v_packagesDir_x3f_1584_;
v___y_1508_ = v_snd_1588_;
v___y_1509_ = v_a_1409_;
goto v___jp_1506_;
}
else
{
lean_object* v___x_1591_; size_t v___x_1592_; size_t v___x_1593_; lean_object* v___x_1594_; 
v___x_1591_ = lean_box(0);
v___x_1592_ = ((size_t)0ULL);
v___x_1593_ = lean_usize_of_nat(v___x_1589_);
v___x_1594_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_1407_, v_packages_1585_, v___x_1592_, v___x_1593_, v___x_1591_, v_snd_1588_);
lean_dec_ref(v_packages_1585_);
lean_dec_ref_known(v_toUpdate_1407_, 5);
if (lean_obj_tag(v___x_1594_) == 0)
{
lean_object* v_a_1595_; lean_object* v_snd_1596_; 
v_a_1595_ = lean_ctor_get(v___x_1594_, 0);
lean_inc(v_a_1595_);
lean_dec_ref_known(v___x_1594_, 1);
v_snd_1596_ = lean_ctor_get(v_a_1595_, 1);
lean_inc(v_snd_1596_);
lean_dec(v_a_1595_);
v_packagesDir_x3f_1507_ = v_packagesDir_x3f_1584_;
v___y_1508_ = v_snd_1596_;
v___y_1509_ = v_a_1409_;
goto v___jp_1506_;
}
else
{
lean_dec(v_packagesDir_x3f_1584_);
return v___x_1594_;
}
}
}
else
{
lean_object* v_snd_1597_; 
lean_dec_ref(v_packages_1585_);
v_snd_1597_ = lean_ctor_get(v_a_1587_, 1);
lean_inc(v_snd_1597_);
lean_dec(v_a_1587_);
v_packagesDir_x3f_1507_ = v_packagesDir_x3f_1584_;
v___y_1508_ = v_snd_1597_;
v___y_1509_ = v_a_1409_;
goto v___jp_1506_;
}
}
else
{
lean_dec_ref(v_packages_1585_);
lean_dec(v_packagesDir_x3f_1584_);
lean_dec(v_toUpdate_1407_);
return v___x_1586_;
}
}
}
v___jp_1600_:
{
uint8_t v___x_1602_; 
v___x_1602_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_1602_ == 0)
{
v_fst_1533_ = v_val_1601_;
v_snd_1534_ = v_a_1408_;
goto v___jp_1532_;
}
else
{
lean_object* v___x_1603_; size_t v___x_1604_; size_t v___x_1605_; lean_object* v___x_1606_; 
v___x_1603_ = lean_box(0);
v___x_1604_ = ((size_t)0ULL);
v___x_1605_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_1606_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_1599_, v___x_1604_, v___x_1605_, v___x_1603_, v_a_1409_);
if (lean_obj_tag(v___x_1606_) == 0)
{
lean_dec_ref_known(v___x_1606_, 1);
v_fst_1533_ = v_val_1601_;
v_snd_1534_ = v_a_1408_;
goto v___jp_1532_;
}
else
{
lean_object* v_a_1607_; lean_object* v___x_1609_; uint8_t v_isShared_1610_; uint8_t v_isSharedCheck_1614_; 
lean_dec_ref(v_val_1601_);
lean_dec_ref(v_rootName_1531_);
lean_dec(v_a_1408_);
lean_dec(v_toUpdate_1407_);
v_a_1607_ = lean_ctor_get(v___x_1606_, 0);
v_isSharedCheck_1614_ = !lean_is_exclusive(v___x_1606_);
if (v_isSharedCheck_1614_ == 0)
{
v___x_1609_ = v___x_1606_;
v_isShared_1610_ = v_isSharedCheck_1614_;
goto v_resetjp_1608_;
}
else
{
lean_inc(v_a_1607_);
lean_dec(v___x_1606_);
v___x_1609_ = lean_box(0);
v_isShared_1610_ = v_isSharedCheck_1614_;
goto v_resetjp_1608_;
}
v_resetjp_1608_:
{
lean_object* v___x_1612_; 
if (v_isShared_1610_ == 0)
{
v___x_1612_ = v___x_1609_;
goto v_reusejp_1611_;
}
else
{
lean_object* v_reuseFailAlloc_1613_; 
v_reuseFailAlloc_1613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1613_, 0, v_a_1607_);
v___x_1612_ = v_reuseFailAlloc_1613_;
goto v_reusejp_1611_;
}
v_reusejp_1611_:
{
return v___x_1612_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___boxed(lean_object* v_ws_1632_, lean_object* v_toUpdate_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_, lean_object* v_a_1636_){
_start:
{
lean_object* v_res_1637_; 
v_res_1637_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest(v_ws_1632_, v_toUpdate_1633_, v_a_1634_, v_a_1635_);
lean_dec_ref(v_a_1635_);
lean_dec_ref(v_ws_1632_);
return v_res_1637_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0(lean_object* v_as_1638_, size_t v_sz_1639_, size_t v_i_1640_, lean_object* v_b_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_){
_start:
{
lean_object* v___x_1645_; 
v___x_1645_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___redArg(v_as_1638_, v_sz_1639_, v_i_1640_, v_b_1641_, v___y_1642_);
return v___x_1645_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0___boxed(lean_object* v_as_1646_, lean_object* v_sz_1647_, lean_object* v_i_1648_, lean_object* v_b_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_){
_start:
{
size_t v_sz_boxed_1653_; size_t v_i_boxed_1654_; lean_object* v_res_1655_; 
v_sz_boxed_1653_ = lean_unbox_usize(v_sz_1647_);
lean_dec(v_sz_1647_);
v_i_boxed_1654_ = lean_unbox_usize(v_i_1648_);
lean_dec(v_i_1648_);
v_res_1655_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__0(v_as_1646_, v_sz_boxed_1653_, v_i_boxed_1654_, v_b_1649_, v___y_1650_, v___y_1651_);
lean_dec_ref(v___y_1651_);
lean_dec_ref(v_as_1646_);
return v_res_1655_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4(lean_object* v_toUpdate_1656_, lean_object* v_as_1657_, size_t v_i_1658_, size_t v_stop_1659_, lean_object* v_b_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_){
_start:
{
lean_object* v___x_1664_; 
v___x_1664_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_1656_, v_as_1657_, v_i_1658_, v_stop_1659_, v_b_1660_, v___y_1661_);
return v___x_1664_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___boxed(lean_object* v_toUpdate_1665_, lean_object* v_as_1666_, lean_object* v_i_1667_, lean_object* v_stop_1668_, lean_object* v_b_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_){
_start:
{
size_t v_i_boxed_1673_; size_t v_stop_boxed_1674_; lean_object* v_res_1675_; 
v_i_boxed_1673_ = lean_unbox_usize(v_i_1667_);
lean_dec(v_i_1667_);
v_stop_boxed_1674_ = lean_unbox_usize(v_stop_1668_);
lean_dec(v_stop_1668_);
v_res_1675_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4(v_toUpdate_1665_, v_as_1666_, v_i_boxed_1673_, v_stop_boxed_1674_, v_b_1669_, v___y_1670_, v___y_1671_);
lean_dec_ref(v___y_1671_);
lean_dec_ref(v_as_1666_);
lean_dec(v_toUpdate_1665_);
return v_res_1675_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(lean_object* v_dep_1676_, lean_object* v_as_1677_, size_t v_i_1678_, size_t v_stop_1679_, lean_object* v_b_1680_, lean_object* v___y_1681_){
_start:
{
lean_object* v_fst_1684_; lean_object* v_snd_1685_; lean_object* v___y_1690_; lean_object* v_name_1691_; uint8_t v___x_1694_; 
v___x_1694_ = lean_usize_dec_eq(v_i_1678_, v_stop_1679_);
if (v___x_1694_ == 0)
{
lean_object* v___x_1695_; lean_object* v_name_1696_; lean_object* v_scope_1697_; lean_object* v_configFile_1698_; lean_object* v_manifestFile_x3f_1699_; lean_object* v_src_1700_; lean_object* v___x_1702_; uint8_t v_isShared_1703_; uint8_t v_isSharedCheck_1727_; 
v___x_1695_ = lean_array_uget(v_as_1677_, v_i_1678_);
v_name_1696_ = lean_ctor_get(v___x_1695_, 0);
v_scope_1697_ = lean_ctor_get(v___x_1695_, 1);
v_configFile_1698_ = lean_ctor_get(v___x_1695_, 2);
v_manifestFile_x3f_1699_ = lean_ctor_get(v___x_1695_, 3);
v_src_1700_ = lean_ctor_get(v___x_1695_, 4);
v_isSharedCheck_1727_ = !lean_is_exclusive(v___x_1695_);
if (v_isSharedCheck_1727_ == 0)
{
v___x_1702_ = v___x_1695_;
v_isShared_1703_ = v_isSharedCheck_1727_;
goto v_resetjp_1701_;
}
else
{
lean_inc(v_src_1700_);
lean_inc(v_manifestFile_x3f_1699_);
lean_inc(v_configFile_1698_);
lean_inc(v_scope_1697_);
lean_inc(v_name_1696_);
lean_dec(v___x_1695_);
v___x_1702_ = lean_box(0);
v_isShared_1703_ = v_isSharedCheck_1727_;
goto v_resetjp_1701_;
}
v_resetjp_1701_:
{
uint8_t v___x_1704_; 
v___x_1704_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_name_1696_, v___y_1681_);
if (v___x_1704_ == 0)
{
uint8_t v___x_1705_; 
v___x_1705_ = 1;
if (lean_obj_tag(v_src_1700_) == 0)
{
uint8_t v_copy_1706_; 
v_copy_1706_ = lean_ctor_get_uint8(v_src_1700_, sizeof(void*)*1);
if (v_copy_1706_ == 0)
{
lean_object* v_dir_1707_; lean_object* v___x_1709_; uint8_t v_isShared_1710_; uint8_t v_isSharedCheck_1719_; 
v_dir_1707_ = lean_ctor_get(v_src_1700_, 0);
v_isSharedCheck_1719_ = !lean_is_exclusive(v_src_1700_);
if (v_isSharedCheck_1719_ == 0)
{
v___x_1709_ = v_src_1700_;
v_isShared_1710_ = v_isSharedCheck_1719_;
goto v_resetjp_1708_;
}
else
{
lean_inc(v_dir_1707_);
lean_dec(v_src_1700_);
v___x_1709_ = lean_box(0);
v_isShared_1710_ = v_isSharedCheck_1719_;
goto v_resetjp_1708_;
}
v_resetjp_1708_:
{
lean_object* v_relPkgDir_1711_; lean_object* v___x_1712_; lean_object* v___x_1714_; 
v_relPkgDir_1711_ = lean_ctor_get(v_dep_1676_, 1);
lean_inc_ref(v_relPkgDir_1711_);
v___x_1712_ = l_Lake_joinRelative(v_relPkgDir_1711_, v_dir_1707_);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 0, v___x_1712_);
v___x_1714_ = v___x_1709_;
goto v_reusejp_1713_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v___x_1712_);
lean_ctor_set_uint8(v_reuseFailAlloc_1718_, sizeof(void*)*1, v_copy_1706_);
v___x_1714_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1713_;
}
v_reusejp_1713_:
{
lean_object* v___x_1716_; 
lean_inc(v_name_1696_);
if (v_isShared_1703_ == 0)
{
lean_ctor_set(v___x_1702_, 4, v___x_1714_);
v___x_1716_ = v___x_1702_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v_name_1696_);
lean_ctor_set(v_reuseFailAlloc_1717_, 1, v_scope_1697_);
lean_ctor_set(v_reuseFailAlloc_1717_, 2, v_configFile_1698_);
lean_ctor_set(v_reuseFailAlloc_1717_, 3, v_manifestFile_x3f_1699_);
lean_ctor_set(v_reuseFailAlloc_1717_, 4, v___x_1714_);
v___x_1716_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
lean_ctor_set_uint8(v___x_1716_, sizeof(void*)*5, v___x_1705_);
v___y_1690_ = v___x_1716_;
v_name_1691_ = v_name_1696_;
goto v___jp_1689_;
}
}
}
}
else
{
lean_object* v___x_1721_; 
lean_inc(v_name_1696_);
if (v_isShared_1703_ == 0)
{
v___x_1721_ = v___x_1702_;
goto v_reusejp_1720_;
}
else
{
lean_object* v_reuseFailAlloc_1722_; 
v_reuseFailAlloc_1722_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1722_, 0, v_name_1696_);
lean_ctor_set(v_reuseFailAlloc_1722_, 1, v_scope_1697_);
lean_ctor_set(v_reuseFailAlloc_1722_, 2, v_configFile_1698_);
lean_ctor_set(v_reuseFailAlloc_1722_, 3, v_manifestFile_x3f_1699_);
lean_ctor_set(v_reuseFailAlloc_1722_, 4, v_src_1700_);
v___x_1721_ = v_reuseFailAlloc_1722_;
goto v_reusejp_1720_;
}
v_reusejp_1720_:
{
lean_ctor_set_uint8(v___x_1721_, sizeof(void*)*5, v___x_1705_);
v___y_1690_ = v___x_1721_;
v_name_1691_ = v_name_1696_;
goto v___jp_1689_;
}
}
}
else
{
lean_object* v___x_1724_; 
lean_inc(v_name_1696_);
if (v_isShared_1703_ == 0)
{
v___x_1724_ = v___x_1702_;
goto v_reusejp_1723_;
}
else
{
lean_object* v_reuseFailAlloc_1725_; 
v_reuseFailAlloc_1725_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1725_, 0, v_name_1696_);
lean_ctor_set(v_reuseFailAlloc_1725_, 1, v_scope_1697_);
lean_ctor_set(v_reuseFailAlloc_1725_, 2, v_configFile_1698_);
lean_ctor_set(v_reuseFailAlloc_1725_, 3, v_manifestFile_x3f_1699_);
lean_ctor_set(v_reuseFailAlloc_1725_, 4, v_src_1700_);
v___x_1724_ = v_reuseFailAlloc_1725_;
goto v_reusejp_1723_;
}
v_reusejp_1723_:
{
lean_ctor_set_uint8(v___x_1724_, sizeof(void*)*5, v___x_1705_);
v___y_1690_ = v___x_1724_;
v_name_1691_ = v_name_1696_;
goto v___jp_1689_;
}
}
}
else
{
lean_object* v___x_1726_; 
lean_del_object(v___x_1702_);
lean_dec_ref(v_src_1700_);
lean_dec(v_manifestFile_x3f_1699_);
lean_dec_ref(v_configFile_1698_);
lean_dec_ref(v_scope_1697_);
lean_dec(v_name_1696_);
v___x_1726_ = lean_box(0);
v_fst_1684_ = v___x_1726_;
v_snd_1685_ = v___y_1681_;
goto v___jp_1683_;
}
}
}
else
{
lean_object* v___x_1728_; lean_object* v___x_1729_; 
lean_dec_ref(v_dep_1676_);
v___x_1728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1728_, 0, v_b_1680_);
lean_ctor_set(v___x_1728_, 1, v___y_1681_);
v___x_1729_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1728_);
return v___x_1729_;
}
v___jp_1683_:
{
size_t v___x_1686_; size_t v___x_1687_; 
v___x_1686_ = ((size_t)1ULL);
v___x_1687_ = lean_usize_add(v_i_1678_, v___x_1686_);
v_i_1678_ = v___x_1687_;
v_b_1680_ = v_fst_1684_;
v___y_1681_ = v_snd_1685_;
goto _start;
}
v___jp_1689_:
{
lean_object* v___x_1692_; lean_object* v___x_1693_; 
v___x_1692_ = lean_box(0);
v___x_1693_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1691_, v___y_1690_, v___y_1681_);
v_fst_1684_ = v___x_1692_;
v_snd_1685_ = v___x_1693_;
goto v___jp_1683_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg___boxed(lean_object* v_dep_1730_, lean_object* v_as_1731_, lean_object* v_i_1732_, lean_object* v_stop_1733_, lean_object* v_b_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_){
_start:
{
size_t v_i_boxed_1737_; size_t v_stop_boxed_1738_; lean_object* v_res_1739_; 
v_i_boxed_1737_ = lean_unbox_usize(v_i_1732_);
lean_dec(v_i_1732_);
v_stop_boxed_1738_ = lean_unbox_usize(v_stop_1733_);
lean_dec(v_stop_1733_);
v_res_1739_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1730_, v_as_1731_, v_i_boxed_1737_, v_stop_boxed_1738_, v_b_1734_, v___y_1735_);
lean_dec_ref(v_as_1731_);
return v_res_1739_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(lean_object* v_dep_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_){
_start:
{
lean_object* v_manifestEntry_1746_; lean_object* v_pkgDir_1747_; lean_object* v_name_1748_; lean_object* v_manifestFile_x3f_1749_; lean_object* v___y_1751_; lean_object* v_fst_1752_; lean_object* v_snd_1753_; lean_object* v___y_1802_; lean_object* v___y_1803_; lean_object* v___y_1804_; lean_object* v_val_1805_; lean_object* v___y_1821_; 
v_manifestEntry_1746_ = lean_ctor_get(v_dep_1742_, 4);
v_pkgDir_1747_ = lean_ctor_get(v_dep_1742_, 0);
v_name_1748_ = lean_ctor_get(v_manifestEntry_1746_, 0);
v_manifestFile_x3f_1749_ = lean_ctor_get(v_manifestEntry_1746_, 3);
if (lean_obj_tag(v_manifestFile_x3f_1749_) == 0)
{
lean_object* v___x_1841_; lean_object* v___x_1842_; 
v___x_1841_ = l_Lake_defaultManifestFile;
lean_inc_ref(v_pkgDir_1747_);
v___x_1842_ = l_Lake_joinRelative(v_pkgDir_1747_, v___x_1841_);
v___y_1821_ = v___x_1842_;
goto v___jp_1820_;
}
else
{
lean_object* v_val_1843_; lean_object* v___x_1844_; 
v_val_1843_ = lean_ctor_get(v_manifestFile_x3f_1749_, 0);
lean_inc(v_val_1843_);
lean_inc_ref(v_pkgDir_1747_);
v___x_1844_ = l_Lake_joinRelative(v_pkgDir_1747_, v_val_1843_);
v___y_1821_ = v___x_1844_;
goto v___jp_1820_;
}
v___jp_1750_:
{
if (lean_obj_tag(v_fst_1752_) == 0)
{
lean_object* v_a_1754_; lean_object* v___x_1756_; uint8_t v_isShared_1757_; uint8_t v_isSharedCheck_1783_; 
lean_inc(v_name_1748_);
lean_dec_ref(v_dep_1742_);
v_a_1754_ = lean_ctor_get(v_fst_1752_, 0);
v_isSharedCheck_1783_ = !lean_is_exclusive(v_fst_1752_);
if (v_isSharedCheck_1783_ == 0)
{
v___x_1756_ = v_fst_1752_;
v_isShared_1757_ = v_isSharedCheck_1783_;
goto v_resetjp_1755_;
}
else
{
lean_inc(v_a_1754_);
lean_dec(v_fst_1752_);
v___x_1756_ = lean_box(0);
v_isShared_1757_ = v_isSharedCheck_1783_;
goto v_resetjp_1755_;
}
v_resetjp_1755_:
{
if (lean_obj_tag(v_a_1754_) == 11)
{
uint8_t v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; uint8_t v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1768_; 
lean_dec_ref_known(v_a_1754_, 2);
v___x_1758_ = 0;
v___x_1759_ = l_Lean_Name_toString(v_name_1748_, v___x_1758_);
v___x_1760_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0));
v___x_1761_ = lean_string_append(v___x_1759_, v___x_1760_);
v___x_1762_ = lean_string_append(v___x_1761_, v___y_1751_);
lean_dec_ref(v___y_1751_);
v___x_1763_ = 2;
v___x_1764_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1764_, 0, v___x_1762_);
lean_ctor_set_uint8(v___x_1764_, sizeof(void*)*1, v___x_1763_);
lean_inc_ref(v_a_1744_);
v___x_1765_ = lean_apply_2(v_a_1744_, v___x_1764_, lean_box(0));
v___x_1766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1766_, 0, v___x_1765_);
lean_ctor_set(v___x_1766_, 1, v_snd_1753_);
if (v_isShared_1757_ == 0)
{
lean_ctor_set(v___x_1756_, 0, v___x_1766_);
v___x_1768_ = v___x_1756_;
goto v_reusejp_1767_;
}
else
{
lean_object* v_reuseFailAlloc_1769_; 
v_reuseFailAlloc_1769_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1769_, 0, v___x_1766_);
v___x_1768_ = v_reuseFailAlloc_1769_;
goto v_reusejp_1767_;
}
v_reusejp_1767_:
{
return v___x_1768_;
}
}
else
{
uint8_t v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; uint8_t v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1781_; 
lean_dec_ref(v___y_1751_);
v___x_1770_ = 0;
v___x_1771_ = l_Lean_Name_toString(v_name_1748_, v___x_1770_);
v___x_1772_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1));
v___x_1773_ = lean_string_append(v___x_1771_, v___x_1772_);
v___x_1774_ = lean_io_error_to_string(v_a_1754_);
v___x_1775_ = lean_string_append(v___x_1773_, v___x_1774_);
lean_dec_ref(v___x_1774_);
v___x_1776_ = 2;
v___x_1777_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1777_, 0, v___x_1775_);
lean_ctor_set_uint8(v___x_1777_, sizeof(void*)*1, v___x_1776_);
lean_inc_ref(v_a_1744_);
v___x_1778_ = lean_apply_2(v_a_1744_, v___x_1777_, lean_box(0));
v___x_1779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1779_, 0, v___x_1778_);
lean_ctor_set(v___x_1779_, 1, v_snd_1753_);
if (v_isShared_1757_ == 0)
{
lean_ctor_set(v___x_1756_, 0, v___x_1779_);
v___x_1781_ = v___x_1756_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1782_; 
v_reuseFailAlloc_1782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1782_, 0, v___x_1779_);
v___x_1781_ = v_reuseFailAlloc_1782_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
return v___x_1781_;
}
}
}
}
else
{
lean_object* v_a_1784_; lean_object* v___x_1786_; uint8_t v_isShared_1787_; uint8_t v_isSharedCheck_1800_; 
lean_dec_ref(v___y_1751_);
v_a_1784_ = lean_ctor_get(v_fst_1752_, 0);
v_isSharedCheck_1800_ = !lean_is_exclusive(v_fst_1752_);
if (v_isSharedCheck_1800_ == 0)
{
v___x_1786_ = v_fst_1752_;
v_isShared_1787_ = v_isSharedCheck_1800_;
goto v_resetjp_1785_;
}
else
{
lean_inc(v_a_1784_);
lean_dec(v_fst_1752_);
v___x_1786_ = lean_box(0);
v_isShared_1787_ = v_isSharedCheck_1800_;
goto v_resetjp_1785_;
}
v_resetjp_1785_:
{
lean_object* v_packages_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; uint8_t v___x_1792_; 
v_packages_1788_ = lean_ctor_get(v_a_1784_, 3);
lean_inc_ref(v_packages_1788_);
lean_dec(v_a_1784_);
v___x_1789_ = lean_unsigned_to_nat(0u);
v___x_1790_ = lean_array_get_size(v_packages_1788_);
v___x_1791_ = lean_box(0);
v___x_1792_ = lean_nat_dec_lt(v___x_1789_, v___x_1790_);
if (v___x_1792_ == 0)
{
lean_object* v___x_1793_; lean_object* v___x_1795_; 
lean_dec_ref(v_packages_1788_);
lean_dec_ref(v_dep_1742_);
v___x_1793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1793_, 0, v___x_1791_);
lean_ctor_set(v___x_1793_, 1, v_snd_1753_);
if (v_isShared_1787_ == 0)
{
lean_ctor_set_tag(v___x_1786_, 0);
lean_ctor_set(v___x_1786_, 0, v___x_1793_);
v___x_1795_ = v___x_1786_;
goto v_reusejp_1794_;
}
else
{
lean_object* v_reuseFailAlloc_1796_; 
v_reuseFailAlloc_1796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1796_, 0, v___x_1793_);
v___x_1795_ = v_reuseFailAlloc_1796_;
goto v_reusejp_1794_;
}
v_reusejp_1794_:
{
return v___x_1795_;
}
}
else
{
size_t v___x_1797_; size_t v___x_1798_; lean_object* v___x_1799_; 
lean_del_object(v___x_1786_);
v___x_1797_ = ((size_t)0ULL);
v___x_1798_ = lean_usize_of_nat(v___x_1790_);
v___x_1799_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1742_, v_packages_1788_, v___x_1797_, v___x_1798_, v___x_1791_, v_snd_1753_);
lean_dec_ref(v_packages_1788_);
return v___x_1799_;
}
}
}
}
v___jp_1801_:
{
lean_object* v___x_1806_; uint8_t v___x_1807_; 
v___x_1806_ = lean_array_get_size(v___y_1804_);
v___x_1807_ = lean_nat_dec_lt(v___y_1803_, v___x_1806_);
if (v___x_1807_ == 0)
{
v___y_1751_ = v___y_1802_;
v_fst_1752_ = v_val_1805_;
v_snd_1753_ = v_a_1743_;
goto v___jp_1750_;
}
else
{
lean_object* v___x_1808_; size_t v___x_1809_; size_t v___x_1810_; lean_object* v___x_1811_; 
v___x_1808_ = lean_box(0);
v___x_1809_ = ((size_t)0ULL);
v___x_1810_ = lean_usize_of_nat(v___x_1806_);
v___x_1811_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_1804_, v___x_1809_, v___x_1810_, v___x_1808_, v_a_1744_);
if (lean_obj_tag(v___x_1811_) == 0)
{
lean_dec_ref_known(v___x_1811_, 1);
v___y_1751_ = v___y_1802_;
v_fst_1752_ = v_val_1805_;
v_snd_1753_ = v_a_1743_;
goto v___jp_1750_;
}
else
{
lean_object* v_a_1812_; lean_object* v___x_1814_; uint8_t v_isShared_1815_; uint8_t v_isSharedCheck_1819_; 
lean_dec_ref(v_val_1805_);
lean_dec_ref(v___y_1802_);
lean_dec(v_a_1743_);
lean_dec_ref(v_dep_1742_);
v_a_1812_ = lean_ctor_get(v___x_1811_, 0);
v_isSharedCheck_1819_ = !lean_is_exclusive(v___x_1811_);
if (v_isSharedCheck_1819_ == 0)
{
v___x_1814_ = v___x_1811_;
v_isShared_1815_ = v_isSharedCheck_1819_;
goto v_resetjp_1813_;
}
else
{
lean_inc(v_a_1812_);
lean_dec(v___x_1811_);
v___x_1814_ = lean_box(0);
v_isShared_1815_ = v_isSharedCheck_1819_;
goto v_resetjp_1813_;
}
v_resetjp_1813_:
{
lean_object* v___x_1817_; 
if (v_isShared_1815_ == 0)
{
v___x_1817_ = v___x_1814_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v_a_1812_);
v___x_1817_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
return v___x_1817_;
}
}
}
}
}
v___jp_1820_:
{
lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; 
v___x_1822_ = lean_unsigned_to_nat(0u);
v___x_1823_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___y_1821_);
v___x_1824_ = l_Lake_Manifest_load(v___y_1821_);
if (lean_obj_tag(v___x_1824_) == 0)
{
lean_object* v_a_1825_; lean_object* v___x_1827_; uint8_t v_isShared_1828_; uint8_t v_isSharedCheck_1832_; 
v_a_1825_ = lean_ctor_get(v___x_1824_, 0);
v_isSharedCheck_1832_ = !lean_is_exclusive(v___x_1824_);
if (v_isSharedCheck_1832_ == 0)
{
v___x_1827_ = v___x_1824_;
v_isShared_1828_ = v_isSharedCheck_1832_;
goto v_resetjp_1826_;
}
else
{
lean_inc(v_a_1825_);
lean_dec(v___x_1824_);
v___x_1827_ = lean_box(0);
v_isShared_1828_ = v_isSharedCheck_1832_;
goto v_resetjp_1826_;
}
v_resetjp_1826_:
{
lean_object* v___x_1830_; 
if (v_isShared_1828_ == 0)
{
lean_ctor_set_tag(v___x_1827_, 1);
v___x_1830_ = v___x_1827_;
goto v_reusejp_1829_;
}
else
{
lean_object* v_reuseFailAlloc_1831_; 
v_reuseFailAlloc_1831_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1831_, 0, v_a_1825_);
v___x_1830_ = v_reuseFailAlloc_1831_;
goto v_reusejp_1829_;
}
v_reusejp_1829_:
{
v___y_1802_ = v___y_1821_;
v___y_1803_ = v___x_1822_;
v___y_1804_ = v___x_1823_;
v_val_1805_ = v___x_1830_;
goto v___jp_1801_;
}
}
}
else
{
lean_object* v_a_1833_; lean_object* v___x_1835_; uint8_t v_isShared_1836_; uint8_t v_isSharedCheck_1840_; 
v_a_1833_ = lean_ctor_get(v___x_1824_, 0);
v_isSharedCheck_1840_ = !lean_is_exclusive(v___x_1824_);
if (v_isSharedCheck_1840_ == 0)
{
v___x_1835_ = v___x_1824_;
v_isShared_1836_ = v_isSharedCheck_1840_;
goto v_resetjp_1834_;
}
else
{
lean_inc(v_a_1833_);
lean_dec(v___x_1824_);
v___x_1835_ = lean_box(0);
v_isShared_1836_ = v_isSharedCheck_1840_;
goto v_resetjp_1834_;
}
v_resetjp_1834_:
{
lean_object* v___x_1838_; 
if (v_isShared_1836_ == 0)
{
lean_ctor_set_tag(v___x_1835_, 0);
v___x_1838_ = v___x_1835_;
goto v_reusejp_1837_;
}
else
{
lean_object* v_reuseFailAlloc_1839_; 
v_reuseFailAlloc_1839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1839_, 0, v_a_1833_);
v___x_1838_ = v_reuseFailAlloc_1839_;
goto v_reusejp_1837_;
}
v_reusejp_1837_:
{
v___y_1802_ = v___y_1821_;
v___y_1803_ = v___x_1822_;
v___y_1804_ = v___x_1823_;
v_val_1805_ = v___x_1838_;
goto v___jp_1801_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___boxed(lean_object* v_dep_1845_, lean_object* v_a_1846_, lean_object* v_a_1847_, lean_object* v_a_1848_){
_start:
{
lean_object* v_res_1849_; 
v_res_1849_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v_dep_1845_, v_a_1846_, v_a_1847_);
lean_dec_ref(v_a_1847_);
return v_res_1849_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0(lean_object* v_dep_1850_, lean_object* v_as_1851_, size_t v_i_1852_, size_t v_stop_1853_, lean_object* v_b_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_){
_start:
{
lean_object* v___x_1858_; 
v___x_1858_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_1850_, v_as_1851_, v_i_1852_, v_stop_1853_, v_b_1854_, v___y_1855_);
return v___x_1858_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___boxed(lean_object* v_dep_1859_, lean_object* v_as_1860_, lean_object* v_i_1861_, lean_object* v_stop_1862_, lean_object* v_b_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_){
_start:
{
size_t v_i_boxed_1867_; size_t v_stop_boxed_1868_; lean_object* v_res_1869_; 
v_i_boxed_1867_ = lean_unbox_usize(v_i_1861_);
lean_dec(v_i_1861_);
v_stop_boxed_1868_ = lean_unbox_usize(v_stop_1862_);
lean_dec(v_stop_1862_);
v_res_1869_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0(v_dep_1859_, v_as_1860_, v_i_boxed_1867_, v_stop_boxed_1868_, v_b_1863_, v___y_1864_, v___y_1865_);
lean_dec_ref(v___y_1865_);
lean_dec_ref(v_as_1860_);
return v_res_1869_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(lean_object* v_ws_1871_, lean_object* v_pkg_1872_, lean_object* v_dep_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_){
_start:
{
uint8_t v___y_1878_; lean_object* v___y_1879_; lean_object* v_name_1909_; lean_object* v___x_1910_; 
v_name_1909_ = lean_ctor_get(v_dep_1873_, 0);
v___x_1910_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_1874_, v_name_1909_);
if (lean_obj_tag(v___x_1910_) == 1)
{
lean_object* v_val_1911_; lean_object* v_lakeEnv_1912_; lean_object* v_packages_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v_config_1916_; lean_object* v_dir_1917_; lean_object* v_toWorkspaceConfig_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; 
lean_dec_ref(v_dep_1873_);
lean_dec_ref(v_pkg_1872_);
v_val_1911_ = lean_ctor_get(v___x_1910_, 0);
lean_inc(v_val_1911_);
lean_dec_ref_known(v___x_1910_, 1);
v_lakeEnv_1912_ = lean_ctor_get(v_ws_1871_, 0);
lean_inc_ref(v_lakeEnv_1912_);
v_packages_1913_ = lean_ctor_get(v_ws_1871_, 4);
lean_inc_ref(v_packages_1913_);
lean_dec_ref(v_ws_1871_);
v___x_1914_ = lean_unsigned_to_nat(0u);
v___x_1915_ = lean_array_fget(v_packages_1913_, v___x_1914_);
lean_dec_ref(v_packages_1913_);
v_config_1916_ = lean_ctor_get(v___x_1915_, 6);
lean_inc_ref(v_config_1916_);
v_dir_1917_ = lean_ctor_get(v___x_1915_, 4);
lean_inc_ref(v_dir_1917_);
lean_dec(v___x_1915_);
v_toWorkspaceConfig_1918_ = lean_ctor_get(v_config_1916_, 0);
lean_inc_ref(v_toWorkspaceConfig_1918_);
lean_dec_ref(v_config_1916_);
v___x_1919_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1918_);
v___x_1920_ = l_Lake_PackageEntry_materialize(v_val_1911_, v_lakeEnv_1912_, v_dir_1917_, v___x_1919_, v_a_1875_);
lean_dec_ref(v_lakeEnv_1912_);
if (lean_obj_tag(v___x_1920_) == 0)
{
lean_object* v_a_1921_; lean_object* v___x_1923_; uint8_t v_isShared_1924_; uint8_t v_isSharedCheck_1929_; 
v_a_1921_ = lean_ctor_get(v___x_1920_, 0);
v_isSharedCheck_1929_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1929_ == 0)
{
v___x_1923_ = v___x_1920_;
v_isShared_1924_ = v_isSharedCheck_1929_;
goto v_resetjp_1922_;
}
else
{
lean_inc(v_a_1921_);
lean_dec(v___x_1920_);
v___x_1923_ = lean_box(0);
v_isShared_1924_ = v_isSharedCheck_1929_;
goto v_resetjp_1922_;
}
v_resetjp_1922_:
{
lean_object* v___x_1925_; lean_object* v___x_1927_; 
v___x_1925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1925_, 0, v_a_1921_);
lean_ctor_set(v___x_1925_, 1, v_a_1874_);
if (v_isShared_1924_ == 0)
{
lean_ctor_set(v___x_1923_, 0, v___x_1925_);
v___x_1927_ = v___x_1923_;
goto v_reusejp_1926_;
}
else
{
lean_object* v_reuseFailAlloc_1928_; 
v_reuseFailAlloc_1928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1928_, 0, v___x_1925_);
v___x_1927_ = v_reuseFailAlloc_1928_;
goto v_reusejp_1926_;
}
v_reusejp_1926_:
{
return v___x_1927_;
}
}
}
else
{
lean_object* v_a_1930_; lean_object* v___x_1932_; uint8_t v_isShared_1933_; uint8_t v_isSharedCheck_1937_; 
lean_dec(v_a_1874_);
v_a_1930_ = lean_ctor_get(v___x_1920_, 0);
v_isSharedCheck_1937_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1937_ == 0)
{
v___x_1932_ = v___x_1920_;
v_isShared_1933_ = v_isSharedCheck_1937_;
goto v_resetjp_1931_;
}
else
{
lean_inc(v_a_1930_);
lean_dec(v___x_1920_);
v___x_1932_ = lean_box(0);
v_isShared_1933_ = v_isSharedCheck_1937_;
goto v_resetjp_1931_;
}
v_resetjp_1931_:
{
lean_object* v___x_1935_; 
if (v_isShared_1933_ == 0)
{
v___x_1935_ = v___x_1932_;
goto v_reusejp_1934_;
}
else
{
lean_object* v_reuseFailAlloc_1936_; 
v_reuseFailAlloc_1936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1936_, 0, v_a_1930_);
v___x_1935_ = v_reuseFailAlloc_1936_;
goto v_reusejp_1934_;
}
v_reusejp_1934_:
{
return v___x_1935_;
}
}
}
}
else
{
lean_object* v_wsIdx_1938_; lean_object* v_relDir_1939_; uint8_t v___y_1941_; lean_object* v___x_1945_; uint8_t v___x_1946_; 
lean_dec(v___x_1910_);
v_wsIdx_1938_ = lean_ctor_get(v_pkg_1872_, 0);
lean_inc(v_wsIdx_1938_);
v_relDir_1939_ = lean_ctor_get(v_pkg_1872_, 5);
lean_inc_ref(v_relDir_1939_);
lean_dec_ref(v_pkg_1872_);
v___x_1945_ = lean_unsigned_to_nat(0u);
v___x_1946_ = lean_nat_dec_eq(v_wsIdx_1938_, v___x_1945_);
lean_dec(v_wsIdx_1938_);
if (v___x_1946_ == 0)
{
uint8_t v___x_1947_; 
v___x_1947_ = 1;
v___y_1941_ = v___x_1947_;
goto v___jp_1940_;
}
else
{
uint8_t v___x_1948_; 
v___x_1948_ = 0;
v___y_1941_ = v___x_1948_;
goto v___jp_1940_;
}
v___jp_1940_:
{
lean_object* v___x_1942_; uint8_t v___x_1943_; 
v___x_1942_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0));
v___x_1943_ = lean_string_dec_eq(v_relDir_1939_, v___x_1942_);
if (v___x_1943_ == 0)
{
lean_object* v___x_1944_; 
v___x_1944_ = l_Lake_joinRelative(v_relDir_1939_, v___x_1942_);
v___y_1878_ = v___y_1941_;
v___y_1879_ = v___x_1944_;
goto v___jp_1877_;
}
else
{
v___y_1878_ = v___y_1941_;
v___y_1879_ = v_relDir_1939_;
goto v___jp_1877_;
}
}
}
v___jp_1877_:
{
lean_object* v_lakeEnv_1880_; lean_object* v_packages_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v_config_1884_; lean_object* v_dir_1885_; lean_object* v_toWorkspaceConfig_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; 
v_lakeEnv_1880_ = lean_ctor_get(v_ws_1871_, 0);
lean_inc_ref(v_lakeEnv_1880_);
v_packages_1881_ = lean_ctor_get(v_ws_1871_, 4);
lean_inc_ref(v_packages_1881_);
lean_dec_ref(v_ws_1871_);
v___x_1882_ = lean_unsigned_to_nat(0u);
v___x_1883_ = lean_array_fget(v_packages_1881_, v___x_1882_);
lean_dec_ref(v_packages_1881_);
v_config_1884_ = lean_ctor_get(v___x_1883_, 6);
lean_inc_ref(v_config_1884_);
v_dir_1885_ = lean_ctor_get(v___x_1883_, 4);
lean_inc_ref(v_dir_1885_);
lean_dec(v___x_1883_);
v_toWorkspaceConfig_1886_ = lean_ctor_get(v_config_1884_, 0);
lean_inc_ref(v_toWorkspaceConfig_1886_);
lean_dec_ref(v_config_1884_);
v___x_1887_ = l_System_FilePath_normalize(v_toWorkspaceConfig_1886_);
v___x_1888_ = l_Lake_Dependency_materialize(v_dep_1873_, v___y_1878_, v_lakeEnv_1880_, v_dir_1885_, v___x_1887_, v___y_1879_, v_a_1875_);
if (lean_obj_tag(v___x_1888_) == 0)
{
lean_object* v_a_1889_; lean_object* v___x_1891_; uint8_t v_isShared_1892_; uint8_t v_isSharedCheck_1900_; 
v_a_1889_ = lean_ctor_get(v___x_1888_, 0);
v_isSharedCheck_1900_ = !lean_is_exclusive(v___x_1888_);
if (v_isSharedCheck_1900_ == 0)
{
v___x_1891_ = v___x_1888_;
v_isShared_1892_ = v_isSharedCheck_1900_;
goto v_resetjp_1890_;
}
else
{
lean_inc(v_a_1889_);
lean_dec(v___x_1888_);
v___x_1891_ = lean_box(0);
v_isShared_1892_ = v_isSharedCheck_1900_;
goto v_resetjp_1890_;
}
v_resetjp_1890_:
{
lean_object* v_manifestEntry_1893_; lean_object* v_name_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1898_; 
v_manifestEntry_1893_ = lean_ctor_get(v_a_1889_, 4);
v_name_1894_ = lean_ctor_get(v_manifestEntry_1893_, 0);
lean_inc_ref(v_manifestEntry_1893_);
lean_inc(v_name_1894_);
v___x_1895_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1894_, v_manifestEntry_1893_, v_a_1874_);
v___x_1896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1896_, 0, v_a_1889_);
lean_ctor_set(v___x_1896_, 1, v___x_1895_);
if (v_isShared_1892_ == 0)
{
lean_ctor_set(v___x_1891_, 0, v___x_1896_);
v___x_1898_ = v___x_1891_;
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
lean_dec(v_a_1874_);
v_a_1901_ = lean_ctor_get(v___x_1888_, 0);
v_isSharedCheck_1908_ = !lean_is_exclusive(v___x_1888_);
if (v_isSharedCheck_1908_ == 0)
{
v___x_1903_ = v___x_1888_;
v_isShared_1904_ = v_isSharedCheck_1908_;
goto v_resetjp_1902_;
}
else
{
lean_inc(v_a_1901_);
lean_dec(v___x_1888_);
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
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___boxed(lean_object* v_ws_1949_, lean_object* v_pkg_1950_, lean_object* v_dep_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_){
_start:
{
lean_object* v_res_1955_; 
v_res_1955_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_1949_, v_pkg_1950_, v_dep_1951_, v_a_1952_, v_a_1953_);
lean_dec_ref(v_a_1953_);
return v_res_1955_;
}
}
static uint32_t _init_l_Lake_restartCode(void){
_start:
{
uint32_t v___x_1956_; 
v___x_1956_ = 4;
return v___x_1956_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace(lean_object* v_src_1957_, lean_object* v_tc_x3f_1958_, uint8_t v_fixed_1959_, lean_object* v_self_1960_){
_start:
{
lean_object* v_clashes_1961_; lean_object* v___x_1963_; uint8_t v_isShared_1964_; uint8_t v_isSharedCheck_1968_; 
v_clashes_1961_ = lean_ctor_get(v_self_1960_, 2);
v_isSharedCheck_1968_ = !lean_is_exclusive(v_self_1960_);
if (v_isSharedCheck_1968_ == 0)
{
lean_object* v_unused_1969_; lean_object* v_unused_1970_; 
v_unused_1969_ = lean_ctor_get(v_self_1960_, 1);
lean_dec(v_unused_1969_);
v_unused_1970_ = lean_ctor_get(v_self_1960_, 0);
lean_dec(v_unused_1970_);
v___x_1963_ = v_self_1960_;
v_isShared_1964_ = v_isSharedCheck_1968_;
goto v_resetjp_1962_;
}
else
{
lean_inc(v_clashes_1961_);
lean_dec(v_self_1960_);
v___x_1963_ = lean_box(0);
v_isShared_1964_ = v_isSharedCheck_1968_;
goto v_resetjp_1962_;
}
v_resetjp_1962_:
{
lean_object* v___x_1966_; 
if (v_isShared_1964_ == 0)
{
lean_ctor_set(v___x_1963_, 1, v_tc_x3f_1958_);
lean_ctor_set(v___x_1963_, 0, v_src_1957_);
v___x_1966_ = v___x_1963_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v_src_1957_);
lean_ctor_set(v_reuseFailAlloc_1967_, 1, v_tc_x3f_1958_);
lean_ctor_set(v_reuseFailAlloc_1967_, 2, v_clashes_1961_);
v___x_1966_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1965_;
}
v_reusejp_1965_:
{
lean_ctor_set_uint8(v___x_1966_, sizeof(void*)*3, v_fixed_1959_);
return v___x_1966_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace___boxed(lean_object* v_src_1971_, lean_object* v_tc_x3f_1972_, lean_object* v_fixed_1973_, lean_object* v_self_1974_){
_start:
{
uint8_t v_fixed_boxed_1975_; lean_object* v_res_1976_; 
v_fixed_boxed_1975_ = lean_unbox(v_fixed_1973_);
v_res_1976_ = l___private_Lake_Load_Resolve_0__Lake_ToolchainState_replace(v_src_1971_, v_tc_x3f_1972_, v_fixed_boxed_1975_, v_self_1974_);
return v_res_1976_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash(lean_object* v_src_1977_, lean_object* v_ver_1978_, uint8_t v_fixed_1979_, lean_object* v_self_1980_){
_start:
{
lean_object* v_src_1981_; lean_object* v_tc_x3f_1982_; lean_object* v_clashes_1983_; uint8_t v_fixed_1984_; lean_object* v___x_1986_; uint8_t v_isShared_1987_; uint8_t v_isSharedCheck_1993_; 
v_src_1981_ = lean_ctor_get(v_self_1980_, 0);
v_tc_x3f_1982_ = lean_ctor_get(v_self_1980_, 1);
v_clashes_1983_ = lean_ctor_get(v_self_1980_, 2);
v_fixed_1984_ = lean_ctor_get_uint8(v_self_1980_, sizeof(void*)*3);
v_isSharedCheck_1993_ = !lean_is_exclusive(v_self_1980_);
if (v_isSharedCheck_1993_ == 0)
{
v___x_1986_ = v_self_1980_;
v_isShared_1987_ = v_isSharedCheck_1993_;
goto v_resetjp_1985_;
}
else
{
lean_inc(v_clashes_1983_);
lean_inc(v_tc_x3f_1982_);
lean_inc(v_src_1981_);
lean_dec(v_self_1980_);
v___x_1986_ = lean_box(0);
v_isShared_1987_ = v_isSharedCheck_1993_;
goto v_resetjp_1985_;
}
v_resetjp_1985_:
{
lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1991_; 
v___x_1988_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1988_, 0, v_src_1977_);
lean_ctor_set(v___x_1988_, 1, v_ver_1978_);
lean_ctor_set_uint8(v___x_1988_, sizeof(void*)*2, v_fixed_1979_);
v___x_1989_ = lean_array_push(v_clashes_1983_, v___x_1988_);
if (v_isShared_1987_ == 0)
{
lean_ctor_set(v___x_1986_, 2, v___x_1989_);
v___x_1991_ = v___x_1986_;
goto v_reusejp_1990_;
}
else
{
lean_object* v_reuseFailAlloc_1992_; 
v_reuseFailAlloc_1992_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1992_, 0, v_src_1981_);
lean_ctor_set(v_reuseFailAlloc_1992_, 1, v_tc_x3f_1982_);
lean_ctor_set(v_reuseFailAlloc_1992_, 2, v___x_1989_);
lean_ctor_set_uint8(v_reuseFailAlloc_1992_, sizeof(void*)*3, v_fixed_1984_);
v___x_1991_ = v_reuseFailAlloc_1992_;
goto v_reusejp_1990_;
}
v_reusejp_1990_:
{
return v___x_1991_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash___boxed(lean_object* v_src_1994_, lean_object* v_ver_1995_, lean_object* v_fixed_1996_, lean_object* v_self_1997_){
_start:
{
uint8_t v_fixed_boxed_1998_; lean_object* v_res_1999_; 
v_fixed_boxed_1998_ = lean_unbox(v_fixed_1996_);
v_res_1999_ = l___private_Lake_Load_Resolve_0__Lake_ToolchainState_addClash(v_src_1994_, v_ver_1995_, v_fixed_boxed_1998_, v_self_1997_);
return v_res_1999_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(lean_object* v___x_2004_, lean_object* v_as_2005_, size_t v_i_2006_, size_t v_stop_2007_, lean_object* v_b_2008_){
_start:
{
uint8_t v___x_2009_; 
v___x_2009_ = lean_usize_dec_eq(v_i_2006_, v_stop_2007_);
if (v___x_2009_ == 0)
{
lean_object* v___x_2010_; lean_object* v_src_2011_; lean_object* v_ver_2012_; uint8_t v_fixed_2013_; lean_object* v___x_2014_; uint8_t v___x_2015_; lean_object* v___y_2017_; lean_object* v___y_2018_; lean_object* v___y_2019_; lean_object* v___y_2030_; 
v___x_2010_ = lean_array_uget_borrowed(v_as_2005_, v_i_2006_);
v_src_2011_ = lean_ctor_get(v___x_2010_, 0);
v_ver_2012_ = lean_ctor_get(v___x_2010_, 1);
v_fixed_2013_ = lean_ctor_get_uint8(v___x_2010_, sizeof(void*)*2);
v___x_2014_ = lean_unsigned_to_nat(0u);
v___x_2015_ = lean_nat_dec_lt(v___x_2014_, v___x_2004_);
if (v_fixed_2013_ == 0)
{
lean_object* v___x_2034_; 
v___x_2034_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_2030_ = v___x_2034_;
goto v___jp_2029_;
}
else
{
lean_object* v___x_2035_; 
v___x_2035_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_2030_ = v___x_2035_;
goto v___jp_2029_;
}
v___jp_2016_:
{
lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; size_t v___x_2026_; size_t v___x_2027_; 
v___x_2020_ = lean_string_append(v___y_2018_, v___y_2019_);
lean_dec_ref(v___y_2019_);
v___x_2021_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_2022_ = lean_string_append(v___x_2020_, v___x_2021_);
lean_inc(v_src_2011_);
v___x_2023_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_src_2011_, v___x_2015_);
v___x_2024_ = lean_string_append(v___x_2022_, v___x_2023_);
lean_dec_ref(v___x_2023_);
v___x_2025_ = lean_string_append(v___x_2024_, v___y_2017_);
v___x_2026_ = ((size_t)1ULL);
v___x_2027_ = lean_usize_add(v_i_2006_, v___x_2026_);
v_i_2006_ = v___x_2027_;
v_b_2008_ = v___x_2025_;
goto _start;
}
v___jp_2029_:
{
lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v_toString_2033_; 
v___x_2031_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__1));
v___x_2032_ = lean_string_append(v_b_2008_, v___x_2031_);
v_toString_2033_ = lean_ctor_get(v_ver_2012_, 0);
lean_inc_ref(v_toString_2033_);
v___y_2017_ = v___y_2030_;
v___y_2018_ = v___x_2032_;
v___y_2019_ = v_toString_2033_;
goto v___jp_2016_;
}
}
else
{
return v_b_2008_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___boxed(lean_object* v___x_2036_, lean_object* v_as_2037_, lean_object* v_i_2038_, lean_object* v_stop_2039_, lean_object* v_b_2040_){
_start:
{
size_t v_i_boxed_2041_; size_t v_stop_boxed_2042_; lean_object* v_res_2043_; 
v_i_boxed_2041_ = lean_unbox_usize(v_i_2038_);
lean_dec(v_i_2038_);
v_stop_boxed_2042_ = lean_unbox_usize(v_stop_2039_);
lean_dec(v_stop_2039_);
v_res_2043_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(v___x_2036_, v_as_2037_, v_i_boxed_2041_, v_stop_boxed_2042_, v_b_2040_);
lean_dec_ref(v_as_2037_);
lean_dec(v___x_2036_);
return v_res_2043_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(lean_object* v___x_2044_, lean_object* v_as_2045_, size_t v_i_2046_, size_t v_stop_2047_, lean_object* v_b_2048_){
_start:
{
uint8_t v___x_2049_; 
v___x_2049_ = lean_usize_dec_eq(v_i_2046_, v_stop_2047_);
if (v___x_2049_ == 0)
{
lean_object* v___x_2050_; lean_object* v_src_2051_; lean_object* v_ver_2052_; uint8_t v_fixed_2053_; lean_object* v___x_2054_; uint8_t v___x_2055_; lean_object* v___y_2057_; lean_object* v___y_2058_; lean_object* v___y_2059_; lean_object* v___y_2070_; 
v___x_2050_ = lean_array_uget_borrowed(v_as_2045_, v_i_2046_);
v_src_2051_ = lean_ctor_get(v___x_2050_, 0);
v_ver_2052_ = lean_ctor_get(v___x_2050_, 1);
v_fixed_2053_ = lean_ctor_get_uint8(v___x_2050_, sizeof(void*)*2);
v___x_2054_ = lean_unsigned_to_nat(0u);
v___x_2055_ = lean_nat_dec_lt(v___x_2054_, v___x_2044_);
if (v_fixed_2053_ == 0)
{
lean_object* v___x_2074_; 
v___x_2074_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_2070_ = v___x_2074_;
goto v___jp_2069_;
}
else
{
lean_object* v___x_2075_; 
v___x_2075_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_2070_ = v___x_2075_;
goto v___jp_2069_;
}
v___jp_2056_:
{
lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; size_t v___x_2066_; size_t v___x_2067_; lean_object* v___x_2068_; 
v___x_2060_ = lean_string_append(v___y_2057_, v___y_2059_);
lean_dec_ref(v___y_2059_);
v___x_2061_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_2062_ = lean_string_append(v___x_2060_, v___x_2061_);
lean_inc(v_src_2051_);
v___x_2063_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_src_2051_, v___x_2055_);
v___x_2064_ = lean_string_append(v___x_2062_, v___x_2063_);
lean_dec_ref(v___x_2063_);
v___x_2065_ = lean_string_append(v___x_2064_, v___y_2058_);
v___x_2066_ = ((size_t)1ULL);
v___x_2067_ = lean_usize_add(v_i_2046_, v___x_2066_);
v___x_2068_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0(v___x_2044_, v_as_2045_, v___x_2067_, v_stop_2047_, v___x_2065_);
return v___x_2068_;
}
v___jp_2069_:
{
lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v_toString_2073_; 
v___x_2071_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__1));
v___x_2072_ = lean_string_append(v_b_2048_, v___x_2071_);
v_toString_2073_ = lean_ctor_get(v_ver_2052_, 0);
lean_inc_ref(v_toString_2073_);
v___y_2057_ = v___x_2072_;
v___y_2058_ = v___y_2070_;
v___y_2059_ = v_toString_2073_;
goto v___jp_2056_;
}
}
else
{
return v_b_2048_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0___boxed(lean_object* v___x_2076_, lean_object* v_as_2077_, lean_object* v_i_2078_, lean_object* v_stop_2079_, lean_object* v_b_2080_){
_start:
{
size_t v_i_boxed_2081_; size_t v_stop_boxed_2082_; lean_object* v_res_2083_; 
v_i_boxed_2081_ = lean_unbox_usize(v_i_2078_);
lean_dec(v_i_2078_);
v_stop_boxed_2082_ = lean_unbox_usize(v_stop_2079_);
lean_dec(v_stop_2079_);
v_res_2083_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___x_2076_, v_as_2077_, v_i_boxed_2081_, v_stop_boxed_2082_, v_b_2080_);
lean_dec_ref(v_as_2077_);
lean_dec(v___x_2076_);
return v_res_2083_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(lean_object* v___x_2084_, lean_object* v_as_2085_, size_t v_i_2086_, size_t v_stop_2087_, lean_object* v_b_2088_, lean_object* v___y_2089_){
_start:
{
lean_object* v_a_2092_; uint8_t v___x_2096_; 
v___x_2096_ = lean_usize_dec_eq(v_i_2086_, v_stop_2087_);
if (v___x_2096_ == 0)
{
lean_object* v___x_2097_; lean_object* v_relPkgDir_2098_; lean_object* v_manifestEntry_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; 
v___x_2097_ = lean_array_uget_borrowed(v_as_2085_, v_i_2086_);
v_relPkgDir_2098_ = lean_ctor_get(v___x_2097_, 1);
v_manifestEntry_2099_ = lean_ctor_get(v___x_2097_, 4);
lean_inc_ref(v_relPkgDir_2098_);
lean_inc_ref(v___x_2084_);
v___x_2100_ = l_Lake_joinRelative(v___x_2084_, v_relPkgDir_2098_);
v___x_2101_ = l_Lake_toolchainFileName;
v___x_2102_ = l_System_FilePath_join(v___x_2100_, v___x_2101_);
v___x_2103_ = l_Lake_ToolchainVer_ofFile_x3f(v___x_2102_);
lean_dec_ref(v___x_2102_);
if (lean_obj_tag(v___x_2103_) == 0)
{
lean_object* v_a_2104_; 
v_a_2104_ = lean_ctor_get(v___x_2103_, 0);
lean_inc(v_a_2104_);
lean_dec_ref_known(v___x_2103_, 1);
if (lean_obj_tag(v_a_2104_) == 1)
{
lean_object* v_tc_x3f_2105_; 
v_tc_x3f_2105_ = lean_ctor_get(v_b_2088_, 1);
if (lean_obj_tag(v_tc_x3f_2105_) == 1)
{
lean_object* v_val_2106_; lean_object* v_src_2107_; lean_object* v_clashes_2108_; uint8_t v_fixed_2109_; lean_object* v_val_2110_; uint8_t v___x_2111_; 
v_val_2106_ = lean_ctor_get(v_a_2104_, 0);
v_src_2107_ = lean_ctor_get(v_b_2088_, 0);
v_clashes_2108_ = lean_ctor_get(v_b_2088_, 2);
v_fixed_2109_ = lean_ctor_get_uint8(v_b_2088_, sizeof(void*)*3);
v_val_2110_ = lean_ctor_get(v_tc_x3f_2105_, 0);
v___x_2111_ = l_Lake_MaterializedDep_fixedToolchain(v___x_2097_);
if (v___x_2111_ == 0)
{
uint8_t v___x_2117_; 
v___x_2117_ = l_Lake_ToolchainVer_ble(v_val_2106_, v_val_2110_);
if (v___x_2117_ == 0)
{
lean_object* v___x_2119_; uint8_t v_isShared_2120_; uint8_t v_isSharedCheck_2126_; 
lean_inc_ref(v_clashes_2108_);
lean_inc(v_src_2107_);
lean_inc_ref(v_tc_x3f_2105_);
v_isSharedCheck_2126_ = !lean_is_exclusive(v_b_2088_);
if (v_isSharedCheck_2126_ == 0)
{
lean_object* v_unused_2127_; lean_object* v_unused_2128_; lean_object* v_unused_2129_; 
v_unused_2127_ = lean_ctor_get(v_b_2088_, 2);
lean_dec(v_unused_2127_);
v_unused_2128_ = lean_ctor_get(v_b_2088_, 1);
lean_dec(v_unused_2128_);
v_unused_2129_ = lean_ctor_get(v_b_2088_, 0);
lean_dec(v_unused_2129_);
v___x_2119_ = v_b_2088_;
v_isShared_2120_ = v_isSharedCheck_2126_;
goto v_resetjp_2118_;
}
else
{
lean_dec(v_b_2088_);
v___x_2119_ = lean_box(0);
v_isShared_2120_ = v_isSharedCheck_2126_;
goto v_resetjp_2118_;
}
v_resetjp_2118_:
{
if (v_fixed_2109_ == 0)
{
uint8_t v___x_2121_; 
v___x_2121_ = l_Lake_ToolchainVer_blt(v_val_2110_, v_val_2106_);
if (v___x_2121_ == 0)
{
lean_inc(v_val_2106_);
lean_del_object(v___x_2119_);
lean_dec_ref_known(v_a_2104_, 1);
goto v___jp_2112_;
}
else
{
lean_object* v_name_2122_; lean_object* v___x_2124_; 
lean_dec(v_src_2107_);
lean_dec_ref_known(v_tc_x3f_2105_, 1);
v_name_2122_ = lean_ctor_get(v_manifestEntry_2099_, 0);
lean_inc(v_name_2122_);
if (v_isShared_2120_ == 0)
{
lean_ctor_set(v___x_2119_, 1, v_a_2104_);
lean_ctor_set(v___x_2119_, 0, v_name_2122_);
v___x_2124_ = v___x_2119_;
goto v_reusejp_2123_;
}
else
{
lean_object* v_reuseFailAlloc_2125_; 
v_reuseFailAlloc_2125_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2125_, 0, v_name_2122_);
lean_ctor_set(v_reuseFailAlloc_2125_, 1, v_a_2104_);
lean_ctor_set(v_reuseFailAlloc_2125_, 2, v_clashes_2108_);
v___x_2124_ = v_reuseFailAlloc_2125_;
goto v_reusejp_2123_;
}
v_reusejp_2123_:
{
lean_ctor_set_uint8(v___x_2124_, sizeof(void*)*3, v___x_2111_);
v_a_2092_ = v___x_2124_;
goto v___jp_2091_;
}
}
}
else
{
lean_inc(v_val_2106_);
lean_del_object(v___x_2119_);
lean_dec_ref_known(v_a_2104_, 1);
goto v___jp_2112_;
}
}
}
else
{
lean_dec_ref_known(v_a_2104_, 1);
v_a_2092_ = v_b_2088_;
goto v___jp_2091_;
}
}
else
{
if (v_fixed_2109_ == 0)
{
lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2144_; 
lean_inc_ref(v_clashes_2108_);
lean_inc(v_src_2107_);
lean_inc_ref(v_tc_x3f_2105_);
v_isSharedCheck_2144_ = !lean_is_exclusive(v_b_2088_);
if (v_isSharedCheck_2144_ == 0)
{
lean_object* v_unused_2145_; lean_object* v_unused_2146_; lean_object* v_unused_2147_; 
v_unused_2145_ = lean_ctor_get(v_b_2088_, 2);
lean_dec(v_unused_2145_);
v_unused_2146_ = lean_ctor_get(v_b_2088_, 1);
lean_dec(v_unused_2146_);
v_unused_2147_ = lean_ctor_get(v_b_2088_, 0);
lean_dec(v_unused_2147_);
v___x_2131_ = v_b_2088_;
v_isShared_2132_ = v_isSharedCheck_2144_;
goto v_resetjp_2130_;
}
else
{
lean_dec(v_b_2088_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2144_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
uint8_t v___x_2133_; 
v___x_2133_ = l_Lake_ToolchainVer_ble(v_val_2110_, v_val_2106_);
if (v___x_2133_ == 0)
{
lean_object* v_name_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2138_; 
lean_inc(v_val_2106_);
lean_dec_ref_known(v_a_2104_, 1);
v_name_2134_ = lean_ctor_get(v_manifestEntry_2099_, 0);
lean_inc(v_name_2134_);
v___x_2135_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2135_, 0, v_name_2134_);
lean_ctor_set(v___x_2135_, 1, v_val_2106_);
lean_ctor_set_uint8(v___x_2135_, sizeof(void*)*2, v___x_2111_);
v___x_2136_ = lean_array_push(v_clashes_2108_, v___x_2135_);
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 2, v___x_2136_);
v___x_2138_ = v___x_2131_;
goto v_reusejp_2137_;
}
else
{
lean_object* v_reuseFailAlloc_2139_; 
v_reuseFailAlloc_2139_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2139_, 0, v_src_2107_);
lean_ctor_set(v_reuseFailAlloc_2139_, 1, v_tc_x3f_2105_);
lean_ctor_set(v_reuseFailAlloc_2139_, 2, v___x_2136_);
lean_ctor_set_uint8(v_reuseFailAlloc_2139_, sizeof(void*)*3, v_fixed_2109_);
v___x_2138_ = v_reuseFailAlloc_2139_;
goto v_reusejp_2137_;
}
v_reusejp_2137_:
{
v_a_2092_ = v___x_2138_;
goto v___jp_2091_;
}
}
else
{
lean_object* v_name_2140_; lean_object* v___x_2142_; 
lean_dec(v_src_2107_);
lean_dec_ref_known(v_tc_x3f_2105_, 1);
v_name_2140_ = lean_ctor_get(v_manifestEntry_2099_, 0);
lean_inc(v_name_2140_);
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 1, v_a_2104_);
lean_ctor_set(v___x_2131_, 0, v_name_2140_);
v___x_2142_ = v___x_2131_;
goto v_reusejp_2141_;
}
else
{
lean_object* v_reuseFailAlloc_2143_; 
v_reuseFailAlloc_2143_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2143_, 0, v_name_2140_);
lean_ctor_set(v_reuseFailAlloc_2143_, 1, v_a_2104_);
lean_ctor_set(v_reuseFailAlloc_2143_, 2, v_clashes_2108_);
v___x_2142_ = v_reuseFailAlloc_2143_;
goto v_reusejp_2141_;
}
v_reusejp_2141_:
{
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*3, v___x_2111_);
v_a_2092_ = v___x_2142_;
goto v___jp_2091_;
}
}
}
}
else
{
uint8_t v___x_2148_; 
lean_inc_n(v_val_2106_, 2);
lean_dec_ref_known(v_a_2104_, 1);
lean_inc(v_val_2110_);
v___x_2148_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_2110_, v_val_2106_);
if (v___x_2148_ == 0)
{
lean_object* v___x_2150_; uint8_t v_isShared_2151_; uint8_t v_isSharedCheck_2158_; 
lean_inc_ref(v_clashes_2108_);
lean_inc(v_src_2107_);
lean_inc_ref(v_tc_x3f_2105_);
v_isSharedCheck_2158_ = !lean_is_exclusive(v_b_2088_);
if (v_isSharedCheck_2158_ == 0)
{
lean_object* v_unused_2159_; lean_object* v_unused_2160_; lean_object* v_unused_2161_; 
v_unused_2159_ = lean_ctor_get(v_b_2088_, 2);
lean_dec(v_unused_2159_);
v_unused_2160_ = lean_ctor_get(v_b_2088_, 1);
lean_dec(v_unused_2160_);
v_unused_2161_ = lean_ctor_get(v_b_2088_, 0);
lean_dec(v_unused_2161_);
v___x_2150_ = v_b_2088_;
v_isShared_2151_ = v_isSharedCheck_2158_;
goto v_resetjp_2149_;
}
else
{
lean_dec(v_b_2088_);
v___x_2150_ = lean_box(0);
v_isShared_2151_ = v_isSharedCheck_2158_;
goto v_resetjp_2149_;
}
v_resetjp_2149_:
{
lean_object* v_name_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2156_; 
v_name_2152_ = lean_ctor_get(v_manifestEntry_2099_, 0);
lean_inc(v_name_2152_);
v___x_2153_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2153_, 0, v_name_2152_);
lean_ctor_set(v___x_2153_, 1, v_val_2106_);
lean_ctor_set_uint8(v___x_2153_, sizeof(void*)*2, v___x_2111_);
v___x_2154_ = lean_array_push(v_clashes_2108_, v___x_2153_);
if (v_isShared_2151_ == 0)
{
lean_ctor_set(v___x_2150_, 2, v___x_2154_);
v___x_2156_ = v___x_2150_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2157_; 
v_reuseFailAlloc_2157_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2157_, 0, v_src_2107_);
lean_ctor_set(v_reuseFailAlloc_2157_, 1, v_tc_x3f_2105_);
lean_ctor_set(v_reuseFailAlloc_2157_, 2, v___x_2154_);
lean_ctor_set_uint8(v_reuseFailAlloc_2157_, sizeof(void*)*3, v_fixed_2109_);
v___x_2156_ = v_reuseFailAlloc_2157_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
v_a_2092_ = v___x_2156_;
goto v___jp_2091_;
}
}
}
else
{
lean_dec(v_val_2106_);
v_a_2092_ = v_b_2088_;
goto v___jp_2091_;
}
}
}
v___jp_2112_:
{
lean_object* v_name_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; 
v_name_2113_ = lean_ctor_get(v_manifestEntry_2099_, 0);
lean_inc(v_name_2113_);
v___x_2114_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2114_, 0, v_name_2113_);
lean_ctor_set(v___x_2114_, 1, v_val_2106_);
lean_ctor_set_uint8(v___x_2114_, sizeof(void*)*2, v___x_2111_);
v___x_2115_ = lean_array_push(v_clashes_2108_, v___x_2114_);
v___x_2116_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2116_, 0, v_src_2107_);
lean_ctor_set(v___x_2116_, 1, v_tc_x3f_2105_);
lean_ctor_set(v___x_2116_, 2, v___x_2115_);
lean_ctor_set_uint8(v___x_2116_, sizeof(void*)*3, v_fixed_2109_);
v_a_2092_ = v___x_2116_;
goto v___jp_2091_;
}
}
else
{
lean_object* v_clashes_2162_; lean_object* v___x_2164_; uint8_t v_isShared_2165_; uint8_t v_isSharedCheck_2171_; 
v_clashes_2162_ = lean_ctor_get(v_b_2088_, 2);
v_isSharedCheck_2171_ = !lean_is_exclusive(v_b_2088_);
if (v_isSharedCheck_2171_ == 0)
{
lean_object* v_unused_2172_; lean_object* v_unused_2173_; 
v_unused_2172_ = lean_ctor_get(v_b_2088_, 1);
lean_dec(v_unused_2172_);
v_unused_2173_ = lean_ctor_get(v_b_2088_, 0);
lean_dec(v_unused_2173_);
v___x_2164_ = v_b_2088_;
v_isShared_2165_ = v_isSharedCheck_2171_;
goto v_resetjp_2163_;
}
else
{
lean_inc(v_clashes_2162_);
lean_dec(v_b_2088_);
v___x_2164_ = lean_box(0);
v_isShared_2165_ = v_isSharedCheck_2171_;
goto v_resetjp_2163_;
}
v_resetjp_2163_:
{
lean_object* v_name_2166_; uint8_t v___x_2167_; lean_object* v___x_2169_; 
v_name_2166_ = lean_ctor_get(v_manifestEntry_2099_, 0);
v___x_2167_ = l_Lake_MaterializedDep_fixedToolchain(v___x_2097_);
lean_inc(v_name_2166_);
if (v_isShared_2165_ == 0)
{
lean_ctor_set(v___x_2164_, 1, v_a_2104_);
lean_ctor_set(v___x_2164_, 0, v_name_2166_);
v___x_2169_ = v___x_2164_;
goto v_reusejp_2168_;
}
else
{
lean_object* v_reuseFailAlloc_2170_; 
v_reuseFailAlloc_2170_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2170_, 0, v_name_2166_);
lean_ctor_set(v_reuseFailAlloc_2170_, 1, v_a_2104_);
lean_ctor_set(v_reuseFailAlloc_2170_, 2, v_clashes_2162_);
v___x_2169_ = v_reuseFailAlloc_2170_;
goto v_reusejp_2168_;
}
v_reusejp_2168_:
{
lean_ctor_set_uint8(v___x_2169_, sizeof(void*)*3, v___x_2167_);
v_a_2092_ = v___x_2169_;
goto v___jp_2091_;
}
}
}
}
else
{
lean_dec(v_a_2104_);
v_a_2092_ = v_b_2088_;
goto v___jp_2091_;
}
}
else
{
lean_object* v_a_2174_; lean_object* v___x_2176_; uint8_t v_isShared_2177_; uint8_t v_isSharedCheck_2186_; 
lean_dec_ref(v_b_2088_);
lean_dec_ref(v___x_2084_);
v_a_2174_ = lean_ctor_get(v___x_2103_, 0);
v_isSharedCheck_2186_ = !lean_is_exclusive(v___x_2103_);
if (v_isSharedCheck_2186_ == 0)
{
v___x_2176_ = v___x_2103_;
v_isShared_2177_ = v_isSharedCheck_2186_;
goto v_resetjp_2175_;
}
else
{
lean_inc(v_a_2174_);
lean_dec(v___x_2103_);
v___x_2176_ = lean_box(0);
v_isShared_2177_ = v_isSharedCheck_2186_;
goto v_resetjp_2175_;
}
v_resetjp_2175_:
{
lean_object* v___x_2178_; uint8_t v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2184_; 
v___x_2178_ = lean_io_error_to_string(v_a_2174_);
v___x_2179_ = 3;
v___x_2180_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2180_, 0, v___x_2178_);
lean_ctor_set_uint8(v___x_2180_, sizeof(void*)*1, v___x_2179_);
lean_inc_ref(v___y_2089_);
v___x_2181_ = lean_apply_2(v___y_2089_, v___x_2180_, lean_box(0));
v___x_2182_ = lean_box(0);
if (v_isShared_2177_ == 0)
{
lean_ctor_set(v___x_2176_, 0, v___x_2182_);
v___x_2184_ = v___x_2176_;
goto v_reusejp_2183_;
}
else
{
lean_object* v_reuseFailAlloc_2185_; 
v_reuseFailAlloc_2185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2185_, 0, v___x_2182_);
v___x_2184_ = v_reuseFailAlloc_2185_;
goto v_reusejp_2183_;
}
v_reusejp_2183_:
{
return v___x_2184_;
}
}
}
}
else
{
lean_object* v___x_2187_; 
lean_dec_ref(v___x_2084_);
v___x_2187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2187_, 0, v_b_2088_);
return v___x_2187_;
}
v___jp_2091_:
{
size_t v___x_2093_; size_t v___x_2094_; 
v___x_2093_ = ((size_t)1ULL);
v___x_2094_ = lean_usize_add(v_i_2086_, v___x_2093_);
v_i_2086_ = v___x_2094_;
v_b_2088_ = v_a_2092_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1___boxed(lean_object* v___x_2188_, lean_object* v_as_2189_, lean_object* v_i_2190_, lean_object* v_stop_2191_, lean_object* v_b_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_){
_start:
{
size_t v_i_boxed_2195_; size_t v_stop_boxed_2196_; lean_object* v_res_2197_; 
v_i_boxed_2195_ = lean_unbox_usize(v_i_2190_);
lean_dec(v_i_2190_);
v_stop_boxed_2196_ = lean_unbox_usize(v_stop_2191_);
lean_dec(v_stop_2191_);
v_res_2197_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v___x_2188_, v_as_2189_, v_i_boxed_2195_, v_stop_boxed_2196_, v_b_2192_, v___y_2193_);
lean_dec_ref(v___y_2193_);
lean_dec_ref(v_as_2189_);
return v_res_2197_;
}
}
static lean_object* _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7(void){
_start:
{
lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; 
v___x_2208_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__4));
v___x_2209_ = lean_unsigned_to_nat(4u);
v___x_2210_ = lean_mk_empty_array_with_capacity(v___x_2209_);
v___x_2211_ = lean_array_push(v___x_2210_, v___x_2208_);
return v___x_2211_;
}
}
static lean_object* _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8(void){
_start:
{
lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; 
v___x_2212_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__5));
v___x_2213_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__7);
v___x_2214_ = lean_array_push(v___x_2213_, v___x_2212_);
return v___x_2214_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain(lean_object* v_ws_2235_, lean_object* v_rootDeps_2236_, lean_object* v_a_2237_){
_start:
{
lean_object* v___y_2240_; lean_object* v___y_2246_; lean_object* v___y_2247_; lean_object* v___y_2248_; lean_object* v___y_2253_; uint8_t v___y_2254_; lean_object* v___y_2255_; lean_object* v___y_2256_; lean_object* v___y_2257_; lean_object* v___y_2258_; lean_object* v___y_2259_; lean_object* v___y_2267_; uint8_t v___y_2268_; lean_object* v___y_2269_; lean_object* v___y_2270_; lean_object* v___y_2271_; lean_object* v___y_2272_; lean_object* v_lakeEnv_2275_; lean_object* v_lakeArgs_x3f_2276_; lean_object* v_packages_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v_baseName_2280_; lean_object* v_dir_2281_; lean_object* v_config_2282_; lean_object* v___x_2283_; lean_object* v_rootToolchainFile_2284_; uint8_t v___y_2286_; lean_object* v___y_2287_; uint8_t v___y_2288_; lean_object* v___y_2289_; lean_object* v___y_2433_; uint8_t v___y_2434_; lean_object* v___x_2438_; lean_object* v___x_2439_; 
v_lakeEnv_2275_ = lean_ctor_get(v_ws_2235_, 0);
lean_inc_ref(v_lakeEnv_2275_);
v_lakeArgs_x3f_2276_ = lean_ctor_get(v_ws_2235_, 3);
lean_inc(v_lakeArgs_x3f_2276_);
v_packages_2277_ = lean_ctor_get(v_ws_2235_, 4);
lean_inc_ref(v_packages_2277_);
lean_dec_ref(v_ws_2235_);
v___x_2278_ = lean_unsigned_to_nat(0u);
v___x_2279_ = lean_array_fget(v_packages_2277_, v___x_2278_);
lean_dec_ref(v_packages_2277_);
v_baseName_2280_ = lean_ctor_get(v___x_2279_, 1);
lean_inc(v_baseName_2280_);
v_dir_2281_ = lean_ctor_get(v___x_2279_, 4);
lean_inc_ref_n(v_dir_2281_, 3);
v_config_2282_ = lean_ctor_get(v___x_2279_, 6);
lean_inc_ref(v_config_2282_);
lean_dec(v___x_2279_);
v___x_2283_ = l_Lake_toolchainFileName;
v_rootToolchainFile_2284_ = l_Lake_joinRelative(v_dir_2281_, v___x_2283_);
v___x_2438_ = l_System_FilePath_join(v_dir_2281_, v___x_2283_);
v___x_2439_ = l_Lake_ToolchainVer_ofFile_x3f(v___x_2438_);
lean_dec_ref(v___x_2438_);
if (lean_obj_tag(v___x_2439_) == 0)
{
lean_object* v_a_2440_; lean_object* v___x_2442_; uint8_t v_isShared_2443_; uint8_t v_isSharedCheck_2492_; 
v_a_2440_ = lean_ctor_get(v___x_2439_, 0);
v_isSharedCheck_2492_ = !lean_is_exclusive(v___x_2439_);
if (v_isSharedCheck_2492_ == 0)
{
v___x_2442_ = v___x_2439_;
v_isShared_2443_ = v_isSharedCheck_2492_;
goto v_resetjp_2441_;
}
else
{
lean_inc(v_a_2440_);
lean_dec(v___x_2439_);
v___x_2442_ = lean_box(0);
v_isShared_2443_ = v_isSharedCheck_2492_;
goto v_resetjp_2441_;
}
v_resetjp_2441_:
{
lean_object* v_src_2445_; lean_object* v_tc_x3f_2446_; lean_object* v_clashes_2447_; uint8_t v_fixed_2448_; uint8_t v_fixedToolchain_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; uint8_t v___x_2474_; 
v_fixedToolchain_2471_ = lean_ctor_get_uint8(v_config_2282_, sizeof(void*)*29 + 6);
lean_dec_ref(v_config_2282_);
v___x_2472_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__19));
v___x_2473_ = lean_array_get_size(v_rootDeps_2236_);
v___x_2474_ = lean_nat_dec_lt(v___x_2278_, v___x_2473_);
if (v___x_2474_ == 0)
{
lean_dec_ref(v_dir_2281_);
lean_inc(v_a_2440_);
v_src_2445_ = v_baseName_2280_;
v_tc_x3f_2446_ = v_a_2440_;
v_clashes_2447_ = v___x_2472_;
v_fixed_2448_ = v_fixedToolchain_2471_;
goto v___jp_2444_;
}
else
{
lean_object* v___x_2475_; size_t v___x_2476_; size_t v___x_2477_; lean_object* v___x_2478_; 
lean_inc(v_a_2440_);
v___x_2475_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2475_, 0, v_baseName_2280_);
lean_ctor_set(v___x_2475_, 1, v_a_2440_);
lean_ctor_set(v___x_2475_, 2, v___x_2472_);
lean_ctor_set_uint8(v___x_2475_, sizeof(void*)*3, v_fixedToolchain_2471_);
v___x_2476_ = ((size_t)0ULL);
v___x_2477_ = lean_usize_of_nat(v___x_2473_);
v___x_2478_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v_dir_2281_, v_rootDeps_2236_, v___x_2476_, v___x_2477_, v___x_2475_, v_a_2237_);
if (lean_obj_tag(v___x_2478_) == 0)
{
lean_object* v_a_2479_; lean_object* v_src_2480_; lean_object* v_tc_x3f_2481_; lean_object* v_clashes_2482_; uint8_t v_fixed_2483_; 
v_a_2479_ = lean_ctor_get(v___x_2478_, 0);
lean_inc(v_a_2479_);
lean_dec_ref_known(v___x_2478_, 1);
v_src_2480_ = lean_ctor_get(v_a_2479_, 0);
lean_inc(v_src_2480_);
v_tc_x3f_2481_ = lean_ctor_get(v_a_2479_, 1);
lean_inc(v_tc_x3f_2481_);
v_clashes_2482_ = lean_ctor_get(v_a_2479_, 2);
lean_inc_ref(v_clashes_2482_);
v_fixed_2483_ = lean_ctor_get_uint8(v_a_2479_, sizeof(void*)*3);
lean_dec(v_a_2479_);
v_src_2445_ = v_src_2480_;
v_tc_x3f_2446_ = v_tc_x3f_2481_;
v_clashes_2447_ = v_clashes_2482_;
v_fixed_2448_ = v_fixed_2483_;
goto v___jp_2444_;
}
else
{
lean_object* v_a_2484_; lean_object* v___x_2486_; uint8_t v_isShared_2487_; uint8_t v_isSharedCheck_2491_; 
lean_del_object(v___x_2442_);
lean_dec(v_a_2440_);
lean_dec_ref(v_rootToolchainFile_2284_);
lean_dec(v_lakeArgs_x3f_2276_);
lean_dec_ref(v_lakeEnv_2275_);
v_a_2484_ = lean_ctor_get(v___x_2478_, 0);
v_isSharedCheck_2491_ = !lean_is_exclusive(v___x_2478_);
if (v_isSharedCheck_2491_ == 0)
{
v___x_2486_ = v___x_2478_;
v_isShared_2487_ = v_isSharedCheck_2491_;
goto v_resetjp_2485_;
}
else
{
lean_inc(v_a_2484_);
lean_dec(v___x_2478_);
v___x_2486_ = lean_box(0);
v_isShared_2487_ = v_isSharedCheck_2491_;
goto v_resetjp_2485_;
}
v_resetjp_2485_:
{
lean_object* v___x_2489_; 
if (v_isShared_2487_ == 0)
{
v___x_2489_ = v___x_2486_;
goto v_reusejp_2488_;
}
else
{
lean_object* v_reuseFailAlloc_2490_; 
v_reuseFailAlloc_2490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2490_, 0, v_a_2484_);
v___x_2489_ = v_reuseFailAlloc_2490_;
goto v_reusejp_2488_;
}
v_reusejp_2488_:
{
return v___x_2489_;
}
}
}
}
v___jp_2444_:
{
lean_object* v___x_2449_; uint8_t v___x_2450_; 
v___x_2449_ = lean_array_get_size(v_clashes_2447_);
v___x_2450_ = lean_nat_dec_lt(v___x_2278_, v___x_2449_);
if (v___x_2450_ == 0)
{
lean_dec_ref(v_clashes_2447_);
lean_dec(v_src_2445_);
if (lean_obj_tag(v_tc_x3f_2446_) == 1)
{
if (lean_obj_tag(v_a_2440_) == 0)
{
lean_object* v_val_2451_; 
lean_del_object(v___x_2442_);
v_val_2451_ = lean_ctor_get(v_tc_x3f_2446_, 0);
lean_inc(v_val_2451_);
lean_dec_ref_known(v_tc_x3f_2446_, 1);
v___y_2433_ = v_val_2451_;
v___y_2434_ = v___x_2450_;
goto v___jp_2432_;
}
else
{
lean_object* v_val_2452_; lean_object* v_val_2453_; uint8_t v___x_2454_; 
v_val_2452_ = lean_ctor_get(v_tc_x3f_2446_, 0);
lean_inc_n(v_val_2452_, 2);
lean_dec_ref_known(v_tc_x3f_2446_, 1);
v_val_2453_ = lean_ctor_get(v_a_2440_, 0);
lean_inc(v_val_2453_);
lean_dec_ref_known(v_a_2440_, 1);
v___x_2454_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_2453_, v_val_2452_);
if (v___x_2454_ == 0)
{
lean_del_object(v___x_2442_);
v___y_2433_ = v_val_2452_;
v___y_2434_ = v___x_2454_;
goto v___jp_2432_;
}
else
{
lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2459_; 
lean_dec(v_val_2452_);
lean_dec_ref(v_rootToolchainFile_2284_);
lean_dec(v_lakeArgs_x3f_2276_);
lean_dec_ref(v_lakeEnv_2275_);
v___x_2455_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15));
lean_inc_ref(v_a_2237_);
v___x_2456_ = lean_apply_2(v_a_2237_, v___x_2455_, lean_box(0));
v___x_2457_ = lean_box(0);
if (v_isShared_2443_ == 0)
{
lean_ctor_set(v___x_2442_, 0, v___x_2457_);
v___x_2459_ = v___x_2442_;
goto v_reusejp_2458_;
}
else
{
lean_object* v_reuseFailAlloc_2460_; 
v_reuseFailAlloc_2460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2460_, 0, v___x_2457_);
v___x_2459_ = v_reuseFailAlloc_2460_;
goto v_reusejp_2458_;
}
v_reusejp_2458_:
{
return v___x_2459_;
}
}
}
}
else
{
lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2464_; 
lean_dec(v_tc_x3f_2446_);
lean_dec(v_a_2440_);
lean_dec_ref(v_rootToolchainFile_2284_);
lean_dec(v_lakeArgs_x3f_2276_);
lean_dec_ref(v_lakeEnv_2275_);
v___x_2461_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__17));
lean_inc_ref(v_a_2237_);
v___x_2462_ = lean_apply_2(v_a_2237_, v___x_2461_, lean_box(0));
if (v_isShared_2443_ == 0)
{
lean_ctor_set(v___x_2442_, 0, v___x_2462_);
v___x_2464_ = v___x_2442_;
goto v_reusejp_2463_;
}
else
{
lean_object* v_reuseFailAlloc_2465_; 
v_reuseFailAlloc_2465_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2465_, 0, v___x_2462_);
v___x_2464_ = v_reuseFailAlloc_2465_;
goto v_reusejp_2463_;
}
v_reusejp_2463_:
{
return v___x_2464_;
}
}
}
else
{
lean_del_object(v___x_2442_);
lean_dec(v_a_2440_);
lean_dec_ref(v_rootToolchainFile_2284_);
lean_dec(v_lakeArgs_x3f_2276_);
lean_dec_ref(v_lakeEnv_2275_);
if (lean_obj_tag(v_tc_x3f_2446_) == 1)
{
if (v_fixed_2448_ == 0)
{
lean_object* v_val_2466_; lean_object* v___x_2467_; 
v_val_2466_ = lean_ctor_get(v_tc_x3f_2446_, 0);
lean_inc(v_val_2466_);
lean_dec_ref_known(v_tc_x3f_2446_, 1);
v___x_2467_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_2267_ = v_val_2466_;
v___y_2268_ = v___x_2450_;
v___y_2269_ = v_clashes_2447_;
v___y_2270_ = v_src_2445_;
v___y_2271_ = v___x_2449_;
v___y_2272_ = v___x_2467_;
goto v___jp_2266_;
}
else
{
lean_object* v_val_2468_; lean_object* v___x_2469_; 
v_val_2468_ = lean_ctor_get(v_tc_x3f_2446_, 0);
lean_inc(v_val_2468_);
lean_dec_ref_known(v_tc_x3f_2446_, 1);
v___x_2469_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_2267_ = v_val_2468_;
v___y_2268_ = v___x_2450_;
v___y_2269_ = v_clashes_2447_;
v___y_2270_ = v_src_2445_;
v___y_2271_ = v___x_2449_;
v___y_2272_ = v___x_2469_;
goto v___jp_2266_;
}
}
else
{
lean_object* v___x_2470_; 
lean_dec(v_tc_x3f_2446_);
lean_dec(v_src_2445_);
v___x_2470_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__18));
v___y_2246_ = v_clashes_2447_;
v___y_2247_ = v___x_2449_;
v___y_2248_ = v___x_2470_;
goto v___jp_2245_;
}
}
}
}
}
else
{
lean_object* v_a_2493_; lean_object* v___x_2495_; uint8_t v_isShared_2496_; uint8_t v_isSharedCheck_2505_; 
lean_dec_ref(v_rootToolchainFile_2284_);
lean_dec_ref(v_config_2282_);
lean_dec_ref(v_dir_2281_);
lean_dec(v_baseName_2280_);
lean_dec(v_lakeArgs_x3f_2276_);
lean_dec_ref(v_lakeEnv_2275_);
v_a_2493_ = lean_ctor_get(v___x_2439_, 0);
v_isSharedCheck_2505_ = !lean_is_exclusive(v___x_2439_);
if (v_isSharedCheck_2505_ == 0)
{
v___x_2495_ = v___x_2439_;
v_isShared_2496_ = v_isSharedCheck_2505_;
goto v_resetjp_2494_;
}
else
{
lean_inc(v_a_2493_);
lean_dec(v___x_2439_);
v___x_2495_ = lean_box(0);
v_isShared_2496_ = v_isSharedCheck_2505_;
goto v_resetjp_2494_;
}
v_resetjp_2494_:
{
lean_object* v___x_2497_; uint8_t v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2503_; 
v___x_2497_ = lean_io_error_to_string(v_a_2493_);
v___x_2498_ = 3;
v___x_2499_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2499_, 0, v___x_2497_);
lean_ctor_set_uint8(v___x_2499_, sizeof(void*)*1, v___x_2498_);
lean_inc_ref(v_a_2237_);
v___x_2500_ = lean_apply_2(v_a_2237_, v___x_2499_, lean_box(0));
v___x_2501_ = lean_box(0);
if (v_isShared_2496_ == 0)
{
lean_ctor_set(v___x_2495_, 0, v___x_2501_);
v___x_2503_ = v___x_2495_;
goto v_reusejp_2502_;
}
else
{
lean_object* v_reuseFailAlloc_2504_; 
v_reuseFailAlloc_2504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2504_, 0, v___x_2501_);
v___x_2503_ = v_reuseFailAlloc_2504_;
goto v_reusejp_2502_;
}
v_reusejp_2502_:
{
return v___x_2503_;
}
}
}
v___jp_2239_:
{
uint8_t v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; 
v___x_2241_ = 2;
v___x_2242_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2242_, 0, v___y_2240_);
lean_ctor_set_uint8(v___x_2242_, sizeof(void*)*1, v___x_2241_);
lean_inc_ref(v_a_2237_);
v___x_2243_ = lean_apply_2(v_a_2237_, v___x_2242_, lean_box(0));
v___x_2244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2244_, 0, v___x_2243_);
return v___x_2244_;
}
v___jp_2245_:
{
size_t v___x_2249_; size_t v___x_2250_; lean_object* v___x_2251_; 
v___x_2249_ = ((size_t)0ULL);
v___x_2250_ = lean_usize_of_nat(v___y_2247_);
v___x_2251_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___y_2247_, v___y_2246_, v___x_2249_, v___x_2250_, v___y_2248_);
lean_dec_ref(v___y_2246_);
lean_dec(v___y_2247_);
v___y_2240_ = v___x_2251_;
goto v___jp_2239_;
}
v___jp_2252_:
{
lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; 
lean_inc_ref(v___y_2253_);
v___x_2260_ = lean_string_append(v___y_2253_, v___y_2259_);
lean_dec_ref(v___y_2259_);
v___x_2261_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_2262_ = lean_string_append(v___x_2260_, v___x_2261_);
v___x_2263_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_2257_, v___y_2254_);
v___x_2264_ = lean_string_append(v___x_2262_, v___x_2263_);
lean_dec_ref(v___x_2263_);
v___x_2265_ = lean_string_append(v___x_2264_, v___y_2256_);
if (v___y_2254_ == 0)
{
lean_dec(v___y_2258_);
lean_dec_ref(v___y_2255_);
v___y_2240_ = v___x_2265_;
goto v___jp_2239_;
}
else
{
v___y_2246_ = v___y_2255_;
v___y_2247_ = v___y_2258_;
v___y_2248_ = v___x_2265_;
goto v___jp_2245_;
}
}
v___jp_2266_:
{
lean_object* v___x_2273_; lean_object* v_toString_2274_; 
v___x_2273_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__0));
v_toString_2274_ = lean_ctor_get(v___y_2267_, 0);
lean_inc_ref(v_toString_2274_);
lean_dec_ref(v___y_2267_);
v___y_2253_ = v___x_2273_;
v___y_2254_ = v___y_2268_;
v___y_2255_ = v___y_2269_;
v___y_2256_ = v___y_2272_;
v___y_2257_ = v___y_2270_;
v___y_2258_ = v___y_2271_;
v___y_2259_ = v_toString_2274_;
goto v___jp_2252_;
}
v___jp_2285_:
{
lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; uint8_t v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; 
lean_inc_ref(v___y_2287_);
v___x_2290_ = lean_string_append(v___y_2287_, v___y_2289_);
v___x_2291_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_2292_ = lean_string_append(v___x_2290_, v___x_2291_);
v___x_2293_ = 1;
v___x_2294_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2294_, 0, v___x_2292_);
lean_ctor_set_uint8(v___x_2294_, sizeof(void*)*1, v___x_2293_);
lean_inc_ref(v_a_2237_);
v___x_2295_ = lean_apply_2(v_a_2237_, v___x_2294_, lean_box(0));
v___x_2296_ = l_IO_FS_writeFile(v_rootToolchainFile_2284_, v___y_2289_);
lean_dec_ref(v_rootToolchainFile_2284_);
if (lean_obj_tag(v___x_2296_) == 0)
{
lean_dec_ref_known(v___x_2296_, 1);
if (lean_obj_tag(v_lakeArgs_x3f_2276_) == 1)
{
lean_object* v_elan_x3f_2297_; 
v_elan_x3f_2297_ = lean_ctor_get(v_lakeEnv_2275_, 2);
if (lean_obj_tag(v_elan_x3f_2297_) == 1)
{
lean_object* v_val_2298_; lean_object* v_val_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v_elan_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; 
v_val_2298_ = lean_ctor_get(v_lakeArgs_x3f_2276_, 0);
lean_inc(v_val_2298_);
lean_dec_ref_known(v_lakeArgs_x3f_2276_, 1);
v_val_2299_ = lean_ctor_get(v_elan_x3f_2297_, 0);
v___x_2300_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2));
lean_inc_ref(v_a_2237_);
v___x_2301_ = lean_apply_2(v_a_2237_, v___x_2300_, lean_box(0));
v___x_2302_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3));
v_elan_2303_ = lean_ctor_get(v_val_2299_, 1);
lean_inc_ref(v_elan_2303_);
v___x_2304_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6));
v___x_2305_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8);
v___x_2306_ = lean_array_push(v___x_2305_, v___y_2289_);
v___x_2307_ = lean_array_push(v___x_2306_, v___x_2304_);
v___x_2308_ = l_Array_append___redArg(v___x_2307_, v_val_2298_);
lean_dec(v_val_2298_);
v___x_2309_ = lean_box(0);
v___x_2310_ = l_Lake_Env_noToolchainVars(v_lakeEnv_2275_);
v___x_2311_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_2311_, 0, v___x_2302_);
lean_ctor_set(v___x_2311_, 1, v_elan_2303_);
lean_ctor_set(v___x_2311_, 2, v___x_2308_);
lean_ctor_set(v___x_2311_, 3, v___x_2309_);
lean_ctor_set(v___x_2311_, 4, v___x_2310_);
lean_ctor_set_uint8(v___x_2311_, sizeof(void*)*5, v___y_2286_);
lean_ctor_set_uint8(v___x_2311_, sizeof(void*)*5 + 1, v___y_2288_);
v___x_2312_ = lean_io_process_spawn(v___x_2311_);
if (lean_obj_tag(v___x_2312_) == 0)
{
lean_object* v_a_2313_; lean_object* v___x_2314_; 
v_a_2313_ = lean_ctor_get(v___x_2312_, 0);
lean_inc(v_a_2313_);
lean_dec_ref_known(v___x_2312_, 1);
v___x_2314_ = lean_io_process_child_wait(v___x_2302_, v_a_2313_);
lean_dec(v_a_2313_);
if (lean_obj_tag(v___x_2314_) == 0)
{
lean_object* v_a_2315_; uint32_t v___x_2316_; uint8_t v___x_2317_; uint32_t v___x_2318_; lean_object* v___x_2319_; 
v_a_2315_ = lean_ctor_get(v___x_2314_, 0);
lean_inc(v_a_2315_);
lean_dec_ref_known(v___x_2314_, 1);
v___x_2316_ = lean_unbox_uint32(v_a_2315_);
lean_dec(v_a_2315_);
v___x_2317_ = lean_uint32_to_uint8(v___x_2316_);
v___x_2318_ = 2000;
v___x_2319_ = lean_io_exit(v___x_2317_, v___x_2318_);
if (lean_obj_tag(v___x_2319_) == 0)
{
lean_object* v_a_2320_; lean_object* v___x_2322_; uint8_t v_isShared_2323_; uint8_t v_isSharedCheck_2327_; 
v_a_2320_ = lean_ctor_get(v___x_2319_, 0);
v_isSharedCheck_2327_ = !lean_is_exclusive(v___x_2319_);
if (v_isSharedCheck_2327_ == 0)
{
v___x_2322_ = v___x_2319_;
v_isShared_2323_ = v_isSharedCheck_2327_;
goto v_resetjp_2321_;
}
else
{
lean_inc(v_a_2320_);
lean_dec(v___x_2319_);
v___x_2322_ = lean_box(0);
v_isShared_2323_ = v_isSharedCheck_2327_;
goto v_resetjp_2321_;
}
v_resetjp_2321_:
{
lean_object* v___x_2325_; 
if (v_isShared_2323_ == 0)
{
v___x_2325_ = v___x_2322_;
goto v_reusejp_2324_;
}
else
{
lean_object* v_reuseFailAlloc_2326_; 
v_reuseFailAlloc_2326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2326_, 0, v_a_2320_);
v___x_2325_ = v_reuseFailAlloc_2326_;
goto v_reusejp_2324_;
}
v_reusejp_2324_:
{
return v___x_2325_;
}
}
}
else
{
lean_object* v_a_2328_; lean_object* v___x_2330_; uint8_t v_isShared_2331_; uint8_t v_isSharedCheck_2340_; 
v_a_2328_ = lean_ctor_get(v___x_2319_, 0);
v_isSharedCheck_2340_ = !lean_is_exclusive(v___x_2319_);
if (v_isSharedCheck_2340_ == 0)
{
v___x_2330_ = v___x_2319_;
v_isShared_2331_ = v_isSharedCheck_2340_;
goto v_resetjp_2329_;
}
else
{
lean_inc(v_a_2328_);
lean_dec(v___x_2319_);
v___x_2330_ = lean_box(0);
v_isShared_2331_ = v_isSharedCheck_2340_;
goto v_resetjp_2329_;
}
v_resetjp_2329_:
{
lean_object* v___x_2332_; uint8_t v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2338_; 
v___x_2332_ = lean_io_error_to_string(v_a_2328_);
v___x_2333_ = 3;
v___x_2334_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2334_, 0, v___x_2332_);
lean_ctor_set_uint8(v___x_2334_, sizeof(void*)*1, v___x_2333_);
lean_inc_ref(v_a_2237_);
v___x_2335_ = lean_apply_2(v_a_2237_, v___x_2334_, lean_box(0));
v___x_2336_ = lean_box(0);
if (v_isShared_2331_ == 0)
{
lean_ctor_set(v___x_2330_, 0, v___x_2336_);
v___x_2338_ = v___x_2330_;
goto v_reusejp_2337_;
}
else
{
lean_object* v_reuseFailAlloc_2339_; 
v_reuseFailAlloc_2339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2339_, 0, v___x_2336_);
v___x_2338_ = v_reuseFailAlloc_2339_;
goto v_reusejp_2337_;
}
v_reusejp_2337_:
{
return v___x_2338_;
}
}
}
}
else
{
lean_object* v_a_2341_; lean_object* v___x_2343_; uint8_t v_isShared_2344_; uint8_t v_isSharedCheck_2353_; 
v_a_2341_ = lean_ctor_get(v___x_2314_, 0);
v_isSharedCheck_2353_ = !lean_is_exclusive(v___x_2314_);
if (v_isSharedCheck_2353_ == 0)
{
v___x_2343_ = v___x_2314_;
v_isShared_2344_ = v_isSharedCheck_2353_;
goto v_resetjp_2342_;
}
else
{
lean_inc(v_a_2341_);
lean_dec(v___x_2314_);
v___x_2343_ = lean_box(0);
v_isShared_2344_ = v_isSharedCheck_2353_;
goto v_resetjp_2342_;
}
v_resetjp_2342_:
{
lean_object* v___x_2345_; uint8_t v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2351_; 
v___x_2345_ = lean_io_error_to_string(v_a_2341_);
v___x_2346_ = 3;
v___x_2347_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2347_, 0, v___x_2345_);
lean_ctor_set_uint8(v___x_2347_, sizeof(void*)*1, v___x_2346_);
lean_inc_ref(v_a_2237_);
v___x_2348_ = lean_apply_2(v_a_2237_, v___x_2347_, lean_box(0));
v___x_2349_ = lean_box(0);
if (v_isShared_2344_ == 0)
{
lean_ctor_set(v___x_2343_, 0, v___x_2349_);
v___x_2351_ = v___x_2343_;
goto v_reusejp_2350_;
}
else
{
lean_object* v_reuseFailAlloc_2352_; 
v_reuseFailAlloc_2352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2352_, 0, v___x_2349_);
v___x_2351_ = v_reuseFailAlloc_2352_;
goto v_reusejp_2350_;
}
v_reusejp_2350_:
{
return v___x_2351_;
}
}
}
}
else
{
lean_object* v_a_2354_; lean_object* v___x_2356_; uint8_t v_isShared_2357_; uint8_t v_isSharedCheck_2366_; 
v_a_2354_ = lean_ctor_get(v___x_2312_, 0);
v_isSharedCheck_2366_ = !lean_is_exclusive(v___x_2312_);
if (v_isSharedCheck_2366_ == 0)
{
v___x_2356_ = v___x_2312_;
v_isShared_2357_ = v_isSharedCheck_2366_;
goto v_resetjp_2355_;
}
else
{
lean_inc(v_a_2354_);
lean_dec(v___x_2312_);
v___x_2356_ = lean_box(0);
v_isShared_2357_ = v_isSharedCheck_2366_;
goto v_resetjp_2355_;
}
v_resetjp_2355_:
{
lean_object* v___x_2358_; uint8_t v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2364_; 
v___x_2358_ = lean_io_error_to_string(v_a_2354_);
v___x_2359_ = 3;
v___x_2360_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2360_, 0, v___x_2358_);
lean_ctor_set_uint8(v___x_2360_, sizeof(void*)*1, v___x_2359_);
lean_inc_ref(v_a_2237_);
v___x_2361_ = lean_apply_2(v_a_2237_, v___x_2360_, lean_box(0));
v___x_2362_ = lean_box(0);
if (v_isShared_2357_ == 0)
{
lean_ctor_set(v___x_2356_, 0, v___x_2362_);
v___x_2364_ = v___x_2356_;
goto v_reusejp_2363_;
}
else
{
lean_object* v_reuseFailAlloc_2365_; 
v_reuseFailAlloc_2365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2365_, 0, v___x_2362_);
v___x_2364_ = v_reuseFailAlloc_2365_;
goto v_reusejp_2363_;
}
v_reusejp_2363_:
{
return v___x_2364_;
}
}
}
}
else
{
lean_object* v___x_2367_; lean_object* v___x_2368_; uint8_t v___x_2369_; uint32_t v___x_2370_; lean_object* v___x_2371_; 
lean_dec_ref_known(v_lakeArgs_x3f_2276_, 1);
lean_dec_ref(v___y_2289_);
lean_dec_ref(v_lakeEnv_2275_);
v___x_2367_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10));
lean_inc_ref(v_a_2237_);
v___x_2368_ = lean_apply_2(v_a_2237_, v___x_2367_, lean_box(0));
v___x_2369_ = 4;
v___x_2370_ = 2000;
v___x_2371_ = lean_io_exit(v___x_2369_, v___x_2370_);
if (lean_obj_tag(v___x_2371_) == 0)
{
lean_object* v_a_2372_; lean_object* v___x_2374_; uint8_t v_isShared_2375_; uint8_t v_isSharedCheck_2379_; 
v_a_2372_ = lean_ctor_get(v___x_2371_, 0);
v_isSharedCheck_2379_ = !lean_is_exclusive(v___x_2371_);
if (v_isSharedCheck_2379_ == 0)
{
v___x_2374_ = v___x_2371_;
v_isShared_2375_ = v_isSharedCheck_2379_;
goto v_resetjp_2373_;
}
else
{
lean_inc(v_a_2372_);
lean_dec(v___x_2371_);
v___x_2374_ = lean_box(0);
v_isShared_2375_ = v_isSharedCheck_2379_;
goto v_resetjp_2373_;
}
v_resetjp_2373_:
{
lean_object* v___x_2377_; 
if (v_isShared_2375_ == 0)
{
v___x_2377_ = v___x_2374_;
goto v_reusejp_2376_;
}
else
{
lean_object* v_reuseFailAlloc_2378_; 
v_reuseFailAlloc_2378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2378_, 0, v_a_2372_);
v___x_2377_ = v_reuseFailAlloc_2378_;
goto v_reusejp_2376_;
}
v_reusejp_2376_:
{
return v___x_2377_;
}
}
}
else
{
lean_object* v_a_2380_; lean_object* v___x_2382_; uint8_t v_isShared_2383_; uint8_t v_isSharedCheck_2392_; 
v_a_2380_ = lean_ctor_get(v___x_2371_, 0);
v_isSharedCheck_2392_ = !lean_is_exclusive(v___x_2371_);
if (v_isSharedCheck_2392_ == 0)
{
v___x_2382_ = v___x_2371_;
v_isShared_2383_ = v_isSharedCheck_2392_;
goto v_resetjp_2381_;
}
else
{
lean_inc(v_a_2380_);
lean_dec(v___x_2371_);
v___x_2382_ = lean_box(0);
v_isShared_2383_ = v_isSharedCheck_2392_;
goto v_resetjp_2381_;
}
v_resetjp_2381_:
{
lean_object* v___x_2384_; uint8_t v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2390_; 
v___x_2384_ = lean_io_error_to_string(v_a_2380_);
v___x_2385_ = 3;
v___x_2386_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2386_, 0, v___x_2384_);
lean_ctor_set_uint8(v___x_2386_, sizeof(void*)*1, v___x_2385_);
lean_inc_ref(v_a_2237_);
v___x_2387_ = lean_apply_2(v_a_2237_, v___x_2386_, lean_box(0));
v___x_2388_ = lean_box(0);
if (v_isShared_2383_ == 0)
{
lean_ctor_set(v___x_2382_, 0, v___x_2388_);
v___x_2390_ = v___x_2382_;
goto v_reusejp_2389_;
}
else
{
lean_object* v_reuseFailAlloc_2391_; 
v_reuseFailAlloc_2391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2391_, 0, v___x_2388_);
v___x_2390_ = v_reuseFailAlloc_2391_;
goto v_reusejp_2389_;
}
v_reusejp_2389_:
{
return v___x_2390_;
}
}
}
}
}
else
{
lean_object* v___x_2393_; lean_object* v___x_2394_; uint8_t v___x_2395_; uint32_t v___x_2396_; lean_object* v___x_2397_; 
lean_dec_ref(v___y_2289_);
lean_dec(v_lakeArgs_x3f_2276_);
lean_dec_ref(v_lakeEnv_2275_);
v___x_2393_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12));
lean_inc_ref(v_a_2237_);
v___x_2394_ = lean_apply_2(v_a_2237_, v___x_2393_, lean_box(0));
v___x_2395_ = 4;
v___x_2396_ = 2000;
v___x_2397_ = lean_io_exit(v___x_2395_, v___x_2396_);
if (lean_obj_tag(v___x_2397_) == 0)
{
lean_object* v_a_2398_; lean_object* v___x_2400_; uint8_t v_isShared_2401_; uint8_t v_isSharedCheck_2405_; 
v_a_2398_ = lean_ctor_get(v___x_2397_, 0);
v_isSharedCheck_2405_ = !lean_is_exclusive(v___x_2397_);
if (v_isSharedCheck_2405_ == 0)
{
v___x_2400_ = v___x_2397_;
v_isShared_2401_ = v_isSharedCheck_2405_;
goto v_resetjp_2399_;
}
else
{
lean_inc(v_a_2398_);
lean_dec(v___x_2397_);
v___x_2400_ = lean_box(0);
v_isShared_2401_ = v_isSharedCheck_2405_;
goto v_resetjp_2399_;
}
v_resetjp_2399_:
{
lean_object* v___x_2403_; 
if (v_isShared_2401_ == 0)
{
v___x_2403_ = v___x_2400_;
goto v_reusejp_2402_;
}
else
{
lean_object* v_reuseFailAlloc_2404_; 
v_reuseFailAlloc_2404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2404_, 0, v_a_2398_);
v___x_2403_ = v_reuseFailAlloc_2404_;
goto v_reusejp_2402_;
}
v_reusejp_2402_:
{
return v___x_2403_;
}
}
}
else
{
lean_object* v_a_2406_; lean_object* v___x_2408_; uint8_t v_isShared_2409_; uint8_t v_isSharedCheck_2418_; 
v_a_2406_ = lean_ctor_get(v___x_2397_, 0);
v_isSharedCheck_2418_ = !lean_is_exclusive(v___x_2397_);
if (v_isSharedCheck_2418_ == 0)
{
v___x_2408_ = v___x_2397_;
v_isShared_2409_ = v_isSharedCheck_2418_;
goto v_resetjp_2407_;
}
else
{
lean_inc(v_a_2406_);
lean_dec(v___x_2397_);
v___x_2408_ = lean_box(0);
v_isShared_2409_ = v_isSharedCheck_2418_;
goto v_resetjp_2407_;
}
v_resetjp_2407_:
{
lean_object* v___x_2410_; uint8_t v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2416_; 
v___x_2410_ = lean_io_error_to_string(v_a_2406_);
v___x_2411_ = 3;
v___x_2412_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2412_, 0, v___x_2410_);
lean_ctor_set_uint8(v___x_2412_, sizeof(void*)*1, v___x_2411_);
lean_inc_ref(v_a_2237_);
v___x_2413_ = lean_apply_2(v_a_2237_, v___x_2412_, lean_box(0));
v___x_2414_ = lean_box(0);
if (v_isShared_2409_ == 0)
{
lean_ctor_set(v___x_2408_, 0, v___x_2414_);
v___x_2416_ = v___x_2408_;
goto v_reusejp_2415_;
}
else
{
lean_object* v_reuseFailAlloc_2417_; 
v_reuseFailAlloc_2417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2417_, 0, v___x_2414_);
v___x_2416_ = v_reuseFailAlloc_2417_;
goto v_reusejp_2415_;
}
v_reusejp_2415_:
{
return v___x_2416_;
}
}
}
}
}
else
{
lean_object* v_a_2419_; lean_object* v___x_2421_; uint8_t v_isShared_2422_; uint8_t v_isSharedCheck_2431_; 
lean_dec_ref(v___y_2289_);
lean_dec(v_lakeArgs_x3f_2276_);
lean_dec_ref(v_lakeEnv_2275_);
v_a_2419_ = lean_ctor_get(v___x_2296_, 0);
v_isSharedCheck_2431_ = !lean_is_exclusive(v___x_2296_);
if (v_isSharedCheck_2431_ == 0)
{
v___x_2421_ = v___x_2296_;
v_isShared_2422_ = v_isSharedCheck_2431_;
goto v_resetjp_2420_;
}
else
{
lean_inc(v_a_2419_);
lean_dec(v___x_2296_);
v___x_2421_ = lean_box(0);
v_isShared_2422_ = v_isSharedCheck_2431_;
goto v_resetjp_2420_;
}
v_resetjp_2420_:
{
lean_object* v___x_2423_; uint8_t v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2429_; 
v___x_2423_ = lean_io_error_to_string(v_a_2419_);
v___x_2424_ = 3;
v___x_2425_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2425_, 0, v___x_2423_);
lean_ctor_set_uint8(v___x_2425_, sizeof(void*)*1, v___x_2424_);
lean_inc_ref(v_a_2237_);
v___x_2426_ = lean_apply_2(v_a_2237_, v___x_2425_, lean_box(0));
v___x_2427_ = lean_box(0);
if (v_isShared_2422_ == 0)
{
lean_ctor_set(v___x_2421_, 0, v___x_2427_);
v___x_2429_ = v___x_2421_;
goto v_reusejp_2428_;
}
else
{
lean_object* v_reuseFailAlloc_2430_; 
v_reuseFailAlloc_2430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2430_, 0, v___x_2427_);
v___x_2429_ = v_reuseFailAlloc_2430_;
goto v_reusejp_2428_;
}
v_reusejp_2428_:
{
return v___x_2429_;
}
}
}
}
v___jp_2432_:
{
uint8_t v___x_2435_; lean_object* v___x_2436_; lean_object* v_toString_2437_; 
v___x_2435_ = 1;
v___x_2436_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13));
v_toString_2437_ = lean_ctor_get(v___y_2433_, 0);
lean_inc_ref(v_toString_2437_);
lean_dec_ref(v___y_2433_);
v___y_2286_ = v___x_2435_;
v___y_2287_ = v___x_2436_;
v___y_2288_ = v___y_2434_;
v___y_2289_ = v_toString_2437_;
goto v___jp_2285_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___boxed(lean_object* v_ws_2506_, lean_object* v_rootDeps_2507_, lean_object* v_a_2508_, lean_object* v_a_2509_){
_start:
{
lean_object* v_res_2510_; 
v_res_2510_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain(v_ws_2506_, v_rootDeps_2507_, v_a_2508_);
lean_dec_ref(v_a_2508_);
lean_dec_ref(v_rootDeps_2507_);
return v_res_2510_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep(lean_object* v_pkg_2511_, lean_object* v_dep_2512_, lean_object* v_ws_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_){
_start:
{
lean_object* v___x_2517_; 
v___x_2517_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_2513_, v_pkg_2511_, v_dep_2512_, v_a_2514_, v_a_2515_);
if (lean_obj_tag(v___x_2517_) == 0)
{
lean_object* v_a_2518_; lean_object* v_fst_2519_; lean_object* v_snd_2520_; lean_object* v___x_2521_; 
v_a_2518_ = lean_ctor_get(v___x_2517_, 0);
lean_inc(v_a_2518_);
lean_dec_ref_known(v___x_2517_, 1);
v_fst_2519_ = lean_ctor_get(v_a_2518_, 0);
lean_inc_n(v_fst_2519_, 2);
v_snd_2520_ = lean_ctor_get(v_a_2518_, 1);
lean_inc(v_snd_2520_);
lean_dec(v_a_2518_);
v___x_2521_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v_fst_2519_, v_snd_2520_, v_a_2515_);
if (lean_obj_tag(v___x_2521_) == 0)
{
lean_object* v_a_2522_; lean_object* v___x_2524_; uint8_t v_isShared_2525_; uint8_t v_isSharedCheck_2538_; 
v_a_2522_ = lean_ctor_get(v___x_2521_, 0);
v_isSharedCheck_2538_ = !lean_is_exclusive(v___x_2521_);
if (v_isSharedCheck_2538_ == 0)
{
v___x_2524_ = v___x_2521_;
v_isShared_2525_ = v_isSharedCheck_2538_;
goto v_resetjp_2523_;
}
else
{
lean_inc(v_a_2522_);
lean_dec(v___x_2521_);
v___x_2524_ = lean_box(0);
v_isShared_2525_ = v_isSharedCheck_2538_;
goto v_resetjp_2523_;
}
v_resetjp_2523_:
{
lean_object* v_snd_2526_; lean_object* v___x_2528_; uint8_t v_isShared_2529_; uint8_t v_isSharedCheck_2536_; 
v_snd_2526_ = lean_ctor_get(v_a_2522_, 1);
v_isSharedCheck_2536_ = !lean_is_exclusive(v_a_2522_);
if (v_isSharedCheck_2536_ == 0)
{
lean_object* v_unused_2537_; 
v_unused_2537_ = lean_ctor_get(v_a_2522_, 0);
lean_dec(v_unused_2537_);
v___x_2528_ = v_a_2522_;
v_isShared_2529_ = v_isSharedCheck_2536_;
goto v_resetjp_2527_;
}
else
{
lean_inc(v_snd_2526_);
lean_dec(v_a_2522_);
v___x_2528_ = lean_box(0);
v_isShared_2529_ = v_isSharedCheck_2536_;
goto v_resetjp_2527_;
}
v_resetjp_2527_:
{
lean_object* v___x_2531_; 
if (v_isShared_2529_ == 0)
{
lean_ctor_set(v___x_2528_, 0, v_fst_2519_);
v___x_2531_ = v___x_2528_;
goto v_reusejp_2530_;
}
else
{
lean_object* v_reuseFailAlloc_2535_; 
v_reuseFailAlloc_2535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2535_, 0, v_fst_2519_);
lean_ctor_set(v_reuseFailAlloc_2535_, 1, v_snd_2526_);
v___x_2531_ = v_reuseFailAlloc_2535_;
goto v_reusejp_2530_;
}
v_reusejp_2530_:
{
lean_object* v___x_2533_; 
if (v_isShared_2525_ == 0)
{
lean_ctor_set(v___x_2524_, 0, v___x_2531_);
v___x_2533_ = v___x_2524_;
goto v_reusejp_2532_;
}
else
{
lean_object* v_reuseFailAlloc_2534_; 
v_reuseFailAlloc_2534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2534_, 0, v___x_2531_);
v___x_2533_ = v_reuseFailAlloc_2534_;
goto v_reusejp_2532_;
}
v_reusejp_2532_:
{
return v___x_2533_;
}
}
}
}
}
else
{
lean_object* v_a_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2546_; 
lean_dec(v_fst_2519_);
v_a_2539_ = lean_ctor_get(v___x_2521_, 0);
v_isSharedCheck_2546_ = !lean_is_exclusive(v___x_2521_);
if (v_isSharedCheck_2546_ == 0)
{
v___x_2541_ = v___x_2521_;
v_isShared_2542_ = v_isSharedCheck_2546_;
goto v_resetjp_2540_;
}
else
{
lean_inc(v_a_2539_);
lean_dec(v___x_2521_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2546_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v___x_2544_; 
if (v_isShared_2542_ == 0)
{
v___x_2544_ = v___x_2541_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v_a_2539_);
v___x_2544_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
return v___x_2544_;
}
}
}
}
else
{
return v___x_2517_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep___boxed(lean_object* v_pkg_2547_, lean_object* v_dep_2548_, lean_object* v_ws_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_){
_start:
{
lean_object* v_res_2553_; 
v_res_2553_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_updateAndAddDep(v_pkg_2547_, v_dep_2548_, v_ws_2549_, v_a_2550_, v_a_2551_);
lean_dec_ref(v_a_2551_);
return v_res_2553_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(lean_object* v___y_2554_, lean_object* v_ws_2555_, lean_object* v_pkg_2556_, lean_object* v_dep_2557_, lean_object* v_a_2558_){
_start:
{
uint8_t v___y_2561_; lean_object* v___y_2562_; lean_object* v_name_2592_; lean_object* v___x_2593_; 
v_name_2592_ = lean_ctor_get(v_dep_2557_, 0);
v___x_2593_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_2558_, v_name_2592_);
if (lean_obj_tag(v___x_2593_) == 1)
{
lean_object* v_val_2594_; lean_object* v_lakeEnv_2595_; lean_object* v_packages_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v_config_2599_; lean_object* v_dir_2600_; lean_object* v_toWorkspaceConfig_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; 
lean_dec_ref(v_dep_2557_);
lean_dec_ref(v_pkg_2556_);
v_val_2594_ = lean_ctor_get(v___x_2593_, 0);
lean_inc(v_val_2594_);
lean_dec_ref_known(v___x_2593_, 1);
v_lakeEnv_2595_ = lean_ctor_get(v_ws_2555_, 0);
lean_inc_ref(v_lakeEnv_2595_);
v_packages_2596_ = lean_ctor_get(v_ws_2555_, 4);
lean_inc_ref(v_packages_2596_);
lean_dec_ref(v_ws_2555_);
v___x_2597_ = lean_unsigned_to_nat(0u);
v___x_2598_ = lean_array_fget(v_packages_2596_, v___x_2597_);
lean_dec_ref(v_packages_2596_);
v_config_2599_ = lean_ctor_get(v___x_2598_, 6);
lean_inc_ref(v_config_2599_);
v_dir_2600_ = lean_ctor_get(v___x_2598_, 4);
lean_inc_ref(v_dir_2600_);
lean_dec(v___x_2598_);
v_toWorkspaceConfig_2601_ = lean_ctor_get(v_config_2599_, 0);
lean_inc_ref(v_toWorkspaceConfig_2601_);
lean_dec_ref(v_config_2599_);
v___x_2602_ = l_System_FilePath_normalize(v_toWorkspaceConfig_2601_);
v___x_2603_ = l_Lake_PackageEntry_materialize(v_val_2594_, v_lakeEnv_2595_, v_dir_2600_, v___x_2602_, v___y_2554_);
lean_dec_ref(v_lakeEnv_2595_);
if (lean_obj_tag(v___x_2603_) == 0)
{
lean_object* v_a_2604_; lean_object* v___x_2606_; uint8_t v_isShared_2607_; uint8_t v_isSharedCheck_2612_; 
v_a_2604_ = lean_ctor_get(v___x_2603_, 0);
v_isSharedCheck_2612_ = !lean_is_exclusive(v___x_2603_);
if (v_isSharedCheck_2612_ == 0)
{
v___x_2606_ = v___x_2603_;
v_isShared_2607_ = v_isSharedCheck_2612_;
goto v_resetjp_2605_;
}
else
{
lean_inc(v_a_2604_);
lean_dec(v___x_2603_);
v___x_2606_ = lean_box(0);
v_isShared_2607_ = v_isSharedCheck_2612_;
goto v_resetjp_2605_;
}
v_resetjp_2605_:
{
lean_object* v___x_2608_; lean_object* v___x_2610_; 
v___x_2608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2608_, 0, v_a_2604_);
lean_ctor_set(v___x_2608_, 1, v_a_2558_);
if (v_isShared_2607_ == 0)
{
lean_ctor_set(v___x_2606_, 0, v___x_2608_);
v___x_2610_ = v___x_2606_;
goto v_reusejp_2609_;
}
else
{
lean_object* v_reuseFailAlloc_2611_; 
v_reuseFailAlloc_2611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2611_, 0, v___x_2608_);
v___x_2610_ = v_reuseFailAlloc_2611_;
goto v_reusejp_2609_;
}
v_reusejp_2609_:
{
return v___x_2610_;
}
}
}
else
{
lean_object* v_a_2613_; lean_object* v___x_2615_; uint8_t v_isShared_2616_; uint8_t v_isSharedCheck_2620_; 
lean_dec(v_a_2558_);
v_a_2613_ = lean_ctor_get(v___x_2603_, 0);
v_isSharedCheck_2620_ = !lean_is_exclusive(v___x_2603_);
if (v_isSharedCheck_2620_ == 0)
{
v___x_2615_ = v___x_2603_;
v_isShared_2616_ = v_isSharedCheck_2620_;
goto v_resetjp_2614_;
}
else
{
lean_inc(v_a_2613_);
lean_dec(v___x_2603_);
v___x_2615_ = lean_box(0);
v_isShared_2616_ = v_isSharedCheck_2620_;
goto v_resetjp_2614_;
}
v_resetjp_2614_:
{
lean_object* v___x_2618_; 
if (v_isShared_2616_ == 0)
{
v___x_2618_ = v___x_2615_;
goto v_reusejp_2617_;
}
else
{
lean_object* v_reuseFailAlloc_2619_; 
v_reuseFailAlloc_2619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2619_, 0, v_a_2613_);
v___x_2618_ = v_reuseFailAlloc_2619_;
goto v_reusejp_2617_;
}
v_reusejp_2617_:
{
return v___x_2618_;
}
}
}
}
else
{
lean_object* v_wsIdx_2621_; lean_object* v_relDir_2622_; uint8_t v___y_2624_; lean_object* v___x_2628_; uint8_t v___x_2629_; 
lean_dec(v___x_2593_);
v_wsIdx_2621_ = lean_ctor_get(v_pkg_2556_, 0);
lean_inc(v_wsIdx_2621_);
v_relDir_2622_ = lean_ctor_get(v_pkg_2556_, 5);
lean_inc_ref(v_relDir_2622_);
lean_dec_ref(v_pkg_2556_);
v___x_2628_ = lean_unsigned_to_nat(0u);
v___x_2629_ = lean_nat_dec_eq(v_wsIdx_2621_, v___x_2628_);
lean_dec(v_wsIdx_2621_);
if (v___x_2629_ == 0)
{
uint8_t v___x_2630_; 
v___x_2630_ = 1;
v___y_2624_ = v___x_2630_;
goto v___jp_2623_;
}
else
{
uint8_t v___x_2631_; 
v___x_2631_ = 0;
v___y_2624_ = v___x_2631_;
goto v___jp_2623_;
}
v___jp_2623_:
{
lean_object* v___x_2625_; uint8_t v___x_2626_; 
v___x_2625_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___closed__0));
v___x_2626_ = lean_string_dec_eq(v_relDir_2622_, v___x_2625_);
if (v___x_2626_ == 0)
{
lean_object* v___x_2627_; 
v___x_2627_ = l_Lake_joinRelative(v_relDir_2622_, v___x_2625_);
v___y_2561_ = v___y_2624_;
v___y_2562_ = v___x_2627_;
goto v___jp_2560_;
}
else
{
v___y_2561_ = v___y_2624_;
v___y_2562_ = v_relDir_2622_;
goto v___jp_2560_;
}
}
}
v___jp_2560_:
{
lean_object* v_lakeEnv_2563_; lean_object* v_packages_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v_config_2567_; lean_object* v_dir_2568_; lean_object* v_toWorkspaceConfig_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; 
v_lakeEnv_2563_ = lean_ctor_get(v_ws_2555_, 0);
lean_inc_ref(v_lakeEnv_2563_);
v_packages_2564_ = lean_ctor_get(v_ws_2555_, 4);
lean_inc_ref(v_packages_2564_);
lean_dec_ref(v_ws_2555_);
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
v___x_2571_ = l_Lake_Dependency_materialize(v_dep_2557_, v___y_2561_, v_lakeEnv_2563_, v_dir_2568_, v___x_2570_, v___y_2562_, v___y_2554_);
if (lean_obj_tag(v___x_2571_) == 0)
{
lean_object* v_a_2572_; lean_object* v___x_2574_; uint8_t v_isShared_2575_; uint8_t v_isSharedCheck_2583_; 
v_a_2572_ = lean_ctor_get(v___x_2571_, 0);
v_isSharedCheck_2583_ = !lean_is_exclusive(v___x_2571_);
if (v_isSharedCheck_2583_ == 0)
{
v___x_2574_ = v___x_2571_;
v_isShared_2575_ = v_isSharedCheck_2583_;
goto v_resetjp_2573_;
}
else
{
lean_inc(v_a_2572_);
lean_dec(v___x_2571_);
v___x_2574_ = lean_box(0);
v_isShared_2575_ = v_isSharedCheck_2583_;
goto v_resetjp_2573_;
}
v_resetjp_2573_:
{
lean_object* v_manifestEntry_2576_; lean_object* v_name_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2581_; 
v_manifestEntry_2576_ = lean_ctor_get(v_a_2572_, 4);
v_name_2577_ = lean_ctor_get(v_manifestEntry_2576_, 0);
lean_inc_ref(v_manifestEntry_2576_);
lean_inc(v_name_2577_);
v___x_2578_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_2577_, v_manifestEntry_2576_, v_a_2558_);
v___x_2579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2579_, 0, v_a_2572_);
lean_ctor_set(v___x_2579_, 1, v___x_2578_);
if (v_isShared_2575_ == 0)
{
lean_ctor_set(v___x_2574_, 0, v___x_2579_);
v___x_2581_ = v___x_2574_;
goto v_reusejp_2580_;
}
else
{
lean_object* v_reuseFailAlloc_2582_; 
v_reuseFailAlloc_2582_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2582_, 0, v___x_2579_);
v___x_2581_ = v_reuseFailAlloc_2582_;
goto v_reusejp_2580_;
}
v_reusejp_2580_:
{
return v___x_2581_;
}
}
}
else
{
lean_object* v_a_2584_; lean_object* v___x_2586_; uint8_t v_isShared_2587_; uint8_t v_isSharedCheck_2591_; 
lean_dec(v_a_2558_);
v_a_2584_ = lean_ctor_get(v___x_2571_, 0);
v_isSharedCheck_2591_ = !lean_is_exclusive(v___x_2571_);
if (v_isSharedCheck_2591_ == 0)
{
v___x_2586_ = v___x_2571_;
v_isShared_2587_ = v_isSharedCheck_2591_;
goto v_resetjp_2585_;
}
else
{
lean_inc(v_a_2584_);
lean_dec(v___x_2571_);
v___x_2586_ = lean_box(0);
v_isShared_2587_ = v_isSharedCheck_2591_;
goto v_resetjp_2585_;
}
v_resetjp_2585_:
{
lean_object* v___x_2589_; 
if (v_isShared_2587_ == 0)
{
v___x_2589_ = v___x_2586_;
goto v_reusejp_2588_;
}
else
{
lean_object* v_reuseFailAlloc_2590_; 
v_reuseFailAlloc_2590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2590_, 0, v_a_2584_);
v___x_2589_ = v_reuseFailAlloc_2590_;
goto v_reusejp_2588_;
}
v_reusejp_2588_:
{
return v___x_2589_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0___boxed(lean_object* v___y_2632_, lean_object* v_ws_2633_, lean_object* v_pkg_2634_, lean_object* v_dep_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_){
_start:
{
lean_object* v_res_2638_; 
v_res_2638_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(v___y_2632_, v_ws_2633_, v_pkg_2634_, v_dep_2635_, v_a_2636_);
lean_dec_ref(v___y_2632_);
return v_res_2638_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(lean_object* v___y_2639_, lean_object* v_dep_2640_, lean_object* v_a_2641_){
_start:
{
lean_object* v_manifestEntry_2643_; lean_object* v_pkgDir_2644_; lean_object* v_name_2645_; lean_object* v_manifestFile_x3f_2646_; lean_object* v___y_2648_; lean_object* v_fst_2649_; lean_object* v_snd_2650_; lean_object* v___y_2699_; lean_object* v___y_2700_; lean_object* v___y_2701_; lean_object* v_val_2702_; lean_object* v___y_2718_; 
v_manifestEntry_2643_ = lean_ctor_get(v_dep_2640_, 4);
v_pkgDir_2644_ = lean_ctor_get(v_dep_2640_, 0);
v_name_2645_ = lean_ctor_get(v_manifestEntry_2643_, 0);
v_manifestFile_x3f_2646_ = lean_ctor_get(v_manifestEntry_2643_, 3);
if (lean_obj_tag(v_manifestFile_x3f_2646_) == 0)
{
lean_object* v___x_2738_; lean_object* v___x_2739_; 
v___x_2738_ = l_Lake_defaultManifestFile;
lean_inc_ref(v_pkgDir_2644_);
v___x_2739_ = l_Lake_joinRelative(v_pkgDir_2644_, v___x_2738_);
v___y_2718_ = v___x_2739_;
goto v___jp_2717_;
}
else
{
lean_object* v_val_2740_; lean_object* v___x_2741_; 
v_val_2740_ = lean_ctor_get(v_manifestFile_x3f_2646_, 0);
lean_inc(v_val_2740_);
lean_inc_ref(v_pkgDir_2644_);
v___x_2741_ = l_Lake_joinRelative(v_pkgDir_2644_, v_val_2740_);
v___y_2718_ = v___x_2741_;
goto v___jp_2717_;
}
v___jp_2647_:
{
if (lean_obj_tag(v_fst_2649_) == 0)
{
lean_object* v_a_2651_; lean_object* v___x_2653_; uint8_t v_isShared_2654_; uint8_t v_isSharedCheck_2680_; 
lean_inc(v_name_2645_);
lean_dec_ref(v_dep_2640_);
v_a_2651_ = lean_ctor_get(v_fst_2649_, 0);
v_isSharedCheck_2680_ = !lean_is_exclusive(v_fst_2649_);
if (v_isSharedCheck_2680_ == 0)
{
v___x_2653_ = v_fst_2649_;
v_isShared_2654_ = v_isSharedCheck_2680_;
goto v_resetjp_2652_;
}
else
{
lean_inc(v_a_2651_);
lean_dec(v_fst_2649_);
v___x_2653_ = lean_box(0);
v_isShared_2654_ = v_isSharedCheck_2680_;
goto v_resetjp_2652_;
}
v_resetjp_2652_:
{
if (lean_obj_tag(v_a_2651_) == 11)
{
uint8_t v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; uint8_t v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2665_; 
lean_dec_ref_known(v_a_2651_, 2);
v___x_2655_ = 0;
v___x_2656_ = l_Lean_Name_toString(v_name_2645_, v___x_2655_);
v___x_2657_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__0));
v___x_2658_ = lean_string_append(v___x_2656_, v___x_2657_);
v___x_2659_ = lean_string_append(v___x_2658_, v___y_2648_);
lean_dec_ref(v___y_2648_);
v___x_2660_ = 2;
v___x_2661_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2661_, 0, v___x_2659_);
lean_ctor_set_uint8(v___x_2661_, sizeof(void*)*1, v___x_2660_);
v___x_2662_ = lean_apply_2(v___y_2639_, v___x_2661_, lean_box(0));
v___x_2663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2663_, 0, v___x_2662_);
lean_ctor_set(v___x_2663_, 1, v_snd_2650_);
if (v_isShared_2654_ == 0)
{
lean_ctor_set(v___x_2653_, 0, v___x_2663_);
v___x_2665_ = v___x_2653_;
goto v_reusejp_2664_;
}
else
{
lean_object* v_reuseFailAlloc_2666_; 
v_reuseFailAlloc_2666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2666_, 0, v___x_2663_);
v___x_2665_ = v_reuseFailAlloc_2666_;
goto v_reusejp_2664_;
}
v_reusejp_2664_:
{
return v___x_2665_;
}
}
else
{
uint8_t v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; uint8_t v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2678_; 
lean_dec_ref(v___y_2648_);
v___x_2667_ = 0;
v___x_2668_ = l_Lean_Name_toString(v_name_2645_, v___x_2667_);
v___x_2669_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___closed__1));
v___x_2670_ = lean_string_append(v___x_2668_, v___x_2669_);
v___x_2671_ = lean_io_error_to_string(v_a_2651_);
v___x_2672_ = lean_string_append(v___x_2670_, v___x_2671_);
lean_dec_ref(v___x_2671_);
v___x_2673_ = 2;
v___x_2674_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2674_, 0, v___x_2672_);
lean_ctor_set_uint8(v___x_2674_, sizeof(void*)*1, v___x_2673_);
v___x_2675_ = lean_apply_2(v___y_2639_, v___x_2674_, lean_box(0));
v___x_2676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2676_, 0, v___x_2675_);
lean_ctor_set(v___x_2676_, 1, v_snd_2650_);
if (v_isShared_2654_ == 0)
{
lean_ctor_set(v___x_2653_, 0, v___x_2676_);
v___x_2678_ = v___x_2653_;
goto v_reusejp_2677_;
}
else
{
lean_object* v_reuseFailAlloc_2679_; 
v_reuseFailAlloc_2679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2679_, 0, v___x_2676_);
v___x_2678_ = v_reuseFailAlloc_2679_;
goto v_reusejp_2677_;
}
v_reusejp_2677_:
{
return v___x_2678_;
}
}
}
}
else
{
lean_object* v_a_2681_; lean_object* v___x_2683_; uint8_t v_isShared_2684_; uint8_t v_isSharedCheck_2697_; 
lean_dec_ref(v___y_2648_);
lean_dec_ref(v___y_2639_);
v_a_2681_ = lean_ctor_get(v_fst_2649_, 0);
v_isSharedCheck_2697_ = !lean_is_exclusive(v_fst_2649_);
if (v_isSharedCheck_2697_ == 0)
{
v___x_2683_ = v_fst_2649_;
v_isShared_2684_ = v_isSharedCheck_2697_;
goto v_resetjp_2682_;
}
else
{
lean_inc(v_a_2681_);
lean_dec(v_fst_2649_);
v___x_2683_ = lean_box(0);
v_isShared_2684_ = v_isSharedCheck_2697_;
goto v_resetjp_2682_;
}
v_resetjp_2682_:
{
lean_object* v_packages_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; uint8_t v___x_2689_; 
v_packages_2685_ = lean_ctor_get(v_a_2681_, 3);
lean_inc_ref(v_packages_2685_);
lean_dec(v_a_2681_);
v___x_2686_ = lean_unsigned_to_nat(0u);
v___x_2687_ = lean_array_get_size(v_packages_2685_);
v___x_2688_ = lean_box(0);
v___x_2689_ = lean_nat_dec_lt(v___x_2686_, v___x_2687_);
if (v___x_2689_ == 0)
{
lean_object* v___x_2690_; lean_object* v___x_2692_; 
lean_dec_ref(v_packages_2685_);
lean_dec_ref(v_dep_2640_);
v___x_2690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2690_, 0, v___x_2688_);
lean_ctor_set(v___x_2690_, 1, v_snd_2650_);
if (v_isShared_2684_ == 0)
{
lean_ctor_set_tag(v___x_2683_, 0);
lean_ctor_set(v___x_2683_, 0, v___x_2690_);
v___x_2692_ = v___x_2683_;
goto v_reusejp_2691_;
}
else
{
lean_object* v_reuseFailAlloc_2693_; 
v_reuseFailAlloc_2693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2693_, 0, v___x_2690_);
v___x_2692_ = v_reuseFailAlloc_2693_;
goto v_reusejp_2691_;
}
v_reusejp_2691_:
{
return v___x_2692_;
}
}
else
{
size_t v___x_2694_; size_t v___x_2695_; lean_object* v___x_2696_; 
lean_del_object(v___x_2683_);
v___x_2694_ = ((size_t)0ULL);
v___x_2695_ = lean_usize_of_nat(v___x_2687_);
v___x_2696_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_addDependencyEntries_spec__0___redArg(v_dep_2640_, v_packages_2685_, v___x_2694_, v___x_2695_, v___x_2688_, v_snd_2650_);
lean_dec_ref(v_packages_2685_);
return v___x_2696_;
}
}
}
}
v___jp_2698_:
{
lean_object* v___x_2703_; uint8_t v___x_2704_; 
v___x_2703_ = lean_array_get_size(v___y_2699_);
v___x_2704_ = lean_nat_dec_lt(v___y_2701_, v___x_2703_);
if (v___x_2704_ == 0)
{
v___y_2648_ = v___y_2700_;
v_fst_2649_ = v_val_2702_;
v_snd_2650_ = v_a_2641_;
goto v___jp_2647_;
}
else
{
lean_object* v___x_2705_; size_t v___x_2706_; size_t v___x_2707_; lean_object* v___x_2708_; 
v___x_2705_ = lean_box(0);
v___x_2706_ = ((size_t)0ULL);
v___x_2707_ = lean_usize_of_nat(v___x_2703_);
v___x_2708_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_2699_, v___x_2706_, v___x_2707_, v___x_2705_, v___y_2639_);
if (lean_obj_tag(v___x_2708_) == 0)
{
lean_dec_ref_known(v___x_2708_, 1);
v___y_2648_ = v___y_2700_;
v_fst_2649_ = v_val_2702_;
v_snd_2650_ = v_a_2641_;
goto v___jp_2647_;
}
else
{
lean_object* v_a_2709_; lean_object* v___x_2711_; uint8_t v_isShared_2712_; uint8_t v_isSharedCheck_2716_; 
lean_dec_ref(v_val_2702_);
lean_dec_ref(v___y_2700_);
lean_dec(v_a_2641_);
lean_dec_ref(v_dep_2640_);
lean_dec_ref(v___y_2639_);
v_a_2709_ = lean_ctor_get(v___x_2708_, 0);
v_isSharedCheck_2716_ = !lean_is_exclusive(v___x_2708_);
if (v_isSharedCheck_2716_ == 0)
{
v___x_2711_ = v___x_2708_;
v_isShared_2712_ = v_isSharedCheck_2716_;
goto v_resetjp_2710_;
}
else
{
lean_inc(v_a_2709_);
lean_dec(v___x_2708_);
v___x_2711_ = lean_box(0);
v_isShared_2712_ = v_isSharedCheck_2716_;
goto v_resetjp_2710_;
}
v_resetjp_2710_:
{
lean_object* v___x_2714_; 
if (v_isShared_2712_ == 0)
{
v___x_2714_ = v___x_2711_;
goto v_reusejp_2713_;
}
else
{
lean_object* v_reuseFailAlloc_2715_; 
v_reuseFailAlloc_2715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2715_, 0, v_a_2709_);
v___x_2714_ = v_reuseFailAlloc_2715_;
goto v_reusejp_2713_;
}
v_reusejp_2713_:
{
return v___x_2714_;
}
}
}
}
}
v___jp_2717_:
{
lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; 
v___x_2719_ = lean_unsigned_to_nat(0u);
v___x_2720_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___y_2718_);
v___x_2721_ = l_Lake_Manifest_load(v___y_2718_);
if (lean_obj_tag(v___x_2721_) == 0)
{
lean_object* v_a_2722_; lean_object* v___x_2724_; uint8_t v_isShared_2725_; uint8_t v_isSharedCheck_2729_; 
v_a_2722_ = lean_ctor_get(v___x_2721_, 0);
v_isSharedCheck_2729_ = !lean_is_exclusive(v___x_2721_);
if (v_isSharedCheck_2729_ == 0)
{
v___x_2724_ = v___x_2721_;
v_isShared_2725_ = v_isSharedCheck_2729_;
goto v_resetjp_2723_;
}
else
{
lean_inc(v_a_2722_);
lean_dec(v___x_2721_);
v___x_2724_ = lean_box(0);
v_isShared_2725_ = v_isSharedCheck_2729_;
goto v_resetjp_2723_;
}
v_resetjp_2723_:
{
lean_object* v___x_2727_; 
if (v_isShared_2725_ == 0)
{
lean_ctor_set_tag(v___x_2724_, 1);
v___x_2727_ = v___x_2724_;
goto v_reusejp_2726_;
}
else
{
lean_object* v_reuseFailAlloc_2728_; 
v_reuseFailAlloc_2728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2728_, 0, v_a_2722_);
v___x_2727_ = v_reuseFailAlloc_2728_;
goto v_reusejp_2726_;
}
v_reusejp_2726_:
{
v___y_2699_ = v___x_2720_;
v___y_2700_ = v___y_2718_;
v___y_2701_ = v___x_2719_;
v_val_2702_ = v___x_2727_;
goto v___jp_2698_;
}
}
}
else
{
lean_object* v_a_2730_; lean_object* v___x_2732_; uint8_t v_isShared_2733_; uint8_t v_isSharedCheck_2737_; 
v_a_2730_ = lean_ctor_get(v___x_2721_, 0);
v_isSharedCheck_2737_ = !lean_is_exclusive(v___x_2721_);
if (v_isSharedCheck_2737_ == 0)
{
v___x_2732_ = v___x_2721_;
v_isShared_2733_ = v_isSharedCheck_2737_;
goto v_resetjp_2731_;
}
else
{
lean_inc(v_a_2730_);
lean_dec(v___x_2721_);
v___x_2732_ = lean_box(0);
v_isShared_2733_ = v_isSharedCheck_2737_;
goto v_resetjp_2731_;
}
v_resetjp_2731_:
{
lean_object* v___x_2735_; 
if (v_isShared_2733_ == 0)
{
lean_ctor_set_tag(v___x_2732_, 0);
v___x_2735_ = v___x_2732_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v_a_2730_);
v___x_2735_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
v___y_2699_ = v___x_2720_;
v___y_2700_ = v___y_2718_;
v___y_2701_ = v___x_2719_;
v_val_2702_ = v___x_2735_;
goto v___jp_2698_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1___boxed(lean_object* v___y_2742_, lean_object* v_dep_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_){
_start:
{
lean_object* v_res_2746_; 
v_res_2746_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(v___y_2742_, v_dep_2743_, v_a_2744_);
return v_res_2746_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(lean_object* v___y_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_, lean_object* v___y_2750_, lean_object* v___y_2751_){
_start:
{
lean_object* v___x_2753_; 
v___x_2753_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__0(v___y_2751_, v___y_2749_, v___y_2747_, v___y_2748_, v___y_2750_);
if (lean_obj_tag(v___x_2753_) == 0)
{
lean_object* v_a_2754_; lean_object* v_fst_2755_; lean_object* v_snd_2756_; lean_object* v___x_2757_; 
v_a_2754_ = lean_ctor_get(v___x_2753_, 0);
lean_inc(v_a_2754_);
lean_dec_ref_known(v___x_2753_, 1);
v_fst_2755_ = lean_ctor_get(v_a_2754_, 0);
lean_inc_n(v_fst_2755_, 2);
v_snd_2756_ = lean_ctor_get(v_a_2754_, 1);
lean_inc(v_snd_2756_);
lean_dec(v_a_2754_);
v___x_2757_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0_spec__1(v___y_2751_, v_fst_2755_, v_snd_2756_);
if (lean_obj_tag(v___x_2757_) == 0)
{
lean_object* v_a_2758_; lean_object* v___x_2760_; uint8_t v_isShared_2761_; uint8_t v_isSharedCheck_2774_; 
v_a_2758_ = lean_ctor_get(v___x_2757_, 0);
v_isSharedCheck_2774_ = !lean_is_exclusive(v___x_2757_);
if (v_isSharedCheck_2774_ == 0)
{
v___x_2760_ = v___x_2757_;
v_isShared_2761_ = v_isSharedCheck_2774_;
goto v_resetjp_2759_;
}
else
{
lean_inc(v_a_2758_);
lean_dec(v___x_2757_);
v___x_2760_ = lean_box(0);
v_isShared_2761_ = v_isSharedCheck_2774_;
goto v_resetjp_2759_;
}
v_resetjp_2759_:
{
lean_object* v_snd_2762_; lean_object* v___x_2764_; uint8_t v_isShared_2765_; uint8_t v_isSharedCheck_2772_; 
v_snd_2762_ = lean_ctor_get(v_a_2758_, 1);
v_isSharedCheck_2772_ = !lean_is_exclusive(v_a_2758_);
if (v_isSharedCheck_2772_ == 0)
{
lean_object* v_unused_2773_; 
v_unused_2773_ = lean_ctor_get(v_a_2758_, 0);
lean_dec(v_unused_2773_);
v___x_2764_ = v_a_2758_;
v_isShared_2765_ = v_isSharedCheck_2772_;
goto v_resetjp_2763_;
}
else
{
lean_inc(v_snd_2762_);
lean_dec(v_a_2758_);
v___x_2764_ = lean_box(0);
v_isShared_2765_ = v_isSharedCheck_2772_;
goto v_resetjp_2763_;
}
v_resetjp_2763_:
{
lean_object* v___x_2767_; 
if (v_isShared_2765_ == 0)
{
lean_ctor_set(v___x_2764_, 0, v_fst_2755_);
v___x_2767_ = v___x_2764_;
goto v_reusejp_2766_;
}
else
{
lean_object* v_reuseFailAlloc_2771_; 
v_reuseFailAlloc_2771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2771_, 0, v_fst_2755_);
lean_ctor_set(v_reuseFailAlloc_2771_, 1, v_snd_2762_);
v___x_2767_ = v_reuseFailAlloc_2771_;
goto v_reusejp_2766_;
}
v_reusejp_2766_:
{
lean_object* v___x_2769_; 
if (v_isShared_2761_ == 0)
{
lean_ctor_set(v___x_2760_, 0, v___x_2767_);
v___x_2769_ = v___x_2760_;
goto v_reusejp_2768_;
}
else
{
lean_object* v_reuseFailAlloc_2770_; 
v_reuseFailAlloc_2770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2770_, 0, v___x_2767_);
v___x_2769_ = v_reuseFailAlloc_2770_;
goto v_reusejp_2768_;
}
v_reusejp_2768_:
{
return v___x_2769_;
}
}
}
}
}
else
{
lean_object* v_a_2775_; lean_object* v___x_2777_; uint8_t v_isShared_2778_; uint8_t v_isSharedCheck_2782_; 
lean_dec(v_fst_2755_);
v_a_2775_ = lean_ctor_get(v___x_2757_, 0);
v_isSharedCheck_2782_ = !lean_is_exclusive(v___x_2757_);
if (v_isSharedCheck_2782_ == 0)
{
v___x_2777_ = v___x_2757_;
v_isShared_2778_ = v_isSharedCheck_2782_;
goto v_resetjp_2776_;
}
else
{
lean_inc(v_a_2775_);
lean_dec(v___x_2757_);
v___x_2777_ = lean_box(0);
v_isShared_2778_ = v_isSharedCheck_2782_;
goto v_resetjp_2776_;
}
v_resetjp_2776_:
{
lean_object* v___x_2780_; 
if (v_isShared_2778_ == 0)
{
v___x_2780_ = v___x_2777_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2781_; 
v_reuseFailAlloc_2781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2781_, 0, v_a_2775_);
v___x_2780_ = v_reuseFailAlloc_2781_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
return v___x_2780_;
}
}
}
}
else
{
lean_dec_ref(v___y_2751_);
return v___x_2753_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0___boxed(lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_){
_start:
{
lean_object* v_res_2789_; 
v_res_2789_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(v___y_2783_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_);
return v_res_2789_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(lean_object* v_a_2790_, lean_object* v_ws_2791_, lean_object* v_toUpdate_2792_, lean_object* v_a_2793_){
_start:
{
lean_object* v___y_2796_; lean_object* v___y_2801_; lean_object* v_fst_2802_; lean_object* v_snd_2803_; lean_object* v_packages_2822_; lean_object* v___x_2823_; lean_object* v___y_2825_; lean_object* v___y_2826_; lean_object* v___y_2827_; lean_object* v_val_2828_; lean_object* v___y_2844_; lean_object* v___y_2845_; lean_object* v___y_2846_; lean_object* v_a_2847_; lean_object* v___x_2849_; lean_object* v_baseName_2850_; lean_object* v_dir_2851_; lean_object* v_config_2852_; lean_object* v_relManifestFile_2853_; lean_object* v_depConfigs_2854_; lean_object* v___y_2856_; lean_object* v___y_2857_; lean_object* v___y_2858_; uint8_t v_fst_2859_; lean_object* v_snd_2860_; lean_object* v_packagesDir_x3f_2891_; lean_object* v___y_2892_; lean_object* v___y_2893_; uint8_t v___x_2914_; lean_object* v_rootName_2915_; lean_object* v_fst_2917_; lean_object* v_snd_2918_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v_val_2985_; lean_object* v___x_2999_; 
v_packages_2822_ = lean_ctor_get(v_ws_2791_, 4);
v___x_2823_ = lean_unsigned_to_nat(0u);
v___x_2849_ = lean_array_fget_borrowed(v_packages_2822_, v___x_2823_);
v_baseName_2850_ = lean_ctor_get(v___x_2849_, 1);
v_dir_2851_ = lean_ctor_get(v___x_2849_, 4);
v_config_2852_ = lean_ctor_get(v___x_2849_, 6);
v_relManifestFile_2853_ = lean_ctor_get(v___x_2849_, 9);
v_depConfigs_2854_ = lean_ctor_get(v___x_2849_, 12);
v___x_2914_ = 0;
lean_inc(v_baseName_2850_);
v_rootName_2915_ = l_Lean_Name_toString(v_baseName_2850_, v___x_2914_);
lean_inc_ref(v_relManifestFile_2853_);
lean_inc_ref(v_dir_2851_);
v___x_2982_ = l_Lake_joinRelative(v_dir_2851_, v_relManifestFile_2853_);
v___x_2983_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_2999_ = l_Lake_Manifest_load(v___x_2982_);
if (lean_obj_tag(v___x_2999_) == 0)
{
lean_object* v_a_3000_; lean_object* v___x_3002_; uint8_t v_isShared_3003_; uint8_t v_isSharedCheck_3007_; 
v_a_3000_ = lean_ctor_get(v___x_2999_, 0);
v_isSharedCheck_3007_ = !lean_is_exclusive(v___x_2999_);
if (v_isSharedCheck_3007_ == 0)
{
v___x_3002_ = v___x_2999_;
v_isShared_3003_ = v_isSharedCheck_3007_;
goto v_resetjp_3001_;
}
else
{
lean_inc(v_a_3000_);
lean_dec(v___x_2999_);
v___x_3002_ = lean_box(0);
v_isShared_3003_ = v_isSharedCheck_3007_;
goto v_resetjp_3001_;
}
v_resetjp_3001_:
{
lean_object* v___x_3005_; 
if (v_isShared_3003_ == 0)
{
lean_ctor_set_tag(v___x_3002_, 1);
v___x_3005_ = v___x_3002_;
goto v_reusejp_3004_;
}
else
{
lean_object* v_reuseFailAlloc_3006_; 
v_reuseFailAlloc_3006_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3006_, 0, v_a_3000_);
v___x_3005_ = v_reuseFailAlloc_3006_;
goto v_reusejp_3004_;
}
v_reusejp_3004_:
{
v_val_2985_ = v___x_3005_;
goto v___jp_2984_;
}
}
}
else
{
lean_object* v_a_3008_; lean_object* v___x_3010_; uint8_t v_isShared_3011_; uint8_t v_isSharedCheck_3015_; 
v_a_3008_ = lean_ctor_get(v___x_2999_, 0);
v_isSharedCheck_3015_ = !lean_is_exclusive(v___x_2999_);
if (v_isSharedCheck_3015_ == 0)
{
v___x_3010_ = v___x_2999_;
v_isShared_3011_ = v_isSharedCheck_3015_;
goto v_resetjp_3009_;
}
else
{
lean_inc(v_a_3008_);
lean_dec(v___x_2999_);
v___x_3010_ = lean_box(0);
v_isShared_3011_ = v_isSharedCheck_3015_;
goto v_resetjp_3009_;
}
v_resetjp_3009_:
{
lean_object* v___x_3013_; 
if (v_isShared_3011_ == 0)
{
lean_ctor_set_tag(v___x_3010_, 0);
v___x_3013_ = v___x_3010_;
goto v_reusejp_3012_;
}
else
{
lean_object* v_reuseFailAlloc_3014_; 
v_reuseFailAlloc_3014_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3014_, 0, v_a_3008_);
v___x_3013_ = v_reuseFailAlloc_3014_;
goto v_reusejp_3012_;
}
v_reusejp_3012_:
{
v_val_2985_ = v___x_3013_;
goto v___jp_2984_;
}
}
}
v___jp_2795_:
{
lean_object* v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; 
v___x_2797_ = lean_box(0);
v___x_2798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2798_, 0, v___x_2797_);
lean_ctor_set(v___x_2798_, 1, v___y_2796_);
v___x_2799_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2799_, 0, v___x_2798_);
return v___x_2799_;
}
v___jp_2800_:
{
if (lean_obj_tag(v_fst_2802_) == 0)
{
lean_object* v_a_2804_; lean_object* v___x_2806_; uint8_t v_isShared_2807_; uint8_t v_isSharedCheck_2818_; 
lean_dec(v_snd_2803_);
v_a_2804_ = lean_ctor_get(v_fst_2802_, 0);
v_isSharedCheck_2818_ = !lean_is_exclusive(v_fst_2802_);
if (v_isSharedCheck_2818_ == 0)
{
v___x_2806_ = v_fst_2802_;
v_isShared_2807_ = v_isSharedCheck_2818_;
goto v_resetjp_2805_;
}
else
{
lean_inc(v_a_2804_);
lean_dec(v_fst_2802_);
v___x_2806_ = lean_box(0);
v_isShared_2807_ = v_isSharedCheck_2818_;
goto v_resetjp_2805_;
}
v_resetjp_2805_:
{
lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; uint8_t v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2816_; 
v___x_2808_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__0));
v___x_2809_ = lean_io_error_to_string(v_a_2804_);
v___x_2810_ = lean_string_append(v___x_2808_, v___x_2809_);
lean_dec_ref(v___x_2809_);
v___x_2811_ = 3;
v___x_2812_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2812_, 0, v___x_2810_);
lean_ctor_set_uint8(v___x_2812_, sizeof(void*)*1, v___x_2811_);
lean_inc_ref(v___y_2801_);
v___x_2813_ = lean_apply_2(v___y_2801_, v___x_2812_, lean_box(0));
v___x_2814_ = lean_box(0);
if (v_isShared_2807_ == 0)
{
lean_ctor_set_tag(v___x_2806_, 1);
lean_ctor_set(v___x_2806_, 0, v___x_2814_);
v___x_2816_ = v___x_2806_;
goto v_reusejp_2815_;
}
else
{
lean_object* v_reuseFailAlloc_2817_; 
v_reuseFailAlloc_2817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2817_, 0, v___x_2814_);
v___x_2816_ = v_reuseFailAlloc_2817_;
goto v_reusejp_2815_;
}
v_reusejp_2815_:
{
return v___x_2816_;
}
}
}
else
{
lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; 
lean_dec_ref(v_fst_2802_);
v___x_2819_ = lean_box(0);
v___x_2820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2820_, 0, v___x_2819_);
lean_ctor_set(v___x_2820_, 1, v_snd_2803_);
v___x_2821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2821_, 0, v___x_2820_);
return v___x_2821_;
}
}
v___jp_2824_:
{
lean_object* v___x_2829_; uint8_t v___x_2830_; 
v___x_2829_ = lean_array_get_size(v___y_2826_);
v___x_2830_ = lean_nat_dec_lt(v___x_2823_, v___x_2829_);
if (v___x_2830_ == 0)
{
v___y_2801_ = v___y_2827_;
v_fst_2802_ = v_val_2828_;
v_snd_2803_ = v___y_2825_;
goto v___jp_2800_;
}
else
{
lean_object* v___x_2831_; size_t v___x_2832_; size_t v___x_2833_; lean_object* v___x_2834_; 
v___x_2831_ = lean_box(0);
v___x_2832_ = ((size_t)0ULL);
v___x_2833_ = lean_usize_of_nat(v___x_2829_);
v___x_2834_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___y_2826_, v___x_2832_, v___x_2833_, v___x_2831_, v___y_2827_);
if (lean_obj_tag(v___x_2834_) == 0)
{
lean_dec_ref_known(v___x_2834_, 1);
v___y_2801_ = v___y_2827_;
v_fst_2802_ = v_val_2828_;
v_snd_2803_ = v___y_2825_;
goto v___jp_2800_;
}
else
{
lean_object* v_a_2835_; lean_object* v___x_2837_; uint8_t v_isShared_2838_; uint8_t v_isSharedCheck_2842_; 
lean_dec_ref(v_val_2828_);
lean_dec(v___y_2825_);
v_a_2835_ = lean_ctor_get(v___x_2834_, 0);
v_isSharedCheck_2842_ = !lean_is_exclusive(v___x_2834_);
if (v_isSharedCheck_2842_ == 0)
{
v___x_2837_ = v___x_2834_;
v_isShared_2838_ = v_isSharedCheck_2842_;
goto v_resetjp_2836_;
}
else
{
lean_inc(v_a_2835_);
lean_dec(v___x_2834_);
v___x_2837_ = lean_box(0);
v_isShared_2838_ = v_isSharedCheck_2842_;
goto v_resetjp_2836_;
}
v_resetjp_2836_:
{
lean_object* v___x_2840_; 
if (v_isShared_2838_ == 0)
{
v___x_2840_ = v___x_2837_;
goto v_reusejp_2839_;
}
else
{
lean_object* v_reuseFailAlloc_2841_; 
v_reuseFailAlloc_2841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2841_, 0, v_a_2835_);
v___x_2840_ = v_reuseFailAlloc_2841_;
goto v_reusejp_2839_;
}
v_reusejp_2839_:
{
return v___x_2840_;
}
}
}
}
}
v___jp_2843_:
{
lean_object* v___x_2848_; 
v___x_2848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2848_, 0, v_a_2847_);
v___y_2825_ = v___y_2844_;
v___y_2826_ = v___y_2845_;
v___y_2827_ = v___y_2846_;
v_val_2828_ = v___x_2848_;
goto v___jp_2824_;
}
v___jp_2855_:
{
lean_object* v_toWorkspaceConfig_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; uint8_t v___x_2865_; 
v_toWorkspaceConfig_2861_ = lean_ctor_get(v_config_2852_, 0);
v___x_2862_ = l_System_FilePath_normalize(v___y_2858_);
lean_inc_ref(v_toWorkspaceConfig_2861_);
v___x_2863_ = l_System_FilePath_normalize(v_toWorkspaceConfig_2861_);
lean_inc_ref(v___x_2863_);
v___x_2864_ = l_System_FilePath_normalize(v___x_2863_);
v___x_2865_ = lean_string_dec_eq(v___x_2862_, v___x_2864_);
lean_dec_ref(v___x_2864_);
lean_dec_ref(v___x_2862_);
if (v___x_2865_ == 0)
{
if (v_fst_2859_ == 0)
{
lean_dec_ref(v___x_2863_);
lean_dec_ref(v___y_2857_);
v___y_2796_ = v_snd_2860_;
goto v___jp_2795_;
}
else
{
lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; uint8_t v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; 
v___x_2866_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__1));
v___x_2867_ = lean_string_append(v___x_2866_, v___y_2857_);
v___x_2868_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__2));
v___x_2869_ = lean_string_append(v___x_2867_, v___x_2868_);
lean_inc_ref(v_dir_2851_);
v___x_2870_ = l_Lake_joinRelative(v_dir_2851_, v___x_2863_);
v___x_2871_ = lean_string_append(v___x_2869_, v___x_2870_);
v___x_2872_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_2873_ = lean_string_append(v___x_2871_, v___x_2872_);
v___x_2874_ = 1;
v___x_2875_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2875_, 0, v___x_2873_);
lean_ctor_set_uint8(v___x_2875_, sizeof(void*)*1, v___x_2874_);
lean_inc_ref(v___y_2856_);
v___x_2876_ = lean_apply_2(v___y_2856_, v___x_2875_, lean_box(0));
v___x_2877_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v___x_2870_);
v___x_2878_ = l_Lake_createParentDirs(v___x_2870_);
if (lean_obj_tag(v___x_2878_) == 0)
{
lean_object* v___x_2879_; 
lean_dec_ref_known(v___x_2878_, 1);
v___x_2879_ = lean_io_rename(v___y_2857_, v___x_2870_);
lean_dec_ref(v___x_2870_);
lean_dec_ref(v___y_2857_);
if (lean_obj_tag(v___x_2879_) == 0)
{
lean_object* v_a_2880_; lean_object* v___x_2882_; uint8_t v_isShared_2883_; uint8_t v_isSharedCheck_2887_; 
v_a_2880_ = lean_ctor_get(v___x_2879_, 0);
v_isSharedCheck_2887_ = !lean_is_exclusive(v___x_2879_);
if (v_isSharedCheck_2887_ == 0)
{
v___x_2882_ = v___x_2879_;
v_isShared_2883_ = v_isSharedCheck_2887_;
goto v_resetjp_2881_;
}
else
{
lean_inc(v_a_2880_);
lean_dec(v___x_2879_);
v___x_2882_ = lean_box(0);
v_isShared_2883_ = v_isSharedCheck_2887_;
goto v_resetjp_2881_;
}
v_resetjp_2881_:
{
lean_object* v___x_2885_; 
if (v_isShared_2883_ == 0)
{
lean_ctor_set_tag(v___x_2882_, 1);
v___x_2885_ = v___x_2882_;
goto v_reusejp_2884_;
}
else
{
lean_object* v_reuseFailAlloc_2886_; 
v_reuseFailAlloc_2886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2886_, 0, v_a_2880_);
v___x_2885_ = v_reuseFailAlloc_2886_;
goto v_reusejp_2884_;
}
v_reusejp_2884_:
{
v___y_2825_ = v_snd_2860_;
v___y_2826_ = v___x_2877_;
v___y_2827_ = v___y_2856_;
v_val_2828_ = v___x_2885_;
goto v___jp_2824_;
}
}
}
else
{
lean_object* v_a_2888_; 
v_a_2888_ = lean_ctor_get(v___x_2879_, 0);
lean_inc(v_a_2888_);
lean_dec_ref_known(v___x_2879_, 1);
v___y_2844_ = v_snd_2860_;
v___y_2845_ = v___x_2877_;
v___y_2846_ = v___y_2856_;
v_a_2847_ = v_a_2888_;
goto v___jp_2843_;
}
}
else
{
lean_object* v_a_2889_; 
lean_dec_ref(v___x_2870_);
lean_dec_ref(v___y_2857_);
v_a_2889_ = lean_ctor_get(v___x_2878_, 0);
lean_inc(v_a_2889_);
lean_dec_ref_known(v___x_2878_, 1);
v___y_2844_ = v_snd_2860_;
v___y_2845_ = v___x_2877_;
v___y_2846_ = v___y_2856_;
v_a_2847_ = v_a_2889_;
goto v___jp_2843_;
}
}
}
else
{
lean_dec_ref(v___x_2863_);
lean_dec_ref(v___y_2857_);
v___y_2796_ = v_snd_2860_;
goto v___jp_2795_;
}
}
v___jp_2890_:
{
if (lean_obj_tag(v_packagesDir_x3f_2891_) == 1)
{
lean_object* v_val_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; uint8_t v___x_2897_; uint8_t v___x_2898_; 
v_val_2894_ = lean_ctor_get(v_packagesDir_x3f_2891_, 0);
lean_inc_n(v_val_2894_, 2);
lean_dec_ref_known(v_packagesDir_x3f_2891_, 1);
lean_inc_ref(v_dir_2851_);
v___x_2895_ = l_Lake_joinRelative(v_dir_2851_, v_val_2894_);
v___x_2896_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_2897_ = l_System_FilePath_pathExists(v___x_2895_);
v___x_2898_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_2898_ == 0)
{
v___y_2856_ = v___y_2893_;
v___y_2857_ = v___x_2895_;
v___y_2858_ = v_val_2894_;
v_fst_2859_ = v___x_2897_;
v_snd_2860_ = v___y_2892_;
goto v___jp_2855_;
}
else
{
lean_object* v___x_2899_; size_t v___x_2900_; size_t v___x_2901_; lean_object* v___x_2902_; 
v___x_2899_ = lean_box(0);
v___x_2900_ = ((size_t)0ULL);
v___x_2901_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_2902_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_2896_, v___x_2900_, v___x_2901_, v___x_2899_, v___y_2893_);
if (lean_obj_tag(v___x_2902_) == 0)
{
lean_dec_ref_known(v___x_2902_, 1);
v___y_2856_ = v___y_2893_;
v___y_2857_ = v___x_2895_;
v___y_2858_ = v_val_2894_;
v_fst_2859_ = v___x_2897_;
v_snd_2860_ = v___y_2892_;
goto v___jp_2855_;
}
else
{
lean_object* v_a_2903_; lean_object* v___x_2905_; uint8_t v_isShared_2906_; uint8_t v_isSharedCheck_2910_; 
lean_dec_ref(v___x_2895_);
lean_dec(v_val_2894_);
lean_dec(v___y_2892_);
v_a_2903_ = lean_ctor_get(v___x_2902_, 0);
v_isSharedCheck_2910_ = !lean_is_exclusive(v___x_2902_);
if (v_isSharedCheck_2910_ == 0)
{
v___x_2905_ = v___x_2902_;
v_isShared_2906_ = v_isSharedCheck_2910_;
goto v_resetjp_2904_;
}
else
{
lean_inc(v_a_2903_);
lean_dec(v___x_2902_);
v___x_2905_ = lean_box(0);
v_isShared_2906_ = v_isSharedCheck_2910_;
goto v_resetjp_2904_;
}
v_resetjp_2904_:
{
lean_object* v___x_2908_; 
if (v_isShared_2906_ == 0)
{
v___x_2908_ = v___x_2905_;
goto v_reusejp_2907_;
}
else
{
lean_object* v_reuseFailAlloc_2909_; 
v_reuseFailAlloc_2909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2909_, 0, v_a_2903_);
v___x_2908_ = v_reuseFailAlloc_2909_;
goto v_reusejp_2907_;
}
v_reusejp_2907_:
{
return v___x_2908_;
}
}
}
}
}
else
{
lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; 
lean_dec(v_packagesDir_x3f_2891_);
v___x_2911_ = lean_box(0);
v___x_2912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2912_, 0, v___x_2911_);
lean_ctor_set(v___x_2912_, 1, v___y_2892_);
v___x_2913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2913_, 0, v___x_2912_);
return v___x_2913_;
}
}
v___jp_2916_:
{
if (lean_obj_tag(v_fst_2917_) == 0)
{
lean_object* v_a_2919_; lean_object* v___x_2921_; uint8_t v_isShared_2922_; uint8_t v_isSharedCheck_2966_; 
v_a_2919_ = lean_ctor_get(v_fst_2917_, 0);
v_isSharedCheck_2966_ = !lean_is_exclusive(v_fst_2917_);
if (v_isSharedCheck_2966_ == 0)
{
v___x_2921_ = v_fst_2917_;
v_isShared_2922_ = v_isSharedCheck_2966_;
goto v_resetjp_2920_;
}
else
{
lean_inc(v_a_2919_);
lean_dec(v_fst_2917_);
v___x_2921_ = lean_box(0);
v_isShared_2922_ = v_isSharedCheck_2966_;
goto v_resetjp_2920_;
}
v_resetjp_2920_:
{
if (lean_obj_tag(v_a_2919_) == 11)
{
lean_object* v___x_2923_; lean_object* v___x_2924_; 
lean_dec_ref_known(v_a_2919_, 2);
lean_del_object(v___x_2921_);
v___x_2923_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_2924_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_2792_, v_depConfigs_2854_, v___x_2823_, v___x_2923_, v_snd_2918_, v_a_2790_);
if (lean_obj_tag(v___x_2924_) == 0)
{
lean_object* v_a_2925_; lean_object* v___x_2927_; uint8_t v_isShared_2928_; uint8_t v_isSharedCheck_2946_; 
v_a_2925_ = lean_ctor_get(v___x_2924_, 0);
v_isSharedCheck_2946_ = !lean_is_exclusive(v___x_2924_);
if (v_isSharedCheck_2946_ == 0)
{
v___x_2927_ = v___x_2924_;
v_isShared_2928_ = v_isSharedCheck_2946_;
goto v_resetjp_2926_;
}
else
{
lean_inc(v_a_2925_);
lean_dec(v___x_2924_);
v___x_2927_ = lean_box(0);
v_isShared_2928_ = v_isSharedCheck_2946_;
goto v_resetjp_2926_;
}
v_resetjp_2926_:
{
lean_object* v_snd_2929_; lean_object* v___x_2931_; uint8_t v_isShared_2932_; uint8_t v_isSharedCheck_2944_; 
v_snd_2929_ = lean_ctor_get(v_a_2925_, 1);
v_isSharedCheck_2944_ = !lean_is_exclusive(v_a_2925_);
if (v_isSharedCheck_2944_ == 0)
{
lean_object* v_unused_2945_; 
v_unused_2945_ = lean_ctor_get(v_a_2925_, 0);
lean_dec(v_unused_2945_);
v___x_2931_ = v_a_2925_;
v_isShared_2932_ = v_isSharedCheck_2944_;
goto v_resetjp_2930_;
}
else
{
lean_inc(v_snd_2929_);
lean_dec(v_a_2925_);
v___x_2931_ = lean_box(0);
v_isShared_2932_ = v_isSharedCheck_2944_;
goto v_resetjp_2930_;
}
v_resetjp_2930_:
{
lean_object* v___x_2933_; lean_object* v___x_2934_; uint8_t v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2939_; 
v___x_2933_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__8));
v___x_2934_ = lean_string_append(v_rootName_2915_, v___x_2933_);
v___x_2935_ = 1;
v___x_2936_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2936_, 0, v___x_2934_);
lean_ctor_set_uint8(v___x_2936_, sizeof(void*)*1, v___x_2935_);
lean_inc_ref(v_a_2790_);
v___x_2937_ = lean_apply_2(v_a_2790_, v___x_2936_, lean_box(0));
if (v_isShared_2932_ == 0)
{
lean_ctor_set(v___x_2931_, 0, v___x_2937_);
v___x_2939_ = v___x_2931_;
goto v_reusejp_2938_;
}
else
{
lean_object* v_reuseFailAlloc_2943_; 
v_reuseFailAlloc_2943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2943_, 0, v___x_2937_);
lean_ctor_set(v_reuseFailAlloc_2943_, 1, v_snd_2929_);
v___x_2939_ = v_reuseFailAlloc_2943_;
goto v_reusejp_2938_;
}
v_reusejp_2938_:
{
lean_object* v___x_2941_; 
if (v_isShared_2928_ == 0)
{
lean_ctor_set(v___x_2927_, 0, v___x_2939_);
v___x_2941_ = v___x_2927_;
goto v_reusejp_2940_;
}
else
{
lean_object* v_reuseFailAlloc_2942_; 
v_reuseFailAlloc_2942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2942_, 0, v___x_2939_);
v___x_2941_ = v_reuseFailAlloc_2942_;
goto v_reusejp_2940_;
}
v_reusejp_2940_:
{
return v___x_2941_;
}
}
}
}
}
else
{
lean_dec_ref(v_rootName_2915_);
return v___x_2924_;
}
}
else
{
if (lean_obj_tag(v_toUpdate_2792_) == 0)
{
lean_object* v___x_2947_; uint8_t v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2953_; 
lean_dec_ref_known(v_toUpdate_2792_, 5);
lean_dec(v_snd_2918_);
lean_dec_ref(v_rootName_2915_);
v___x_2947_ = lean_io_error_to_string(v_a_2919_);
v___x_2948_ = 3;
v___x_2949_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2949_, 0, v___x_2947_);
lean_ctor_set_uint8(v___x_2949_, sizeof(void*)*1, v___x_2948_);
lean_inc_ref(v_a_2790_);
v___x_2950_ = lean_apply_2(v_a_2790_, v___x_2949_, lean_box(0));
v___x_2951_ = lean_box(0);
if (v_isShared_2922_ == 0)
{
lean_ctor_set_tag(v___x_2921_, 1);
lean_ctor_set(v___x_2921_, 0, v___x_2951_);
v___x_2953_ = v___x_2921_;
goto v_reusejp_2952_;
}
else
{
lean_object* v_reuseFailAlloc_2954_; 
v_reuseFailAlloc_2954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2954_, 0, v___x_2951_);
v___x_2953_ = v_reuseFailAlloc_2954_;
goto v_reusejp_2952_;
}
v_reusejp_2952_:
{
return v___x_2953_;
}
}
else
{
lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; uint8_t v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2964_; 
v___x_2955_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__9));
v___x_2956_ = lean_string_append(v_rootName_2915_, v___x_2955_);
v___x_2957_ = lean_io_error_to_string(v_a_2919_);
v___x_2958_ = lean_string_append(v___x_2956_, v___x_2957_);
lean_dec_ref(v___x_2957_);
v___x_2959_ = 2;
v___x_2960_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2960_, 0, v___x_2958_);
lean_ctor_set_uint8(v___x_2960_, sizeof(void*)*1, v___x_2959_);
lean_inc_ref(v_a_2790_);
v___x_2961_ = lean_apply_2(v_a_2790_, v___x_2960_, lean_box(0));
v___x_2962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2962_, 0, v___x_2961_);
lean_ctor_set(v___x_2962_, 1, v_snd_2918_);
if (v_isShared_2922_ == 0)
{
lean_ctor_set(v___x_2921_, 0, v___x_2962_);
v___x_2964_ = v___x_2921_;
goto v_reusejp_2963_;
}
else
{
lean_object* v_reuseFailAlloc_2965_; 
v_reuseFailAlloc_2965_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2965_, 0, v___x_2962_);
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
else
{
lean_object* v_a_2967_; lean_object* v_packagesDir_x3f_2968_; lean_object* v_packages_2969_; lean_object* v___x_2970_; 
lean_dec_ref(v_rootName_2915_);
v_a_2967_ = lean_ctor_get(v_fst_2917_, 0);
lean_inc(v_a_2967_);
lean_dec_ref_known(v_fst_2917_, 1);
v_packagesDir_x3f_2968_ = lean_ctor_get(v_a_2967_, 2);
lean_inc(v_packagesDir_x3f_2968_);
v_packages_2969_ = lean_ctor_get(v_a_2967_, 3);
lean_inc_ref(v_packages_2969_);
lean_dec(v_a_2967_);
lean_inc(v_toUpdate_2792_);
v___x_2970_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___lam__0(v_toUpdate_2792_, v_depConfigs_2854_, v___x_2823_, v_packages_2969_, v_snd_2918_, v_a_2790_);
if (lean_obj_tag(v___x_2970_) == 0)
{
lean_object* v_a_2971_; 
v_a_2971_ = lean_ctor_get(v___x_2970_, 0);
lean_inc(v_a_2971_);
lean_dec_ref_known(v___x_2970_, 1);
if (lean_obj_tag(v_toUpdate_2792_) == 0)
{
lean_object* v_snd_2972_; lean_object* v___x_2973_; uint8_t v___x_2974_; 
v_snd_2972_ = lean_ctor_get(v_a_2971_, 1);
lean_inc(v_snd_2972_);
lean_dec(v_a_2971_);
v___x_2973_ = lean_array_get_size(v_packages_2969_);
v___x_2974_ = lean_nat_dec_lt(v___x_2823_, v___x_2973_);
if (v___x_2974_ == 0)
{
lean_dec_ref_known(v_toUpdate_2792_, 5);
lean_dec_ref(v_packages_2969_);
v_packagesDir_x3f_2891_ = v_packagesDir_x3f_2968_;
v___y_2892_ = v_snd_2972_;
v___y_2893_ = v_a_2790_;
goto v___jp_2890_;
}
else
{
lean_object* v___x_2975_; size_t v___x_2976_; size_t v___x_2977_; lean_object* v___x_2978_; 
v___x_2975_ = lean_box(0);
v___x_2976_ = ((size_t)0ULL);
v___x_2977_ = lean_usize_of_nat(v___x_2973_);
v___x_2978_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__4___redArg(v_toUpdate_2792_, v_packages_2969_, v___x_2976_, v___x_2977_, v___x_2975_, v_snd_2972_);
lean_dec_ref(v_packages_2969_);
lean_dec_ref_known(v_toUpdate_2792_, 5);
if (lean_obj_tag(v___x_2978_) == 0)
{
lean_object* v_a_2979_; lean_object* v_snd_2980_; 
v_a_2979_ = lean_ctor_get(v___x_2978_, 0);
lean_inc(v_a_2979_);
lean_dec_ref_known(v___x_2978_, 1);
v_snd_2980_ = lean_ctor_get(v_a_2979_, 1);
lean_inc(v_snd_2980_);
lean_dec(v_a_2979_);
v_packagesDir_x3f_2891_ = v_packagesDir_x3f_2968_;
v___y_2892_ = v_snd_2980_;
v___y_2893_ = v_a_2790_;
goto v___jp_2890_;
}
else
{
lean_dec(v_packagesDir_x3f_2968_);
return v___x_2978_;
}
}
}
else
{
lean_object* v_snd_2981_; 
lean_dec_ref(v_packages_2969_);
v_snd_2981_ = lean_ctor_get(v_a_2971_, 1);
lean_inc(v_snd_2981_);
lean_dec(v_a_2971_);
v_packagesDir_x3f_2891_ = v_packagesDir_x3f_2968_;
v___y_2892_ = v_snd_2981_;
v___y_2893_ = v_a_2790_;
goto v___jp_2890_;
}
}
else
{
lean_dec_ref(v_packages_2969_);
lean_dec(v_packagesDir_x3f_2968_);
lean_dec(v_toUpdate_2792_);
return v___x_2970_;
}
}
}
v___jp_2984_:
{
uint8_t v___x_2986_; 
v___x_2986_ = lean_uint8_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__6);
if (v___x_2986_ == 0)
{
v_fst_2917_ = v_val_2985_;
v_snd_2918_ = v_a_2793_;
goto v___jp_2916_;
}
else
{
lean_object* v___x_2987_; size_t v___x_2988_; size_t v___x_2989_; lean_object* v___x_2990_; 
v___x_2987_ = lean_box(0);
v___x_2988_ = ((size_t)0ULL);
v___x_2989_ = lean_usize_once(&l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7, &l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7_once, _init_l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__7);
v___x_2990_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v___x_2983_, v___x_2988_, v___x_2989_, v___x_2987_, v_a_2790_);
if (lean_obj_tag(v___x_2990_) == 0)
{
lean_dec_ref_known(v___x_2990_, 1);
v_fst_2917_ = v_val_2985_;
v_snd_2918_ = v_a_2793_;
goto v___jp_2916_;
}
else
{
lean_object* v_a_2991_; lean_object* v___x_2993_; uint8_t v_isShared_2994_; uint8_t v_isSharedCheck_2998_; 
lean_dec_ref(v_val_2985_);
lean_dec_ref(v_rootName_2915_);
lean_dec(v_a_2793_);
lean_dec(v_toUpdate_2792_);
v_a_2991_ = lean_ctor_get(v___x_2990_, 0);
v_isSharedCheck_2998_ = !lean_is_exclusive(v___x_2990_);
if (v_isSharedCheck_2998_ == 0)
{
v___x_2993_ = v___x_2990_;
v_isShared_2994_ = v_isSharedCheck_2998_;
goto v_resetjp_2992_;
}
else
{
lean_inc(v_a_2991_);
lean_dec(v___x_2990_);
v___x_2993_ = lean_box(0);
v_isShared_2994_ = v_isSharedCheck_2998_;
goto v_resetjp_2992_;
}
v_resetjp_2992_:
{
lean_object* v___x_2996_; 
if (v_isShared_2994_ == 0)
{
v___x_2996_ = v___x_2993_;
goto v_reusejp_2995_;
}
else
{
lean_object* v_reuseFailAlloc_2997_; 
v_reuseFailAlloc_2997_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2997_, 0, v_a_2991_);
v___x_2996_ = v_reuseFailAlloc_2997_;
goto v_reusejp_2995_;
}
v_reusejp_2995_:
{
return v___x_2996_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3___boxed(lean_object* v_a_3016_, lean_object* v_ws_3017_, lean_object* v_toUpdate_3018_, lean_object* v_a_3019_, lean_object* v_a_3020_){
_start:
{
lean_object* v_res_3021_; 
v_res_3021_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_3016_, v_ws_3017_, v_toUpdate_3018_, v_a_3019_);
lean_dec_ref(v_ws_3017_);
lean_dec_ref(v_a_3016_);
return v_res_3021_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(lean_object* v_a_3022_, lean_object* v_ws_3023_, lean_object* v_rootDeps_3024_){
_start:
{
lean_object* v___y_3027_; lean_object* v___y_3033_; lean_object* v___y_3034_; lean_object* v___y_3035_; lean_object* v___y_3040_; lean_object* v___y_3041_; lean_object* v___y_3042_; lean_object* v___y_3043_; lean_object* v___y_3044_; uint8_t v___y_3045_; lean_object* v___y_3046_; lean_object* v___y_3054_; lean_object* v___y_3055_; lean_object* v___y_3056_; uint8_t v___y_3057_; lean_object* v___y_3058_; lean_object* v___y_3059_; lean_object* v_lakeEnv_3062_; lean_object* v_lakeArgs_x3f_3063_; lean_object* v_packages_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v_baseName_3067_; lean_object* v_dir_3068_; lean_object* v_config_3069_; lean_object* v___x_3070_; lean_object* v_rootToolchainFile_3071_; uint8_t v___y_3073_; lean_object* v___y_3074_; uint8_t v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3222_; uint8_t v___y_3223_; lean_object* v___x_3227_; lean_object* v___x_3228_; 
v_lakeEnv_3062_ = lean_ctor_get(v_ws_3023_, 0);
lean_inc_ref(v_lakeEnv_3062_);
v_lakeArgs_x3f_3063_ = lean_ctor_get(v_ws_3023_, 3);
lean_inc(v_lakeArgs_x3f_3063_);
v_packages_3064_ = lean_ctor_get(v_ws_3023_, 4);
lean_inc_ref(v_packages_3064_);
lean_dec_ref(v_ws_3023_);
v___x_3065_ = lean_unsigned_to_nat(0u);
v___x_3066_ = lean_array_fget(v_packages_3064_, v___x_3065_);
lean_dec_ref(v_packages_3064_);
v_baseName_3067_ = lean_ctor_get(v___x_3066_, 1);
lean_inc(v_baseName_3067_);
v_dir_3068_ = lean_ctor_get(v___x_3066_, 4);
lean_inc_ref_n(v_dir_3068_, 3);
v_config_3069_ = lean_ctor_get(v___x_3066_, 6);
lean_inc_ref(v_config_3069_);
lean_dec(v___x_3066_);
v___x_3070_ = l_Lake_toolchainFileName;
v_rootToolchainFile_3071_ = l_Lake_joinRelative(v_dir_3068_, v___x_3070_);
v___x_3227_ = l_System_FilePath_join(v_dir_3068_, v___x_3070_);
v___x_3228_ = l_Lake_ToolchainVer_ofFile_x3f(v___x_3227_);
lean_dec_ref(v___x_3227_);
if (lean_obj_tag(v___x_3228_) == 0)
{
lean_object* v_a_3229_; lean_object* v___x_3231_; uint8_t v_isShared_3232_; uint8_t v_isSharedCheck_3281_; 
v_a_3229_ = lean_ctor_get(v___x_3228_, 0);
v_isSharedCheck_3281_ = !lean_is_exclusive(v___x_3228_);
if (v_isSharedCheck_3281_ == 0)
{
v___x_3231_ = v___x_3228_;
v_isShared_3232_ = v_isSharedCheck_3281_;
goto v_resetjp_3230_;
}
else
{
lean_inc(v_a_3229_);
lean_dec(v___x_3228_);
v___x_3231_ = lean_box(0);
v_isShared_3232_ = v_isSharedCheck_3281_;
goto v_resetjp_3230_;
}
v_resetjp_3230_:
{
lean_object* v_src_3234_; lean_object* v_tc_x3f_3235_; lean_object* v_clashes_3236_; uint8_t v_fixed_3237_; uint8_t v_fixedToolchain_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; uint8_t v___x_3263_; 
v_fixedToolchain_3260_ = lean_ctor_get_uint8(v_config_3069_, sizeof(void*)*29 + 6);
lean_dec_ref(v_config_3069_);
v___x_3261_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__19));
v___x_3262_ = lean_array_get_size(v_rootDeps_3024_);
v___x_3263_ = lean_nat_dec_lt(v___x_3065_, v___x_3262_);
if (v___x_3263_ == 0)
{
lean_dec_ref(v_dir_3068_);
lean_inc(v_a_3229_);
v_src_3234_ = v_baseName_3067_;
v_tc_x3f_3235_ = v_a_3229_;
v_clashes_3236_ = v___x_3261_;
v_fixed_3237_ = v_fixedToolchain_3260_;
goto v___jp_3233_;
}
else
{
lean_object* v___x_3264_; size_t v___x_3265_; size_t v___x_3266_; lean_object* v___x_3267_; 
lean_inc(v_a_3229_);
v___x_3264_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3264_, 0, v_baseName_3067_);
lean_ctor_set(v___x_3264_, 1, v_a_3229_);
lean_ctor_set(v___x_3264_, 2, v___x_3261_);
lean_ctor_set_uint8(v___x_3264_, sizeof(void*)*3, v_fixedToolchain_3260_);
v___x_3265_ = ((size_t)0ULL);
v___x_3266_ = lean_usize_of_nat(v___x_3262_);
v___x_3267_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__1(v_dir_3068_, v_rootDeps_3024_, v___x_3265_, v___x_3266_, v___x_3264_, v_a_3022_);
if (lean_obj_tag(v___x_3267_) == 0)
{
lean_object* v_a_3268_; lean_object* v_src_3269_; lean_object* v_tc_x3f_3270_; lean_object* v_clashes_3271_; uint8_t v_fixed_3272_; 
v_a_3268_ = lean_ctor_get(v___x_3267_, 0);
lean_inc(v_a_3268_);
lean_dec_ref_known(v___x_3267_, 1);
v_src_3269_ = lean_ctor_get(v_a_3268_, 0);
lean_inc(v_src_3269_);
v_tc_x3f_3270_ = lean_ctor_get(v_a_3268_, 1);
lean_inc(v_tc_x3f_3270_);
v_clashes_3271_ = lean_ctor_get(v_a_3268_, 2);
lean_inc_ref(v_clashes_3271_);
v_fixed_3272_ = lean_ctor_get_uint8(v_a_3268_, sizeof(void*)*3);
lean_dec(v_a_3268_);
v_src_3234_ = v_src_3269_;
v_tc_x3f_3235_ = v_tc_x3f_3270_;
v_clashes_3236_ = v_clashes_3271_;
v_fixed_3237_ = v_fixed_3272_;
goto v___jp_3233_;
}
else
{
lean_object* v_a_3273_; lean_object* v___x_3275_; uint8_t v_isShared_3276_; uint8_t v_isSharedCheck_3280_; 
lean_del_object(v___x_3231_);
lean_dec(v_a_3229_);
lean_dec_ref(v_rootToolchainFile_3071_);
lean_dec(v_lakeArgs_x3f_3063_);
lean_dec_ref(v_lakeEnv_3062_);
v_a_3273_ = lean_ctor_get(v___x_3267_, 0);
v_isSharedCheck_3280_ = !lean_is_exclusive(v___x_3267_);
if (v_isSharedCheck_3280_ == 0)
{
v___x_3275_ = v___x_3267_;
v_isShared_3276_ = v_isSharedCheck_3280_;
goto v_resetjp_3274_;
}
else
{
lean_inc(v_a_3273_);
lean_dec(v___x_3267_);
v___x_3275_ = lean_box(0);
v_isShared_3276_ = v_isSharedCheck_3280_;
goto v_resetjp_3274_;
}
v_resetjp_3274_:
{
lean_object* v___x_3278_; 
if (v_isShared_3276_ == 0)
{
v___x_3278_ = v___x_3275_;
goto v_reusejp_3277_;
}
else
{
lean_object* v_reuseFailAlloc_3279_; 
v_reuseFailAlloc_3279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3279_, 0, v_a_3273_);
v___x_3278_ = v_reuseFailAlloc_3279_;
goto v_reusejp_3277_;
}
v_reusejp_3277_:
{
return v___x_3278_;
}
}
}
}
v___jp_3233_:
{
lean_object* v___x_3238_; uint8_t v___x_3239_; 
v___x_3238_ = lean_array_get_size(v_clashes_3236_);
v___x_3239_ = lean_nat_dec_lt(v___x_3065_, v___x_3238_);
if (v___x_3239_ == 0)
{
lean_dec_ref(v_clashes_3236_);
lean_dec(v_src_3234_);
if (lean_obj_tag(v_tc_x3f_3235_) == 1)
{
if (lean_obj_tag(v_a_3229_) == 0)
{
lean_object* v_val_3240_; 
lean_del_object(v___x_3231_);
v_val_3240_ = lean_ctor_get(v_tc_x3f_3235_, 0);
lean_inc(v_val_3240_);
lean_dec_ref_known(v_tc_x3f_3235_, 1);
v___y_3222_ = v_val_3240_;
v___y_3223_ = v___x_3239_;
goto v___jp_3221_;
}
else
{
lean_object* v_val_3241_; lean_object* v_val_3242_; uint8_t v___x_3243_; 
v_val_3241_ = lean_ctor_get(v_tc_x3f_3235_, 0);
lean_inc_n(v_val_3241_, 2);
lean_dec_ref_known(v_tc_x3f_3235_, 1);
v_val_3242_ = lean_ctor_get(v_a_3229_, 0);
lean_inc(v_val_3242_);
lean_dec_ref_known(v_a_3229_, 1);
v___x_3243_ = l_Lake_instDecidableEqToolchainVer_decEq(v_val_3242_, v_val_3241_);
if (v___x_3243_ == 0)
{
lean_del_object(v___x_3231_);
v___y_3222_ = v_val_3241_;
v___y_3223_ = v___x_3243_;
goto v___jp_3221_;
}
else
{
lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3248_; 
lean_dec(v_val_3241_);
lean_dec_ref(v_rootToolchainFile_3071_);
lean_dec(v_lakeArgs_x3f_3063_);
lean_dec_ref(v_lakeEnv_3062_);
v___x_3244_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__15));
lean_inc_ref(v_a_3022_);
v___x_3245_ = lean_apply_2(v_a_3022_, v___x_3244_, lean_box(0));
v___x_3246_ = lean_box(0);
if (v_isShared_3232_ == 0)
{
lean_ctor_set(v___x_3231_, 0, v___x_3246_);
v___x_3248_ = v___x_3231_;
goto v_reusejp_3247_;
}
else
{
lean_object* v_reuseFailAlloc_3249_; 
v_reuseFailAlloc_3249_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3249_, 0, v___x_3246_);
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
lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3253_; 
lean_dec(v_tc_x3f_3235_);
lean_dec(v_a_3229_);
lean_dec_ref(v_rootToolchainFile_3071_);
lean_dec(v_lakeArgs_x3f_3063_);
lean_dec_ref(v_lakeEnv_3062_);
v___x_3250_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__17));
lean_inc_ref(v_a_3022_);
v___x_3251_ = lean_apply_2(v_a_3022_, v___x_3250_, lean_box(0));
if (v_isShared_3232_ == 0)
{
lean_ctor_set(v___x_3231_, 0, v___x_3251_);
v___x_3253_ = v___x_3231_;
goto v_reusejp_3252_;
}
else
{
lean_object* v_reuseFailAlloc_3254_; 
v_reuseFailAlloc_3254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3254_, 0, v___x_3251_);
v___x_3253_ = v_reuseFailAlloc_3254_;
goto v_reusejp_3252_;
}
v_reusejp_3252_:
{
return v___x_3253_;
}
}
}
else
{
lean_del_object(v___x_3231_);
lean_dec(v_a_3229_);
lean_dec_ref(v_rootToolchainFile_3071_);
lean_dec(v_lakeArgs_x3f_3063_);
lean_dec_ref(v_lakeEnv_3062_);
if (lean_obj_tag(v_tc_x3f_3235_) == 1)
{
if (v_fixed_3237_ == 0)
{
lean_object* v_val_3255_; lean_object* v___x_3256_; 
v_val_3255_ = lean_ctor_get(v_tc_x3f_3235_, 0);
lean_inc(v_val_3255_);
lean_dec_ref_known(v_tc_x3f_3235_, 1);
v___x_3256_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__2));
v___y_3054_ = v_val_3255_;
v___y_3055_ = v_clashes_3236_;
v___y_3056_ = v_src_3234_;
v___y_3057_ = v___x_3239_;
v___y_3058_ = v___x_3238_;
v___y_3059_ = v___x_3256_;
goto v___jp_3053_;
}
else
{
lean_object* v_val_3257_; lean_object* v___x_3258_; 
v_val_3257_ = lean_ctor_get(v_tc_x3f_3235_, 0);
lean_inc(v_val_3257_);
lean_dec_ref_known(v_tc_x3f_3235_, 1);
v___x_3258_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__3));
v___y_3054_ = v_val_3257_;
v___y_3055_ = v_clashes_3236_;
v___y_3056_ = v_src_3234_;
v___y_3057_ = v___x_3239_;
v___y_3058_ = v___x_3238_;
v___y_3059_ = v___x_3258_;
goto v___jp_3053_;
}
}
else
{
lean_object* v___x_3259_; 
lean_dec(v_tc_x3f_3235_);
lean_dec(v_src_3234_);
v___x_3259_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__18));
v___y_3033_ = v_clashes_3236_;
v___y_3034_ = v___x_3238_;
v___y_3035_ = v___x_3259_;
goto v___jp_3032_;
}
}
}
}
}
else
{
lean_object* v_a_3282_; lean_object* v___x_3284_; uint8_t v_isShared_3285_; uint8_t v_isSharedCheck_3294_; 
lean_dec_ref(v_rootToolchainFile_3071_);
lean_dec_ref(v_config_3069_);
lean_dec_ref(v_dir_3068_);
lean_dec(v_baseName_3067_);
lean_dec(v_lakeArgs_x3f_3063_);
lean_dec_ref(v_lakeEnv_3062_);
v_a_3282_ = lean_ctor_get(v___x_3228_, 0);
v_isSharedCheck_3294_ = !lean_is_exclusive(v___x_3228_);
if (v_isSharedCheck_3294_ == 0)
{
v___x_3284_ = v___x_3228_;
v_isShared_3285_ = v_isSharedCheck_3294_;
goto v_resetjp_3283_;
}
else
{
lean_inc(v_a_3282_);
lean_dec(v___x_3228_);
v___x_3284_ = lean_box(0);
v_isShared_3285_ = v_isSharedCheck_3294_;
goto v_resetjp_3283_;
}
v_resetjp_3283_:
{
lean_object* v___x_3286_; uint8_t v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; lean_object* v___x_3290_; lean_object* v___x_3292_; 
v___x_3286_ = lean_io_error_to_string(v_a_3282_);
v___x_3287_ = 3;
v___x_3288_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3288_, 0, v___x_3286_);
lean_ctor_set_uint8(v___x_3288_, sizeof(void*)*1, v___x_3287_);
lean_inc_ref(v_a_3022_);
v___x_3289_ = lean_apply_2(v_a_3022_, v___x_3288_, lean_box(0));
v___x_3290_ = lean_box(0);
if (v_isShared_3285_ == 0)
{
lean_ctor_set(v___x_3284_, 0, v___x_3290_);
v___x_3292_ = v___x_3284_;
goto v_reusejp_3291_;
}
else
{
lean_object* v_reuseFailAlloc_3293_; 
v_reuseFailAlloc_3293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3293_, 0, v___x_3290_);
v___x_3292_ = v_reuseFailAlloc_3293_;
goto v_reusejp_3291_;
}
v_reusejp_3291_:
{
return v___x_3292_;
}
}
}
v___jp_3026_:
{
uint8_t v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; 
v___x_3028_ = 2;
v___x_3029_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3029_, 0, v___y_3027_);
lean_ctor_set_uint8(v___x_3029_, sizeof(void*)*1, v___x_3028_);
lean_inc_ref(v_a_3022_);
v___x_3030_ = lean_apply_2(v_a_3022_, v___x_3029_, lean_box(0));
v___x_3031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3031_, 0, v___x_3030_);
return v___x_3031_;
}
v___jp_3032_:
{
size_t v___x_3036_; size_t v___x_3037_; lean_object* v___x_3038_; 
v___x_3036_ = ((size_t)0ULL);
v___x_3037_ = lean_usize_of_nat(v___y_3034_);
v___x_3038_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0(v___y_3034_, v___y_3033_, v___x_3036_, v___x_3037_, v___y_3035_);
lean_dec_ref(v___y_3033_);
lean_dec(v___y_3034_);
v___y_3027_ = v___x_3038_;
goto v___jp_3026_;
}
v___jp_3039_:
{
lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; 
lean_inc_ref(v___y_3042_);
v___x_3047_ = lean_string_append(v___y_3042_, v___y_3046_);
lean_dec_ref(v___y_3046_);
v___x_3048_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain_spec__0_spec__0___closed__0));
v___x_3049_ = lean_string_append(v___x_3047_, v___x_3048_);
v___x_3050_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_3043_, v___y_3045_);
v___x_3051_ = lean_string_append(v___x_3049_, v___x_3050_);
lean_dec_ref(v___x_3050_);
v___x_3052_ = lean_string_append(v___x_3051_, v___y_3041_);
if (v___y_3045_ == 0)
{
lean_dec(v___y_3044_);
lean_dec_ref(v___y_3040_);
v___y_3027_ = v___x_3052_;
goto v___jp_3026_;
}
else
{
v___y_3033_ = v___y_3040_;
v___y_3034_ = v___y_3044_;
v___y_3035_ = v___x_3052_;
goto v___jp_3032_;
}
}
v___jp_3053_:
{
lean_object* v___x_3060_; lean_object* v_toString_3061_; 
v___x_3060_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__0));
v_toString_3061_ = lean_ctor_get(v___y_3054_, 0);
lean_inc_ref(v_toString_3061_);
lean_dec_ref(v___y_3054_);
v___y_3040_ = v___y_3055_;
v___y_3041_ = v___y_3059_;
v___y_3042_ = v___x_3060_;
v___y_3043_ = v___y_3056_;
v___y_3044_ = v___y_3058_;
v___y_3045_ = v___y_3057_;
v___y_3046_ = v_toString_3061_;
goto v___jp_3039_;
}
v___jp_3072_:
{
lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; uint8_t v___x_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; 
lean_inc_ref(v___y_3074_);
v___x_3077_ = lean_string_append(v___y_3074_, v___y_3076_);
v___x_3078_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__3));
v___x_3079_ = lean_string_append(v___x_3077_, v___x_3078_);
v___x_3080_ = 1;
v___x_3081_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3081_, 0, v___x_3079_);
lean_ctor_set_uint8(v___x_3081_, sizeof(void*)*1, v___x_3080_);
lean_inc_ref(v_a_3022_);
v___x_3082_ = lean_apply_2(v_a_3022_, v___x_3081_, lean_box(0));
v___x_3083_ = l_IO_FS_writeFile(v_rootToolchainFile_3071_, v___y_3076_);
lean_dec_ref(v_rootToolchainFile_3071_);
if (lean_obj_tag(v___x_3083_) == 0)
{
lean_dec_ref_known(v___x_3083_, 1);
if (lean_obj_tag(v_lakeArgs_x3f_3063_) == 1)
{
lean_object* v_elan_x3f_3084_; 
v_elan_x3f_3084_ = lean_ctor_get(v_lakeEnv_3062_, 2);
if (lean_obj_tag(v_elan_x3f_3084_) == 1)
{
lean_object* v_val_3085_; lean_object* v_val_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v_elan_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; 
v_val_3085_ = lean_ctor_get(v_lakeArgs_x3f_3063_, 0);
lean_inc(v_val_3085_);
lean_dec_ref_known(v_lakeArgs_x3f_3063_, 1);
v_val_3086_ = lean_ctor_get(v_elan_x3f_3084_, 0);
v___x_3087_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__2));
lean_inc_ref(v_a_3022_);
v___x_3088_ = lean_apply_2(v_a_3022_, v___x_3087_, lean_box(0));
v___x_3089_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__3));
v_elan_3090_ = lean_ctor_get(v_val_3086_, 1);
lean_inc_ref(v_elan_3090_);
v___x_3091_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__6));
v___x_3092_ = lean_unsigned_to_nat(4u);
v___x_3093_ = lean_mk_empty_array_with_capacity(v___x_3092_);
lean_dec_ref(v___x_3093_);
v___x_3094_ = lean_obj_once(&l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8, &l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8_once, _init_l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__8);
v___x_3095_ = lean_array_push(v___x_3094_, v___y_3076_);
v___x_3096_ = lean_array_push(v___x_3095_, v___x_3091_);
v___x_3097_ = l_Array_append___redArg(v___x_3096_, v_val_3085_);
lean_dec(v_val_3085_);
v___x_3098_ = lean_box(0);
v___x_3099_ = l_Lake_Env_noToolchainVars(v_lakeEnv_3062_);
v___x_3100_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_3100_, 0, v___x_3089_);
lean_ctor_set(v___x_3100_, 1, v_elan_3090_);
lean_ctor_set(v___x_3100_, 2, v___x_3097_);
lean_ctor_set(v___x_3100_, 3, v___x_3098_);
lean_ctor_set(v___x_3100_, 4, v___x_3099_);
lean_ctor_set_uint8(v___x_3100_, sizeof(void*)*5, v___y_3075_);
lean_ctor_set_uint8(v___x_3100_, sizeof(void*)*5 + 1, v___y_3073_);
v___x_3101_ = lean_io_process_spawn(v___x_3100_);
if (lean_obj_tag(v___x_3101_) == 0)
{
lean_object* v_a_3102_; lean_object* v___x_3103_; 
v_a_3102_ = lean_ctor_get(v___x_3101_, 0);
lean_inc(v_a_3102_);
lean_dec_ref_known(v___x_3101_, 1);
v___x_3103_ = lean_io_process_child_wait(v___x_3089_, v_a_3102_);
lean_dec(v_a_3102_);
if (lean_obj_tag(v___x_3103_) == 0)
{
lean_object* v_a_3104_; uint32_t v___x_3105_; uint8_t v___x_3106_; uint32_t v___x_3107_; lean_object* v___x_3108_; 
v_a_3104_ = lean_ctor_get(v___x_3103_, 0);
lean_inc(v_a_3104_);
lean_dec_ref_known(v___x_3103_, 1);
v___x_3105_ = lean_unbox_uint32(v_a_3104_);
lean_dec(v_a_3104_);
v___x_3106_ = lean_uint32_to_uint8(v___x_3105_);
v___x_3107_ = 2000;
v___x_3108_ = lean_io_exit(v___x_3106_, v___x_3107_);
if (lean_obj_tag(v___x_3108_) == 0)
{
lean_object* v_a_3109_; lean_object* v___x_3111_; uint8_t v_isShared_3112_; uint8_t v_isSharedCheck_3116_; 
v_a_3109_ = lean_ctor_get(v___x_3108_, 0);
v_isSharedCheck_3116_ = !lean_is_exclusive(v___x_3108_);
if (v_isSharedCheck_3116_ == 0)
{
v___x_3111_ = v___x_3108_;
v_isShared_3112_ = v_isSharedCheck_3116_;
goto v_resetjp_3110_;
}
else
{
lean_inc(v_a_3109_);
lean_dec(v___x_3108_);
v___x_3111_ = lean_box(0);
v_isShared_3112_ = v_isSharedCheck_3116_;
goto v_resetjp_3110_;
}
v_resetjp_3110_:
{
lean_object* v___x_3114_; 
if (v_isShared_3112_ == 0)
{
v___x_3114_ = v___x_3111_;
goto v_reusejp_3113_;
}
else
{
lean_object* v_reuseFailAlloc_3115_; 
v_reuseFailAlloc_3115_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3115_, 0, v_a_3109_);
v___x_3114_ = v_reuseFailAlloc_3115_;
goto v_reusejp_3113_;
}
v_reusejp_3113_:
{
return v___x_3114_;
}
}
}
else
{
lean_object* v_a_3117_; lean_object* v___x_3119_; uint8_t v_isShared_3120_; uint8_t v_isSharedCheck_3129_; 
v_a_3117_ = lean_ctor_get(v___x_3108_, 0);
v_isSharedCheck_3129_ = !lean_is_exclusive(v___x_3108_);
if (v_isSharedCheck_3129_ == 0)
{
v___x_3119_ = v___x_3108_;
v_isShared_3120_ = v_isSharedCheck_3129_;
goto v_resetjp_3118_;
}
else
{
lean_inc(v_a_3117_);
lean_dec(v___x_3108_);
v___x_3119_ = lean_box(0);
v_isShared_3120_ = v_isSharedCheck_3129_;
goto v_resetjp_3118_;
}
v_resetjp_3118_:
{
lean_object* v___x_3121_; uint8_t v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3127_; 
v___x_3121_ = lean_io_error_to_string(v_a_3117_);
v___x_3122_ = 3;
v___x_3123_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3123_, 0, v___x_3121_);
lean_ctor_set_uint8(v___x_3123_, sizeof(void*)*1, v___x_3122_);
lean_inc_ref(v_a_3022_);
v___x_3124_ = lean_apply_2(v_a_3022_, v___x_3123_, lean_box(0));
v___x_3125_ = lean_box(0);
if (v_isShared_3120_ == 0)
{
lean_ctor_set(v___x_3119_, 0, v___x_3125_);
v___x_3127_ = v___x_3119_;
goto v_reusejp_3126_;
}
else
{
lean_object* v_reuseFailAlloc_3128_; 
v_reuseFailAlloc_3128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3128_, 0, v___x_3125_);
v___x_3127_ = v_reuseFailAlloc_3128_;
goto v_reusejp_3126_;
}
v_reusejp_3126_:
{
return v___x_3127_;
}
}
}
}
else
{
lean_object* v_a_3130_; lean_object* v___x_3132_; uint8_t v_isShared_3133_; uint8_t v_isSharedCheck_3142_; 
v_a_3130_ = lean_ctor_get(v___x_3103_, 0);
v_isSharedCheck_3142_ = !lean_is_exclusive(v___x_3103_);
if (v_isSharedCheck_3142_ == 0)
{
v___x_3132_ = v___x_3103_;
v_isShared_3133_ = v_isSharedCheck_3142_;
goto v_resetjp_3131_;
}
else
{
lean_inc(v_a_3130_);
lean_dec(v___x_3103_);
v___x_3132_ = lean_box(0);
v_isShared_3133_ = v_isSharedCheck_3142_;
goto v_resetjp_3131_;
}
v_resetjp_3131_:
{
lean_object* v___x_3134_; uint8_t v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3140_; 
v___x_3134_ = lean_io_error_to_string(v_a_3130_);
v___x_3135_ = 3;
v___x_3136_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3136_, 0, v___x_3134_);
lean_ctor_set_uint8(v___x_3136_, sizeof(void*)*1, v___x_3135_);
lean_inc_ref(v_a_3022_);
v___x_3137_ = lean_apply_2(v_a_3022_, v___x_3136_, lean_box(0));
v___x_3138_ = lean_box(0);
if (v_isShared_3133_ == 0)
{
lean_ctor_set(v___x_3132_, 0, v___x_3138_);
v___x_3140_ = v___x_3132_;
goto v_reusejp_3139_;
}
else
{
lean_object* v_reuseFailAlloc_3141_; 
v_reuseFailAlloc_3141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3141_, 0, v___x_3138_);
v___x_3140_ = v_reuseFailAlloc_3141_;
goto v_reusejp_3139_;
}
v_reusejp_3139_:
{
return v___x_3140_;
}
}
}
}
else
{
lean_object* v_a_3143_; lean_object* v___x_3145_; uint8_t v_isShared_3146_; uint8_t v_isSharedCheck_3155_; 
v_a_3143_ = lean_ctor_get(v___x_3101_, 0);
v_isSharedCheck_3155_ = !lean_is_exclusive(v___x_3101_);
if (v_isSharedCheck_3155_ == 0)
{
v___x_3145_ = v___x_3101_;
v_isShared_3146_ = v_isSharedCheck_3155_;
goto v_resetjp_3144_;
}
else
{
lean_inc(v_a_3143_);
lean_dec(v___x_3101_);
v___x_3145_ = lean_box(0);
v_isShared_3146_ = v_isSharedCheck_3155_;
goto v_resetjp_3144_;
}
v_resetjp_3144_:
{
lean_object* v___x_3147_; uint8_t v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3153_; 
v___x_3147_ = lean_io_error_to_string(v_a_3143_);
v___x_3148_ = 3;
v___x_3149_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3149_, 0, v___x_3147_);
lean_ctor_set_uint8(v___x_3149_, sizeof(void*)*1, v___x_3148_);
lean_inc_ref(v_a_3022_);
v___x_3150_ = lean_apply_2(v_a_3022_, v___x_3149_, lean_box(0));
v___x_3151_ = lean_box(0);
if (v_isShared_3146_ == 0)
{
lean_ctor_set(v___x_3145_, 0, v___x_3151_);
v___x_3153_ = v___x_3145_;
goto v_reusejp_3152_;
}
else
{
lean_object* v_reuseFailAlloc_3154_; 
v_reuseFailAlloc_3154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3154_, 0, v___x_3151_);
v___x_3153_ = v_reuseFailAlloc_3154_;
goto v_reusejp_3152_;
}
v_reusejp_3152_:
{
return v___x_3153_;
}
}
}
}
else
{
lean_object* v___x_3156_; lean_object* v___x_3157_; uint8_t v___x_3158_; uint32_t v___x_3159_; lean_object* v___x_3160_; 
lean_dec_ref_known(v_lakeArgs_x3f_3063_, 1);
lean_dec_ref(v___y_3076_);
lean_dec_ref(v_lakeEnv_3062_);
v___x_3156_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__10));
lean_inc_ref(v_a_3022_);
v___x_3157_ = lean_apply_2(v_a_3022_, v___x_3156_, lean_box(0));
v___x_3158_ = 4;
v___x_3159_ = 2000;
v___x_3160_ = lean_io_exit(v___x_3158_, v___x_3159_);
if (lean_obj_tag(v___x_3160_) == 0)
{
lean_object* v_a_3161_; lean_object* v___x_3163_; uint8_t v_isShared_3164_; uint8_t v_isSharedCheck_3168_; 
v_a_3161_ = lean_ctor_get(v___x_3160_, 0);
v_isSharedCheck_3168_ = !lean_is_exclusive(v___x_3160_);
if (v_isSharedCheck_3168_ == 0)
{
v___x_3163_ = v___x_3160_;
v_isShared_3164_ = v_isSharedCheck_3168_;
goto v_resetjp_3162_;
}
else
{
lean_inc(v_a_3161_);
lean_dec(v___x_3160_);
v___x_3163_ = lean_box(0);
v_isShared_3164_ = v_isSharedCheck_3168_;
goto v_resetjp_3162_;
}
v_resetjp_3162_:
{
lean_object* v___x_3166_; 
if (v_isShared_3164_ == 0)
{
v___x_3166_ = v___x_3163_;
goto v_reusejp_3165_;
}
else
{
lean_object* v_reuseFailAlloc_3167_; 
v_reuseFailAlloc_3167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3167_, 0, v_a_3161_);
v___x_3166_ = v_reuseFailAlloc_3167_;
goto v_reusejp_3165_;
}
v_reusejp_3165_:
{
return v___x_3166_;
}
}
}
else
{
lean_object* v_a_3169_; lean_object* v___x_3171_; uint8_t v_isShared_3172_; uint8_t v_isSharedCheck_3181_; 
v_a_3169_ = lean_ctor_get(v___x_3160_, 0);
v_isSharedCheck_3181_ = !lean_is_exclusive(v___x_3160_);
if (v_isSharedCheck_3181_ == 0)
{
v___x_3171_ = v___x_3160_;
v_isShared_3172_ = v_isSharedCheck_3181_;
goto v_resetjp_3170_;
}
else
{
lean_inc(v_a_3169_);
lean_dec(v___x_3160_);
v___x_3171_ = lean_box(0);
v_isShared_3172_ = v_isSharedCheck_3181_;
goto v_resetjp_3170_;
}
v_resetjp_3170_:
{
lean_object* v___x_3173_; uint8_t v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; lean_object* v___x_3179_; 
v___x_3173_ = lean_io_error_to_string(v_a_3169_);
v___x_3174_ = 3;
v___x_3175_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3175_, 0, v___x_3173_);
lean_ctor_set_uint8(v___x_3175_, sizeof(void*)*1, v___x_3174_);
lean_inc_ref(v_a_3022_);
v___x_3176_ = lean_apply_2(v_a_3022_, v___x_3175_, lean_box(0));
v___x_3177_ = lean_box(0);
if (v_isShared_3172_ == 0)
{
lean_ctor_set(v___x_3171_, 0, v___x_3177_);
v___x_3179_ = v___x_3171_;
goto v_reusejp_3178_;
}
else
{
lean_object* v_reuseFailAlloc_3180_; 
v_reuseFailAlloc_3180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3180_, 0, v___x_3177_);
v___x_3179_ = v_reuseFailAlloc_3180_;
goto v_reusejp_3178_;
}
v_reusejp_3178_:
{
return v___x_3179_;
}
}
}
}
}
else
{
lean_object* v___x_3182_; lean_object* v___x_3183_; uint8_t v___x_3184_; uint32_t v___x_3185_; lean_object* v___x_3186_; 
lean_dec_ref(v___y_3076_);
lean_dec(v_lakeArgs_x3f_3063_);
lean_dec_ref(v_lakeEnv_3062_);
v___x_3182_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__12));
lean_inc_ref(v_a_3022_);
v___x_3183_ = lean_apply_2(v_a_3022_, v___x_3182_, lean_box(0));
v___x_3184_ = 4;
v___x_3185_ = 2000;
v___x_3186_ = lean_io_exit(v___x_3184_, v___x_3185_);
if (lean_obj_tag(v___x_3186_) == 0)
{
lean_object* v_a_3187_; lean_object* v___x_3189_; uint8_t v_isShared_3190_; uint8_t v_isSharedCheck_3194_; 
v_a_3187_ = lean_ctor_get(v___x_3186_, 0);
v_isSharedCheck_3194_ = !lean_is_exclusive(v___x_3186_);
if (v_isSharedCheck_3194_ == 0)
{
v___x_3189_ = v___x_3186_;
v_isShared_3190_ = v_isSharedCheck_3194_;
goto v_resetjp_3188_;
}
else
{
lean_inc(v_a_3187_);
lean_dec(v___x_3186_);
v___x_3189_ = lean_box(0);
v_isShared_3190_ = v_isSharedCheck_3194_;
goto v_resetjp_3188_;
}
v_resetjp_3188_:
{
lean_object* v___x_3192_; 
if (v_isShared_3190_ == 0)
{
v___x_3192_ = v___x_3189_;
goto v_reusejp_3191_;
}
else
{
lean_object* v_reuseFailAlloc_3193_; 
v_reuseFailAlloc_3193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3193_, 0, v_a_3187_);
v___x_3192_ = v_reuseFailAlloc_3193_;
goto v_reusejp_3191_;
}
v_reusejp_3191_:
{
return v___x_3192_;
}
}
}
else
{
lean_object* v_a_3195_; lean_object* v___x_3197_; uint8_t v_isShared_3198_; uint8_t v_isSharedCheck_3207_; 
v_a_3195_ = lean_ctor_get(v___x_3186_, 0);
v_isSharedCheck_3207_ = !lean_is_exclusive(v___x_3186_);
if (v_isSharedCheck_3207_ == 0)
{
v___x_3197_ = v___x_3186_;
v_isShared_3198_ = v_isSharedCheck_3207_;
goto v_resetjp_3196_;
}
else
{
lean_inc(v_a_3195_);
lean_dec(v___x_3186_);
v___x_3197_ = lean_box(0);
v_isShared_3198_ = v_isSharedCheck_3207_;
goto v_resetjp_3196_;
}
v_resetjp_3196_:
{
lean_object* v___x_3199_; uint8_t v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3205_; 
v___x_3199_ = lean_io_error_to_string(v_a_3195_);
v___x_3200_ = 3;
v___x_3201_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3201_, 0, v___x_3199_);
lean_ctor_set_uint8(v___x_3201_, sizeof(void*)*1, v___x_3200_);
lean_inc_ref(v_a_3022_);
v___x_3202_ = lean_apply_2(v_a_3022_, v___x_3201_, lean_box(0));
v___x_3203_ = lean_box(0);
if (v_isShared_3198_ == 0)
{
lean_ctor_set(v___x_3197_, 0, v___x_3203_);
v___x_3205_ = v___x_3197_;
goto v_reusejp_3204_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v___x_3203_);
v___x_3205_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3204_;
}
v_reusejp_3204_:
{
return v___x_3205_;
}
}
}
}
}
else
{
lean_object* v_a_3208_; lean_object* v___x_3210_; uint8_t v_isShared_3211_; uint8_t v_isSharedCheck_3220_; 
lean_dec_ref(v___y_3076_);
lean_dec(v_lakeArgs_x3f_3063_);
lean_dec_ref(v_lakeEnv_3062_);
v_a_3208_ = lean_ctor_get(v___x_3083_, 0);
v_isSharedCheck_3220_ = !lean_is_exclusive(v___x_3083_);
if (v_isSharedCheck_3220_ == 0)
{
v___x_3210_ = v___x_3083_;
v_isShared_3211_ = v_isSharedCheck_3220_;
goto v_resetjp_3209_;
}
else
{
lean_inc(v_a_3208_);
lean_dec(v___x_3083_);
v___x_3210_ = lean_box(0);
v_isShared_3211_ = v_isSharedCheck_3220_;
goto v_resetjp_3209_;
}
v_resetjp_3209_:
{
lean_object* v___x_3212_; uint8_t v___x_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; lean_object* v___x_3216_; lean_object* v___x_3218_; 
v___x_3212_ = lean_io_error_to_string(v_a_3208_);
v___x_3213_ = 3;
v___x_3214_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3214_, 0, v___x_3212_);
lean_ctor_set_uint8(v___x_3214_, sizeof(void*)*1, v___x_3213_);
lean_inc_ref(v_a_3022_);
v___x_3215_ = lean_apply_2(v_a_3022_, v___x_3214_, lean_box(0));
v___x_3216_ = lean_box(0);
if (v_isShared_3211_ == 0)
{
lean_ctor_set(v___x_3210_, 0, v___x_3216_);
v___x_3218_ = v___x_3210_;
goto v_reusejp_3217_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(1, 1, 0);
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
}
v___jp_3221_:
{
uint8_t v___x_3224_; lean_object* v___x_3225_; lean_object* v_toString_3226_; 
v___x_3224_ = 1;
v___x_3225_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___closed__13));
v_toString_3226_ = lean_ctor_get(v___y_3222_, 0);
lean_inc_ref(v_toString_3226_);
lean_dec_ref(v___y_3222_);
v___y_3073_ = v___y_3223_;
v___y_3074_ = v___x_3225_;
v___y_3075_ = v___x_3224_;
v___y_3076_ = v_toString_3226_;
goto v___jp_3072_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9___boxed(lean_object* v_a_3295_, lean_object* v_ws_3296_, lean_object* v_rootDeps_3297_, lean_object* v_a_3298_){
_start:
{
lean_object* v_res_3299_; 
v_res_3299_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_3295_, v_ws_3296_, v_rootDeps_3297_);
lean_dec_ref(v_rootDeps_3297_);
lean_dec_ref(v_a_3295_);
return v_res_3299_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(lean_object* v_msg_3300_){
_start:
{
lean_object* v___x_3301_; lean_object* v___x_3302_; 
v___x_3301_ = lean_box(1);
v___x_3302_ = lean_panic_fn_borrowed(v___x_3301_, v_msg_3300_);
return v___x_3302_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; 
v___x_3306_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__2));
v___x_3307_ = lean_unsigned_to_nat(35u);
v___x_3308_ = lean_unsigned_to_nat(182u);
v___x_3309_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__1));
v___x_3310_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3311_ = l_mkPanicMessageWithDecl(v___x_3310_, v___x_3309_, v___x_3308_, v___x_3307_, v___x_3306_);
return v___x_3311_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4(void){
_start:
{
lean_object* v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; 
v___x_3312_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__2));
v___x_3313_ = lean_unsigned_to_nat(21u);
v___x_3314_ = lean_unsigned_to_nat(183u);
v___x_3315_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__1));
v___x_3316_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3317_ = l_mkPanicMessageWithDecl(v___x_3316_, v___x_3315_, v___x_3314_, v___x_3313_, v___x_3312_);
return v___x_3317_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7(void){
_start:
{
lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; 
v___x_3320_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__6));
v___x_3321_ = lean_unsigned_to_nat(35u);
v___x_3322_ = lean_unsigned_to_nat(276u);
v___x_3323_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__5));
v___x_3324_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3325_ = l_mkPanicMessageWithDecl(v___x_3324_, v___x_3323_, v___x_3322_, v___x_3321_, v___x_3320_);
return v___x_3325_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8(void){
_start:
{
lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; 
v___x_3326_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__6));
v___x_3327_ = lean_unsigned_to_nat(21u);
v___x_3328_ = lean_unsigned_to_nat(277u);
v___x_3329_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__5));
v___x_3330_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__0));
v___x_3331_ = l_mkPanicMessageWithDecl(v___x_3330_, v___x_3329_, v___x_3328_, v___x_3327_, v___x_3326_);
return v___x_3331_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(lean_object* v_k_3332_, lean_object* v_v_3333_, lean_object* v_t_3334_){
_start:
{
if (lean_obj_tag(v_t_3334_) == 0)
{
lean_object* v_size_3335_; lean_object* v_k_3336_; lean_object* v_v_3337_; lean_object* v_l_3338_; lean_object* v_r_3339_; lean_object* v___x_3341_; uint8_t v_isShared_3342_; uint8_t v_isSharedCheck_3695_; 
v_size_3335_ = lean_ctor_get(v_t_3334_, 0);
v_k_3336_ = lean_ctor_get(v_t_3334_, 1);
v_v_3337_ = lean_ctor_get(v_t_3334_, 2);
v_l_3338_ = lean_ctor_get(v_t_3334_, 3);
v_r_3339_ = lean_ctor_get(v_t_3334_, 4);
v_isSharedCheck_3695_ = !lean_is_exclusive(v_t_3334_);
if (v_isSharedCheck_3695_ == 0)
{
v___x_3341_ = v_t_3334_;
v_isShared_3342_ = v_isSharedCheck_3695_;
goto v_resetjp_3340_;
}
else
{
lean_inc(v_r_3339_);
lean_inc(v_l_3338_);
lean_inc(v_v_3337_);
lean_inc(v_k_3336_);
lean_inc(v_size_3335_);
lean_dec(v_t_3334_);
v___x_3341_ = lean_box(0);
v_isShared_3342_ = v_isSharedCheck_3695_;
goto v_resetjp_3340_;
}
v_resetjp_3340_:
{
uint8_t v___x_3343_; 
v___x_3343_ = lean_string_compare(v_k_3332_, v_k_3336_);
switch(v___x_3343_)
{
case 0:
{
lean_object* v___x_3344_; 
lean_dec(v_size_3335_);
v___x_3344_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_3332_, v_v_3333_, v_l_3338_);
if (lean_obj_tag(v_r_3339_) == 0)
{
if (lean_obj_tag(v___x_3344_) == 0)
{
lean_object* v_size_3345_; lean_object* v_size_3346_; lean_object* v_k_3347_; lean_object* v_v_3348_; lean_object* v_l_3349_; lean_object* v_r_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; uint8_t v___x_3353_; 
v_size_3345_ = lean_ctor_get(v_r_3339_, 0);
v_size_3346_ = lean_ctor_get(v___x_3344_, 0);
v_k_3347_ = lean_ctor_get(v___x_3344_, 1);
v_v_3348_ = lean_ctor_get(v___x_3344_, 2);
v_l_3349_ = lean_ctor_get(v___x_3344_, 3);
v_r_3350_ = lean_ctor_get(v___x_3344_, 4);
lean_inc(v_r_3350_);
v___x_3351_ = lean_unsigned_to_nat(3u);
v___x_3352_ = lean_nat_mul(v___x_3351_, v_size_3345_);
v___x_3353_ = lean_nat_dec_lt(v___x_3352_, v_size_3346_);
lean_dec(v___x_3352_);
if (v___x_3353_ == 0)
{
lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3358_; 
lean_dec(v_r_3350_);
v___x_3354_ = lean_unsigned_to_nat(1u);
v___x_3355_ = lean_nat_add(v___x_3354_, v_size_3346_);
v___x_3356_ = lean_nat_add(v___x_3355_, v_size_3345_);
lean_dec(v___x_3355_);
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 3, v___x_3344_);
lean_ctor_set(v___x_3341_, 0, v___x_3356_);
v___x_3358_ = v___x_3341_;
goto v_reusejp_3357_;
}
else
{
lean_object* v_reuseFailAlloc_3359_; 
v_reuseFailAlloc_3359_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3359_, 0, v___x_3356_);
lean_ctor_set(v_reuseFailAlloc_3359_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3359_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3359_, 3, v___x_3344_);
lean_ctor_set(v_reuseFailAlloc_3359_, 4, v_r_3339_);
v___x_3358_ = v_reuseFailAlloc_3359_;
goto v_reusejp_3357_;
}
v_reusejp_3357_:
{
return v___x_3358_;
}
}
else
{
lean_object* v___x_3361_; uint8_t v_isShared_3362_; uint8_t v_isSharedCheck_3431_; 
lean_inc(v_l_3349_);
lean_inc(v_v_3348_);
lean_inc(v_k_3347_);
lean_inc(v_size_3346_);
v_isSharedCheck_3431_ = !lean_is_exclusive(v___x_3344_);
if (v_isSharedCheck_3431_ == 0)
{
lean_object* v_unused_3432_; lean_object* v_unused_3433_; lean_object* v_unused_3434_; lean_object* v_unused_3435_; lean_object* v_unused_3436_; 
v_unused_3432_ = lean_ctor_get(v___x_3344_, 4);
lean_dec(v_unused_3432_);
v_unused_3433_ = lean_ctor_get(v___x_3344_, 3);
lean_dec(v_unused_3433_);
v_unused_3434_ = lean_ctor_get(v___x_3344_, 2);
lean_dec(v_unused_3434_);
v_unused_3435_ = lean_ctor_get(v___x_3344_, 1);
lean_dec(v_unused_3435_);
v_unused_3436_ = lean_ctor_get(v___x_3344_, 0);
lean_dec(v_unused_3436_);
v___x_3361_ = v___x_3344_;
v_isShared_3362_ = v_isSharedCheck_3431_;
goto v_resetjp_3360_;
}
else
{
lean_dec(v___x_3344_);
v___x_3361_ = lean_box(0);
v_isShared_3362_ = v_isSharedCheck_3431_;
goto v_resetjp_3360_;
}
v_resetjp_3360_:
{
if (lean_obj_tag(v_l_3349_) == 0)
{
if (lean_obj_tag(v_r_3350_) == 0)
{
lean_object* v_size_3363_; lean_object* v_size_3364_; lean_object* v_k_3365_; lean_object* v_v_3366_; lean_object* v_l_3367_; lean_object* v_r_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; uint8_t v___x_3371_; 
v_size_3363_ = lean_ctor_get(v_l_3349_, 0);
v_size_3364_ = lean_ctor_get(v_r_3350_, 0);
v_k_3365_ = lean_ctor_get(v_r_3350_, 1);
v_v_3366_ = lean_ctor_get(v_r_3350_, 2);
v_l_3367_ = lean_ctor_get(v_r_3350_, 3);
v_r_3368_ = lean_ctor_get(v_r_3350_, 4);
v___x_3369_ = lean_unsigned_to_nat(2u);
v___x_3370_ = lean_nat_mul(v___x_3369_, v_size_3363_);
v___x_3371_ = lean_nat_dec_lt(v_size_3364_, v___x_3370_);
lean_dec(v___x_3370_);
if (v___x_3371_ == 0)
{
lean_object* v___x_3373_; uint8_t v_isShared_3374_; uint8_t v_isSharedCheck_3401_; 
lean_inc(v_r_3368_);
lean_inc(v_l_3367_);
lean_inc(v_v_3366_);
lean_inc(v_k_3365_);
v_isSharedCheck_3401_ = !lean_is_exclusive(v_r_3350_);
if (v_isSharedCheck_3401_ == 0)
{
lean_object* v_unused_3402_; lean_object* v_unused_3403_; lean_object* v_unused_3404_; lean_object* v_unused_3405_; lean_object* v_unused_3406_; 
v_unused_3402_ = lean_ctor_get(v_r_3350_, 4);
lean_dec(v_unused_3402_);
v_unused_3403_ = lean_ctor_get(v_r_3350_, 3);
lean_dec(v_unused_3403_);
v_unused_3404_ = lean_ctor_get(v_r_3350_, 2);
lean_dec(v_unused_3404_);
v_unused_3405_ = lean_ctor_get(v_r_3350_, 1);
lean_dec(v_unused_3405_);
v_unused_3406_ = lean_ctor_get(v_r_3350_, 0);
lean_dec(v_unused_3406_);
v___x_3373_ = v_r_3350_;
v_isShared_3374_ = v_isSharedCheck_3401_;
goto v_resetjp_3372_;
}
else
{
lean_dec(v_r_3350_);
v___x_3373_ = lean_box(0);
v_isShared_3374_ = v_isSharedCheck_3401_;
goto v_resetjp_3372_;
}
v_resetjp_3372_:
{
lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___y_3379_; lean_object* v___y_3380_; lean_object* v___y_3381_; lean_object* v___x_3389_; lean_object* v___y_3391_; 
v___x_3375_ = lean_unsigned_to_nat(1u);
v___x_3376_ = lean_nat_add(v___x_3375_, v_size_3346_);
lean_dec(v_size_3346_);
v___x_3377_ = lean_nat_add(v___x_3376_, v_size_3345_);
lean_dec(v___x_3376_);
v___x_3389_ = lean_nat_add(v___x_3375_, v_size_3363_);
if (lean_obj_tag(v_l_3367_) == 0)
{
lean_object* v_size_3399_; 
v_size_3399_ = lean_ctor_get(v_l_3367_, 0);
lean_inc(v_size_3399_);
v___y_3391_ = v_size_3399_;
goto v___jp_3390_;
}
else
{
lean_object* v___x_3400_; 
v___x_3400_ = lean_unsigned_to_nat(0u);
v___y_3391_ = v___x_3400_;
goto v___jp_3390_;
}
v___jp_3378_:
{
lean_object* v___x_3382_; lean_object* v___x_3384_; 
v___x_3382_ = lean_nat_add(v___y_3380_, v___y_3381_);
lean_dec(v___y_3381_);
lean_dec(v___y_3380_);
if (v_isShared_3374_ == 0)
{
lean_ctor_set(v___x_3373_, 4, v_r_3339_);
lean_ctor_set(v___x_3373_, 3, v_r_3368_);
lean_ctor_set(v___x_3373_, 2, v_v_3337_);
lean_ctor_set(v___x_3373_, 1, v_k_3336_);
lean_ctor_set(v___x_3373_, 0, v___x_3382_);
v___x_3384_ = v___x_3373_;
goto v_reusejp_3383_;
}
else
{
lean_object* v_reuseFailAlloc_3388_; 
v_reuseFailAlloc_3388_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3388_, 0, v___x_3382_);
lean_ctor_set(v_reuseFailAlloc_3388_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3388_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3388_, 3, v_r_3368_);
lean_ctor_set(v_reuseFailAlloc_3388_, 4, v_r_3339_);
v___x_3384_ = v_reuseFailAlloc_3388_;
goto v_reusejp_3383_;
}
v_reusejp_3383_:
{
lean_object* v___x_3386_; 
if (v_isShared_3362_ == 0)
{
lean_ctor_set(v___x_3361_, 4, v___x_3384_);
lean_ctor_set(v___x_3361_, 3, v___y_3379_);
lean_ctor_set(v___x_3361_, 2, v_v_3366_);
lean_ctor_set(v___x_3361_, 1, v_k_3365_);
lean_ctor_set(v___x_3361_, 0, v___x_3377_);
v___x_3386_ = v___x_3361_;
goto v_reusejp_3385_;
}
else
{
lean_object* v_reuseFailAlloc_3387_; 
v_reuseFailAlloc_3387_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3387_, 0, v___x_3377_);
lean_ctor_set(v_reuseFailAlloc_3387_, 1, v_k_3365_);
lean_ctor_set(v_reuseFailAlloc_3387_, 2, v_v_3366_);
lean_ctor_set(v_reuseFailAlloc_3387_, 3, v___y_3379_);
lean_ctor_set(v_reuseFailAlloc_3387_, 4, v___x_3384_);
v___x_3386_ = v_reuseFailAlloc_3387_;
goto v_reusejp_3385_;
}
v_reusejp_3385_:
{
return v___x_3386_;
}
}
}
v___jp_3390_:
{
lean_object* v___x_3392_; lean_object* v___x_3394_; 
v___x_3392_ = lean_nat_add(v___x_3389_, v___y_3391_);
lean_dec(v___y_3391_);
lean_dec(v___x_3389_);
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v_l_3367_);
lean_ctor_set(v___x_3341_, 3, v_l_3349_);
lean_ctor_set(v___x_3341_, 2, v_v_3348_);
lean_ctor_set(v___x_3341_, 1, v_k_3347_);
lean_ctor_set(v___x_3341_, 0, v___x_3392_);
v___x_3394_ = v___x_3341_;
goto v_reusejp_3393_;
}
else
{
lean_object* v_reuseFailAlloc_3398_; 
v_reuseFailAlloc_3398_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3398_, 0, v___x_3392_);
lean_ctor_set(v_reuseFailAlloc_3398_, 1, v_k_3347_);
lean_ctor_set(v_reuseFailAlloc_3398_, 2, v_v_3348_);
lean_ctor_set(v_reuseFailAlloc_3398_, 3, v_l_3349_);
lean_ctor_set(v_reuseFailAlloc_3398_, 4, v_l_3367_);
v___x_3394_ = v_reuseFailAlloc_3398_;
goto v_reusejp_3393_;
}
v_reusejp_3393_:
{
lean_object* v___x_3395_; 
v___x_3395_ = lean_nat_add(v___x_3375_, v_size_3345_);
if (lean_obj_tag(v_r_3368_) == 0)
{
lean_object* v_size_3396_; 
v_size_3396_ = lean_ctor_get(v_r_3368_, 0);
lean_inc(v_size_3396_);
v___y_3379_ = v___x_3394_;
v___y_3380_ = v___x_3395_;
v___y_3381_ = v_size_3396_;
goto v___jp_3378_;
}
else
{
lean_object* v___x_3397_; 
v___x_3397_ = lean_unsigned_to_nat(0u);
v___y_3379_ = v___x_3394_;
v___y_3380_ = v___x_3395_;
v___y_3381_ = v___x_3397_;
goto v___jp_3378_;
}
}
}
}
}
else
{
lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3413_; 
lean_del_object(v___x_3341_);
v___x_3407_ = lean_unsigned_to_nat(1u);
v___x_3408_ = lean_nat_add(v___x_3407_, v_size_3346_);
lean_dec(v_size_3346_);
v___x_3409_ = lean_nat_add(v___x_3408_, v_size_3345_);
lean_dec(v___x_3408_);
v___x_3410_ = lean_nat_add(v___x_3407_, v_size_3345_);
v___x_3411_ = lean_nat_add(v___x_3410_, v_size_3364_);
lean_dec(v___x_3410_);
lean_inc_ref(v_r_3339_);
if (v_isShared_3362_ == 0)
{
lean_ctor_set(v___x_3361_, 4, v_r_3339_);
lean_ctor_set(v___x_3361_, 3, v_r_3350_);
lean_ctor_set(v___x_3361_, 2, v_v_3337_);
lean_ctor_set(v___x_3361_, 1, v_k_3336_);
lean_ctor_set(v___x_3361_, 0, v___x_3411_);
v___x_3413_ = v___x_3361_;
goto v_reusejp_3412_;
}
else
{
lean_object* v_reuseFailAlloc_3426_; 
v_reuseFailAlloc_3426_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3426_, 0, v___x_3411_);
lean_ctor_set(v_reuseFailAlloc_3426_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3426_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3426_, 3, v_r_3350_);
lean_ctor_set(v_reuseFailAlloc_3426_, 4, v_r_3339_);
v___x_3413_ = v_reuseFailAlloc_3426_;
goto v_reusejp_3412_;
}
v_reusejp_3412_:
{
lean_object* v___x_3415_; uint8_t v_isShared_3416_; uint8_t v_isSharedCheck_3420_; 
v_isSharedCheck_3420_ = !lean_is_exclusive(v_r_3339_);
if (v_isSharedCheck_3420_ == 0)
{
lean_object* v_unused_3421_; lean_object* v_unused_3422_; lean_object* v_unused_3423_; lean_object* v_unused_3424_; lean_object* v_unused_3425_; 
v_unused_3421_ = lean_ctor_get(v_r_3339_, 4);
lean_dec(v_unused_3421_);
v_unused_3422_ = lean_ctor_get(v_r_3339_, 3);
lean_dec(v_unused_3422_);
v_unused_3423_ = lean_ctor_get(v_r_3339_, 2);
lean_dec(v_unused_3423_);
v_unused_3424_ = lean_ctor_get(v_r_3339_, 1);
lean_dec(v_unused_3424_);
v_unused_3425_ = lean_ctor_get(v_r_3339_, 0);
lean_dec(v_unused_3425_);
v___x_3415_ = v_r_3339_;
v_isShared_3416_ = v_isSharedCheck_3420_;
goto v_resetjp_3414_;
}
else
{
lean_dec(v_r_3339_);
v___x_3415_ = lean_box(0);
v_isShared_3416_ = v_isSharedCheck_3420_;
goto v_resetjp_3414_;
}
v_resetjp_3414_:
{
lean_object* v___x_3418_; 
if (v_isShared_3416_ == 0)
{
lean_ctor_set(v___x_3415_, 4, v___x_3413_);
lean_ctor_set(v___x_3415_, 3, v_l_3349_);
lean_ctor_set(v___x_3415_, 2, v_v_3348_);
lean_ctor_set(v___x_3415_, 1, v_k_3347_);
lean_ctor_set(v___x_3415_, 0, v___x_3409_);
v___x_3418_ = v___x_3415_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3419_; 
v_reuseFailAlloc_3419_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3419_, 0, v___x_3409_);
lean_ctor_set(v_reuseFailAlloc_3419_, 1, v_k_3347_);
lean_ctor_set(v_reuseFailAlloc_3419_, 2, v_v_3348_);
lean_ctor_set(v_reuseFailAlloc_3419_, 3, v_l_3349_);
lean_ctor_set(v_reuseFailAlloc_3419_, 4, v___x_3413_);
v___x_3418_ = v_reuseFailAlloc_3419_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
return v___x_3418_;
}
}
}
}
}
else
{
lean_object* v___x_3427_; lean_object* v___x_3428_; 
lean_dec_ref_known(v_l_3349_, 5);
lean_del_object(v___x_3361_);
lean_dec(v_v_3348_);
lean_dec(v_k_3347_);
lean_dec(v_size_3346_);
lean_dec_ref_known(v_r_3339_, 5);
lean_del_object(v___x_3341_);
lean_dec(v_v_3337_);
lean_dec(v_k_3336_);
v___x_3427_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__3);
v___x_3428_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3427_);
return v___x_3428_;
}
}
else
{
lean_object* v___x_3429_; lean_object* v___x_3430_; 
lean_del_object(v___x_3361_);
lean_dec(v_r_3350_);
lean_dec(v_v_3348_);
lean_dec(v_k_3347_);
lean_dec(v_size_3346_);
lean_dec_ref_known(v_r_3339_, 5);
lean_del_object(v___x_3341_);
lean_dec(v_v_3337_);
lean_dec(v_k_3336_);
v___x_3429_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__4);
v___x_3430_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3429_);
return v___x_3430_;
}
}
}
}
else
{
lean_object* v_size_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3441_; 
v_size_3437_ = lean_ctor_get(v_r_3339_, 0);
v___x_3438_ = lean_unsigned_to_nat(1u);
v___x_3439_ = lean_nat_add(v___x_3438_, v_size_3437_);
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 3, v___x_3344_);
lean_ctor_set(v___x_3341_, 0, v___x_3439_);
v___x_3441_ = v___x_3341_;
goto v_reusejp_3440_;
}
else
{
lean_object* v_reuseFailAlloc_3442_; 
v_reuseFailAlloc_3442_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3442_, 0, v___x_3439_);
lean_ctor_set(v_reuseFailAlloc_3442_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3442_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3442_, 3, v___x_3344_);
lean_ctor_set(v_reuseFailAlloc_3442_, 4, v_r_3339_);
v___x_3441_ = v_reuseFailAlloc_3442_;
goto v_reusejp_3440_;
}
v_reusejp_3440_:
{
return v___x_3441_;
}
}
}
else
{
if (lean_obj_tag(v___x_3344_) == 0)
{
lean_object* v_l_3443_; 
v_l_3443_ = lean_ctor_get(v___x_3344_, 3);
if (lean_obj_tag(v_l_3443_) == 0)
{
lean_object* v_r_3444_; 
lean_inc_ref(v_l_3443_);
v_r_3444_ = lean_ctor_get(v___x_3344_, 4);
lean_inc(v_r_3444_);
if (lean_obj_tag(v_r_3444_) == 0)
{
lean_object* v_size_3445_; lean_object* v_k_3446_; lean_object* v_v_3447_; lean_object* v___x_3449_; uint8_t v_isShared_3450_; uint8_t v_isSharedCheck_3461_; 
v_size_3445_ = lean_ctor_get(v___x_3344_, 0);
v_k_3446_ = lean_ctor_get(v___x_3344_, 1);
v_v_3447_ = lean_ctor_get(v___x_3344_, 2);
v_isSharedCheck_3461_ = !lean_is_exclusive(v___x_3344_);
if (v_isSharedCheck_3461_ == 0)
{
lean_object* v_unused_3462_; lean_object* v_unused_3463_; 
v_unused_3462_ = lean_ctor_get(v___x_3344_, 4);
lean_dec(v_unused_3462_);
v_unused_3463_ = lean_ctor_get(v___x_3344_, 3);
lean_dec(v_unused_3463_);
v___x_3449_ = v___x_3344_;
v_isShared_3450_ = v_isSharedCheck_3461_;
goto v_resetjp_3448_;
}
else
{
lean_inc(v_v_3447_);
lean_inc(v_k_3446_);
lean_inc(v_size_3445_);
lean_dec(v___x_3344_);
v___x_3449_ = lean_box(0);
v_isShared_3450_ = v_isSharedCheck_3461_;
goto v_resetjp_3448_;
}
v_resetjp_3448_:
{
lean_object* v_size_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3456_; 
v_size_3451_ = lean_ctor_get(v_r_3444_, 0);
v___x_3452_ = lean_unsigned_to_nat(1u);
v___x_3453_ = lean_nat_add(v___x_3452_, v_size_3445_);
lean_dec(v_size_3445_);
v___x_3454_ = lean_nat_add(v___x_3452_, v_size_3451_);
if (v_isShared_3450_ == 0)
{
lean_ctor_set(v___x_3449_, 4, v_r_3339_);
lean_ctor_set(v___x_3449_, 3, v_r_3444_);
lean_ctor_set(v___x_3449_, 2, v_v_3337_);
lean_ctor_set(v___x_3449_, 1, v_k_3336_);
lean_ctor_set(v___x_3449_, 0, v___x_3454_);
v___x_3456_ = v___x_3449_;
goto v_reusejp_3455_;
}
else
{
lean_object* v_reuseFailAlloc_3460_; 
v_reuseFailAlloc_3460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3460_, 0, v___x_3454_);
lean_ctor_set(v_reuseFailAlloc_3460_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3460_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3460_, 3, v_r_3444_);
lean_ctor_set(v_reuseFailAlloc_3460_, 4, v_r_3339_);
v___x_3456_ = v_reuseFailAlloc_3460_;
goto v_reusejp_3455_;
}
v_reusejp_3455_:
{
lean_object* v___x_3458_; 
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v___x_3456_);
lean_ctor_set(v___x_3341_, 3, v_l_3443_);
lean_ctor_set(v___x_3341_, 2, v_v_3447_);
lean_ctor_set(v___x_3341_, 1, v_k_3446_);
lean_ctor_set(v___x_3341_, 0, v___x_3453_);
v___x_3458_ = v___x_3341_;
goto v_reusejp_3457_;
}
else
{
lean_object* v_reuseFailAlloc_3459_; 
v_reuseFailAlloc_3459_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3459_, 0, v___x_3453_);
lean_ctor_set(v_reuseFailAlloc_3459_, 1, v_k_3446_);
lean_ctor_set(v_reuseFailAlloc_3459_, 2, v_v_3447_);
lean_ctor_set(v_reuseFailAlloc_3459_, 3, v_l_3443_);
lean_ctor_set(v_reuseFailAlloc_3459_, 4, v___x_3456_);
v___x_3458_ = v_reuseFailAlloc_3459_;
goto v_reusejp_3457_;
}
v_reusejp_3457_:
{
return v___x_3458_;
}
}
}
}
else
{
lean_object* v_k_3464_; lean_object* v_v_3465_; lean_object* v___x_3467_; uint8_t v_isShared_3468_; uint8_t v_isSharedCheck_3477_; 
v_k_3464_ = lean_ctor_get(v___x_3344_, 1);
v_v_3465_ = lean_ctor_get(v___x_3344_, 2);
v_isSharedCheck_3477_ = !lean_is_exclusive(v___x_3344_);
if (v_isSharedCheck_3477_ == 0)
{
lean_object* v_unused_3478_; lean_object* v_unused_3479_; lean_object* v_unused_3480_; 
v_unused_3478_ = lean_ctor_get(v___x_3344_, 4);
lean_dec(v_unused_3478_);
v_unused_3479_ = lean_ctor_get(v___x_3344_, 3);
lean_dec(v_unused_3479_);
v_unused_3480_ = lean_ctor_get(v___x_3344_, 0);
lean_dec(v_unused_3480_);
v___x_3467_ = v___x_3344_;
v_isShared_3468_ = v_isSharedCheck_3477_;
goto v_resetjp_3466_;
}
else
{
lean_inc(v_v_3465_);
lean_inc(v_k_3464_);
lean_dec(v___x_3344_);
v___x_3467_ = lean_box(0);
v_isShared_3468_ = v_isSharedCheck_3477_;
goto v_resetjp_3466_;
}
v_resetjp_3466_:
{
lean_object* v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3472_; 
v___x_3469_ = lean_unsigned_to_nat(3u);
v___x_3470_ = lean_unsigned_to_nat(1u);
if (v_isShared_3468_ == 0)
{
lean_ctor_set(v___x_3467_, 3, v_r_3444_);
lean_ctor_set(v___x_3467_, 2, v_v_3337_);
lean_ctor_set(v___x_3467_, 1, v_k_3336_);
lean_ctor_set(v___x_3467_, 0, v___x_3470_);
v___x_3472_ = v___x_3467_;
goto v_reusejp_3471_;
}
else
{
lean_object* v_reuseFailAlloc_3476_; 
v_reuseFailAlloc_3476_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3476_, 0, v___x_3470_);
lean_ctor_set(v_reuseFailAlloc_3476_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3476_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3476_, 3, v_r_3444_);
lean_ctor_set(v_reuseFailAlloc_3476_, 4, v_r_3444_);
v___x_3472_ = v_reuseFailAlloc_3476_;
goto v_reusejp_3471_;
}
v_reusejp_3471_:
{
lean_object* v___x_3474_; 
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v___x_3472_);
lean_ctor_set(v___x_3341_, 3, v_l_3443_);
lean_ctor_set(v___x_3341_, 2, v_v_3465_);
lean_ctor_set(v___x_3341_, 1, v_k_3464_);
lean_ctor_set(v___x_3341_, 0, v___x_3469_);
v___x_3474_ = v___x_3341_;
goto v_reusejp_3473_;
}
else
{
lean_object* v_reuseFailAlloc_3475_; 
v_reuseFailAlloc_3475_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3475_, 0, v___x_3469_);
lean_ctor_set(v_reuseFailAlloc_3475_, 1, v_k_3464_);
lean_ctor_set(v_reuseFailAlloc_3475_, 2, v_v_3465_);
lean_ctor_set(v_reuseFailAlloc_3475_, 3, v_l_3443_);
lean_ctor_set(v_reuseFailAlloc_3475_, 4, v___x_3472_);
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
lean_object* v_r_3481_; 
v_r_3481_ = lean_ctor_get(v___x_3344_, 4);
lean_inc(v_r_3481_);
if (lean_obj_tag(v_r_3481_) == 0)
{
lean_object* v_k_3482_; lean_object* v_v_3483_; lean_object* v___x_3485_; uint8_t v_isShared_3486_; uint8_t v_isSharedCheck_3507_; 
lean_inc(v_l_3443_);
v_k_3482_ = lean_ctor_get(v___x_3344_, 1);
v_v_3483_ = lean_ctor_get(v___x_3344_, 2);
v_isSharedCheck_3507_ = !lean_is_exclusive(v___x_3344_);
if (v_isSharedCheck_3507_ == 0)
{
lean_object* v_unused_3508_; lean_object* v_unused_3509_; lean_object* v_unused_3510_; 
v_unused_3508_ = lean_ctor_get(v___x_3344_, 4);
lean_dec(v_unused_3508_);
v_unused_3509_ = lean_ctor_get(v___x_3344_, 3);
lean_dec(v_unused_3509_);
v_unused_3510_ = lean_ctor_get(v___x_3344_, 0);
lean_dec(v_unused_3510_);
v___x_3485_ = v___x_3344_;
v_isShared_3486_ = v_isSharedCheck_3507_;
goto v_resetjp_3484_;
}
else
{
lean_inc(v_v_3483_);
lean_inc(v_k_3482_);
lean_dec(v___x_3344_);
v___x_3485_ = lean_box(0);
v_isShared_3486_ = v_isSharedCheck_3507_;
goto v_resetjp_3484_;
}
v_resetjp_3484_:
{
lean_object* v_k_3487_; lean_object* v_v_3488_; lean_object* v___x_3490_; uint8_t v_isShared_3491_; uint8_t v_isSharedCheck_3503_; 
v_k_3487_ = lean_ctor_get(v_r_3481_, 1);
v_v_3488_ = lean_ctor_get(v_r_3481_, 2);
v_isSharedCheck_3503_ = !lean_is_exclusive(v_r_3481_);
if (v_isSharedCheck_3503_ == 0)
{
lean_object* v_unused_3504_; lean_object* v_unused_3505_; lean_object* v_unused_3506_; 
v_unused_3504_ = lean_ctor_get(v_r_3481_, 4);
lean_dec(v_unused_3504_);
v_unused_3505_ = lean_ctor_get(v_r_3481_, 3);
lean_dec(v_unused_3505_);
v_unused_3506_ = lean_ctor_get(v_r_3481_, 0);
lean_dec(v_unused_3506_);
v___x_3490_ = v_r_3481_;
v_isShared_3491_ = v_isSharedCheck_3503_;
goto v_resetjp_3489_;
}
else
{
lean_inc(v_v_3488_);
lean_inc(v_k_3487_);
lean_dec(v_r_3481_);
v___x_3490_ = lean_box(0);
v_isShared_3491_ = v_isSharedCheck_3503_;
goto v_resetjp_3489_;
}
v_resetjp_3489_:
{
lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3495_; 
v___x_3492_ = lean_unsigned_to_nat(3u);
v___x_3493_ = lean_unsigned_to_nat(1u);
if (v_isShared_3491_ == 0)
{
lean_ctor_set(v___x_3490_, 4, v_l_3443_);
lean_ctor_set(v___x_3490_, 3, v_l_3443_);
lean_ctor_set(v___x_3490_, 2, v_v_3483_);
lean_ctor_set(v___x_3490_, 1, v_k_3482_);
lean_ctor_set(v___x_3490_, 0, v___x_3493_);
v___x_3495_ = v___x_3490_;
goto v_reusejp_3494_;
}
else
{
lean_object* v_reuseFailAlloc_3502_; 
v_reuseFailAlloc_3502_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3502_, 0, v___x_3493_);
lean_ctor_set(v_reuseFailAlloc_3502_, 1, v_k_3482_);
lean_ctor_set(v_reuseFailAlloc_3502_, 2, v_v_3483_);
lean_ctor_set(v_reuseFailAlloc_3502_, 3, v_l_3443_);
lean_ctor_set(v_reuseFailAlloc_3502_, 4, v_l_3443_);
v___x_3495_ = v_reuseFailAlloc_3502_;
goto v_reusejp_3494_;
}
v_reusejp_3494_:
{
lean_object* v___x_3497_; 
if (v_isShared_3486_ == 0)
{
lean_ctor_set(v___x_3485_, 4, v_l_3443_);
lean_ctor_set(v___x_3485_, 2, v_v_3337_);
lean_ctor_set(v___x_3485_, 1, v_k_3336_);
lean_ctor_set(v___x_3485_, 0, v___x_3493_);
v___x_3497_ = v___x_3485_;
goto v_reusejp_3496_;
}
else
{
lean_object* v_reuseFailAlloc_3501_; 
v_reuseFailAlloc_3501_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3501_, 0, v___x_3493_);
lean_ctor_set(v_reuseFailAlloc_3501_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3501_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3501_, 3, v_l_3443_);
lean_ctor_set(v_reuseFailAlloc_3501_, 4, v_l_3443_);
v___x_3497_ = v_reuseFailAlloc_3501_;
goto v_reusejp_3496_;
}
v_reusejp_3496_:
{
lean_object* v___x_3499_; 
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v___x_3497_);
lean_ctor_set(v___x_3341_, 3, v___x_3495_);
lean_ctor_set(v___x_3341_, 2, v_v_3488_);
lean_ctor_set(v___x_3341_, 1, v_k_3487_);
lean_ctor_set(v___x_3341_, 0, v___x_3492_);
v___x_3499_ = v___x_3341_;
goto v_reusejp_3498_;
}
else
{
lean_object* v_reuseFailAlloc_3500_; 
v_reuseFailAlloc_3500_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3500_, 0, v___x_3492_);
lean_ctor_set(v_reuseFailAlloc_3500_, 1, v_k_3487_);
lean_ctor_set(v_reuseFailAlloc_3500_, 2, v_v_3488_);
lean_ctor_set(v_reuseFailAlloc_3500_, 3, v___x_3495_);
lean_ctor_set(v_reuseFailAlloc_3500_, 4, v___x_3497_);
v___x_3499_ = v_reuseFailAlloc_3500_;
goto v_reusejp_3498_;
}
v_reusejp_3498_:
{
return v___x_3499_;
}
}
}
}
}
}
else
{
lean_object* v___x_3511_; lean_object* v___x_3513_; 
v___x_3511_ = lean_unsigned_to_nat(2u);
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v_r_3481_);
lean_ctor_set(v___x_3341_, 3, v___x_3344_);
lean_ctor_set(v___x_3341_, 0, v___x_3511_);
v___x_3513_ = v___x_3341_;
goto v_reusejp_3512_;
}
else
{
lean_object* v_reuseFailAlloc_3514_; 
v_reuseFailAlloc_3514_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3514_, 0, v___x_3511_);
lean_ctor_set(v_reuseFailAlloc_3514_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3514_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3514_, 3, v___x_3344_);
lean_ctor_set(v_reuseFailAlloc_3514_, 4, v_r_3481_);
v___x_3513_ = v_reuseFailAlloc_3514_;
goto v_reusejp_3512_;
}
v_reusejp_3512_:
{
return v___x_3513_;
}
}
}
}
else
{
lean_object* v___x_3515_; lean_object* v___x_3517_; 
v___x_3515_ = lean_unsigned_to_nat(1u);
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v___x_3344_);
lean_ctor_set(v___x_3341_, 3, v___x_3344_);
lean_ctor_set(v___x_3341_, 0, v___x_3515_);
v___x_3517_ = v___x_3341_;
goto v_reusejp_3516_;
}
else
{
lean_object* v_reuseFailAlloc_3518_; 
v_reuseFailAlloc_3518_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3518_, 0, v___x_3515_);
lean_ctor_set(v_reuseFailAlloc_3518_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3518_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3518_, 3, v___x_3344_);
lean_ctor_set(v_reuseFailAlloc_3518_, 4, v___x_3344_);
v___x_3517_ = v_reuseFailAlloc_3518_;
goto v_reusejp_3516_;
}
v_reusejp_3516_:
{
return v___x_3517_;
}
}
}
}
case 1:
{
lean_object* v___x_3520_; 
lean_dec(v_v_3337_);
lean_dec(v_k_3336_);
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 2, v_v_3333_);
lean_ctor_set(v___x_3341_, 1, v_k_3332_);
v___x_3520_ = v___x_3341_;
goto v_reusejp_3519_;
}
else
{
lean_object* v_reuseFailAlloc_3521_; 
v_reuseFailAlloc_3521_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3521_, 0, v_size_3335_);
lean_ctor_set(v_reuseFailAlloc_3521_, 1, v_k_3332_);
lean_ctor_set(v_reuseFailAlloc_3521_, 2, v_v_3333_);
lean_ctor_set(v_reuseFailAlloc_3521_, 3, v_l_3338_);
lean_ctor_set(v_reuseFailAlloc_3521_, 4, v_r_3339_);
v___x_3520_ = v_reuseFailAlloc_3521_;
goto v_reusejp_3519_;
}
v_reusejp_3519_:
{
return v___x_3520_;
}
}
default: 
{
lean_object* v___x_3522_; 
lean_dec(v_size_3335_);
v___x_3522_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_3332_, v_v_3333_, v_r_3339_);
if (lean_obj_tag(v_l_3338_) == 0)
{
if (lean_obj_tag(v___x_3522_) == 0)
{
lean_object* v_size_3523_; lean_object* v_size_3524_; lean_object* v_k_3525_; lean_object* v_v_3526_; lean_object* v_l_3527_; lean_object* v_r_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; uint8_t v___x_3531_; 
v_size_3523_ = lean_ctor_get(v_l_3338_, 0);
v_size_3524_ = lean_ctor_get(v___x_3522_, 0);
v_k_3525_ = lean_ctor_get(v___x_3522_, 1);
v_v_3526_ = lean_ctor_get(v___x_3522_, 2);
v_l_3527_ = lean_ctor_get(v___x_3522_, 3);
lean_inc(v_l_3527_);
v_r_3528_ = lean_ctor_get(v___x_3522_, 4);
v___x_3529_ = lean_unsigned_to_nat(3u);
v___x_3530_ = lean_nat_mul(v___x_3529_, v_size_3523_);
v___x_3531_ = lean_nat_dec_lt(v___x_3530_, v_size_3524_);
lean_dec(v___x_3530_);
if (v___x_3531_ == 0)
{
lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3536_; 
lean_dec(v_l_3527_);
v___x_3532_ = lean_unsigned_to_nat(1u);
v___x_3533_ = lean_nat_add(v___x_3532_, v_size_3523_);
v___x_3534_ = lean_nat_add(v___x_3533_, v_size_3524_);
lean_dec(v___x_3533_);
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v___x_3522_);
lean_ctor_set(v___x_3341_, 0, v___x_3534_);
v___x_3536_ = v___x_3341_;
goto v_reusejp_3535_;
}
else
{
lean_object* v_reuseFailAlloc_3537_; 
v_reuseFailAlloc_3537_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3537_, 0, v___x_3534_);
lean_ctor_set(v_reuseFailAlloc_3537_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3537_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3537_, 3, v_l_3338_);
lean_ctor_set(v_reuseFailAlloc_3537_, 4, v___x_3522_);
v___x_3536_ = v_reuseFailAlloc_3537_;
goto v_reusejp_3535_;
}
v_reusejp_3535_:
{
return v___x_3536_;
}
}
else
{
lean_object* v___x_3539_; uint8_t v_isShared_3540_; uint8_t v_isSharedCheck_3607_; 
lean_inc(v_r_3528_);
lean_inc(v_v_3526_);
lean_inc(v_k_3525_);
lean_inc(v_size_3524_);
v_isSharedCheck_3607_ = !lean_is_exclusive(v___x_3522_);
if (v_isSharedCheck_3607_ == 0)
{
lean_object* v_unused_3608_; lean_object* v_unused_3609_; lean_object* v_unused_3610_; lean_object* v_unused_3611_; lean_object* v_unused_3612_; 
v_unused_3608_ = lean_ctor_get(v___x_3522_, 4);
lean_dec(v_unused_3608_);
v_unused_3609_ = lean_ctor_get(v___x_3522_, 3);
lean_dec(v_unused_3609_);
v_unused_3610_ = lean_ctor_get(v___x_3522_, 2);
lean_dec(v_unused_3610_);
v_unused_3611_ = lean_ctor_get(v___x_3522_, 1);
lean_dec(v_unused_3611_);
v_unused_3612_ = lean_ctor_get(v___x_3522_, 0);
lean_dec(v_unused_3612_);
v___x_3539_ = v___x_3522_;
v_isShared_3540_ = v_isSharedCheck_3607_;
goto v_resetjp_3538_;
}
else
{
lean_dec(v___x_3522_);
v___x_3539_ = lean_box(0);
v_isShared_3540_ = v_isSharedCheck_3607_;
goto v_resetjp_3538_;
}
v_resetjp_3538_:
{
if (lean_obj_tag(v_l_3527_) == 0)
{
if (lean_obj_tag(v_r_3528_) == 0)
{
lean_object* v_size_3541_; lean_object* v_k_3542_; lean_object* v_v_3543_; lean_object* v_l_3544_; lean_object* v_r_3545_; lean_object* v_size_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; uint8_t v___x_3549_; 
v_size_3541_ = lean_ctor_get(v_l_3527_, 0);
v_k_3542_ = lean_ctor_get(v_l_3527_, 1);
v_v_3543_ = lean_ctor_get(v_l_3527_, 2);
v_l_3544_ = lean_ctor_get(v_l_3527_, 3);
v_r_3545_ = lean_ctor_get(v_l_3527_, 4);
v_size_3546_ = lean_ctor_get(v_r_3528_, 0);
v___x_3547_ = lean_unsigned_to_nat(2u);
v___x_3548_ = lean_nat_mul(v___x_3547_, v_size_3546_);
v___x_3549_ = lean_nat_dec_lt(v_size_3541_, v___x_3548_);
lean_dec(v___x_3548_);
if (v___x_3549_ == 0)
{
lean_object* v___x_3551_; uint8_t v_isShared_3552_; uint8_t v_isSharedCheck_3578_; 
lean_inc(v_r_3545_);
lean_inc(v_l_3544_);
lean_inc(v_v_3543_);
lean_inc(v_k_3542_);
v_isSharedCheck_3578_ = !lean_is_exclusive(v_l_3527_);
if (v_isSharedCheck_3578_ == 0)
{
lean_object* v_unused_3579_; lean_object* v_unused_3580_; lean_object* v_unused_3581_; lean_object* v_unused_3582_; lean_object* v_unused_3583_; 
v_unused_3579_ = lean_ctor_get(v_l_3527_, 4);
lean_dec(v_unused_3579_);
v_unused_3580_ = lean_ctor_get(v_l_3527_, 3);
lean_dec(v_unused_3580_);
v_unused_3581_ = lean_ctor_get(v_l_3527_, 2);
lean_dec(v_unused_3581_);
v_unused_3582_ = lean_ctor_get(v_l_3527_, 1);
lean_dec(v_unused_3582_);
v_unused_3583_ = lean_ctor_get(v_l_3527_, 0);
lean_dec(v_unused_3583_);
v___x_3551_ = v_l_3527_;
v_isShared_3552_ = v_isSharedCheck_3578_;
goto v_resetjp_3550_;
}
else
{
lean_dec(v_l_3527_);
v___x_3551_ = lean_box(0);
v_isShared_3552_ = v_isSharedCheck_3578_;
goto v_resetjp_3550_;
}
v_resetjp_3550_:
{
lean_object* v___x_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v___y_3557_; lean_object* v___y_3558_; lean_object* v___y_3559_; lean_object* v___y_3568_; 
v___x_3553_ = lean_unsigned_to_nat(1u);
v___x_3554_ = lean_nat_add(v___x_3553_, v_size_3523_);
v___x_3555_ = lean_nat_add(v___x_3554_, v_size_3524_);
lean_dec(v_size_3524_);
if (lean_obj_tag(v_l_3544_) == 0)
{
lean_object* v_size_3576_; 
v_size_3576_ = lean_ctor_get(v_l_3544_, 0);
lean_inc(v_size_3576_);
v___y_3568_ = v_size_3576_;
goto v___jp_3567_;
}
else
{
lean_object* v___x_3577_; 
v___x_3577_ = lean_unsigned_to_nat(0u);
v___y_3568_ = v___x_3577_;
goto v___jp_3567_;
}
v___jp_3556_:
{
lean_object* v___x_3560_; lean_object* v___x_3562_; 
v___x_3560_ = lean_nat_add(v___y_3558_, v___y_3559_);
lean_dec(v___y_3559_);
lean_dec(v___y_3558_);
if (v_isShared_3552_ == 0)
{
lean_ctor_set(v___x_3551_, 4, v_r_3528_);
lean_ctor_set(v___x_3551_, 3, v_r_3545_);
lean_ctor_set(v___x_3551_, 2, v_v_3526_);
lean_ctor_set(v___x_3551_, 1, v_k_3525_);
lean_ctor_set(v___x_3551_, 0, v___x_3560_);
v___x_3562_ = v___x_3551_;
goto v_reusejp_3561_;
}
else
{
lean_object* v_reuseFailAlloc_3566_; 
v_reuseFailAlloc_3566_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3566_, 0, v___x_3560_);
lean_ctor_set(v_reuseFailAlloc_3566_, 1, v_k_3525_);
lean_ctor_set(v_reuseFailAlloc_3566_, 2, v_v_3526_);
lean_ctor_set(v_reuseFailAlloc_3566_, 3, v_r_3545_);
lean_ctor_set(v_reuseFailAlloc_3566_, 4, v_r_3528_);
v___x_3562_ = v_reuseFailAlloc_3566_;
goto v_reusejp_3561_;
}
v_reusejp_3561_:
{
lean_object* v___x_3564_; 
if (v_isShared_3540_ == 0)
{
lean_ctor_set(v___x_3539_, 4, v___x_3562_);
lean_ctor_set(v___x_3539_, 3, v___y_3557_);
lean_ctor_set(v___x_3539_, 2, v_v_3543_);
lean_ctor_set(v___x_3539_, 1, v_k_3542_);
lean_ctor_set(v___x_3539_, 0, v___x_3555_);
v___x_3564_ = v___x_3539_;
goto v_reusejp_3563_;
}
else
{
lean_object* v_reuseFailAlloc_3565_; 
v_reuseFailAlloc_3565_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3565_, 0, v___x_3555_);
lean_ctor_set(v_reuseFailAlloc_3565_, 1, v_k_3542_);
lean_ctor_set(v_reuseFailAlloc_3565_, 2, v_v_3543_);
lean_ctor_set(v_reuseFailAlloc_3565_, 3, v___y_3557_);
lean_ctor_set(v_reuseFailAlloc_3565_, 4, v___x_3562_);
v___x_3564_ = v_reuseFailAlloc_3565_;
goto v_reusejp_3563_;
}
v_reusejp_3563_:
{
return v___x_3564_;
}
}
}
v___jp_3567_:
{
lean_object* v___x_3569_; lean_object* v___x_3571_; 
v___x_3569_ = lean_nat_add(v___x_3554_, v___y_3568_);
lean_dec(v___y_3568_);
lean_dec(v___x_3554_);
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v_l_3544_);
lean_ctor_set(v___x_3341_, 0, v___x_3569_);
v___x_3571_ = v___x_3341_;
goto v_reusejp_3570_;
}
else
{
lean_object* v_reuseFailAlloc_3575_; 
v_reuseFailAlloc_3575_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3575_, 0, v___x_3569_);
lean_ctor_set(v_reuseFailAlloc_3575_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3575_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3575_, 3, v_l_3338_);
lean_ctor_set(v_reuseFailAlloc_3575_, 4, v_l_3544_);
v___x_3571_ = v_reuseFailAlloc_3575_;
goto v_reusejp_3570_;
}
v_reusejp_3570_:
{
lean_object* v___x_3572_; 
v___x_3572_ = lean_nat_add(v___x_3553_, v_size_3546_);
if (lean_obj_tag(v_r_3545_) == 0)
{
lean_object* v_size_3573_; 
v_size_3573_ = lean_ctor_get(v_r_3545_, 0);
lean_inc(v_size_3573_);
v___y_3557_ = v___x_3571_;
v___y_3558_ = v___x_3572_;
v___y_3559_ = v_size_3573_;
goto v___jp_3556_;
}
else
{
lean_object* v___x_3574_; 
v___x_3574_ = lean_unsigned_to_nat(0u);
v___y_3557_ = v___x_3571_;
v___y_3558_ = v___x_3572_;
v___y_3559_ = v___x_3574_;
goto v___jp_3556_;
}
}
}
}
}
else
{
lean_object* v___x_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3589_; 
lean_del_object(v___x_3341_);
v___x_3584_ = lean_unsigned_to_nat(1u);
v___x_3585_ = lean_nat_add(v___x_3584_, v_size_3523_);
v___x_3586_ = lean_nat_add(v___x_3585_, v_size_3524_);
lean_dec(v_size_3524_);
v___x_3587_ = lean_nat_add(v___x_3585_, v_size_3541_);
lean_dec(v___x_3585_);
lean_inc_ref(v_l_3338_);
if (v_isShared_3540_ == 0)
{
lean_ctor_set(v___x_3539_, 4, v_l_3527_);
lean_ctor_set(v___x_3539_, 3, v_l_3338_);
lean_ctor_set(v___x_3539_, 2, v_v_3337_);
lean_ctor_set(v___x_3539_, 1, v_k_3336_);
lean_ctor_set(v___x_3539_, 0, v___x_3587_);
v___x_3589_ = v___x_3539_;
goto v_reusejp_3588_;
}
else
{
lean_object* v_reuseFailAlloc_3602_; 
v_reuseFailAlloc_3602_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3602_, 0, v___x_3587_);
lean_ctor_set(v_reuseFailAlloc_3602_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3602_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3602_, 3, v_l_3338_);
lean_ctor_set(v_reuseFailAlloc_3602_, 4, v_l_3527_);
v___x_3589_ = v_reuseFailAlloc_3602_;
goto v_reusejp_3588_;
}
v_reusejp_3588_:
{
lean_object* v___x_3591_; uint8_t v_isShared_3592_; uint8_t v_isSharedCheck_3596_; 
v_isSharedCheck_3596_ = !lean_is_exclusive(v_l_3338_);
if (v_isSharedCheck_3596_ == 0)
{
lean_object* v_unused_3597_; lean_object* v_unused_3598_; lean_object* v_unused_3599_; lean_object* v_unused_3600_; lean_object* v_unused_3601_; 
v_unused_3597_ = lean_ctor_get(v_l_3338_, 4);
lean_dec(v_unused_3597_);
v_unused_3598_ = lean_ctor_get(v_l_3338_, 3);
lean_dec(v_unused_3598_);
v_unused_3599_ = lean_ctor_get(v_l_3338_, 2);
lean_dec(v_unused_3599_);
v_unused_3600_ = lean_ctor_get(v_l_3338_, 1);
lean_dec(v_unused_3600_);
v_unused_3601_ = lean_ctor_get(v_l_3338_, 0);
lean_dec(v_unused_3601_);
v___x_3591_ = v_l_3338_;
v_isShared_3592_ = v_isSharedCheck_3596_;
goto v_resetjp_3590_;
}
else
{
lean_dec(v_l_3338_);
v___x_3591_ = lean_box(0);
v_isShared_3592_ = v_isSharedCheck_3596_;
goto v_resetjp_3590_;
}
v_resetjp_3590_:
{
lean_object* v___x_3594_; 
if (v_isShared_3592_ == 0)
{
lean_ctor_set(v___x_3591_, 4, v_r_3528_);
lean_ctor_set(v___x_3591_, 3, v___x_3589_);
lean_ctor_set(v___x_3591_, 2, v_v_3526_);
lean_ctor_set(v___x_3591_, 1, v_k_3525_);
lean_ctor_set(v___x_3591_, 0, v___x_3586_);
v___x_3594_ = v___x_3591_;
goto v_reusejp_3593_;
}
else
{
lean_object* v_reuseFailAlloc_3595_; 
v_reuseFailAlloc_3595_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3595_, 0, v___x_3586_);
lean_ctor_set(v_reuseFailAlloc_3595_, 1, v_k_3525_);
lean_ctor_set(v_reuseFailAlloc_3595_, 2, v_v_3526_);
lean_ctor_set(v_reuseFailAlloc_3595_, 3, v___x_3589_);
lean_ctor_set(v_reuseFailAlloc_3595_, 4, v_r_3528_);
v___x_3594_ = v_reuseFailAlloc_3595_;
goto v_reusejp_3593_;
}
v_reusejp_3593_:
{
return v___x_3594_;
}
}
}
}
}
else
{
lean_object* v___x_3603_; lean_object* v___x_3604_; 
lean_dec_ref_known(v_l_3527_, 5);
lean_del_object(v___x_3539_);
lean_dec(v_v_3526_);
lean_dec(v_k_3525_);
lean_dec(v_size_3524_);
lean_dec_ref_known(v_l_3338_, 5);
lean_del_object(v___x_3341_);
lean_dec(v_v_3337_);
lean_dec(v_k_3336_);
v___x_3603_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__7);
v___x_3604_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3603_);
return v___x_3604_;
}
}
else
{
lean_object* v___x_3605_; lean_object* v___x_3606_; 
lean_del_object(v___x_3539_);
lean_dec(v_r_3528_);
lean_dec(v_v_3526_);
lean_dec(v_k_3525_);
lean_dec(v_size_3524_);
lean_dec_ref_known(v_l_3338_, 5);
lean_del_object(v___x_3341_);
lean_dec(v_v_3337_);
lean_dec(v_k_3336_);
v___x_3605_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg___closed__8);
v___x_3606_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v___x_3605_);
return v___x_3606_;
}
}
}
}
else
{
lean_object* v_size_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3617_; 
v_size_3613_ = lean_ctor_get(v_l_3338_, 0);
v___x_3614_ = lean_unsigned_to_nat(1u);
v___x_3615_ = lean_nat_add(v___x_3614_, v_size_3613_);
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v___x_3522_);
lean_ctor_set(v___x_3341_, 0, v___x_3615_);
v___x_3617_ = v___x_3341_;
goto v_reusejp_3616_;
}
else
{
lean_object* v_reuseFailAlloc_3618_; 
v_reuseFailAlloc_3618_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3618_, 0, v___x_3615_);
lean_ctor_set(v_reuseFailAlloc_3618_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3618_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3618_, 3, v_l_3338_);
lean_ctor_set(v_reuseFailAlloc_3618_, 4, v___x_3522_);
v___x_3617_ = v_reuseFailAlloc_3618_;
goto v_reusejp_3616_;
}
v_reusejp_3616_:
{
return v___x_3617_;
}
}
}
else
{
if (lean_obj_tag(v___x_3522_) == 0)
{
lean_object* v_l_3619_; 
v_l_3619_ = lean_ctor_get(v___x_3522_, 3);
lean_inc(v_l_3619_);
if (lean_obj_tag(v_l_3619_) == 0)
{
lean_object* v_r_3620_; 
v_r_3620_ = lean_ctor_get(v___x_3522_, 4);
lean_inc(v_r_3620_);
if (lean_obj_tag(v_r_3620_) == 0)
{
lean_object* v_size_3621_; lean_object* v_k_3622_; lean_object* v_v_3623_; lean_object* v___x_3625_; uint8_t v_isShared_3626_; uint8_t v_isSharedCheck_3637_; 
v_size_3621_ = lean_ctor_get(v___x_3522_, 0);
v_k_3622_ = lean_ctor_get(v___x_3522_, 1);
v_v_3623_ = lean_ctor_get(v___x_3522_, 2);
v_isSharedCheck_3637_ = !lean_is_exclusive(v___x_3522_);
if (v_isSharedCheck_3637_ == 0)
{
lean_object* v_unused_3638_; lean_object* v_unused_3639_; 
v_unused_3638_ = lean_ctor_get(v___x_3522_, 4);
lean_dec(v_unused_3638_);
v_unused_3639_ = lean_ctor_get(v___x_3522_, 3);
lean_dec(v_unused_3639_);
v___x_3625_ = v___x_3522_;
v_isShared_3626_ = v_isSharedCheck_3637_;
goto v_resetjp_3624_;
}
else
{
lean_inc(v_v_3623_);
lean_inc(v_k_3622_);
lean_inc(v_size_3621_);
lean_dec(v___x_3522_);
v___x_3625_ = lean_box(0);
v_isShared_3626_ = v_isSharedCheck_3637_;
goto v_resetjp_3624_;
}
v_resetjp_3624_:
{
lean_object* v_size_3627_; lean_object* v___x_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3632_; 
v_size_3627_ = lean_ctor_get(v_l_3619_, 0);
v___x_3628_ = lean_unsigned_to_nat(1u);
v___x_3629_ = lean_nat_add(v___x_3628_, v_size_3621_);
lean_dec(v_size_3621_);
v___x_3630_ = lean_nat_add(v___x_3628_, v_size_3627_);
if (v_isShared_3626_ == 0)
{
lean_ctor_set(v___x_3625_, 4, v_l_3619_);
lean_ctor_set(v___x_3625_, 3, v_l_3338_);
lean_ctor_set(v___x_3625_, 2, v_v_3337_);
lean_ctor_set(v___x_3625_, 1, v_k_3336_);
lean_ctor_set(v___x_3625_, 0, v___x_3630_);
v___x_3632_ = v___x_3625_;
goto v_reusejp_3631_;
}
else
{
lean_object* v_reuseFailAlloc_3636_; 
v_reuseFailAlloc_3636_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3636_, 0, v___x_3630_);
lean_ctor_set(v_reuseFailAlloc_3636_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3636_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3636_, 3, v_l_3338_);
lean_ctor_set(v_reuseFailAlloc_3636_, 4, v_l_3619_);
v___x_3632_ = v_reuseFailAlloc_3636_;
goto v_reusejp_3631_;
}
v_reusejp_3631_:
{
lean_object* v___x_3634_; 
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v_r_3620_);
lean_ctor_set(v___x_3341_, 3, v___x_3632_);
lean_ctor_set(v___x_3341_, 2, v_v_3623_);
lean_ctor_set(v___x_3341_, 1, v_k_3622_);
lean_ctor_set(v___x_3341_, 0, v___x_3629_);
v___x_3634_ = v___x_3341_;
goto v_reusejp_3633_;
}
else
{
lean_object* v_reuseFailAlloc_3635_; 
v_reuseFailAlloc_3635_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3635_, 0, v___x_3629_);
lean_ctor_set(v_reuseFailAlloc_3635_, 1, v_k_3622_);
lean_ctor_set(v_reuseFailAlloc_3635_, 2, v_v_3623_);
lean_ctor_set(v_reuseFailAlloc_3635_, 3, v___x_3632_);
lean_ctor_set(v_reuseFailAlloc_3635_, 4, v_r_3620_);
v___x_3634_ = v_reuseFailAlloc_3635_;
goto v_reusejp_3633_;
}
v_reusejp_3633_:
{
return v___x_3634_;
}
}
}
}
else
{
lean_object* v_k_3640_; lean_object* v_v_3641_; lean_object* v___x_3643_; uint8_t v_isShared_3644_; uint8_t v_isSharedCheck_3665_; 
v_k_3640_ = lean_ctor_get(v___x_3522_, 1);
v_v_3641_ = lean_ctor_get(v___x_3522_, 2);
v_isSharedCheck_3665_ = !lean_is_exclusive(v___x_3522_);
if (v_isSharedCheck_3665_ == 0)
{
lean_object* v_unused_3666_; lean_object* v_unused_3667_; lean_object* v_unused_3668_; 
v_unused_3666_ = lean_ctor_get(v___x_3522_, 4);
lean_dec(v_unused_3666_);
v_unused_3667_ = lean_ctor_get(v___x_3522_, 3);
lean_dec(v_unused_3667_);
v_unused_3668_ = lean_ctor_get(v___x_3522_, 0);
lean_dec(v_unused_3668_);
v___x_3643_ = v___x_3522_;
v_isShared_3644_ = v_isSharedCheck_3665_;
goto v_resetjp_3642_;
}
else
{
lean_inc(v_v_3641_);
lean_inc(v_k_3640_);
lean_dec(v___x_3522_);
v___x_3643_ = lean_box(0);
v_isShared_3644_ = v_isSharedCheck_3665_;
goto v_resetjp_3642_;
}
v_resetjp_3642_:
{
lean_object* v_k_3645_; lean_object* v_v_3646_; lean_object* v___x_3648_; uint8_t v_isShared_3649_; uint8_t v_isSharedCheck_3661_; 
v_k_3645_ = lean_ctor_get(v_l_3619_, 1);
v_v_3646_ = lean_ctor_get(v_l_3619_, 2);
v_isSharedCheck_3661_ = !lean_is_exclusive(v_l_3619_);
if (v_isSharedCheck_3661_ == 0)
{
lean_object* v_unused_3662_; lean_object* v_unused_3663_; lean_object* v_unused_3664_; 
v_unused_3662_ = lean_ctor_get(v_l_3619_, 4);
lean_dec(v_unused_3662_);
v_unused_3663_ = lean_ctor_get(v_l_3619_, 3);
lean_dec(v_unused_3663_);
v_unused_3664_ = lean_ctor_get(v_l_3619_, 0);
lean_dec(v_unused_3664_);
v___x_3648_ = v_l_3619_;
v_isShared_3649_ = v_isSharedCheck_3661_;
goto v_resetjp_3647_;
}
else
{
lean_inc(v_v_3646_);
lean_inc(v_k_3645_);
lean_dec(v_l_3619_);
v___x_3648_ = lean_box(0);
v_isShared_3649_ = v_isSharedCheck_3661_;
goto v_resetjp_3647_;
}
v_resetjp_3647_:
{
lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3653_; 
v___x_3650_ = lean_unsigned_to_nat(3u);
v___x_3651_ = lean_unsigned_to_nat(1u);
if (v_isShared_3649_ == 0)
{
lean_ctor_set(v___x_3648_, 4, v_r_3620_);
lean_ctor_set(v___x_3648_, 3, v_r_3620_);
lean_ctor_set(v___x_3648_, 2, v_v_3337_);
lean_ctor_set(v___x_3648_, 1, v_k_3336_);
lean_ctor_set(v___x_3648_, 0, v___x_3651_);
v___x_3653_ = v___x_3648_;
goto v_reusejp_3652_;
}
else
{
lean_object* v_reuseFailAlloc_3660_; 
v_reuseFailAlloc_3660_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3660_, 0, v___x_3651_);
lean_ctor_set(v_reuseFailAlloc_3660_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3660_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3660_, 3, v_r_3620_);
lean_ctor_set(v_reuseFailAlloc_3660_, 4, v_r_3620_);
v___x_3653_ = v_reuseFailAlloc_3660_;
goto v_reusejp_3652_;
}
v_reusejp_3652_:
{
lean_object* v___x_3655_; 
if (v_isShared_3644_ == 0)
{
lean_ctor_set(v___x_3643_, 3, v_r_3620_);
lean_ctor_set(v___x_3643_, 0, v___x_3651_);
v___x_3655_ = v___x_3643_;
goto v_reusejp_3654_;
}
else
{
lean_object* v_reuseFailAlloc_3659_; 
v_reuseFailAlloc_3659_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3659_, 0, v___x_3651_);
lean_ctor_set(v_reuseFailAlloc_3659_, 1, v_k_3640_);
lean_ctor_set(v_reuseFailAlloc_3659_, 2, v_v_3641_);
lean_ctor_set(v_reuseFailAlloc_3659_, 3, v_r_3620_);
lean_ctor_set(v_reuseFailAlloc_3659_, 4, v_r_3620_);
v___x_3655_ = v_reuseFailAlloc_3659_;
goto v_reusejp_3654_;
}
v_reusejp_3654_:
{
lean_object* v___x_3657_; 
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v___x_3655_);
lean_ctor_set(v___x_3341_, 3, v___x_3653_);
lean_ctor_set(v___x_3341_, 2, v_v_3646_);
lean_ctor_set(v___x_3341_, 1, v_k_3645_);
lean_ctor_set(v___x_3341_, 0, v___x_3650_);
v___x_3657_ = v___x_3341_;
goto v_reusejp_3656_;
}
else
{
lean_object* v_reuseFailAlloc_3658_; 
v_reuseFailAlloc_3658_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3658_, 0, v___x_3650_);
lean_ctor_set(v_reuseFailAlloc_3658_, 1, v_k_3645_);
lean_ctor_set(v_reuseFailAlloc_3658_, 2, v_v_3646_);
lean_ctor_set(v_reuseFailAlloc_3658_, 3, v___x_3653_);
lean_ctor_set(v_reuseFailAlloc_3658_, 4, v___x_3655_);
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
}
}
else
{
lean_object* v_r_3669_; 
v_r_3669_ = lean_ctor_get(v___x_3522_, 4);
lean_inc(v_r_3669_);
if (lean_obj_tag(v_r_3669_) == 0)
{
lean_object* v_k_3670_; lean_object* v_v_3671_; lean_object* v___x_3673_; uint8_t v_isShared_3674_; uint8_t v_isSharedCheck_3683_; 
v_k_3670_ = lean_ctor_get(v___x_3522_, 1);
v_v_3671_ = lean_ctor_get(v___x_3522_, 2);
v_isSharedCheck_3683_ = !lean_is_exclusive(v___x_3522_);
if (v_isSharedCheck_3683_ == 0)
{
lean_object* v_unused_3684_; lean_object* v_unused_3685_; lean_object* v_unused_3686_; 
v_unused_3684_ = lean_ctor_get(v___x_3522_, 4);
lean_dec(v_unused_3684_);
v_unused_3685_ = lean_ctor_get(v___x_3522_, 3);
lean_dec(v_unused_3685_);
v_unused_3686_ = lean_ctor_get(v___x_3522_, 0);
lean_dec(v_unused_3686_);
v___x_3673_ = v___x_3522_;
v_isShared_3674_ = v_isSharedCheck_3683_;
goto v_resetjp_3672_;
}
else
{
lean_inc(v_v_3671_);
lean_inc(v_k_3670_);
lean_dec(v___x_3522_);
v___x_3673_ = lean_box(0);
v_isShared_3674_ = v_isSharedCheck_3683_;
goto v_resetjp_3672_;
}
v_resetjp_3672_:
{
lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3678_; 
v___x_3675_ = lean_unsigned_to_nat(3u);
v___x_3676_ = lean_unsigned_to_nat(1u);
if (v_isShared_3674_ == 0)
{
lean_ctor_set(v___x_3673_, 4, v_l_3619_);
lean_ctor_set(v___x_3673_, 2, v_v_3337_);
lean_ctor_set(v___x_3673_, 1, v_k_3336_);
lean_ctor_set(v___x_3673_, 0, v___x_3676_);
v___x_3678_ = v___x_3673_;
goto v_reusejp_3677_;
}
else
{
lean_object* v_reuseFailAlloc_3682_; 
v_reuseFailAlloc_3682_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3682_, 0, v___x_3676_);
lean_ctor_set(v_reuseFailAlloc_3682_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3682_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3682_, 3, v_l_3619_);
lean_ctor_set(v_reuseFailAlloc_3682_, 4, v_l_3619_);
v___x_3678_ = v_reuseFailAlloc_3682_;
goto v_reusejp_3677_;
}
v_reusejp_3677_:
{
lean_object* v___x_3680_; 
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v_r_3669_);
lean_ctor_set(v___x_3341_, 3, v___x_3678_);
lean_ctor_set(v___x_3341_, 2, v_v_3671_);
lean_ctor_set(v___x_3341_, 1, v_k_3670_);
lean_ctor_set(v___x_3341_, 0, v___x_3675_);
v___x_3680_ = v___x_3341_;
goto v_reusejp_3679_;
}
else
{
lean_object* v_reuseFailAlloc_3681_; 
v_reuseFailAlloc_3681_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3681_, 0, v___x_3675_);
lean_ctor_set(v_reuseFailAlloc_3681_, 1, v_k_3670_);
lean_ctor_set(v_reuseFailAlloc_3681_, 2, v_v_3671_);
lean_ctor_set(v_reuseFailAlloc_3681_, 3, v___x_3678_);
lean_ctor_set(v_reuseFailAlloc_3681_, 4, v_r_3669_);
v___x_3680_ = v_reuseFailAlloc_3681_;
goto v_reusejp_3679_;
}
v_reusejp_3679_:
{
return v___x_3680_;
}
}
}
}
else
{
lean_object* v___x_3687_; lean_object* v___x_3689_; 
v___x_3687_ = lean_unsigned_to_nat(2u);
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v___x_3522_);
lean_ctor_set(v___x_3341_, 3, v_r_3669_);
lean_ctor_set(v___x_3341_, 0, v___x_3687_);
v___x_3689_ = v___x_3341_;
goto v_reusejp_3688_;
}
else
{
lean_object* v_reuseFailAlloc_3690_; 
v_reuseFailAlloc_3690_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3690_, 0, v___x_3687_);
lean_ctor_set(v_reuseFailAlloc_3690_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3690_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3690_, 3, v_r_3669_);
lean_ctor_set(v_reuseFailAlloc_3690_, 4, v___x_3522_);
v___x_3689_ = v_reuseFailAlloc_3690_;
goto v_reusejp_3688_;
}
v_reusejp_3688_:
{
return v___x_3689_;
}
}
}
}
else
{
lean_object* v___x_3691_; lean_object* v___x_3693_; 
v___x_3691_ = lean_unsigned_to_nat(1u);
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v___x_3522_);
lean_ctor_set(v___x_3341_, 3, v___x_3522_);
lean_ctor_set(v___x_3341_, 0, v___x_3691_);
v___x_3693_ = v___x_3341_;
goto v_reusejp_3692_;
}
else
{
lean_object* v_reuseFailAlloc_3694_; 
v_reuseFailAlloc_3694_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3694_, 0, v___x_3691_);
lean_ctor_set(v_reuseFailAlloc_3694_, 1, v_k_3336_);
lean_ctor_set(v_reuseFailAlloc_3694_, 2, v_v_3337_);
lean_ctor_set(v_reuseFailAlloc_3694_, 3, v___x_3522_);
lean_ctor_set(v_reuseFailAlloc_3694_, 4, v___x_3522_);
v___x_3693_ = v_reuseFailAlloc_3694_;
goto v_reusejp_3692_;
}
v_reusejp_3692_:
{
return v___x_3693_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_3696_; lean_object* v___x_3697_; 
v___x_3696_ = lean_unsigned_to_nat(1u);
v___x_3697_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3697_, 0, v___x_3696_);
lean_ctor_set(v___x_3697_, 1, v_k_3332_);
lean_ctor_set(v___x_3697_, 2, v_v_3333_);
lean_ctor_set(v___x_3697_, 3, v_t_3334_);
lean_ctor_set(v___x_3697_, 4, v_t_3334_);
return v___x_3697_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(lean_object* v_init_3698_, lean_object* v_x_3699_){
_start:
{
if (lean_obj_tag(v_x_3699_) == 0)
{
lean_object* v_k_3700_; lean_object* v_v_3701_; lean_object* v_l_3702_; lean_object* v_r_3703_; lean_object* v___x_3704_; uint8_t v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; 
v_k_3700_ = lean_ctor_get(v_x_3699_, 1);
lean_inc(v_k_3700_);
v_v_3701_ = lean_ctor_get(v_x_3699_, 2);
lean_inc(v_v_3701_);
v_l_3702_ = lean_ctor_get(v_x_3699_, 3);
lean_inc(v_l_3702_);
v_r_3703_ = lean_ctor_get(v_x_3699_, 4);
lean_inc(v_r_3703_);
lean_dec_ref_known(v_x_3699_, 5);
v___x_3704_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v_init_3698_, v_l_3702_);
v___x_3705_ = 1;
v___x_3706_ = l_Lean_Name_toString(v_k_3700_, v___x_3705_);
v___x_3707_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3707_, 0, v_v_3701_);
v___x_3708_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v___x_3706_, v___x_3707_, v___x_3704_);
v_init_3698_ = v___x_3708_;
v_x_3699_ = v_r_3703_;
goto _start;
}
else
{
return v_init_3698_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4(lean_object* v_m_3710_){
_start:
{
lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; 
v___x_3711_ = lean_box(1);
v___x_3712_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v___x_3711_, v_m_3710_);
v___x_3713_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_3713_, 0, v___x_3712_);
return v___x_3713_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0(lean_object* v_baseName_3716_, lean_object* v_ws_3717_, lean_object* v___x_3718_, lean_object* v_dep_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_){
_start:
{
lean_object* v_name_3723_; lean_object* v_opts_3724_; uint8_t v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; uint8_t v___x_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; uint8_t v___x_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; 
v_name_3723_ = lean_ctor_get(v_dep_3719_, 0);
v_opts_3724_ = lean_ctor_get(v_dep_3719_, 4);
v___x_3725_ = 0;
v___x_3726_ = l_Lean_Name_toString(v_baseName_3716_, v___x_3725_);
v___x_3727_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__0));
v___x_3728_ = lean_string_append(v___x_3726_, v___x_3727_);
v___x_3729_ = 1;
lean_inc(v_name_3723_);
v___x_3730_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3723_, v___x_3729_);
v___x_3731_ = lean_string_append(v___x_3728_, v___x_3730_);
lean_dec_ref(v___x_3730_);
v___x_3732_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___closed__1));
v___x_3733_ = lean_string_append(v___x_3731_, v___x_3732_);
lean_inc(v_opts_3724_);
v___x_3734_ = l_Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4(v_opts_3724_);
v___x_3735_ = lean_unsigned_to_nat(80u);
v___x_3736_ = l_Lean_Json_pretty(v___x_3734_, v___x_3735_);
v___x_3737_ = lean_string_append(v___x_3733_, v___x_3736_);
lean_dec_ref(v___x_3736_);
v___x_3738_ = 0;
v___x_3739_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3739_, 0, v___x_3737_);
lean_ctor_set_uint8(v___x_3739_, sizeof(void*)*1, v___x_3738_);
lean_inc_ref(v___y_3721_);
v___x_3740_ = lean_apply_2(v___y_3721_, v___x_3739_, lean_box(0));
v___x_3741_ = l___private_Lake_Load_Resolve_0__Lake_updateAndMaterializeDep(v_ws_3717_, v___x_3718_, v_dep_3719_, v___y_3720_, v___y_3721_);
return v___x_3741_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed(lean_object* v_baseName_3742_, lean_object* v_ws_3743_, lean_object* v___x_3744_, lean_object* v_dep_3745_, lean_object* v___y_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_){
_start:
{
lean_object* v_res_3749_; 
v_res_3749_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0(v_baseName_3742_, v_ws_3743_, v___x_3744_, v_dep_3745_, v___y_3746_, v___y_3747_);
lean_dec_ref(v___y_3747_);
return v_res_3749_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0(lean_object* v___x_3750_, lean_object* v_x_3751_){
_start:
{
lean_object* v_baseName_3752_; lean_object* v_name_3753_; uint8_t v___x_3754_; 
v_baseName_3752_ = lean_ctor_get(v_x_3751_, 1);
v_name_3753_ = lean_ctor_get(v___x_3750_, 0);
v___x_3754_ = lean_name_eq(v_baseName_3752_, v_name_3753_);
return v___x_3754_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed(lean_object* v___x_3755_, lean_object* v_x_3756_){
_start:
{
uint8_t v_res_3757_; lean_object* v_r_3758_; 
v_res_3757_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0(v___x_3755_, v_x_3756_);
lean_dec_ref(v_x_3756_);
lean_dec_ref(v___x_3755_);
v_r_3758_ = lean_box(v_res_3757_);
return v_r_3758_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(lean_object* v_pkg_3759_, lean_object* v_leanOpts_3760_, uint8_t v_reconfigure_3761_, lean_object* v_as_3762_, size_t v_i_3763_, size_t v_stop_3764_, lean_object* v_b_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_){
_start:
{
uint8_t v___x_3769_; 
v___x_3769_ = lean_usize_dec_eq(v_i_3763_, v_stop_3764_);
if (v___x_3769_ == 0)
{
lean_object* v_ws_3770_; lean_object* v_depIdxs_3771_; lean_object* v___x_3773_; uint8_t v_isShared_3774_; uint8_t v_isSharedCheck_3868_; 
v_ws_3770_ = lean_ctor_get(v_b_3765_, 0);
v_depIdxs_3771_ = lean_ctor_get(v_b_3765_, 1);
v_isSharedCheck_3868_ = !lean_is_exclusive(v_b_3765_);
if (v_isSharedCheck_3868_ == 0)
{
v___x_3773_ = v_b_3765_;
v_isShared_3774_ = v_isSharedCheck_3868_;
goto v_resetjp_3772_;
}
else
{
lean_inc(v_depIdxs_3771_);
lean_inc(v_ws_3770_);
lean_dec(v_b_3765_);
v___x_3773_ = lean_box(0);
v_isShared_3774_ = v_isSharedCheck_3868_;
goto v_resetjp_3772_;
}
v_resetjp_3772_:
{
lean_object* v_packages_3775_; size_t v___x_3776_; size_t v___x_3777_; lean_object* v___x_3778_; lean_object* v___f_3779_; lean_object* v___x_3780_; lean_object* v___x_3781_; 
v_packages_3775_ = lean_ctor_get(v_ws_3770_, 4);
v___x_3776_ = ((size_t)1ULL);
v___x_3777_ = lean_usize_sub(v_i_3763_, v___x_3776_);
v___x_3778_ = lean_array_uget_borrowed(v_as_3762_, v___x_3777_);
lean_inc(v___x_3778_);
v___f_3779_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3779_, 0, v___x_3778_);
v___x_3780_ = lean_unsigned_to_nat(0u);
v___x_3781_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_3779_, v_packages_3775_, v___x_3780_);
if (lean_obj_tag(v___x_3781_) == 1)
{
lean_object* v_val_3782_; lean_object* v___x_3783_; lean_object* v___x_3785_; 
v_val_3782_ = lean_ctor_get(v___x_3781_, 0);
lean_inc(v_val_3782_);
lean_dec_ref_known(v___x_3781_, 1);
v___x_3783_ = lean_array_push(v_depIdxs_3771_, v_val_3782_);
if (v_isShared_3774_ == 0)
{
lean_ctor_set(v___x_3773_, 1, v___x_3783_);
v___x_3785_ = v___x_3773_;
goto v_reusejp_3784_;
}
else
{
lean_object* v_reuseFailAlloc_3787_; 
v_reuseFailAlloc_3787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3787_, 0, v_ws_3770_);
lean_ctor_set(v_reuseFailAlloc_3787_, 1, v___x_3783_);
v___x_3785_ = v_reuseFailAlloc_3787_;
goto v_reusejp_3784_;
}
v_reusejp_3784_:
{
v_i_3763_ = v___x_3777_;
v_b_3765_ = v___x_3785_;
goto _start;
}
}
else
{
lean_object* v_baseName_3788_; lean_object* v_name_3789_; lean_object* v_opts_3790_; uint8_t v___x_3791_; 
lean_dec(v___x_3781_);
v_baseName_3788_ = lean_ctor_get(v_pkg_3759_, 1);
v_name_3789_ = lean_ctor_get(v___x_3778_, 0);
v_opts_3790_ = lean_ctor_get(v___x_3778_, 4);
v___x_3791_ = lean_name_eq(v_baseName_3788_, v_name_3789_);
if (v___x_3791_ == 0)
{
lean_object* v___x_3792_; 
lean_inc_ref(v___y_3767_);
lean_inc_ref(v_ws_3770_);
lean_inc(v___x_3778_);
lean_inc_ref(v_pkg_3759_);
v___x_3792_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___elam__0(v_pkg_3759_, v___x_3778_, v_ws_3770_, v___y_3766_, v___y_3767_);
if (lean_obj_tag(v___x_3792_) == 0)
{
lean_object* v_a_3793_; lean_object* v___x_3795_; uint8_t v_isShared_3796_; uint8_t v_isSharedCheck_3851_; 
v_a_3793_ = lean_ctor_get(v___x_3792_, 0);
v_isSharedCheck_3851_ = !lean_is_exclusive(v___x_3792_);
if (v_isSharedCheck_3851_ == 0)
{
v___x_3795_ = v___x_3792_;
v_isShared_3796_ = v_isSharedCheck_3851_;
goto v_resetjp_3794_;
}
else
{
lean_inc(v_a_3793_);
lean_dec(v___x_3792_);
v___x_3795_ = lean_box(0);
v_isShared_3796_ = v_isSharedCheck_3851_;
goto v_resetjp_3794_;
}
v_resetjp_3794_:
{
lean_object* v_fst_3797_; lean_object* v_snd_3798_; lean_object* v___x_3799_; lean_object* v_wsIdx_3800_; lean_object* v___x_3801_; 
v_fst_3797_ = lean_ctor_get(v_a_3793_, 0);
lean_inc(v_fst_3797_);
v_snd_3798_ = lean_ctor_get(v_a_3793_, 1);
lean_inc(v_snd_3798_);
lean_dec(v_a_3793_);
v___x_3799_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_3800_ = lean_array_get_size(v_packages_3775_);
lean_inc_ref(v_leanOpts_3760_);
lean_inc(v_opts_3790_);
v___x_3801_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_3770_, v_fst_3797_, v_opts_3790_, v_leanOpts_3760_, v_reconfigure_3761_, v___x_3799_);
if (lean_obj_tag(v___x_3801_) == 0)
{
lean_object* v_a_3802_; lean_object* v_a_3803_; lean_object* v___x_3804_; lean_object* v___x_3806_; 
lean_del_object(v___x_3795_);
v_a_3802_ = lean_ctor_get(v___x_3801_, 0);
lean_inc(v_a_3802_);
v_a_3803_ = lean_ctor_get(v___x_3801_, 1);
lean_inc(v_a_3803_);
lean_dec_ref_known(v___x_3801_, 2);
v___x_3804_ = lean_array_push(v_depIdxs_3771_, v_wsIdx_3800_);
if (v_isShared_3774_ == 0)
{
lean_ctor_set(v___x_3773_, 1, v___x_3804_);
lean_ctor_set(v___x_3773_, 0, v_a_3802_);
v___x_3806_ = v___x_3773_;
goto v_reusejp_3805_;
}
else
{
lean_object* v_reuseFailAlloc_3823_; 
v_reuseFailAlloc_3823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3823_, 0, v_a_3802_);
lean_ctor_set(v_reuseFailAlloc_3823_, 1, v___x_3804_);
v___x_3806_ = v_reuseFailAlloc_3823_;
goto v_reusejp_3805_;
}
v_reusejp_3805_:
{
lean_object* v___x_3807_; uint8_t v___x_3808_; 
v___x_3807_ = lean_array_get_size(v_a_3803_);
v___x_3808_ = lean_nat_dec_lt(v___x_3780_, v___x_3807_);
if (v___x_3808_ == 0)
{
lean_dec(v_a_3803_);
v_i_3763_ = v___x_3777_;
v_b_3765_ = v___x_3806_;
v___y_3766_ = v_snd_3798_;
goto _start;
}
else
{
lean_object* v___x_3810_; size_t v___x_3811_; size_t v___x_3812_; lean_object* v___x_3813_; 
v___x_3810_ = lean_box(0);
v___x_3811_ = ((size_t)0ULL);
v___x_3812_ = lean_usize_of_nat(v___x_3807_);
v___x_3813_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3803_, v___x_3811_, v___x_3812_, v___x_3810_, v___y_3767_);
lean_dec(v_a_3803_);
if (lean_obj_tag(v___x_3813_) == 0)
{
lean_dec_ref_known(v___x_3813_, 1);
v_i_3763_ = v___x_3777_;
v_b_3765_ = v___x_3806_;
v___y_3766_ = v_snd_3798_;
goto _start;
}
else
{
lean_object* v_a_3815_; lean_object* v___x_3817_; uint8_t v_isShared_3818_; uint8_t v_isSharedCheck_3822_; 
lean_dec_ref(v___x_3806_);
lean_dec(v_snd_3798_);
lean_dec_ref(v_leanOpts_3760_);
lean_dec_ref(v_pkg_3759_);
v_a_3815_ = lean_ctor_get(v___x_3813_, 0);
v_isSharedCheck_3822_ = !lean_is_exclusive(v___x_3813_);
if (v_isSharedCheck_3822_ == 0)
{
v___x_3817_ = v___x_3813_;
v_isShared_3818_ = v_isSharedCheck_3822_;
goto v_resetjp_3816_;
}
else
{
lean_inc(v_a_3815_);
lean_dec(v___x_3813_);
v___x_3817_ = lean_box(0);
v_isShared_3818_ = v_isSharedCheck_3822_;
goto v_resetjp_3816_;
}
v_resetjp_3816_:
{
lean_object* v___x_3820_; 
if (v_isShared_3818_ == 0)
{
v___x_3820_ = v___x_3817_;
goto v_reusejp_3819_;
}
else
{
lean_object* v_reuseFailAlloc_3821_; 
v_reuseFailAlloc_3821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3821_, 0, v_a_3815_);
v___x_3820_ = v_reuseFailAlloc_3821_;
goto v_reusejp_3819_;
}
v_reusejp_3819_:
{
return v___x_3820_;
}
}
}
}
}
}
else
{
lean_object* v_a_3824_; lean_object* v___x_3825_; uint8_t v___x_3826_; 
lean_dec(v_snd_3798_);
lean_del_object(v___x_3773_);
lean_dec_ref(v_depIdxs_3771_);
lean_dec_ref(v_leanOpts_3760_);
lean_dec_ref(v_pkg_3759_);
v_a_3824_ = lean_ctor_get(v___x_3801_, 1);
lean_inc(v_a_3824_);
lean_dec_ref_known(v___x_3801_, 2);
v___x_3825_ = lean_array_get_size(v_a_3824_);
v___x_3826_ = lean_nat_dec_lt(v___x_3780_, v___x_3825_);
if (v___x_3826_ == 0)
{
lean_object* v___x_3827_; lean_object* v___x_3829_; 
lean_dec(v_a_3824_);
v___x_3827_ = lean_box(0);
if (v_isShared_3796_ == 0)
{
lean_ctor_set_tag(v___x_3795_, 1);
lean_ctor_set(v___x_3795_, 0, v___x_3827_);
v___x_3829_ = v___x_3795_;
goto v_reusejp_3828_;
}
else
{
lean_object* v_reuseFailAlloc_3830_; 
v_reuseFailAlloc_3830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3830_, 0, v___x_3827_);
v___x_3829_ = v_reuseFailAlloc_3830_;
goto v_reusejp_3828_;
}
v_reusejp_3828_:
{
return v___x_3829_;
}
}
else
{
lean_object* v___x_3831_; size_t v___x_3832_; size_t v___x_3833_; lean_object* v___x_3834_; 
lean_del_object(v___x_3795_);
v___x_3831_ = lean_box(0);
v___x_3832_ = ((size_t)0ULL);
v___x_3833_ = lean_usize_of_nat(v___x_3825_);
v___x_3834_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_3824_, v___x_3832_, v___x_3833_, v___x_3831_, v___y_3767_);
lean_dec(v_a_3824_);
if (lean_obj_tag(v___x_3834_) == 0)
{
lean_object* v___x_3836_; uint8_t v_isShared_3837_; uint8_t v_isSharedCheck_3841_; 
v_isSharedCheck_3841_ = !lean_is_exclusive(v___x_3834_);
if (v_isSharedCheck_3841_ == 0)
{
lean_object* v_unused_3842_; 
v_unused_3842_ = lean_ctor_get(v___x_3834_, 0);
lean_dec(v_unused_3842_);
v___x_3836_ = v___x_3834_;
v_isShared_3837_ = v_isSharedCheck_3841_;
goto v_resetjp_3835_;
}
else
{
lean_dec(v___x_3834_);
v___x_3836_ = lean_box(0);
v_isShared_3837_ = v_isSharedCheck_3841_;
goto v_resetjp_3835_;
}
v_resetjp_3835_:
{
lean_object* v___x_3839_; 
if (v_isShared_3837_ == 0)
{
lean_ctor_set_tag(v___x_3836_, 1);
lean_ctor_set(v___x_3836_, 0, v___x_3831_);
v___x_3839_ = v___x_3836_;
goto v_reusejp_3838_;
}
else
{
lean_object* v_reuseFailAlloc_3840_; 
v_reuseFailAlloc_3840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3840_, 0, v___x_3831_);
v___x_3839_ = v_reuseFailAlloc_3840_;
goto v_reusejp_3838_;
}
v_reusejp_3838_:
{
return v___x_3839_;
}
}
}
else
{
lean_object* v_a_3843_; lean_object* v___x_3845_; uint8_t v_isShared_3846_; uint8_t v_isSharedCheck_3850_; 
v_a_3843_ = lean_ctor_get(v___x_3834_, 0);
v_isSharedCheck_3850_ = !lean_is_exclusive(v___x_3834_);
if (v_isSharedCheck_3850_ == 0)
{
v___x_3845_ = v___x_3834_;
v_isShared_3846_ = v_isSharedCheck_3850_;
goto v_resetjp_3844_;
}
else
{
lean_inc(v_a_3843_);
lean_dec(v___x_3834_);
v___x_3845_ = lean_box(0);
v_isShared_3846_ = v_isSharedCheck_3850_;
goto v_resetjp_3844_;
}
v_resetjp_3844_:
{
lean_object* v___x_3848_; 
if (v_isShared_3846_ == 0)
{
v___x_3848_ = v___x_3845_;
goto v_reusejp_3847_;
}
else
{
lean_object* v_reuseFailAlloc_3849_; 
v_reuseFailAlloc_3849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3849_, 0, v_a_3843_);
v___x_3848_ = v_reuseFailAlloc_3849_;
goto v_reusejp_3847_;
}
v_reusejp_3847_:
{
return v___x_3848_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3852_; lean_object* v___x_3854_; uint8_t v_isShared_3855_; uint8_t v_isSharedCheck_3859_; 
lean_del_object(v___x_3773_);
lean_dec_ref(v_depIdxs_3771_);
lean_dec_ref(v_ws_3770_);
lean_dec_ref(v_leanOpts_3760_);
lean_dec_ref(v_pkg_3759_);
v_a_3852_ = lean_ctor_get(v___x_3792_, 0);
v_isSharedCheck_3859_ = !lean_is_exclusive(v___x_3792_);
if (v_isSharedCheck_3859_ == 0)
{
v___x_3854_ = v___x_3792_;
v_isShared_3855_ = v_isSharedCheck_3859_;
goto v_resetjp_3853_;
}
else
{
lean_inc(v_a_3852_);
lean_dec(v___x_3792_);
v___x_3854_ = lean_box(0);
v_isShared_3855_ = v_isSharedCheck_3859_;
goto v_resetjp_3853_;
}
v_resetjp_3853_:
{
lean_object* v___x_3857_; 
if (v_isShared_3855_ == 0)
{
v___x_3857_ = v___x_3854_;
goto v_reusejp_3856_;
}
else
{
lean_object* v_reuseFailAlloc_3858_; 
v_reuseFailAlloc_3858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3858_, 0, v_a_3852_);
v___x_3857_ = v_reuseFailAlloc_3858_;
goto v_reusejp_3856_;
}
v_reusejp_3856_:
{
return v___x_3857_;
}
}
}
}
else
{
lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3862_; uint8_t v___x_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; 
lean_inc(v_baseName_3788_);
lean_del_object(v___x_3773_);
lean_dec_ref(v_depIdxs_3771_);
lean_dec_ref(v_ws_3770_);
lean_dec(v___y_3766_);
lean_dec_ref(v_leanOpts_3760_);
lean_dec_ref(v_pkg_3759_);
v___x_3860_ = l_Lean_Name_toString(v_baseName_3788_, v___x_3769_);
v___x_3861_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_3862_ = lean_string_append(v___x_3860_, v___x_3861_);
v___x_3863_ = 3;
v___x_3864_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3864_, 0, v___x_3862_);
lean_ctor_set_uint8(v___x_3864_, sizeof(void*)*1, v___x_3863_);
lean_inc_ref(v___y_3767_);
v___x_3865_ = lean_apply_2(v___y_3767_, v___x_3864_, lean_box(0));
v___x_3866_ = lean_box(0);
v___x_3867_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3867_, 0, v___x_3866_);
return v___x_3867_;
}
}
}
}
else
{
lean_object* v___x_3869_; lean_object* v___x_3870_; 
lean_dec_ref(v_leanOpts_3760_);
lean_dec_ref(v_pkg_3759_);
v___x_3869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3869_, 0, v_b_3765_);
lean_ctor_set(v___x_3869_, 1, v___y_3766_);
v___x_3870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3870_, 0, v___x_3869_);
return v___x_3870_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___boxed(lean_object* v_pkg_3871_, lean_object* v_leanOpts_3872_, lean_object* v_reconfigure_3873_, lean_object* v_as_3874_, lean_object* v_i_3875_, lean_object* v_stop_3876_, lean_object* v_b_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_){
_start:
{
uint8_t v_reconfigure_boxed_3881_; size_t v_i_boxed_3882_; size_t v_stop_boxed_3883_; lean_object* v_res_3884_; 
v_reconfigure_boxed_3881_ = lean_unbox(v_reconfigure_3873_);
v_i_boxed_3882_ = lean_unbox_usize(v_i_3875_);
lean_dec(v_i_3875_);
v_stop_boxed_3883_ = lean_unbox_usize(v_stop_3876_);
lean_dec(v_stop_3876_);
v_res_3884_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3871_, v_leanOpts_3872_, v_reconfigure_boxed_3881_, v_as_3874_, v_i_boxed_3882_, v_stop_boxed_3883_, v_b_3877_, v___y_3878_, v___y_3879_);
lean_dec_ref(v___y_3879_);
lean_dec_ref(v_as_3874_);
return v_res_3884_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(lean_object* v_leanOpts_3885_, uint8_t v_reconfigure_3886_, lean_object* v_ws_3887_, lean_object* v_i_3888_, lean_object* v_next_3889_, lean_object* v___y_3890_, lean_object* v___y_3891_){
_start:
{
lean_object* v_packages_3893_; lean_object* v_pkg_3894_; lean_object* v_ws_3896_; lean_object* v_depIdxs_3897_; lean_object* v___y_3898_; lean_object* v___y_3899_; lean_object* v_____x_3910_; lean_object* v___y_3911_; lean_object* v___y_3912_; lean_object* v_depConfigs_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v_s_3918_; lean_object* v___x_3919_; uint8_t v___x_3920_; 
v_packages_3893_ = lean_ctor_get(v_ws_3887_, 4);
v_pkg_3894_ = lean_array_fget(v_packages_3893_, v_i_3888_);
lean_dec(v_i_3888_);
v_depConfigs_3915_ = lean_ctor_get(v_pkg_3894_, 12);
v___x_3916_ = lean_array_get_size(v_depConfigs_3915_);
v___x_3917_ = lean_mk_empty_array_with_capacity(v___x_3916_);
lean_inc_ref(v___x_3917_);
lean_inc_ref(v_ws_3887_);
v_s_3918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_3918_, 0, v_ws_3887_);
lean_ctor_set(v_s_3918_, 1, v___x_3917_);
v___x_3919_ = lean_unsigned_to_nat(0u);
v___x_3920_ = lean_nat_dec_le(v___x_3916_, v___x_3916_);
if (v___x_3920_ == 0)
{
uint8_t v___x_3921_; 
v___x_3921_ = lean_nat_dec_lt(v___x_3919_, v___x_3916_);
if (v___x_3921_ == 0)
{
lean_object* v_ws_3922_; lean_object* v_packages_3923_; lean_object* v___x_3924_; uint8_t v___x_3925_; 
lean_dec_ref_known(v_s_3918_, 2);
v_ws_3922_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_3887_, v_pkg_3894_, v___x_3917_);
v_packages_3923_ = lean_ctor_get(v_ws_3922_, 4);
v___x_3924_ = lean_array_get_size(v_packages_3923_);
v___x_3925_ = lean_nat_dec_lt(v_next_3889_, v___x_3924_);
if (v___x_3925_ == 0)
{
lean_object* v___x_3926_; lean_object* v___x_3927_; 
lean_dec(v_next_3889_);
lean_dec_ref(v_leanOpts_3885_);
v___x_3926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3926_, 0, v_ws_3922_);
lean_ctor_set(v___x_3926_, 1, v___y_3890_);
v___x_3927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3927_, 0, v___x_3926_);
return v___x_3927_;
}
else
{
lean_object* v___x_3928_; lean_object* v___x_3929_; 
v___x_3928_ = lean_unsigned_to_nat(1u);
v___x_3929_ = lean_nat_add(v_next_3889_, v___x_3928_);
v_ws_3887_ = v_ws_3922_;
v_i_3888_ = v_next_3889_;
v_next_3889_ = v___x_3929_;
goto _start;
}
}
else
{
size_t v___x_3931_; size_t v___x_3932_; lean_object* v___x_3933_; 
lean_dec_ref(v___x_3917_);
lean_dec_ref(v_ws_3887_);
v___x_3931_ = lean_usize_of_nat(v___x_3916_);
v___x_3932_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_3885_);
lean_inc(v_pkg_3894_);
v___x_3933_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3894_, v_leanOpts_3885_, v_reconfigure_3886_, v_depConfigs_3915_, v___x_3931_, v___x_3932_, v_s_3918_, v___y_3890_, v___y_3891_);
if (lean_obj_tag(v___x_3933_) == 0)
{
lean_object* v_a_3934_; lean_object* v_fst_3935_; lean_object* v_snd_3936_; 
v_a_3934_ = lean_ctor_get(v___x_3933_, 0);
lean_inc(v_a_3934_);
lean_dec_ref_known(v___x_3933_, 1);
v_fst_3935_ = lean_ctor_get(v_a_3934_, 0);
lean_inc(v_fst_3935_);
v_snd_3936_ = lean_ctor_get(v_a_3934_, 1);
lean_inc(v_snd_3936_);
lean_dec(v_a_3934_);
v_____x_3910_ = v_fst_3935_;
v___y_3911_ = v_snd_3936_;
v___y_3912_ = v___y_3891_;
goto v___jp_3909_;
}
else
{
lean_object* v_a_3937_; lean_object* v___x_3939_; uint8_t v_isShared_3940_; uint8_t v_isSharedCheck_3944_; 
lean_dec(v_pkg_3894_);
lean_dec(v_next_3889_);
lean_dec_ref(v_leanOpts_3885_);
v_a_3937_ = lean_ctor_get(v___x_3933_, 0);
v_isSharedCheck_3944_ = !lean_is_exclusive(v___x_3933_);
if (v_isSharedCheck_3944_ == 0)
{
v___x_3939_ = v___x_3933_;
v_isShared_3940_ = v_isSharedCheck_3944_;
goto v_resetjp_3938_;
}
else
{
lean_inc(v_a_3937_);
lean_dec(v___x_3933_);
v___x_3939_ = lean_box(0);
v_isShared_3940_ = v_isSharedCheck_3944_;
goto v_resetjp_3938_;
}
v_resetjp_3938_:
{
lean_object* v___x_3942_; 
if (v_isShared_3940_ == 0)
{
v___x_3942_ = v___x_3939_;
goto v_reusejp_3941_;
}
else
{
lean_object* v_reuseFailAlloc_3943_; 
v_reuseFailAlloc_3943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3943_, 0, v_a_3937_);
v___x_3942_ = v_reuseFailAlloc_3943_;
goto v_reusejp_3941_;
}
v_reusejp_3941_:
{
return v___x_3942_;
}
}
}
}
}
else
{
uint8_t v___x_3945_; 
v___x_3945_ = lean_nat_dec_lt(v___x_3919_, v___x_3916_);
if (v___x_3945_ == 0)
{
lean_dec_ref_known(v_s_3918_, 2);
v_ws_3896_ = v_ws_3887_;
v_depIdxs_3897_ = v___x_3917_;
v___y_3898_ = v___y_3890_;
v___y_3899_ = v___y_3891_;
goto v___jp_3895_;
}
else
{
size_t v___x_3946_; size_t v___x_3947_; lean_object* v___x_3948_; 
lean_dec_ref(v___x_3917_);
lean_dec_ref(v_ws_3887_);
v___x_3946_ = lean_usize_of_nat(v___x_3916_);
v___x_3947_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_3885_);
lean_inc(v_pkg_3894_);
v___x_3948_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_3894_, v_leanOpts_3885_, v_reconfigure_3886_, v_depConfigs_3915_, v___x_3946_, v___x_3947_, v_s_3918_, v___y_3890_, v___y_3891_);
if (lean_obj_tag(v___x_3948_) == 0)
{
lean_object* v_a_3949_; lean_object* v_fst_3950_; lean_object* v_snd_3951_; 
v_a_3949_ = lean_ctor_get(v___x_3948_, 0);
lean_inc(v_a_3949_);
lean_dec_ref_known(v___x_3948_, 1);
v_fst_3950_ = lean_ctor_get(v_a_3949_, 0);
lean_inc(v_fst_3950_);
v_snd_3951_ = lean_ctor_get(v_a_3949_, 1);
lean_inc(v_snd_3951_);
lean_dec(v_a_3949_);
v_____x_3910_ = v_fst_3950_;
v___y_3911_ = v_snd_3951_;
v___y_3912_ = v___y_3891_;
goto v___jp_3909_;
}
else
{
lean_object* v_a_3952_; lean_object* v___x_3954_; uint8_t v_isShared_3955_; uint8_t v_isSharedCheck_3959_; 
lean_dec(v_pkg_3894_);
lean_dec(v_next_3889_);
lean_dec_ref(v_leanOpts_3885_);
v_a_3952_ = lean_ctor_get(v___x_3948_, 0);
v_isSharedCheck_3959_ = !lean_is_exclusive(v___x_3948_);
if (v_isSharedCheck_3959_ == 0)
{
v___x_3954_ = v___x_3948_;
v_isShared_3955_ = v_isSharedCheck_3959_;
goto v_resetjp_3953_;
}
else
{
lean_inc(v_a_3952_);
lean_dec(v___x_3948_);
v___x_3954_ = lean_box(0);
v_isShared_3955_ = v_isSharedCheck_3959_;
goto v_resetjp_3953_;
}
v_resetjp_3953_:
{
lean_object* v___x_3957_; 
if (v_isShared_3955_ == 0)
{
v___x_3957_ = v___x_3954_;
goto v_reusejp_3956_;
}
else
{
lean_object* v_reuseFailAlloc_3958_; 
v_reuseFailAlloc_3958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3958_, 0, v_a_3952_);
v___x_3957_ = v_reuseFailAlloc_3958_;
goto v_reusejp_3956_;
}
v_reusejp_3956_:
{
return v___x_3957_;
}
}
}
}
}
v___jp_3895_:
{
lean_object* v_ws_3900_; lean_object* v_packages_3901_; lean_object* v___x_3902_; uint8_t v___x_3903_; 
v_ws_3900_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_3896_, v_pkg_3894_, v_depIdxs_3897_);
v_packages_3901_ = lean_ctor_get(v_ws_3900_, 4);
v___x_3902_ = lean_array_get_size(v_packages_3901_);
v___x_3903_ = lean_nat_dec_lt(v_next_3889_, v___x_3902_);
if (v___x_3903_ == 0)
{
lean_object* v___x_3904_; lean_object* v___x_3905_; 
lean_dec(v_next_3889_);
lean_dec_ref(v_leanOpts_3885_);
v___x_3904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3904_, 0, v_ws_3900_);
lean_ctor_set(v___x_3904_, 1, v___y_3898_);
v___x_3905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3905_, 0, v___x_3904_);
return v___x_3905_;
}
else
{
lean_object* v___x_3906_; lean_object* v___x_3907_; 
v___x_3906_ = lean_unsigned_to_nat(1u);
v___x_3907_ = lean_nat_add(v_next_3889_, v___x_3906_);
v_ws_3887_ = v_ws_3900_;
v_i_3888_ = v_next_3889_;
v_next_3889_ = v___x_3907_;
v___y_3890_ = v___y_3898_;
v___y_3891_ = v___y_3899_;
goto _start;
}
}
v___jp_3909_:
{
lean_object* v_ws_3913_; lean_object* v_depIdxs_3914_; 
v_ws_3913_ = lean_ctor_get(v_____x_3910_, 0);
lean_inc_ref(v_ws_3913_);
v_depIdxs_3914_ = lean_ctor_get(v_____x_3910_, 1);
lean_inc_ref(v_depIdxs_3914_);
lean_dec_ref(v_____x_3910_);
v_ws_3896_ = v_ws_3913_;
v_depIdxs_3897_ = v_depIdxs_3914_;
v___y_3898_ = v___y_3911_;
v___y_3899_ = v___y_3912_;
goto v___jp_3895_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg___boxed(lean_object* v_leanOpts_3960_, lean_object* v_reconfigure_3961_, lean_object* v_ws_3962_, lean_object* v_i_3963_, lean_object* v_next_3964_, lean_object* v___y_3965_, lean_object* v___y_3966_, lean_object* v___y_3967_){
_start:
{
uint8_t v_reconfigure_boxed_3968_; lean_object* v_res_3969_; 
v_reconfigure_boxed_3968_ = lean_unbox(v_reconfigure_3961_);
v_res_3969_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_3960_, v_reconfigure_boxed_3968_, v_ws_3962_, v_i_3963_, v_next_3964_, v___y_3965_, v___y_3966_);
lean_dec_ref(v___y_3966_);
return v_res_3969_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(lean_object* v_n_3970_, lean_object* v_f_3971_, lean_object* v_xs_3972_, lean_object* v_k_3973_, lean_object* v_acc_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_){
_start:
{
uint8_t v___x_3978_; 
v___x_3978_ = lean_nat_dec_lt(v_k_3973_, v_n_3970_);
if (v___x_3978_ == 0)
{
lean_object* v___x_3979_; lean_object* v___x_3980_; 
lean_dec(v_k_3973_);
lean_dec_ref(v_f_3971_);
v___x_3979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3979_, 0, v_acc_3974_);
lean_ctor_set(v___x_3979_, 1, v___y_3975_);
v___x_3980_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3980_, 0, v___x_3979_);
return v___x_3980_;
}
else
{
lean_object* v___x_3981_; lean_object* v___x_3982_; 
v___x_3981_ = lean_array_fget_borrowed(v_xs_3972_, v_k_3973_);
lean_inc_ref(v_f_3971_);
lean_inc_ref(v___y_3976_);
lean_inc(v___x_3981_);
v___x_3982_ = lean_apply_4(v_f_3971_, v___x_3981_, v___y_3975_, v___y_3976_, lean_box(0));
if (lean_obj_tag(v___x_3982_) == 0)
{
lean_object* v_a_3983_; lean_object* v_fst_3984_; lean_object* v_snd_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; lean_object* v___x_3988_; 
v_a_3983_ = lean_ctor_get(v___x_3982_, 0);
lean_inc(v_a_3983_);
lean_dec_ref_known(v___x_3982_, 1);
v_fst_3984_ = lean_ctor_get(v_a_3983_, 0);
lean_inc(v_fst_3984_);
v_snd_3985_ = lean_ctor_get(v_a_3983_, 1);
lean_inc(v_snd_3985_);
lean_dec(v_a_3983_);
v___x_3986_ = lean_unsigned_to_nat(1u);
v___x_3987_ = lean_nat_add(v_k_3973_, v___x_3986_);
lean_dec(v_k_3973_);
v___x_3988_ = lean_array_push(v_acc_3974_, v_fst_3984_);
v_k_3973_ = v___x_3987_;
v_acc_3974_ = v___x_3988_;
v___y_3975_ = v_snd_3985_;
goto _start;
}
else
{
lean_object* v_a_3990_; lean_object* v___x_3992_; uint8_t v_isShared_3993_; uint8_t v_isSharedCheck_3997_; 
lean_dec_ref(v_acc_3974_);
lean_dec(v_k_3973_);
lean_dec_ref(v_f_3971_);
v_a_3990_ = lean_ctor_get(v___x_3982_, 0);
v_isSharedCheck_3997_ = !lean_is_exclusive(v___x_3982_);
if (v_isSharedCheck_3997_ == 0)
{
v___x_3992_ = v___x_3982_;
v_isShared_3993_ = v_isSharedCheck_3997_;
goto v_resetjp_3991_;
}
else
{
lean_inc(v_a_3990_);
lean_dec(v___x_3982_);
v___x_3992_ = lean_box(0);
v_isShared_3993_ = v_isSharedCheck_3997_;
goto v_resetjp_3991_;
}
v_resetjp_3991_:
{
lean_object* v___x_3995_; 
if (v_isShared_3993_ == 0)
{
v___x_3995_ = v___x_3992_;
goto v_reusejp_3994_;
}
else
{
lean_object* v_reuseFailAlloc_3996_; 
v_reuseFailAlloc_3996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3996_, 0, v_a_3990_);
v___x_3995_ = v_reuseFailAlloc_3996_;
goto v_reusejp_3994_;
}
v_reusejp_3994_:
{
return v___x_3995_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg___boxed(lean_object* v_n_3998_, lean_object* v_f_3999_, lean_object* v_xs_4000_, lean_object* v_k_4001_, lean_object* v_acc_4002_, lean_object* v___y_4003_, lean_object* v___y_4004_, lean_object* v___y_4005_){
_start:
{
lean_object* v_res_4006_; 
v_res_4006_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v_n_3998_, v_f_3999_, v_xs_4000_, v_k_4001_, v_acc_4002_, v___y_4003_, v___y_4004_);
lean_dec_ref(v___y_4004_);
lean_dec_ref(v_xs_4000_);
lean_dec(v_n_3998_);
return v_res_4006_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(lean_object* v_upperBound_4007_, lean_object* v_fst_4008_, lean_object* v___x_4009_, lean_object* v_leanOpts_4010_, lean_object* v_a_4011_, lean_object* v_b_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_){
_start:
{
lean_object* v_fst_4017_; lean_object* v_snd_4018_; uint8_t v___x_4022_; 
v___x_4022_ = lean_nat_dec_lt(v_a_4011_, v_upperBound_4007_);
if (v___x_4022_ == 0)
{
lean_object* v___x_4023_; lean_object* v___x_4024_; 
lean_dec(v_a_4011_);
lean_dec_ref(v_leanOpts_4010_);
v___x_4023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4023_, 0, v_b_4012_);
lean_ctor_set(v___x_4023_, 1, v___y_4013_);
v___x_4024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4024_, 0, v___x_4023_);
return v___x_4024_;
}
else
{
lean_object* v___x_4025_; lean_object* v___x_4026_; 
v___x_4025_ = lean_array_fget_borrowed(v_fst_4008_, v_a_4011_);
lean_inc(v___x_4025_);
v___x_4026_ = l___private_Lake_Load_Resolve_0__Lake_addDependencyEntries(v___x_4025_, v___y_4013_, v___y_4014_);
if (lean_obj_tag(v___x_4026_) == 0)
{
lean_object* v_a_4027_; lean_object* v___x_4029_; uint8_t v_isShared_4030_; uint8_t v_isSharedCheck_4080_; 
v_a_4027_ = lean_ctor_get(v___x_4026_, 0);
v_isSharedCheck_4080_ = !lean_is_exclusive(v___x_4026_);
if (v_isSharedCheck_4080_ == 0)
{
v___x_4029_ = v___x_4026_;
v_isShared_4030_ = v_isSharedCheck_4080_;
goto v_resetjp_4028_;
}
else
{
lean_inc(v_a_4027_);
lean_dec(v___x_4026_);
v___x_4029_ = lean_box(0);
v_isShared_4030_ = v_isSharedCheck_4080_;
goto v_resetjp_4028_;
}
v_resetjp_4028_:
{
lean_object* v_snd_4031_; lean_object* v___x_4032_; lean_object* v_opts_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; 
v_snd_4031_ = lean_ctor_get(v_a_4027_, 1);
lean_inc(v_snd_4031_);
lean_dec(v_a_4027_);
v___x_4032_ = lean_array_fget_borrowed(v___x_4009_, v_a_4011_);
v_opts_4033_ = lean_ctor_get(v___x_4032_, 4);
v___x_4034_ = lean_unsigned_to_nat(0u);
v___x_4035_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
lean_inc_ref(v_leanOpts_4010_);
lean_inc(v_opts_4033_);
lean_inc(v___x_4025_);
v___x_4036_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_b_4012_, v___x_4025_, v_opts_4033_, v_leanOpts_4010_, v___x_4022_, v___x_4035_);
if (lean_obj_tag(v___x_4036_) == 0)
{
lean_object* v_a_4037_; lean_object* v_a_4038_; lean_object* v___x_4039_; uint8_t v___x_4040_; 
lean_del_object(v___x_4029_);
v_a_4037_ = lean_ctor_get(v___x_4036_, 0);
lean_inc(v_a_4037_);
v_a_4038_ = lean_ctor_get(v___x_4036_, 1);
lean_inc(v_a_4038_);
lean_dec_ref_known(v___x_4036_, 2);
v___x_4039_ = lean_array_get_size(v_a_4038_);
v___x_4040_ = lean_nat_dec_lt(v___x_4034_, v___x_4039_);
if (v___x_4040_ == 0)
{
lean_dec(v_a_4038_);
v_fst_4017_ = v_a_4037_;
v_snd_4018_ = v_snd_4031_;
goto v___jp_4016_;
}
else
{
lean_object* v___x_4041_; size_t v___x_4042_; size_t v___x_4043_; lean_object* v___x_4044_; 
v___x_4041_ = lean_box(0);
v___x_4042_ = ((size_t)0ULL);
v___x_4043_ = lean_usize_of_nat(v___x_4039_);
v___x_4044_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4038_, v___x_4042_, v___x_4043_, v___x_4041_, v___y_4014_);
lean_dec(v_a_4038_);
if (lean_obj_tag(v___x_4044_) == 0)
{
lean_dec_ref_known(v___x_4044_, 1);
v_fst_4017_ = v_a_4037_;
v_snd_4018_ = v_snd_4031_;
goto v___jp_4016_;
}
else
{
lean_object* v_a_4045_; lean_object* v___x_4047_; uint8_t v_isShared_4048_; uint8_t v_isSharedCheck_4052_; 
lean_dec(v_a_4037_);
lean_dec(v_snd_4031_);
lean_dec(v_a_4011_);
lean_dec_ref(v_leanOpts_4010_);
v_a_4045_ = lean_ctor_get(v___x_4044_, 0);
v_isSharedCheck_4052_ = !lean_is_exclusive(v___x_4044_);
if (v_isSharedCheck_4052_ == 0)
{
v___x_4047_ = v___x_4044_;
v_isShared_4048_ = v_isSharedCheck_4052_;
goto v_resetjp_4046_;
}
else
{
lean_inc(v_a_4045_);
lean_dec(v___x_4044_);
v___x_4047_ = lean_box(0);
v_isShared_4048_ = v_isSharedCheck_4052_;
goto v_resetjp_4046_;
}
v_resetjp_4046_:
{
lean_object* v___x_4050_; 
if (v_isShared_4048_ == 0)
{
v___x_4050_ = v___x_4047_;
goto v_reusejp_4049_;
}
else
{
lean_object* v_reuseFailAlloc_4051_; 
v_reuseFailAlloc_4051_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4051_, 0, v_a_4045_);
v___x_4050_ = v_reuseFailAlloc_4051_;
goto v_reusejp_4049_;
}
v_reusejp_4049_:
{
return v___x_4050_;
}
}
}
}
}
else
{
lean_object* v_a_4053_; lean_object* v___x_4054_; uint8_t v___x_4055_; 
lean_dec(v_snd_4031_);
lean_dec(v_a_4011_);
lean_dec_ref(v_leanOpts_4010_);
v_a_4053_ = lean_ctor_get(v___x_4036_, 1);
lean_inc(v_a_4053_);
lean_dec_ref_known(v___x_4036_, 2);
v___x_4054_ = lean_array_get_size(v_a_4053_);
v___x_4055_ = lean_nat_dec_lt(v___x_4034_, v___x_4054_);
if (v___x_4055_ == 0)
{
lean_object* v___x_4056_; lean_object* v___x_4058_; 
lean_dec(v_a_4053_);
v___x_4056_ = lean_box(0);
if (v_isShared_4030_ == 0)
{
lean_ctor_set_tag(v___x_4029_, 1);
lean_ctor_set(v___x_4029_, 0, v___x_4056_);
v___x_4058_ = v___x_4029_;
goto v_reusejp_4057_;
}
else
{
lean_object* v_reuseFailAlloc_4059_; 
v_reuseFailAlloc_4059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4059_, 0, v___x_4056_);
v___x_4058_ = v_reuseFailAlloc_4059_;
goto v_reusejp_4057_;
}
v_reusejp_4057_:
{
return v___x_4058_;
}
}
else
{
lean_object* v___x_4060_; size_t v___x_4061_; size_t v___x_4062_; lean_object* v___x_4063_; 
lean_del_object(v___x_4029_);
v___x_4060_ = lean_box(0);
v___x_4061_ = ((size_t)0ULL);
v___x_4062_ = lean_usize_of_nat(v___x_4054_);
v___x_4063_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4053_, v___x_4061_, v___x_4062_, v___x_4060_, v___y_4014_);
lean_dec(v_a_4053_);
if (lean_obj_tag(v___x_4063_) == 0)
{
lean_object* v___x_4065_; uint8_t v_isShared_4066_; uint8_t v_isSharedCheck_4070_; 
v_isSharedCheck_4070_ = !lean_is_exclusive(v___x_4063_);
if (v_isSharedCheck_4070_ == 0)
{
lean_object* v_unused_4071_; 
v_unused_4071_ = lean_ctor_get(v___x_4063_, 0);
lean_dec(v_unused_4071_);
v___x_4065_ = v___x_4063_;
v_isShared_4066_ = v_isSharedCheck_4070_;
goto v_resetjp_4064_;
}
else
{
lean_dec(v___x_4063_);
v___x_4065_ = lean_box(0);
v_isShared_4066_ = v_isSharedCheck_4070_;
goto v_resetjp_4064_;
}
v_resetjp_4064_:
{
lean_object* v___x_4068_; 
if (v_isShared_4066_ == 0)
{
lean_ctor_set_tag(v___x_4065_, 1);
lean_ctor_set(v___x_4065_, 0, v___x_4060_);
v___x_4068_ = v___x_4065_;
goto v_reusejp_4067_;
}
else
{
lean_object* v_reuseFailAlloc_4069_; 
v_reuseFailAlloc_4069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4069_, 0, v___x_4060_);
v___x_4068_ = v_reuseFailAlloc_4069_;
goto v_reusejp_4067_;
}
v_reusejp_4067_:
{
return v___x_4068_;
}
}
}
else
{
lean_object* v_a_4072_; lean_object* v___x_4074_; uint8_t v_isShared_4075_; uint8_t v_isSharedCheck_4079_; 
v_a_4072_ = lean_ctor_get(v___x_4063_, 0);
v_isSharedCheck_4079_ = !lean_is_exclusive(v___x_4063_);
if (v_isSharedCheck_4079_ == 0)
{
v___x_4074_ = v___x_4063_;
v_isShared_4075_ = v_isSharedCheck_4079_;
goto v_resetjp_4073_;
}
else
{
lean_inc(v_a_4072_);
lean_dec(v___x_4063_);
v___x_4074_ = lean_box(0);
v_isShared_4075_ = v_isSharedCheck_4079_;
goto v_resetjp_4073_;
}
v_resetjp_4073_:
{
lean_object* v___x_4077_; 
if (v_isShared_4075_ == 0)
{
v___x_4077_ = v___x_4074_;
goto v_reusejp_4076_;
}
else
{
lean_object* v_reuseFailAlloc_4078_; 
v_reuseFailAlloc_4078_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4078_, 0, v_a_4072_);
v___x_4077_ = v_reuseFailAlloc_4078_;
goto v_reusejp_4076_;
}
v_reusejp_4076_:
{
return v___x_4077_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4081_; lean_object* v___x_4083_; uint8_t v_isShared_4084_; uint8_t v_isSharedCheck_4088_; 
lean_dec_ref(v_b_4012_);
lean_dec(v_a_4011_);
lean_dec_ref(v_leanOpts_4010_);
v_a_4081_ = lean_ctor_get(v___x_4026_, 0);
v_isSharedCheck_4088_ = !lean_is_exclusive(v___x_4026_);
if (v_isSharedCheck_4088_ == 0)
{
v___x_4083_ = v___x_4026_;
v_isShared_4084_ = v_isSharedCheck_4088_;
goto v_resetjp_4082_;
}
else
{
lean_inc(v_a_4081_);
lean_dec(v___x_4026_);
v___x_4083_ = lean_box(0);
v_isShared_4084_ = v_isSharedCheck_4088_;
goto v_resetjp_4082_;
}
v_resetjp_4082_:
{
lean_object* v___x_4086_; 
if (v_isShared_4084_ == 0)
{
v___x_4086_ = v___x_4083_;
goto v_reusejp_4085_;
}
else
{
lean_object* v_reuseFailAlloc_4087_; 
v_reuseFailAlloc_4087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4087_, 0, v_a_4081_);
v___x_4086_ = v_reuseFailAlloc_4087_;
goto v_reusejp_4085_;
}
v_reusejp_4085_:
{
return v___x_4086_;
}
}
}
}
v___jp_4016_:
{
lean_object* v___x_4019_; lean_object* v___x_4020_; 
v___x_4019_ = lean_unsigned_to_nat(1u);
v___x_4020_ = lean_nat_add(v_a_4011_, v___x_4019_);
lean_dec(v_a_4011_);
v_a_4011_ = v___x_4020_;
v_b_4012_ = v_fst_4017_;
v___y_4013_ = v_snd_4018_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg___boxed(lean_object* v_upperBound_4089_, lean_object* v_fst_4090_, lean_object* v___x_4091_, lean_object* v_leanOpts_4092_, lean_object* v_a_4093_, lean_object* v_b_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_){
_start:
{
lean_object* v_res_4098_; 
v_res_4098_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v_upperBound_4089_, v_fst_4090_, v___x_4091_, v_leanOpts_4092_, v_a_4093_, v_b_4094_, v___y_4095_, v___y_4096_);
lean_dec_ref(v___y_4096_);
lean_dec_ref(v___x_4091_);
lean_dec_ref(v_fst_4090_);
lean_dec(v_upperBound_4089_);
return v_res_4098_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(lean_object* v_a_4099_, lean_object* v_b_4100_){
_start:
{
lean_object* v_next_4101_; 
v_next_4101_ = lean_ctor_get(v_a_4099_, 0);
lean_inc(v_next_4101_);
if (lean_obj_tag(v_next_4101_) == 0)
{
lean_dec_ref(v_a_4099_);
return v_b_4100_;
}
else
{
lean_object* v_upperBound_4102_; lean_object* v___x_4104_; uint8_t v_isShared_4105_; uint8_t v_isSharedCheck_4122_; 
v_upperBound_4102_ = lean_ctor_get(v_a_4099_, 1);
v_isSharedCheck_4122_ = !lean_is_exclusive(v_a_4099_);
if (v_isSharedCheck_4122_ == 0)
{
lean_object* v_unused_4123_; 
v_unused_4123_ = lean_ctor_get(v_a_4099_, 0);
lean_dec(v_unused_4123_);
v___x_4104_ = v_a_4099_;
v_isShared_4105_ = v_isSharedCheck_4122_;
goto v_resetjp_4103_;
}
else
{
lean_inc(v_upperBound_4102_);
lean_dec(v_a_4099_);
v___x_4104_ = lean_box(0);
v_isShared_4105_ = v_isSharedCheck_4122_;
goto v_resetjp_4103_;
}
v_resetjp_4103_:
{
lean_object* v_val_4106_; lean_object* v___x_4108_; uint8_t v_isShared_4109_; uint8_t v_isSharedCheck_4121_; 
v_val_4106_ = lean_ctor_get(v_next_4101_, 0);
v_isSharedCheck_4121_ = !lean_is_exclusive(v_next_4101_);
if (v_isSharedCheck_4121_ == 0)
{
v___x_4108_ = v_next_4101_;
v_isShared_4109_ = v_isSharedCheck_4121_;
goto v_resetjp_4107_;
}
else
{
lean_inc(v_val_4106_);
lean_dec(v_next_4101_);
v___x_4108_ = lean_box(0);
v_isShared_4109_ = v_isSharedCheck_4121_;
goto v_resetjp_4107_;
}
v_resetjp_4107_:
{
uint8_t v___x_4110_; 
v___x_4110_ = lean_nat_dec_lt(v_val_4106_, v_upperBound_4102_);
if (v___x_4110_ == 0)
{
lean_del_object(v___x_4108_);
lean_dec(v_val_4106_);
lean_del_object(v___x_4104_);
lean_dec(v_upperBound_4102_);
return v_b_4100_;
}
else
{
lean_object* v___x_4111_; lean_object* v___x_4112_; lean_object* v___x_4114_; 
v___x_4111_ = lean_unsigned_to_nat(1u);
v___x_4112_ = lean_nat_add(v_val_4106_, v___x_4111_);
if (v_isShared_4109_ == 0)
{
lean_ctor_set(v___x_4108_, 0, v___x_4112_);
v___x_4114_ = v___x_4108_;
goto v_reusejp_4113_;
}
else
{
lean_object* v_reuseFailAlloc_4120_; 
v_reuseFailAlloc_4120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4120_, 0, v___x_4112_);
v___x_4114_ = v_reuseFailAlloc_4120_;
goto v_reusejp_4113_;
}
v_reusejp_4113_:
{
lean_object* v___x_4116_; 
if (v_isShared_4105_ == 0)
{
lean_ctor_set(v___x_4104_, 0, v___x_4114_);
v___x_4116_ = v___x_4104_;
goto v_reusejp_4115_;
}
else
{
lean_object* v_reuseFailAlloc_4119_; 
v_reuseFailAlloc_4119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4119_, 0, v___x_4114_);
lean_ctor_set(v_reuseFailAlloc_4119_, 1, v_upperBound_4102_);
v___x_4116_ = v_reuseFailAlloc_4119_;
goto v_reusejp_4115_;
}
v_reusejp_4115_:
{
lean_object* v___x_4117_; 
v___x_4117_ = lean_array_push(v_b_4100_, v_val_4106_);
v_a_4099_ = v___x_4116_;
v_b_4100_ = v___x_4117_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore(lean_object* v_ws_4126_, lean_object* v_toUpdate_4127_, lean_object* v_leanOpts_4128_, uint8_t v_updateToolchain_4129_, lean_object* v_a_4130_){
_start:
{
lean_object* v___x_4132_; lean_object* v___x_4133_; 
v___x_4132_ = lean_box(1);
v___x_4133_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_4130_, v_ws_4126_, v_toUpdate_4127_, v___x_4132_);
if (lean_obj_tag(v___x_4133_) == 0)
{
lean_object* v_a_4134_; lean_object* v_snd_4135_; lean_object* v_packages_4136_; lean_object* v___x_4137_; lean_object* v___x_4138_; lean_object* v_baseName_4139_; lean_object* v_depConfigs_4140_; lean_object* v___f_4141_; lean_object* v___x_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; lean_object* v___x_4145_; 
v_a_4134_ = lean_ctor_get(v___x_4133_, 0);
lean_inc(v_a_4134_);
lean_dec_ref_known(v___x_4133_, 1);
v_snd_4135_ = lean_ctor_get(v_a_4134_, 1);
lean_inc(v_snd_4135_);
lean_dec(v_a_4134_);
v_packages_4136_ = lean_ctor_get(v_ws_4126_, 4);
v___x_4137_ = lean_unsigned_to_nat(0u);
v___x_4138_ = lean_array_fget_borrowed(v_packages_4136_, v___x_4137_);
v_baseName_4139_ = lean_ctor_get(v___x_4138_, 1);
v_depConfigs_4140_ = lean_ctor_get(v___x_4138_, 12);
lean_inc(v___x_4138_);
lean_inc_ref(v_ws_4126_);
lean_inc(v_baseName_4139_);
v___f_4141_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed), 7, 3);
lean_closure_set(v___f_4141_, 0, v_baseName_4139_);
lean_closure_set(v___f_4141_, 1, v_ws_4126_);
lean_closure_set(v___f_4141_, 2, v___x_4138_);
v___x_4142_ = lean_array_get_size(v_depConfigs_4140_);
lean_inc_ref(v_depConfigs_4140_);
v___x_4143_ = l_Array_reverse___redArg(v_depConfigs_4140_);
v___x_4144_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0));
v___x_4145_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v___x_4142_, v___f_4141_, v___x_4143_, v___x_4137_, v___x_4144_, v_snd_4135_, v_a_4130_);
if (lean_obj_tag(v___x_4145_) == 0)
{
lean_object* v_a_4146_; lean_object* v_fst_4147_; lean_object* v_snd_4148_; lean_object* v___x_4150_; uint8_t v_isShared_4151_; uint8_t v_isSharedCheck_4223_; 
v_a_4146_ = lean_ctor_get(v___x_4145_, 0);
lean_inc(v_a_4146_);
lean_dec_ref_known(v___x_4145_, 1);
v_fst_4147_ = lean_ctor_get(v_a_4146_, 0);
v_snd_4148_ = lean_ctor_get(v_a_4146_, 1);
v_isSharedCheck_4223_ = !lean_is_exclusive(v_a_4146_);
if (v_isSharedCheck_4223_ == 0)
{
v___x_4150_ = v_a_4146_;
v_isShared_4151_ = v_isSharedCheck_4223_;
goto v_resetjp_4149_;
}
else
{
lean_inc(v_snd_4148_);
lean_inc(v_fst_4147_);
lean_dec(v_a_4146_);
v___x_4150_ = lean_box(0);
v_isShared_4151_ = v_isSharedCheck_4223_;
goto v_resetjp_4149_;
}
v_resetjp_4149_:
{
lean_object* v___y_4153_; 
if (v_updateToolchain_4129_ == 0)
{
v___y_4153_ = v_a_4130_;
goto v___jp_4152_;
}
else
{
lean_object* v___x_4214_; 
lean_inc_ref(v_ws_4126_);
v___x_4214_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_4130_, v_ws_4126_, v_fst_4147_);
if (lean_obj_tag(v___x_4214_) == 0)
{
lean_dec_ref_known(v___x_4214_, 1);
v___y_4153_ = v_a_4130_;
goto v___jp_4152_;
}
else
{
lean_object* v_a_4215_; lean_object* v___x_4217_; uint8_t v_isShared_4218_; uint8_t v_isSharedCheck_4222_; 
lean_del_object(v___x_4150_);
lean_dec(v_snd_4148_);
lean_dec(v_fst_4147_);
lean_dec_ref(v___x_4143_);
lean_dec_ref(v_leanOpts_4128_);
lean_dec_ref(v_ws_4126_);
v_a_4215_ = lean_ctor_get(v___x_4214_, 0);
v_isSharedCheck_4222_ = !lean_is_exclusive(v___x_4214_);
if (v_isSharedCheck_4222_ == 0)
{
v___x_4217_ = v___x_4214_;
v_isShared_4218_ = v_isSharedCheck_4222_;
goto v_resetjp_4216_;
}
else
{
lean_inc(v_a_4215_);
lean_dec(v___x_4214_);
v___x_4217_ = lean_box(0);
v_isShared_4218_ = v_isSharedCheck_4222_;
goto v_resetjp_4216_;
}
v_resetjp_4216_:
{
lean_object* v___x_4220_; 
if (v_isShared_4218_ == 0)
{
v___x_4220_ = v___x_4217_;
goto v_reusejp_4219_;
}
else
{
lean_object* v_reuseFailAlloc_4221_; 
v_reuseFailAlloc_4221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4221_, 0, v_a_4215_);
v___x_4220_ = v_reuseFailAlloc_4221_;
goto v_reusejp_4219_;
}
v_reusejp_4219_:
{
return v___x_4220_;
}
}
}
}
v___jp_4152_:
{
lean_object* v___x_4154_; lean_object* v___x_4155_; 
v___x_4154_ = lean_array_get_size(v_packages_4136_);
lean_inc_ref(v_leanOpts_4128_);
v___x_4155_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v___x_4142_, v_fst_4147_, v___x_4143_, v_leanOpts_4128_, v___x_4137_, v_ws_4126_, v_snd_4148_, v___y_4153_);
lean_dec_ref(v___x_4143_);
lean_dec(v_fst_4147_);
if (lean_obj_tag(v___x_4155_) == 0)
{
lean_object* v_a_4156_; lean_object* v___x_4158_; uint8_t v_isShared_4159_; uint8_t v_isSharedCheck_4205_; 
v_a_4156_ = lean_ctor_get(v___x_4155_, 0);
v_isSharedCheck_4205_ = !lean_is_exclusive(v___x_4155_);
if (v_isSharedCheck_4205_ == 0)
{
v___x_4158_ = v___x_4155_;
v_isShared_4159_ = v_isSharedCheck_4205_;
goto v_resetjp_4157_;
}
else
{
lean_inc(v_a_4156_);
lean_dec(v___x_4155_);
v___x_4158_ = lean_box(0);
v_isShared_4159_ = v_isSharedCheck_4205_;
goto v_resetjp_4157_;
}
v_resetjp_4157_:
{
lean_object* v_fst_4160_; lean_object* v_snd_4161_; lean_object* v___x_4163_; uint8_t v_isShared_4164_; uint8_t v_isSharedCheck_4204_; 
v_fst_4160_ = lean_ctor_get(v_a_4156_, 0);
v_snd_4161_ = lean_ctor_get(v_a_4156_, 1);
v_isSharedCheck_4204_ = !lean_is_exclusive(v_a_4156_);
if (v_isSharedCheck_4204_ == 0)
{
v___x_4163_ = v_a_4156_;
v_isShared_4164_ = v_isSharedCheck_4204_;
goto v_resetjp_4162_;
}
else
{
lean_inc(v_snd_4161_);
lean_inc(v_fst_4160_);
lean_dec(v_a_4156_);
v___x_4163_ = lean_box(0);
v_isShared_4164_ = v_isSharedCheck_4204_;
goto v_resetjp_4162_;
}
v_resetjp_4162_:
{
lean_object* v_packages_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4170_; 
v_packages_4165_ = lean_ctor_get(v_fst_4160_, 4);
v___x_4166_ = lean_array_get_size(v_packages_4165_);
v___x_4167_ = lean_array_fget(v_packages_4165_, v___x_4137_);
v___x_4168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4168_, 0, v___x_4154_);
if (v_isShared_4151_ == 0)
{
lean_ctor_set(v___x_4150_, 1, v___x_4166_);
lean_ctor_set(v___x_4150_, 0, v___x_4168_);
v___x_4170_ = v___x_4150_;
goto v_reusejp_4169_;
}
else
{
lean_object* v_reuseFailAlloc_4203_; 
v_reuseFailAlloc_4203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4203_, 0, v___x_4168_);
lean_ctor_set(v_reuseFailAlloc_4203_, 1, v___x_4166_);
v___x_4170_ = v_reuseFailAlloc_4203_;
goto v_reusejp_4169_;
}
v_reusejp_4169_:
{
lean_object* v___x_4171_; lean_object* v___x_4172_; uint8_t v___x_4173_; 
v___x_4171_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v___x_4170_, v___x_4144_);
v___x_4172_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_fst_4160_, v___x_4167_, v___x_4171_);
v___x_4173_ = lean_nat_dec_eq(v___x_4154_, v___x_4166_);
if (v___x_4173_ == 0)
{
uint8_t v___x_4174_; lean_object* v___x_4175_; lean_object* v___x_4176_; lean_object* v___x_4177_; 
lean_del_object(v___x_4163_);
lean_del_object(v___x_4158_);
v___x_4174_ = 1;
v___x_4175_ = lean_unsigned_to_nat(1u);
v___x_4176_ = lean_nat_add(v___x_4154_, v___x_4175_);
v___x_4177_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_4128_, v___x_4174_, v___x_4172_, v___x_4154_, v___x_4176_, v_snd_4161_, v___y_4153_);
if (lean_obj_tag(v___x_4177_) == 0)
{
lean_object* v_a_4178_; lean_object* v___x_4180_; uint8_t v_isShared_4181_; uint8_t v_isSharedCheck_4195_; 
v_a_4178_ = lean_ctor_get(v___x_4177_, 0);
v_isSharedCheck_4195_ = !lean_is_exclusive(v___x_4177_);
if (v_isSharedCheck_4195_ == 0)
{
v___x_4180_ = v___x_4177_;
v_isShared_4181_ = v_isSharedCheck_4195_;
goto v_resetjp_4179_;
}
else
{
lean_inc(v_a_4178_);
lean_dec(v___x_4177_);
v___x_4180_ = lean_box(0);
v_isShared_4181_ = v_isSharedCheck_4195_;
goto v_resetjp_4179_;
}
v_resetjp_4179_:
{
lean_object* v_fst_4182_; lean_object* v_snd_4183_; lean_object* v___x_4185_; uint8_t v_isShared_4186_; uint8_t v_isSharedCheck_4194_; 
v_fst_4182_ = lean_ctor_get(v_a_4178_, 0);
v_snd_4183_ = lean_ctor_get(v_a_4178_, 1);
v_isSharedCheck_4194_ = !lean_is_exclusive(v_a_4178_);
if (v_isSharedCheck_4194_ == 0)
{
v___x_4185_ = v_a_4178_;
v_isShared_4186_ = v_isSharedCheck_4194_;
goto v_resetjp_4184_;
}
else
{
lean_inc(v_snd_4183_);
lean_inc(v_fst_4182_);
lean_dec(v_a_4178_);
v___x_4185_ = lean_box(0);
v_isShared_4186_ = v_isSharedCheck_4194_;
goto v_resetjp_4184_;
}
v_resetjp_4184_:
{
lean_object* v___x_4187_; lean_object* v___x_4189_; 
v___x_4187_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v_fst_4182_);
if (v_isShared_4186_ == 0)
{
lean_ctor_set(v___x_4185_, 0, v___x_4187_);
v___x_4189_ = v___x_4185_;
goto v_reusejp_4188_;
}
else
{
lean_object* v_reuseFailAlloc_4193_; 
v_reuseFailAlloc_4193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4193_, 0, v___x_4187_);
lean_ctor_set(v_reuseFailAlloc_4193_, 1, v_snd_4183_);
v___x_4189_ = v_reuseFailAlloc_4193_;
goto v_reusejp_4188_;
}
v_reusejp_4188_:
{
lean_object* v___x_4191_; 
if (v_isShared_4181_ == 0)
{
lean_ctor_set(v___x_4180_, 0, v___x_4189_);
v___x_4191_ = v___x_4180_;
goto v_reusejp_4190_;
}
else
{
lean_object* v_reuseFailAlloc_4192_; 
v_reuseFailAlloc_4192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4192_, 0, v___x_4189_);
v___x_4191_ = v_reuseFailAlloc_4192_;
goto v_reusejp_4190_;
}
v_reusejp_4190_:
{
return v___x_4191_;
}
}
}
}
}
else
{
return v___x_4177_;
}
}
else
{
lean_object* v___x_4196_; lean_object* v___x_4198_; 
lean_dec_ref(v_leanOpts_4128_);
v___x_4196_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v___x_4172_);
if (v_isShared_4164_ == 0)
{
lean_ctor_set(v___x_4163_, 0, v___x_4196_);
v___x_4198_ = v___x_4163_;
goto v_reusejp_4197_;
}
else
{
lean_object* v_reuseFailAlloc_4202_; 
v_reuseFailAlloc_4202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4202_, 0, v___x_4196_);
lean_ctor_set(v_reuseFailAlloc_4202_, 1, v_snd_4161_);
v___x_4198_ = v_reuseFailAlloc_4202_;
goto v_reusejp_4197_;
}
v_reusejp_4197_:
{
lean_object* v___x_4200_; 
if (v_isShared_4159_ == 0)
{
lean_ctor_set(v___x_4158_, 0, v___x_4198_);
v___x_4200_ = v___x_4158_;
goto v_reusejp_4199_;
}
else
{
lean_object* v_reuseFailAlloc_4201_; 
v_reuseFailAlloc_4201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4201_, 0, v___x_4198_);
v___x_4200_ = v_reuseFailAlloc_4201_;
goto v_reusejp_4199_;
}
v_reusejp_4199_:
{
return v___x_4200_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4206_; lean_object* v___x_4208_; uint8_t v_isShared_4209_; uint8_t v_isSharedCheck_4213_; 
lean_del_object(v___x_4150_);
lean_dec_ref(v_leanOpts_4128_);
v_a_4206_ = lean_ctor_get(v___x_4155_, 0);
v_isSharedCheck_4213_ = !lean_is_exclusive(v___x_4155_);
if (v_isSharedCheck_4213_ == 0)
{
v___x_4208_ = v___x_4155_;
v_isShared_4209_ = v_isSharedCheck_4213_;
goto v_resetjp_4207_;
}
else
{
lean_inc(v_a_4206_);
lean_dec(v___x_4155_);
v___x_4208_ = lean_box(0);
v_isShared_4209_ = v_isSharedCheck_4213_;
goto v_resetjp_4207_;
}
v_resetjp_4207_:
{
lean_object* v___x_4211_; 
if (v_isShared_4209_ == 0)
{
v___x_4211_ = v___x_4208_;
goto v_reusejp_4210_;
}
else
{
lean_object* v_reuseFailAlloc_4212_; 
v_reuseFailAlloc_4212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4212_, 0, v_a_4206_);
v___x_4211_ = v_reuseFailAlloc_4212_;
goto v_reusejp_4210_;
}
v_reusejp_4210_:
{
return v___x_4211_;
}
}
}
}
}
}
else
{
lean_object* v_a_4224_; lean_object* v___x_4226_; uint8_t v_isShared_4227_; uint8_t v_isSharedCheck_4231_; 
lean_dec_ref(v___x_4143_);
lean_dec_ref(v_leanOpts_4128_);
lean_dec_ref(v_ws_4126_);
v_a_4224_ = lean_ctor_get(v___x_4145_, 0);
v_isSharedCheck_4231_ = !lean_is_exclusive(v___x_4145_);
if (v_isSharedCheck_4231_ == 0)
{
v___x_4226_ = v___x_4145_;
v_isShared_4227_ = v_isSharedCheck_4231_;
goto v_resetjp_4225_;
}
else
{
lean_inc(v_a_4224_);
lean_dec(v___x_4145_);
v___x_4226_ = lean_box(0);
v_isShared_4227_ = v_isSharedCheck_4231_;
goto v_resetjp_4225_;
}
v_resetjp_4225_:
{
lean_object* v___x_4229_; 
if (v_isShared_4227_ == 0)
{
v___x_4229_ = v___x_4226_;
goto v_reusejp_4228_;
}
else
{
lean_object* v_reuseFailAlloc_4230_; 
v_reuseFailAlloc_4230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4230_, 0, v_a_4224_);
v___x_4229_ = v_reuseFailAlloc_4230_;
goto v_reusejp_4228_;
}
v_reusejp_4228_:
{
return v___x_4229_;
}
}
}
}
else
{
lean_object* v_a_4232_; lean_object* v___x_4234_; uint8_t v_isShared_4235_; uint8_t v_isSharedCheck_4239_; 
lean_dec_ref(v_leanOpts_4128_);
lean_dec_ref(v_ws_4126_);
v_a_4232_ = lean_ctor_get(v___x_4133_, 0);
v_isSharedCheck_4239_ = !lean_is_exclusive(v___x_4133_);
if (v_isSharedCheck_4239_ == 0)
{
v___x_4234_ = v___x_4133_;
v_isShared_4235_ = v_isSharedCheck_4239_;
goto v_resetjp_4233_;
}
else
{
lean_inc(v_a_4232_);
lean_dec(v___x_4133_);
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
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___boxed(lean_object* v_ws_4240_, lean_object* v_toUpdate_4241_, lean_object* v_leanOpts_4242_, lean_object* v_updateToolchain_4243_, lean_object* v_a_4244_, lean_object* v_a_4245_){
_start:
{
uint8_t v_updateToolchain_boxed_4246_; lean_object* v_res_4247_; 
v_updateToolchain_boxed_4246_ = lean_unbox(v_updateToolchain_4243_);
v_res_4247_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore(v_ws_4240_, v_toUpdate_4241_, v_leanOpts_4242_, v_updateToolchain_boxed_4246_, v_a_4244_);
lean_dec_ref(v_a_4244_);
return v_res_4247_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5(lean_object* v_00_u03b1_4248_, lean_object* v_00_u03b2_4249_, lean_object* v_n_4250_, lean_object* v_f_4251_, lean_object* v_xs_4252_, lean_object* v_k_4253_, lean_object* v_h_4254_, lean_object* v_acc_4255_, lean_object* v___y_4256_, lean_object* v___y_4257_){
_start:
{
lean_object* v___x_4259_; 
v___x_4259_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v_n_4250_, v_f_4251_, v_xs_4252_, v_k_4253_, v_acc_4255_, v___y_4256_, v___y_4257_);
return v___x_4259_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___boxed(lean_object* v_00_u03b1_4260_, lean_object* v_00_u03b2_4261_, lean_object* v_n_4262_, lean_object* v_f_4263_, lean_object* v_xs_4264_, lean_object* v_k_4265_, lean_object* v_h_4266_, lean_object* v_acc_4267_, lean_object* v___y_4268_, lean_object* v___y_4269_, lean_object* v___y_4270_){
_start:
{
lean_object* v_res_4271_; 
v_res_4271_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5(v_00_u03b1_4260_, v_00_u03b2_4261_, v_n_4262_, v_f_4263_, v_xs_4264_, v_k_4265_, v_h_4266_, v_acc_4267_, v___y_4268_, v___y_4269_);
lean_dec_ref(v___y_4269_);
lean_dec_ref(v_xs_4264_);
lean_dec(v_n_4262_);
return v_res_4271_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6(lean_object* v_inst_4272_, lean_object* v_R_4273_, lean_object* v_a_4274_, lean_object* v_b_4275_){
_start:
{
lean_object* v___x_4276_; 
v___x_4276_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v_a_4274_, v_b_4275_);
return v___x_4276_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7(lean_object* v_leanOpts_4277_, uint8_t v_reconfigure_4278_, lean_object* v_ws_4279_, lean_object* v_i_4280_, lean_object* v_i__lt_4281_, lean_object* v_next_4282_, lean_object* v_lt__next_4283_, lean_object* v___y_4284_, lean_object* v___y_4285_){
_start:
{
lean_object* v___x_4287_; 
v___x_4287_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_4277_, v_reconfigure_4278_, v_ws_4279_, v_i_4280_, v_next_4282_, v___y_4284_, v___y_4285_);
return v___x_4287_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___boxed(lean_object* v_leanOpts_4288_, lean_object* v_reconfigure_4289_, lean_object* v_ws_4290_, lean_object* v_i_4291_, lean_object* v_i__lt_4292_, lean_object* v_next_4293_, lean_object* v_lt__next_4294_, lean_object* v___y_4295_, lean_object* v___y_4296_, lean_object* v___y_4297_){
_start:
{
uint8_t v_reconfigure_boxed_4298_; lean_object* v_res_4299_; 
v_reconfigure_boxed_4298_ = lean_unbox(v_reconfigure_4289_);
v_res_4299_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7(v_leanOpts_4288_, v_reconfigure_boxed_4298_, v_ws_4290_, v_i_4291_, v_i__lt_4292_, v_next_4293_, v_lt__next_4294_, v___y_4295_, v___y_4296_);
lean_dec_ref(v___y_4296_);
return v_res_4299_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8(lean_object* v_upperBound_4300_, lean_object* v_fst_4301_, lean_object* v___x_4302_, lean_object* v_leanOpts_4303_, lean_object* v_inst_4304_, lean_object* v_R_4305_, lean_object* v_a_4306_, lean_object* v_b_4307_, lean_object* v_c_4308_, lean_object* v___y_4309_, lean_object* v___y_4310_){
_start:
{
lean_object* v___x_4312_; 
v___x_4312_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v_upperBound_4300_, v_fst_4301_, v___x_4302_, v_leanOpts_4303_, v_a_4306_, v_b_4307_, v___y_4309_, v___y_4310_);
return v___x_4312_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___boxed(lean_object* v_upperBound_4313_, lean_object* v_fst_4314_, lean_object* v___x_4315_, lean_object* v_leanOpts_4316_, lean_object* v_inst_4317_, lean_object* v_R_4318_, lean_object* v_a_4319_, lean_object* v_b_4320_, lean_object* v_c_4321_, lean_object* v___y_4322_, lean_object* v___y_4323_, lean_object* v___y_4324_){
_start:
{
lean_object* v_res_4325_; 
v_res_4325_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8(v_upperBound_4313_, v_fst_4314_, v___x_4315_, v_leanOpts_4316_, v_inst_4317_, v_R_4318_, v_a_4319_, v_b_4320_, v_c_4321_, v___y_4322_, v___y_4323_);
lean_dec_ref(v___y_4323_);
lean_dec_ref(v___x_4315_);
lean_dec_ref(v_fst_4314_);
lean_dec(v_upperBound_4313_);
return v_res_4325_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6(lean_object* v_00_u03b2_4326_, lean_object* v_msg_4327_){
_start:
{
lean_object* v___x_4328_; 
v___x_4328_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4_spec__6___redArg(v_msg_4327_);
return v___x_4328_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4(lean_object* v_00_u03b2_4329_, lean_object* v_k_4330_, lean_object* v_v_4331_, lean_object* v_t_4332_){
_start:
{
lean_object* v___x_4333_; 
v___x_4333_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__4___redArg(v_k_4330_, v_v_4331_, v_t_4332_);
return v___x_4333_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5(lean_object* v_init_4334_, lean_object* v_t_4335_){
_start:
{
lean_object* v___x_4336_; 
v___x_4336_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__4_spec__5_spec__8(v_init_4334_, v_t_4335_);
return v___x_4336_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9(lean_object* v_start_4337_, lean_object* v_pkg_4338_, lean_object* v_leanOpts_4339_, uint8_t v_reconfigure_4340_, lean_object* v_as_4341_, size_t v_i_4342_, size_t v_stop_4343_, lean_object* v_b_4344_, lean_object* v___y_4345_, lean_object* v___y_4346_){
_start:
{
lean_object* v___x_4348_; 
v___x_4348_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg(v_pkg_4338_, v_leanOpts_4339_, v_reconfigure_4340_, v_as_4341_, v_i_4342_, v_stop_4343_, v_b_4344_, v___y_4345_, v___y_4346_);
return v___x_4348_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___boxed(lean_object* v_start_4349_, lean_object* v_pkg_4350_, lean_object* v_leanOpts_4351_, lean_object* v_reconfigure_4352_, lean_object* v_as_4353_, lean_object* v_i_4354_, lean_object* v_stop_4355_, lean_object* v_b_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_){
_start:
{
uint8_t v_reconfigure_boxed_4360_; size_t v_i_boxed_4361_; size_t v_stop_boxed_4362_; lean_object* v_res_4363_; 
v_reconfigure_boxed_4360_ = lean_unbox(v_reconfigure_4352_);
v_i_boxed_4361_ = lean_unbox_usize(v_i_4354_);
lean_dec(v_i_4354_);
v_stop_boxed_4362_ = lean_unbox_usize(v_stop_4355_);
lean_dec(v_stop_4355_);
v_res_4363_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9(v_start_4349_, v_pkg_4350_, v_leanOpts_4351_, v_reconfigure_boxed_4360_, v_as_4353_, v_i_boxed_4361_, v_stop_boxed_4362_, v_b_4356_, v___y_4357_, v___y_4358_);
lean_dec_ref(v___y_4358_);
lean_dec_ref(v_as_4353_);
lean_dec(v_start_4349_);
return v_res_4363_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(lean_object* v_entries_4364_, lean_object* v_as_4365_, size_t v_i_4366_, size_t v_stop_4367_, lean_object* v_b_4368_){
_start:
{
lean_object* v___y_4370_; uint8_t v___x_4374_; 
v___x_4374_ = lean_usize_dec_eq(v_i_4366_, v_stop_4367_);
if (v___x_4374_ == 0)
{
lean_object* v___x_4375_; lean_object* v_baseName_4376_; lean_object* v_relConfigFile_4377_; lean_object* v_relManifestFile_4378_; lean_object* v___x_4379_; 
v___x_4375_ = lean_array_uget_borrowed(v_as_4365_, v_i_4366_);
v_baseName_4376_ = lean_ctor_get(v___x_4375_, 1);
v_relConfigFile_4377_ = lean_ctor_get(v___x_4375_, 8);
v_relManifestFile_4378_ = lean_ctor_get(v___x_4375_, 9);
v___x_4379_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_entries_4364_, v_baseName_4376_);
if (lean_obj_tag(v___x_4379_) == 0)
{
v___y_4370_ = v_b_4368_;
goto v___jp_4369_;
}
else
{
lean_object* v_val_4380_; lean_object* v___x_4382_; uint8_t v_isShared_4383_; uint8_t v_isSharedCheck_4401_; 
v_val_4380_ = lean_ctor_get(v___x_4379_, 0);
v_isSharedCheck_4401_ = !lean_is_exclusive(v___x_4379_);
if (v_isSharedCheck_4401_ == 0)
{
v___x_4382_ = v___x_4379_;
v_isShared_4383_ = v_isSharedCheck_4401_;
goto v_resetjp_4381_;
}
else
{
lean_inc(v_val_4380_);
lean_dec(v___x_4379_);
v___x_4382_ = lean_box(0);
v_isShared_4383_ = v_isSharedCheck_4401_;
goto v_resetjp_4381_;
}
v_resetjp_4381_:
{
lean_object* v_name_4384_; lean_object* v_scope_4385_; uint8_t v_inherited_4386_; lean_object* v_src_4387_; lean_object* v___x_4389_; uint8_t v_isShared_4390_; uint8_t v_isSharedCheck_4398_; 
v_name_4384_ = lean_ctor_get(v_val_4380_, 0);
v_scope_4385_ = lean_ctor_get(v_val_4380_, 1);
v_inherited_4386_ = lean_ctor_get_uint8(v_val_4380_, sizeof(void*)*5);
v_src_4387_ = lean_ctor_get(v_val_4380_, 4);
v_isSharedCheck_4398_ = !lean_is_exclusive(v_val_4380_);
if (v_isSharedCheck_4398_ == 0)
{
lean_object* v_unused_4399_; lean_object* v_unused_4400_; 
v_unused_4399_ = lean_ctor_get(v_val_4380_, 3);
lean_dec(v_unused_4399_);
v_unused_4400_ = lean_ctor_get(v_val_4380_, 2);
lean_dec(v_unused_4400_);
v___x_4389_ = v_val_4380_;
v_isShared_4390_ = v_isSharedCheck_4398_;
goto v_resetjp_4388_;
}
else
{
lean_inc(v_src_4387_);
lean_inc(v_scope_4385_);
lean_inc(v_name_4384_);
lean_dec(v_val_4380_);
v___x_4389_ = lean_box(0);
v_isShared_4390_ = v_isSharedCheck_4398_;
goto v_resetjp_4388_;
}
v_resetjp_4388_:
{
lean_object* v___x_4392_; 
lean_inc_ref(v_relManifestFile_4378_);
if (v_isShared_4383_ == 0)
{
lean_ctor_set(v___x_4382_, 0, v_relManifestFile_4378_);
v___x_4392_ = v___x_4382_;
goto v_reusejp_4391_;
}
else
{
lean_object* v_reuseFailAlloc_4397_; 
v_reuseFailAlloc_4397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4397_, 0, v_relManifestFile_4378_);
v___x_4392_ = v_reuseFailAlloc_4397_;
goto v_reusejp_4391_;
}
v_reusejp_4391_:
{
lean_object* v___x_4394_; 
lean_inc_ref(v_relConfigFile_4377_);
if (v_isShared_4390_ == 0)
{
lean_ctor_set(v___x_4389_, 3, v___x_4392_);
lean_ctor_set(v___x_4389_, 2, v_relConfigFile_4377_);
v___x_4394_ = v___x_4389_;
goto v_reusejp_4393_;
}
else
{
lean_object* v_reuseFailAlloc_4396_; 
v_reuseFailAlloc_4396_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4396_, 0, v_name_4384_);
lean_ctor_set(v_reuseFailAlloc_4396_, 1, v_scope_4385_);
lean_ctor_set(v_reuseFailAlloc_4396_, 2, v_relConfigFile_4377_);
lean_ctor_set(v_reuseFailAlloc_4396_, 3, v___x_4392_);
lean_ctor_set(v_reuseFailAlloc_4396_, 4, v_src_4387_);
lean_ctor_set_uint8(v_reuseFailAlloc_4396_, sizeof(void*)*5, v_inherited_4386_);
v___x_4394_ = v_reuseFailAlloc_4396_;
goto v_reusejp_4393_;
}
v_reusejp_4393_:
{
lean_object* v___x_4395_; 
v___x_4395_ = lean_array_push(v_b_4368_, v___x_4394_);
v___y_4370_ = v___x_4395_;
goto v___jp_4369_;
}
}
}
}
}
}
else
{
return v_b_4368_;
}
v___jp_4369_:
{
size_t v___x_4371_; size_t v___x_4372_; 
v___x_4371_ = ((size_t)1ULL);
v___x_4372_ = lean_usize_add(v_i_4366_, v___x_4371_);
v_i_4366_ = v___x_4372_;
v_b_4368_ = v___y_4370_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0___boxed(lean_object* v_entries_4402_, lean_object* v_as_4403_, lean_object* v_i_4404_, lean_object* v_stop_4405_, lean_object* v_b_4406_){
_start:
{
size_t v_i_boxed_4407_; size_t v_stop_boxed_4408_; lean_object* v_res_4409_; 
v_i_boxed_4407_ = lean_unbox_usize(v_i_4404_);
lean_dec(v_i_4404_);
v_stop_boxed_4408_ = lean_unbox_usize(v_stop_4405_);
lean_dec(v_stop_4405_);
v_res_4409_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(v_entries_4402_, v_as_4403_, v_i_boxed_4407_, v_stop_boxed_4408_, v_b_4406_);
lean_dec_ref(v_as_4403_);
lean_dec(v_entries_4402_);
return v_res_4409_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(lean_object* v_ws_4410_, lean_object* v_entries_4411_){
_start:
{
lean_object* v_packages_4413_; lean_object* v___y_4415_; lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; uint8_t v___x_4433_; 
v_packages_4413_ = lean_ctor_get(v_ws_4410_, 4);
v___x_4430_ = lean_unsigned_to_nat(0u);
v___x_4431_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_mkDepLoadConfig___closed__0));
v___x_4432_ = lean_array_get_size(v_packages_4413_);
v___x_4433_ = lean_nat_dec_lt(v___x_4430_, v___x_4432_);
if (v___x_4433_ == 0)
{
v___y_4415_ = v___x_4431_;
goto v___jp_4414_;
}
else
{
size_t v___x_4434_; size_t v___x_4435_; lean_object* v___x_4436_; 
v___x_4434_ = ((size_t)0ULL);
v___x_4435_ = lean_usize_of_nat(v___x_4432_);
v___x_4436_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest_spec__0(v_entries_4411_, v_packages_4413_, v___x_4434_, v___x_4435_, v___x_4431_);
v___y_4415_ = v___x_4436_;
goto v___jp_4414_;
}
v___jp_4414_:
{
lean_object* v___x_4416_; lean_object* v___x_4417_; lean_object* v_config_4418_; lean_object* v_baseName_4419_; lean_object* v_dir_4420_; lean_object* v_relManifestFile_4421_; lean_object* v_toWorkspaceConfig_4422_; uint8_t v_fixedToolchain_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v_manifest_4427_; lean_object* v___x_4428_; lean_object* v___x_4429_; 
v___x_4416_ = lean_unsigned_to_nat(0u);
v___x_4417_ = lean_array_fget_borrowed(v_packages_4413_, v___x_4416_);
v_config_4418_ = lean_ctor_get(v___x_4417_, 6);
v_baseName_4419_ = lean_ctor_get(v___x_4417_, 1);
v_dir_4420_ = lean_ctor_get(v___x_4417_, 4);
v_relManifestFile_4421_ = lean_ctor_get(v___x_4417_, 9);
v_toWorkspaceConfig_4422_ = lean_ctor_get(v_config_4418_, 0);
v_fixedToolchain_4423_ = lean_ctor_get_uint8(v_config_4418_, sizeof(void*)*29 + 6);
v___x_4424_ = l_Lake_defaultLakeDir;
lean_inc_ref(v_toWorkspaceConfig_4422_);
v___x_4425_ = l_System_FilePath_normalize(v_toWorkspaceConfig_4422_);
v___x_4426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4426_, 0, v___x_4425_);
lean_inc(v_baseName_4419_);
v_manifest_4427_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_manifest_4427_, 0, v_baseName_4419_);
lean_ctor_set(v_manifest_4427_, 1, v___x_4424_);
lean_ctor_set(v_manifest_4427_, 2, v___x_4426_);
lean_ctor_set(v_manifest_4427_, 3, v___y_4415_);
lean_ctor_set_uint8(v_manifest_4427_, sizeof(void*)*4, v_fixedToolchain_4423_);
lean_inc_ref(v_relManifestFile_4421_);
lean_inc_ref(v_dir_4420_);
v___x_4428_ = l_Lake_joinRelative(v_dir_4420_, v_relManifestFile_4421_);
v___x_4429_ = l_Lake_Manifest_save(v_manifest_4427_, v___x_4428_);
lean_dec_ref(v___x_4428_);
return v___x_4429_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest___boxed(lean_object* v_ws_4437_, lean_object* v_entries_4438_, lean_object* v_a_4439_){
_start:
{
lean_object* v_res_4440_; 
v_res_4440_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(v_ws_4437_, v_entries_4438_);
lean_dec(v_entries_4438_);
lean_dec_ref(v_ws_4437_);
return v_res_4440_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(lean_object* v_pkg_4441_, lean_object* v_as_4442_, size_t v_i_4443_, size_t v_stop_4444_, lean_object* v_b_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_){
_start:
{
lean_object* v_a_4450_; uint8_t v___x_4454_; 
v___x_4454_ = lean_usize_dec_eq(v_i_4443_, v_stop_4444_);
if (v___x_4454_ == 0)
{
lean_object* v___x_4455_; lean_object* v___x_4456_; lean_object* v___x_6568__overap_4457_; lean_object* v___x_4458_; 
v___x_4455_ = lean_unsigned_to_nat(0u);
v___x_4456_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v___x_6568__overap_4457_ = lean_array_uget_borrowed(v_as_4442_, v_i_4443_);
lean_inc(v___x_6568__overap_4457_);
lean_inc(v___y_4446_);
lean_inc_ref(v_pkg_4441_);
v___x_4458_ = lean_apply_4(v___x_6568__overap_4457_, v_pkg_4441_, v___y_4446_, v___x_4456_, lean_box(0));
if (lean_obj_tag(v___x_4458_) == 0)
{
lean_object* v_a_4459_; lean_object* v_a_4460_; lean_object* v___x_4461_; uint8_t v___x_4462_; 
v_a_4459_ = lean_ctor_get(v___x_4458_, 0);
lean_inc(v_a_4459_);
v_a_4460_ = lean_ctor_get(v___x_4458_, 1);
lean_inc(v_a_4460_);
lean_dec_ref_known(v___x_4458_, 2);
v___x_4461_ = lean_array_get_size(v_a_4460_);
v___x_4462_ = lean_nat_dec_lt(v___x_4455_, v___x_4461_);
if (v___x_4462_ == 0)
{
lean_dec(v_a_4460_);
v_a_4450_ = v_a_4459_;
goto v___jp_4449_;
}
else
{
lean_object* v___x_4463_; size_t v___x_4464_; size_t v___x_4465_; lean_object* v___x_4466_; 
v___x_4463_ = lean_box(0);
v___x_4464_ = ((size_t)0ULL);
v___x_4465_ = lean_usize_of_nat(v___x_4461_);
v___x_4466_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4460_, v___x_4464_, v___x_4465_, v___x_4463_, v___y_4447_);
lean_dec(v_a_4460_);
if (lean_obj_tag(v___x_4466_) == 0)
{
lean_dec_ref_known(v___x_4466_, 1);
v_a_4450_ = v_a_4459_;
goto v___jp_4449_;
}
else
{
lean_dec(v_a_4459_);
lean_dec_ref(v_pkg_4441_);
return v___x_4466_;
}
}
}
else
{
lean_object* v_a_4467_; lean_object* v___x_4468_; uint8_t v___x_4469_; 
lean_dec_ref(v_pkg_4441_);
v_a_4467_ = lean_ctor_get(v___x_4458_, 1);
lean_inc(v_a_4467_);
lean_dec_ref_known(v___x_4458_, 2);
v___x_4468_ = lean_array_get_size(v_a_4467_);
v___x_4469_ = lean_nat_dec_lt(v___x_4455_, v___x_4468_);
if (v___x_4469_ == 0)
{
lean_object* v___x_4470_; lean_object* v___x_4471_; 
lean_dec(v_a_4467_);
v___x_4470_ = lean_box(0);
v___x_4471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4471_, 0, v___x_4470_);
return v___x_4471_;
}
else
{
lean_object* v___x_4472_; size_t v___x_4473_; size_t v___x_4474_; lean_object* v___x_4475_; 
v___x_4472_ = lean_box(0);
v___x_4473_ = ((size_t)0ULL);
v___x_4474_ = lean_usize_of_nat(v___x_4468_);
v___x_4475_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4467_, v___x_4473_, v___x_4474_, v___x_4472_, v___y_4447_);
lean_dec(v_a_4467_);
if (lean_obj_tag(v___x_4475_) == 0)
{
lean_object* v___x_4477_; uint8_t v_isShared_4478_; uint8_t v_isSharedCheck_4482_; 
v_isSharedCheck_4482_ = !lean_is_exclusive(v___x_4475_);
if (v_isSharedCheck_4482_ == 0)
{
lean_object* v_unused_4483_; 
v_unused_4483_ = lean_ctor_get(v___x_4475_, 0);
lean_dec(v_unused_4483_);
v___x_4477_ = v___x_4475_;
v_isShared_4478_ = v_isSharedCheck_4482_;
goto v_resetjp_4476_;
}
else
{
lean_dec(v___x_4475_);
v___x_4477_ = lean_box(0);
v_isShared_4478_ = v_isSharedCheck_4482_;
goto v_resetjp_4476_;
}
v_resetjp_4476_:
{
lean_object* v___x_4480_; 
if (v_isShared_4478_ == 0)
{
lean_ctor_set_tag(v___x_4477_, 1);
lean_ctor_set(v___x_4477_, 0, v___x_4472_);
v___x_4480_ = v___x_4477_;
goto v_reusejp_4479_;
}
else
{
lean_object* v_reuseFailAlloc_4481_; 
v_reuseFailAlloc_4481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4481_, 0, v___x_4472_);
v___x_4480_ = v_reuseFailAlloc_4481_;
goto v_reusejp_4479_;
}
v_reusejp_4479_:
{
return v___x_4480_;
}
}
}
else
{
return v___x_4475_;
}
}
}
}
else
{
lean_object* v___x_4484_; 
lean_dec_ref(v_pkg_4441_);
v___x_4484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4484_, 0, v_b_4445_);
return v___x_4484_;
}
v___jp_4449_:
{
size_t v___x_4451_; size_t v___x_4452_; 
v___x_4451_ = ((size_t)1ULL);
v___x_4452_ = lean_usize_add(v_i_4443_, v___x_4451_);
v_i_4443_ = v___x_4452_;
v_b_4445_ = v_a_4450_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0___boxed(lean_object* v_pkg_4485_, lean_object* v_as_4486_, lean_object* v_i_4487_, lean_object* v_stop_4488_, lean_object* v_b_4489_, lean_object* v___y_4490_, lean_object* v___y_4491_, lean_object* v___y_4492_){
_start:
{
size_t v_i_boxed_4493_; size_t v_stop_boxed_4494_; lean_object* v_res_4495_; 
v_i_boxed_4493_ = lean_unbox_usize(v_i_4487_);
lean_dec(v_i_4487_);
v_stop_boxed_4494_ = lean_unbox_usize(v_stop_4488_);
lean_dec(v_stop_4488_);
v_res_4495_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(v_pkg_4485_, v_as_4486_, v_i_boxed_4493_, v_stop_boxed_4494_, v_b_4489_, v___y_4490_, v___y_4491_);
lean_dec_ref(v___y_4491_);
lean_dec(v___y_4490_);
lean_dec_ref(v_as_4486_);
return v_res_4495_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(lean_object* v_pkg_4497_, lean_object* v_a_4498_, lean_object* v_a_4499_){
_start:
{
lean_object* v_baseName_4501_; lean_object* v_postUpdateHooks_4502_; lean_object* v___x_4503_; lean_object* v___x_4504_; uint8_t v___x_4505_; 
v_baseName_4501_ = lean_ctor_get(v_pkg_4497_, 1);
v_postUpdateHooks_4502_ = lean_ctor_get(v_pkg_4497_, 21);
lean_inc_ref(v_postUpdateHooks_4502_);
v___x_4503_ = lean_array_get_size(v_postUpdateHooks_4502_);
v___x_4504_ = lean_unsigned_to_nat(0u);
v___x_4505_ = lean_nat_dec_eq(v___x_4503_, v___x_4504_);
if (v___x_4505_ == 0)
{
lean_object* v___x_4506_; lean_object* v___x_4507_; lean_object* v___x_4508_; uint8_t v___x_4509_; lean_object* v___x_4510_; lean_object* v___x_4511_; lean_object* v___x_4512_; uint8_t v___x_4513_; 
lean_inc(v_baseName_4501_);
v___x_4506_ = l_Lean_Name_toString(v_baseName_4501_, v___x_4505_);
v___x_4507_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___closed__0));
v___x_4508_ = lean_string_append(v___x_4506_, v___x_4507_);
v___x_4509_ = 1;
v___x_4510_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4510_, 0, v___x_4508_);
lean_ctor_set_uint8(v___x_4510_, sizeof(void*)*1, v___x_4509_);
lean_inc_ref(v_a_4499_);
v___x_4511_ = lean_apply_2(v_a_4499_, v___x_4510_, lean_box(0));
v___x_4512_ = lean_box(0);
v___x_4513_ = lean_nat_dec_lt(v___x_4504_, v___x_4503_);
if (v___x_4513_ == 0)
{
lean_object* v___x_4514_; 
lean_dec_ref(v_postUpdateHooks_4502_);
lean_dec_ref(v_pkg_4497_);
v___x_4514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4514_, 0, v___x_4512_);
return v___x_4514_;
}
else
{
size_t v___x_4515_; size_t v___x_4516_; lean_object* v___x_4517_; 
v___x_4515_ = ((size_t)0ULL);
v___x_4516_ = lean_usize_of_nat(v___x_4503_);
v___x_4517_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks_spec__0(v_pkg_4497_, v_postUpdateHooks_4502_, v___x_4515_, v___x_4516_, v___x_4512_, v_a_4498_, v_a_4499_);
lean_dec_ref(v_postUpdateHooks_4502_);
return v___x_4517_;
}
}
else
{
lean_object* v___x_4518_; lean_object* v___x_4519_; 
lean_dec_ref(v_postUpdateHooks_4502_);
lean_dec_ref(v_pkg_4497_);
v___x_4518_ = lean_box(0);
v___x_4519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4519_, 0, v___x_4518_);
return v___x_4519_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks___boxed(lean_object* v_pkg_4520_, lean_object* v_a_4521_, lean_object* v_a_4522_, lean_object* v_a_4523_){
_start:
{
lean_object* v_res_4524_; 
v_res_4524_ = l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(v_pkg_4520_, v_a_4521_, v_a_4522_);
lean_dec_ref(v_a_4522_);
lean_dec(v_a_4521_);
return v_res_4524_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(lean_object* v_a_4525_, lean_object* v_ws_4526_, lean_object* v_toUpdate_4527_, lean_object* v_leanOpts_4528_, uint8_t v_updateToolchain_4529_){
_start:
{
lean_object* v___x_4531_; lean_object* v___x_4532_; 
v___x_4531_ = lean_box(1);
v___x_4532_ = l___private_Lake_Load_Resolve_0__Lake_reuseManifest___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__3(v_a_4525_, v_ws_4526_, v_toUpdate_4527_, v___x_4531_);
if (lean_obj_tag(v___x_4532_) == 0)
{
lean_object* v_a_4533_; lean_object* v_snd_4534_; lean_object* v_packages_4535_; lean_object* v___x_4536_; lean_object* v___x_4537_; lean_object* v_baseName_4538_; lean_object* v_depConfigs_4539_; lean_object* v___f_4540_; lean_object* v___x_4541_; lean_object* v___x_4542_; lean_object* v___x_4543_; lean_object* v___x_4544_; 
v_a_4533_ = lean_ctor_get(v___x_4532_, 0);
lean_inc(v_a_4533_);
lean_dec_ref_known(v___x_4532_, 1);
v_snd_4534_ = lean_ctor_get(v_a_4533_, 1);
lean_inc(v_snd_4534_);
lean_dec(v_a_4533_);
v_packages_4535_ = lean_ctor_get(v_ws_4526_, 4);
v___x_4536_ = lean_unsigned_to_nat(0u);
v___x_4537_ = lean_array_fget_borrowed(v_packages_4535_, v___x_4536_);
v_baseName_4538_ = lean_ctor_get(v___x_4537_, 1);
v_depConfigs_4539_ = lean_ctor_get(v___x_4537_, 12);
lean_inc(v___x_4537_);
lean_inc_ref(v_ws_4526_);
lean_inc(v_baseName_4538_);
v___f_4540_ = lean_alloc_closure((void*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___lam__0___boxed), 7, 3);
lean_closure_set(v___f_4540_, 0, v_baseName_4538_);
lean_closure_set(v___f_4540_, 1, v_ws_4526_);
lean_closure_set(v___f_4540_, 2, v___x_4537_);
v___x_4541_ = lean_array_get_size(v_depConfigs_4539_);
lean_inc_ref(v_depConfigs_4539_);
v___x_4542_ = l_Array_reverse___redArg(v_depConfigs_4539_);
v___x_4543_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___closed__0));
v___x_4544_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__5___redArg(v___x_4541_, v___f_4540_, v___x_4542_, v___x_4536_, v___x_4543_, v_snd_4534_, v_a_4525_);
if (lean_obj_tag(v___x_4544_) == 0)
{
lean_object* v_a_4545_; lean_object* v_fst_4546_; lean_object* v_snd_4547_; lean_object* v___x_4549_; uint8_t v_isShared_4550_; uint8_t v_isSharedCheck_4622_; 
v_a_4545_ = lean_ctor_get(v___x_4544_, 0);
lean_inc(v_a_4545_);
lean_dec_ref_known(v___x_4544_, 1);
v_fst_4546_ = lean_ctor_get(v_a_4545_, 0);
v_snd_4547_ = lean_ctor_get(v_a_4545_, 1);
v_isSharedCheck_4622_ = !lean_is_exclusive(v_a_4545_);
if (v_isSharedCheck_4622_ == 0)
{
v___x_4549_ = v_a_4545_;
v_isShared_4550_ = v_isSharedCheck_4622_;
goto v_resetjp_4548_;
}
else
{
lean_inc(v_snd_4547_);
lean_inc(v_fst_4546_);
lean_dec(v_a_4545_);
v___x_4549_ = lean_box(0);
v_isShared_4550_ = v_isSharedCheck_4622_;
goto v_resetjp_4548_;
}
v_resetjp_4548_:
{
lean_object* v___y_4552_; 
if (v_updateToolchain_4529_ == 0)
{
v___y_4552_ = v_a_4525_;
goto v___jp_4551_;
}
else
{
lean_object* v___x_4613_; 
lean_inc_ref(v_ws_4526_);
v___x_4613_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateToolchain___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__9(v_a_4525_, v_ws_4526_, v_fst_4546_);
if (lean_obj_tag(v___x_4613_) == 0)
{
lean_dec_ref_known(v___x_4613_, 1);
v___y_4552_ = v_a_4525_;
goto v___jp_4551_;
}
else
{
lean_object* v_a_4614_; lean_object* v___x_4616_; uint8_t v_isShared_4617_; uint8_t v_isSharedCheck_4621_; 
lean_del_object(v___x_4549_);
lean_dec(v_snd_4547_);
lean_dec(v_fst_4546_);
lean_dec_ref(v___x_4542_);
lean_dec_ref(v_leanOpts_4528_);
lean_dec_ref(v_ws_4526_);
v_a_4614_ = lean_ctor_get(v___x_4613_, 0);
v_isSharedCheck_4621_ = !lean_is_exclusive(v___x_4613_);
if (v_isSharedCheck_4621_ == 0)
{
v___x_4616_ = v___x_4613_;
v_isShared_4617_ = v_isSharedCheck_4621_;
goto v_resetjp_4615_;
}
else
{
lean_inc(v_a_4614_);
lean_dec(v___x_4613_);
v___x_4616_ = lean_box(0);
v_isShared_4617_ = v_isSharedCheck_4621_;
goto v_resetjp_4615_;
}
v_resetjp_4615_:
{
lean_object* v___x_4619_; 
if (v_isShared_4617_ == 0)
{
v___x_4619_ = v___x_4616_;
goto v_reusejp_4618_;
}
else
{
lean_object* v_reuseFailAlloc_4620_; 
v_reuseFailAlloc_4620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4620_, 0, v_a_4614_);
v___x_4619_ = v_reuseFailAlloc_4620_;
goto v_reusejp_4618_;
}
v_reusejp_4618_:
{
return v___x_4619_;
}
}
}
}
v___jp_4551_:
{
lean_object* v___x_4553_; lean_object* v___x_4554_; 
v___x_4553_ = lean_array_get_size(v_packages_4535_);
lean_inc_ref(v_leanOpts_4528_);
v___x_4554_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__8___redArg(v___x_4541_, v_fst_4546_, v___x_4542_, v_leanOpts_4528_, v___x_4536_, v_ws_4526_, v_snd_4547_, v___y_4552_);
lean_dec_ref(v___x_4542_);
lean_dec(v_fst_4546_);
if (lean_obj_tag(v___x_4554_) == 0)
{
lean_object* v_a_4555_; lean_object* v___x_4557_; uint8_t v_isShared_4558_; uint8_t v_isSharedCheck_4604_; 
v_a_4555_ = lean_ctor_get(v___x_4554_, 0);
v_isSharedCheck_4604_ = !lean_is_exclusive(v___x_4554_);
if (v_isSharedCheck_4604_ == 0)
{
v___x_4557_ = v___x_4554_;
v_isShared_4558_ = v_isSharedCheck_4604_;
goto v_resetjp_4556_;
}
else
{
lean_inc(v_a_4555_);
lean_dec(v___x_4554_);
v___x_4557_ = lean_box(0);
v_isShared_4558_ = v_isSharedCheck_4604_;
goto v_resetjp_4556_;
}
v_resetjp_4556_:
{
lean_object* v_fst_4559_; lean_object* v_snd_4560_; lean_object* v___x_4562_; uint8_t v_isShared_4563_; uint8_t v_isSharedCheck_4603_; 
v_fst_4559_ = lean_ctor_get(v_a_4555_, 0);
v_snd_4560_ = lean_ctor_get(v_a_4555_, 1);
v_isSharedCheck_4603_ = !lean_is_exclusive(v_a_4555_);
if (v_isSharedCheck_4603_ == 0)
{
v___x_4562_ = v_a_4555_;
v_isShared_4563_ = v_isSharedCheck_4603_;
goto v_resetjp_4561_;
}
else
{
lean_inc(v_snd_4560_);
lean_inc(v_fst_4559_);
lean_dec(v_a_4555_);
v___x_4562_ = lean_box(0);
v_isShared_4563_ = v_isSharedCheck_4603_;
goto v_resetjp_4561_;
}
v_resetjp_4561_:
{
lean_object* v_packages_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; lean_object* v___x_4569_; 
v_packages_4564_ = lean_ctor_get(v_fst_4559_, 4);
v___x_4565_ = lean_array_get_size(v_packages_4564_);
v___x_4566_ = lean_array_fget(v_packages_4564_, v___x_4536_);
v___x_4567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4567_, 0, v___x_4553_);
if (v_isShared_4550_ == 0)
{
lean_ctor_set(v___x_4549_, 1, v___x_4565_);
lean_ctor_set(v___x_4549_, 0, v___x_4567_);
v___x_4569_ = v___x_4549_;
goto v_reusejp_4568_;
}
else
{
lean_object* v_reuseFailAlloc_4602_; 
v_reuseFailAlloc_4602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4602_, 0, v___x_4567_);
lean_ctor_set(v_reuseFailAlloc_4602_, 1, v___x_4565_);
v___x_4569_ = v_reuseFailAlloc_4602_;
goto v_reusejp_4568_;
}
v_reusejp_4568_:
{
lean_object* v___x_4570_; lean_object* v___x_4571_; uint8_t v___x_4572_; 
v___x_4570_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__6___redArg(v___x_4569_, v___x_4543_);
v___x_4571_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_fst_4559_, v___x_4566_, v___x_4570_);
v___x_4572_ = lean_nat_dec_eq(v___x_4553_, v___x_4565_);
if (v___x_4572_ == 0)
{
uint8_t v___x_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; 
lean_del_object(v___x_4562_);
lean_del_object(v___x_4557_);
v___x_4573_ = 1;
v___x_4574_ = lean_unsigned_to_nat(1u);
v___x_4575_ = lean_nat_add(v___x_4553_, v___x_4574_);
v___x_4576_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7___redArg(v_leanOpts_4528_, v___x_4573_, v___x_4571_, v___x_4553_, v___x_4575_, v_snd_4560_, v___y_4552_);
if (lean_obj_tag(v___x_4576_) == 0)
{
lean_object* v_a_4577_; lean_object* v___x_4579_; uint8_t v_isShared_4580_; uint8_t v_isSharedCheck_4594_; 
v_a_4577_ = lean_ctor_get(v___x_4576_, 0);
v_isSharedCheck_4594_ = !lean_is_exclusive(v___x_4576_);
if (v_isSharedCheck_4594_ == 0)
{
v___x_4579_ = v___x_4576_;
v_isShared_4580_ = v_isSharedCheck_4594_;
goto v_resetjp_4578_;
}
else
{
lean_inc(v_a_4577_);
lean_dec(v___x_4576_);
v___x_4579_ = lean_box(0);
v_isShared_4580_ = v_isSharedCheck_4594_;
goto v_resetjp_4578_;
}
v_resetjp_4578_:
{
lean_object* v_fst_4581_; lean_object* v_snd_4582_; lean_object* v___x_4584_; uint8_t v_isShared_4585_; uint8_t v_isSharedCheck_4593_; 
v_fst_4581_ = lean_ctor_get(v_a_4577_, 0);
v_snd_4582_ = lean_ctor_get(v_a_4577_, 1);
v_isSharedCheck_4593_ = !lean_is_exclusive(v_a_4577_);
if (v_isSharedCheck_4593_ == 0)
{
v___x_4584_ = v_a_4577_;
v_isShared_4585_ = v_isSharedCheck_4593_;
goto v_resetjp_4583_;
}
else
{
lean_inc(v_snd_4582_);
lean_inc(v_fst_4581_);
lean_dec(v_a_4577_);
v___x_4584_ = lean_box(0);
v_isShared_4585_ = v_isSharedCheck_4593_;
goto v_resetjp_4583_;
}
v_resetjp_4583_:
{
lean_object* v___x_4586_; lean_object* v___x_4588_; 
v___x_4586_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v_fst_4581_);
if (v_isShared_4585_ == 0)
{
lean_ctor_set(v___x_4584_, 0, v___x_4586_);
v___x_4588_ = v___x_4584_;
goto v_reusejp_4587_;
}
else
{
lean_object* v_reuseFailAlloc_4592_; 
v_reuseFailAlloc_4592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4592_, 0, v___x_4586_);
lean_ctor_set(v_reuseFailAlloc_4592_, 1, v_snd_4582_);
v___x_4588_ = v_reuseFailAlloc_4592_;
goto v_reusejp_4587_;
}
v_reusejp_4587_:
{
lean_object* v___x_4590_; 
if (v_isShared_4580_ == 0)
{
lean_ctor_set(v___x_4579_, 0, v___x_4588_);
v___x_4590_ = v___x_4579_;
goto v_reusejp_4589_;
}
else
{
lean_object* v_reuseFailAlloc_4591_; 
v_reuseFailAlloc_4591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4591_, 0, v___x_4588_);
v___x_4590_ = v_reuseFailAlloc_4591_;
goto v_reusejp_4589_;
}
v_reusejp_4589_:
{
return v___x_4590_;
}
}
}
}
}
else
{
return v___x_4576_;
}
}
else
{
lean_object* v___x_4595_; lean_object* v___x_4597_; 
lean_dec_ref(v_leanOpts_4528_);
v___x_4595_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v___x_4571_);
if (v_isShared_4563_ == 0)
{
lean_ctor_set(v___x_4562_, 0, v___x_4595_);
v___x_4597_ = v___x_4562_;
goto v_reusejp_4596_;
}
else
{
lean_object* v_reuseFailAlloc_4601_; 
v_reuseFailAlloc_4601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4601_, 0, v___x_4595_);
lean_ctor_set(v_reuseFailAlloc_4601_, 1, v_snd_4560_);
v___x_4597_ = v_reuseFailAlloc_4601_;
goto v_reusejp_4596_;
}
v_reusejp_4596_:
{
lean_object* v___x_4599_; 
if (v_isShared_4558_ == 0)
{
lean_ctor_set(v___x_4557_, 0, v___x_4597_);
v___x_4599_ = v___x_4557_;
goto v_reusejp_4598_;
}
else
{
lean_object* v_reuseFailAlloc_4600_; 
v_reuseFailAlloc_4600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4600_, 0, v___x_4597_);
v___x_4599_ = v_reuseFailAlloc_4600_;
goto v_reusejp_4598_;
}
v_reusejp_4598_:
{
return v___x_4599_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4605_; lean_object* v___x_4607_; uint8_t v_isShared_4608_; uint8_t v_isSharedCheck_4612_; 
lean_del_object(v___x_4549_);
lean_dec_ref(v_leanOpts_4528_);
v_a_4605_ = lean_ctor_get(v___x_4554_, 0);
v_isSharedCheck_4612_ = !lean_is_exclusive(v___x_4554_);
if (v_isSharedCheck_4612_ == 0)
{
v___x_4607_ = v___x_4554_;
v_isShared_4608_ = v_isSharedCheck_4612_;
goto v_resetjp_4606_;
}
else
{
lean_inc(v_a_4605_);
lean_dec(v___x_4554_);
v___x_4607_ = lean_box(0);
v_isShared_4608_ = v_isSharedCheck_4612_;
goto v_resetjp_4606_;
}
v_resetjp_4606_:
{
lean_object* v___x_4610_; 
if (v_isShared_4608_ == 0)
{
v___x_4610_ = v___x_4607_;
goto v_reusejp_4609_;
}
else
{
lean_object* v_reuseFailAlloc_4611_; 
v_reuseFailAlloc_4611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4611_, 0, v_a_4605_);
v___x_4610_ = v_reuseFailAlloc_4611_;
goto v_reusejp_4609_;
}
v_reusejp_4609_:
{
return v___x_4610_;
}
}
}
}
}
}
else
{
lean_object* v_a_4623_; lean_object* v___x_4625_; uint8_t v_isShared_4626_; uint8_t v_isSharedCheck_4630_; 
lean_dec_ref(v___x_4542_);
lean_dec_ref(v_leanOpts_4528_);
lean_dec_ref(v_ws_4526_);
v_a_4623_ = lean_ctor_get(v___x_4544_, 0);
v_isSharedCheck_4630_ = !lean_is_exclusive(v___x_4544_);
if (v_isSharedCheck_4630_ == 0)
{
v___x_4625_ = v___x_4544_;
v_isShared_4626_ = v_isSharedCheck_4630_;
goto v_resetjp_4624_;
}
else
{
lean_inc(v_a_4623_);
lean_dec(v___x_4544_);
v___x_4625_ = lean_box(0);
v_isShared_4626_ = v_isSharedCheck_4630_;
goto v_resetjp_4624_;
}
v_resetjp_4624_:
{
lean_object* v___x_4628_; 
if (v_isShared_4626_ == 0)
{
v___x_4628_ = v___x_4625_;
goto v_reusejp_4627_;
}
else
{
lean_object* v_reuseFailAlloc_4629_; 
v_reuseFailAlloc_4629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4629_, 0, v_a_4623_);
v___x_4628_ = v_reuseFailAlloc_4629_;
goto v_reusejp_4627_;
}
v_reusejp_4627_:
{
return v___x_4628_;
}
}
}
}
else
{
lean_object* v_a_4631_; lean_object* v___x_4633_; uint8_t v_isShared_4634_; uint8_t v_isSharedCheck_4638_; 
lean_dec_ref(v_leanOpts_4528_);
lean_dec_ref(v_ws_4526_);
v_a_4631_ = lean_ctor_get(v___x_4532_, 0);
v_isSharedCheck_4638_ = !lean_is_exclusive(v___x_4532_);
if (v_isSharedCheck_4638_ == 0)
{
v___x_4633_ = v___x_4532_;
v_isShared_4634_ = v_isSharedCheck_4638_;
goto v_resetjp_4632_;
}
else
{
lean_inc(v_a_4631_);
lean_dec(v___x_4532_);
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
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0___boxed(lean_object* v_a_4639_, lean_object* v_ws_4640_, lean_object* v_toUpdate_4641_, lean_object* v_leanOpts_4642_, lean_object* v_updateToolchain_4643_, lean_object* v_a_4644_){
_start:
{
uint8_t v_updateToolchain_boxed_4645_; lean_object* v_res_4646_; 
v_updateToolchain_boxed_4645_ = lean_unbox(v_updateToolchain_4643_);
v_res_4646_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(v_a_4639_, v_ws_4640_, v_toUpdate_4641_, v_leanOpts_4642_, v_updateToolchain_boxed_4645_);
lean_dec_ref(v_a_4639_);
return v_res_4646_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(lean_object* v_as_4647_, size_t v_i_4648_, size_t v_stop_4649_, lean_object* v_b_4650_, lean_object* v___y_4651_, lean_object* v___y_4652_){
_start:
{
uint8_t v___x_4654_; 
v___x_4654_ = lean_usize_dec_eq(v_i_4648_, v_stop_4649_);
if (v___x_4654_ == 0)
{
lean_object* v___x_4655_; lean_object* v___x_4656_; 
v___x_4655_ = lean_array_uget_borrowed(v_as_4647_, v_i_4648_);
lean_inc(v___x_4655_);
v___x_4656_ = l___private_Lake_Load_Resolve_0__Lake_Package_runPostUpdateHooks(v___x_4655_, v___y_4651_, v___y_4652_);
if (lean_obj_tag(v___x_4656_) == 0)
{
lean_object* v_a_4657_; size_t v___x_4658_; size_t v___x_4659_; 
v_a_4657_ = lean_ctor_get(v___x_4656_, 0);
lean_inc(v_a_4657_);
lean_dec_ref_known(v___x_4656_, 1);
v___x_4658_ = ((size_t)1ULL);
v___x_4659_ = lean_usize_add(v_i_4648_, v___x_4658_);
v_i_4648_ = v___x_4659_;
v_b_4650_ = v_a_4657_;
goto _start;
}
else
{
return v___x_4656_;
}
}
else
{
lean_object* v___x_4661_; 
v___x_4661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4661_, 0, v_b_4650_);
return v___x_4661_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1___boxed(lean_object* v_as_4662_, lean_object* v_i_4663_, lean_object* v_stop_4664_, lean_object* v_b_4665_, lean_object* v___y_4666_, lean_object* v___y_4667_, lean_object* v___y_4668_){
_start:
{
size_t v_i_boxed_4669_; size_t v_stop_boxed_4670_; lean_object* v_res_4671_; 
v_i_boxed_4669_ = lean_unbox_usize(v_i_4663_);
lean_dec(v_i_4663_);
v_stop_boxed_4670_ = lean_unbox_usize(v_stop_4664_);
lean_dec(v_stop_4664_);
v_res_4671_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(v_as_4662_, v_i_boxed_4669_, v_stop_boxed_4670_, v_b_4665_, v___y_4666_, v___y_4667_);
lean_dec_ref(v___y_4667_);
lean_dec(v___y_4666_);
lean_dec_ref(v_as_4662_);
return v_res_4671_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_updateAndMaterialize(lean_object* v_ws_4672_, lean_object* v_toUpdate_4673_, lean_object* v_leanOpts_4674_, uint8_t v_updateToolchain_4675_, lean_object* v_a_4676_){
_start:
{
lean_object* v___x_4678_; 
v___x_4678_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore___at___00Lake_Workspace_updateAndMaterialize_spec__0(v_a_4676_, v_ws_4672_, v_toUpdate_4673_, v_leanOpts_4674_, v_updateToolchain_4675_);
if (lean_obj_tag(v___x_4678_) == 0)
{
lean_object* v_a_4679_; lean_object* v_fst_4680_; lean_object* v_snd_4681_; lean_object* v___x_4682_; 
v_a_4679_ = lean_ctor_get(v___x_4678_, 0);
lean_inc(v_a_4679_);
lean_dec_ref_known(v___x_4678_, 1);
v_fst_4680_ = lean_ctor_get(v_a_4679_, 0);
lean_inc(v_fst_4680_);
v_snd_4681_ = lean_ctor_get(v_a_4679_, 1);
lean_inc(v_snd_4681_);
lean_dec(v_a_4679_);
v___x_4682_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_writeManifest(v_fst_4680_, v_snd_4681_);
lean_dec(v_snd_4681_);
if (lean_obj_tag(v___x_4682_) == 0)
{
lean_object* v___x_4684_; uint8_t v_isShared_4685_; uint8_t v_isSharedCheck_4713_; 
v_isSharedCheck_4713_ = !lean_is_exclusive(v___x_4682_);
if (v_isSharedCheck_4713_ == 0)
{
lean_object* v_unused_4714_; 
v_unused_4714_ = lean_ctor_get(v___x_4682_, 0);
lean_dec(v_unused_4714_);
v___x_4684_ = v___x_4682_;
v_isShared_4685_ = v_isSharedCheck_4713_;
goto v_resetjp_4683_;
}
else
{
lean_dec(v___x_4682_);
v___x_4684_ = lean_box(0);
v_isShared_4685_ = v_isSharedCheck_4713_;
goto v_resetjp_4683_;
}
v_resetjp_4683_:
{
lean_object* v_packages_4686_; lean_object* v___x_4687_; lean_object* v___x_4688_; uint8_t v___x_4689_; 
v_packages_4686_ = lean_ctor_get(v_fst_4680_, 4);
v___x_4687_ = lean_unsigned_to_nat(0u);
v___x_4688_ = lean_array_get_size(v_packages_4686_);
v___x_4689_ = lean_nat_dec_lt(v___x_4687_, v___x_4688_);
if (v___x_4689_ == 0)
{
lean_object* v___x_4691_; 
if (v_isShared_4685_ == 0)
{
lean_ctor_set(v___x_4684_, 0, v_fst_4680_);
v___x_4691_ = v___x_4684_;
goto v_reusejp_4690_;
}
else
{
lean_object* v_reuseFailAlloc_4692_; 
v_reuseFailAlloc_4692_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4692_, 0, v_fst_4680_);
v___x_4691_ = v_reuseFailAlloc_4692_;
goto v_reusejp_4690_;
}
v_reusejp_4690_:
{
return v___x_4691_;
}
}
else
{
lean_object* v___x_4693_; size_t v___x_4694_; size_t v___x_4695_; lean_object* v___x_4696_; 
lean_del_object(v___x_4684_);
v___x_4693_ = lean_box(0);
v___x_4694_ = ((size_t)0ULL);
v___x_4695_ = lean_usize_of_nat(v___x_4688_);
v___x_4696_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_updateAndMaterialize_spec__1(v_packages_4686_, v___x_4694_, v___x_4695_, v___x_4693_, v_fst_4680_, v_a_4676_);
if (lean_obj_tag(v___x_4696_) == 0)
{
lean_object* v___x_4698_; uint8_t v_isShared_4699_; uint8_t v_isSharedCheck_4703_; 
v_isSharedCheck_4703_ = !lean_is_exclusive(v___x_4696_);
if (v_isSharedCheck_4703_ == 0)
{
lean_object* v_unused_4704_; 
v_unused_4704_ = lean_ctor_get(v___x_4696_, 0);
lean_dec(v_unused_4704_);
v___x_4698_ = v___x_4696_;
v_isShared_4699_ = v_isSharedCheck_4703_;
goto v_resetjp_4697_;
}
else
{
lean_dec(v___x_4696_);
v___x_4698_ = lean_box(0);
v_isShared_4699_ = v_isSharedCheck_4703_;
goto v_resetjp_4697_;
}
v_resetjp_4697_:
{
lean_object* v___x_4701_; 
if (v_isShared_4699_ == 0)
{
lean_ctor_set(v___x_4698_, 0, v_fst_4680_);
v___x_4701_ = v___x_4698_;
goto v_reusejp_4700_;
}
else
{
lean_object* v_reuseFailAlloc_4702_; 
v_reuseFailAlloc_4702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4702_, 0, v_fst_4680_);
v___x_4701_ = v_reuseFailAlloc_4702_;
goto v_reusejp_4700_;
}
v_reusejp_4700_:
{
return v___x_4701_;
}
}
}
else
{
lean_object* v_a_4705_; lean_object* v___x_4707_; uint8_t v_isShared_4708_; uint8_t v_isSharedCheck_4712_; 
lean_dec(v_fst_4680_);
v_a_4705_ = lean_ctor_get(v___x_4696_, 0);
v_isSharedCheck_4712_ = !lean_is_exclusive(v___x_4696_);
if (v_isSharedCheck_4712_ == 0)
{
v___x_4707_ = v___x_4696_;
v_isShared_4708_ = v_isSharedCheck_4712_;
goto v_resetjp_4706_;
}
else
{
lean_inc(v_a_4705_);
lean_dec(v___x_4696_);
v___x_4707_ = lean_box(0);
v_isShared_4708_ = v_isSharedCheck_4712_;
goto v_resetjp_4706_;
}
v_resetjp_4706_:
{
lean_object* v___x_4710_; 
if (v_isShared_4708_ == 0)
{
v___x_4710_ = v___x_4707_;
goto v_reusejp_4709_;
}
else
{
lean_object* v_reuseFailAlloc_4711_; 
v_reuseFailAlloc_4711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4711_, 0, v_a_4705_);
v___x_4710_ = v_reuseFailAlloc_4711_;
goto v_reusejp_4709_;
}
v_reusejp_4709_:
{
return v___x_4710_;
}
}
}
}
}
}
else
{
lean_object* v_a_4715_; lean_object* v___x_4717_; uint8_t v_isShared_4718_; uint8_t v_isSharedCheck_4727_; 
lean_dec(v_fst_4680_);
v_a_4715_ = lean_ctor_get(v___x_4682_, 0);
v_isSharedCheck_4727_ = !lean_is_exclusive(v___x_4682_);
if (v_isSharedCheck_4727_ == 0)
{
v___x_4717_ = v___x_4682_;
v_isShared_4718_ = v_isSharedCheck_4727_;
goto v_resetjp_4716_;
}
else
{
lean_inc(v_a_4715_);
lean_dec(v___x_4682_);
v___x_4717_ = lean_box(0);
v_isShared_4718_ = v_isSharedCheck_4727_;
goto v_resetjp_4716_;
}
v_resetjp_4716_:
{
lean_object* v___x_4719_; uint8_t v___x_4720_; lean_object* v___x_4721_; lean_object* v___x_4722_; lean_object* v___x_4723_; lean_object* v___x_4725_; 
v___x_4719_ = lean_io_error_to_string(v_a_4715_);
v___x_4720_ = 3;
v___x_4721_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4721_, 0, v___x_4719_);
lean_ctor_set_uint8(v___x_4721_, sizeof(void*)*1, v___x_4720_);
lean_inc_ref(v_a_4676_);
v___x_4722_ = lean_apply_2(v_a_4676_, v___x_4721_, lean_box(0));
v___x_4723_ = lean_box(0);
if (v_isShared_4718_ == 0)
{
lean_ctor_set(v___x_4717_, 0, v___x_4723_);
v___x_4725_ = v___x_4717_;
goto v_reusejp_4724_;
}
else
{
lean_object* v_reuseFailAlloc_4726_; 
v_reuseFailAlloc_4726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4726_, 0, v___x_4723_);
v___x_4725_ = v_reuseFailAlloc_4726_;
goto v_reusejp_4724_;
}
v_reusejp_4724_:
{
return v___x_4725_;
}
}
}
}
else
{
lean_object* v_a_4728_; lean_object* v___x_4730_; uint8_t v_isShared_4731_; uint8_t v_isSharedCheck_4735_; 
v_a_4728_ = lean_ctor_get(v___x_4678_, 0);
v_isSharedCheck_4735_ = !lean_is_exclusive(v___x_4678_);
if (v_isSharedCheck_4735_ == 0)
{
v___x_4730_ = v___x_4678_;
v_isShared_4731_ = v_isSharedCheck_4735_;
goto v_resetjp_4729_;
}
else
{
lean_inc(v_a_4728_);
lean_dec(v___x_4678_);
v___x_4730_ = lean_box(0);
v_isShared_4731_ = v_isSharedCheck_4735_;
goto v_resetjp_4729_;
}
v_resetjp_4729_:
{
lean_object* v___x_4733_; 
if (v_isShared_4731_ == 0)
{
v___x_4733_ = v___x_4730_;
goto v_reusejp_4732_;
}
else
{
lean_object* v_reuseFailAlloc_4734_; 
v_reuseFailAlloc_4734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4734_, 0, v_a_4728_);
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
}
LEAN_EXPORT lean_object* l_Lake_Workspace_updateAndMaterialize___boxed(lean_object* v_ws_4736_, lean_object* v_toUpdate_4737_, lean_object* v_leanOpts_4738_, lean_object* v_updateToolchain_4739_, lean_object* v_a_4740_, lean_object* v_a_4741_){
_start:
{
uint8_t v_updateToolchain_boxed_4742_; lean_object* v_res_4743_; 
v_updateToolchain_boxed_4742_ = lean_unbox(v_updateToolchain_4739_);
v_res_4743_ = l_Lake_Workspace_updateAndMaterialize(v_ws_4736_, v_toUpdate_4737_, v_leanOpts_4738_, v_updateToolchain_boxed_4742_, v_a_4740_);
lean_dec_ref(v_a_4740_);
return v_res_4743_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(lean_object* v_name_4748_, lean_object* v_what_4749_, lean_object* v___y_4750_){
_start:
{
lean_object* v___x_4752_; lean_object* v___x_4753_; lean_object* v___x_4754_; lean_object* v___x_4755_; uint8_t v___x_4756_; lean_object* v___x_4757_; lean_object* v___x_4758_; lean_object* v___x_4759_; lean_object* v___x_4760_; lean_object* v___x_4761_; lean_object* v___x_4762_; lean_object* v___x_4763_; uint8_t v___x_4764_; lean_object* v___x_4765_; lean_object* v___x_4766_; lean_object* v___x_4767_; 
v___x_4752_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__0));
v___x_4753_ = lean_string_append(v___x_4752_, v_what_4749_);
v___x_4754_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__1));
v___x_4755_ = lean_string_append(v___x_4753_, v___x_4754_);
v___x_4756_ = 1;
v___x_4757_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4748_, v___x_4756_);
v___x_4758_ = lean_string_append(v___x_4755_, v___x_4757_);
v___x_4759_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__2));
v___x_4760_ = lean_string_append(v___x_4758_, v___x_4759_);
v___x_4761_ = lean_string_append(v___x_4760_, v___x_4757_);
lean_dec_ref(v___x_4757_);
v___x_4762_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___closed__3));
v___x_4763_ = lean_string_append(v___x_4761_, v___x_4762_);
v___x_4764_ = 2;
v___x_4765_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4765_, 0, v___x_4763_);
lean_ctor_set_uint8(v___x_4765_, sizeof(void*)*1, v___x_4764_);
lean_inc_ref(v___y_4750_);
v___x_4766_ = lean_apply_2(v___y_4750_, v___x_4765_, lean_box(0));
v___x_4767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4767_, 0, v___x_4766_);
return v___x_4767_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0___boxed(lean_object* v_name_4768_, lean_object* v_what_4769_, lean_object* v___y_4770_, lean_object* v___y_4771_){
_start:
{
lean_object* v_res_4772_; 
v_res_4772_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4768_, v_what_4769_, v___y_4770_);
lean_dec_ref(v___y_4770_);
lean_dec_ref(v_what_4769_);
return v_res_4772_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(lean_object* v_pkgEntries_4776_, lean_object* v_as_4777_, size_t v_i_4778_, size_t v_stop_4779_, lean_object* v_b_4780_, lean_object* v___y_4781_){
_start:
{
lean_object* v_a_4784_; lean_object* v___y_4789_; uint8_t v___x_4791_; 
v___x_4791_ = lean_usize_dec_eq(v_i_4778_, v_stop_4779_);
if (v___x_4791_ == 0)
{
lean_object* v___x_4792_; lean_object* v_src_x3f_4793_; 
v___x_4792_ = lean_array_uget_borrowed(v_as_4777_, v_i_4778_);
v_src_x3f_4793_ = lean_ctor_get(v___x_4792_, 3);
if (lean_obj_tag(v_src_x3f_4793_) == 1)
{
lean_object* v_name_4794_; lean_object* v_val_4795_; lean_object* v___x_4796_; 
v_name_4794_ = lean_ctor_get(v___x_4792_, 0);
v_val_4795_ = lean_ctor_get(v_src_x3f_4793_, 0);
v___x_4796_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_pkgEntries_4776_, v_name_4794_);
if (lean_obj_tag(v___x_4796_) == 1)
{
lean_object* v_val_4797_; lean_object* v___y_4799_; 
v_val_4797_ = lean_ctor_get(v___x_4796_, 0);
lean_inc(v_val_4797_);
lean_dec_ref_known(v___x_4796_, 1);
if (lean_obj_tag(v_val_4795_) == 0)
{
lean_object* v_src_4802_; 
v_src_4802_ = lean_ctor_get(v_val_4797_, 4);
lean_inc_ref(v_src_4802_);
lean_dec(v_val_4797_);
if (lean_obj_tag(v_src_4802_) == 0)
{
lean_object* v___x_4803_; 
lean_dec_ref_known(v_src_4802_, 1);
v___x_4803_ = lean_box(0);
v_a_4784_ = v___x_4803_;
goto v___jp_4783_;
}
else
{
lean_dec_ref(v_src_4802_);
v___y_4799_ = v___y_4781_;
goto v___jp_4798_;
}
}
else
{
lean_object* v_src_4804_; 
v_src_4804_ = lean_ctor_get(v_val_4797_, 4);
lean_inc_ref(v_src_4804_);
lean_dec(v_val_4797_);
if (lean_obj_tag(v_src_4804_) == 1)
{
lean_object* v_url_4805_; lean_object* v_rev_4806_; lean_object* v_url_4807_; lean_object* v_inputRev_x3f_4808_; lean_object* v___y_4810_; uint8_t v___x_4816_; 
v_url_4805_ = lean_ctor_get(v_val_4795_, 0);
v_rev_4806_ = lean_ctor_get(v_val_4795_, 1);
v_url_4807_ = lean_ctor_get(v_src_4804_, 0);
lean_inc_ref(v_url_4807_);
v_inputRev_x3f_4808_ = lean_ctor_get(v_src_4804_, 2);
lean_inc(v_inputRev_x3f_4808_);
lean_dec_ref_known(v_src_4804_, 4);
v___x_4816_ = lean_string_dec_eq(v_url_4805_, v_url_4807_);
lean_dec_ref(v_url_4807_);
if (v___x_4816_ == 0)
{
lean_object* v___x_4817_; lean_object* v___x_4818_; 
v___x_4817_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__2));
lean_inc(v_name_4794_);
v___x_4818_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4794_, v___x_4817_, v___y_4781_);
if (lean_obj_tag(v___x_4818_) == 0)
{
lean_dec_ref_known(v___x_4818_, 1);
v___y_4810_ = v___y_4781_;
goto v___jp_4809_;
}
else
{
lean_dec(v_inputRev_x3f_4808_);
return v___x_4818_;
}
}
else
{
v___y_4810_ = v___y_4781_;
goto v___jp_4809_;
}
v___jp_4809_:
{
lean_object* v___x_4811_; uint8_t v___x_4812_; 
v___x_4811_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
lean_inc(v_rev_4806_);
v___x_4812_ = l_Option_instDecidableEq___redArg(v___x_4811_, v_rev_4806_, v_inputRev_x3f_4808_);
if (v___x_4812_ == 0)
{
lean_object* v___x_4813_; lean_object* v___x_4814_; 
v___x_4813_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__1));
lean_inc(v_name_4794_);
v___x_4814_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4794_, v___x_4813_, v___y_4810_);
v___y_4789_ = v___x_4814_;
goto v___jp_4788_;
}
else
{
lean_object* v___x_4815_; 
v___x_4815_ = lean_box(0);
v_a_4784_ = v___x_4815_;
goto v___jp_4783_;
}
}
}
else
{
lean_dec_ref(v_src_4804_);
v___y_4799_ = v___y_4781_;
goto v___jp_4798_;
}
}
v___jp_4798_:
{
lean_object* v___x_4800_; lean_object* v___x_4801_; 
v___x_4800_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___closed__0));
lean_inc(v_name_4794_);
v___x_4801_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___lam__0(v_name_4794_, v___x_4800_, v___y_4799_);
v___y_4789_ = v___x_4801_;
goto v___jp_4788_;
}
}
else
{
lean_object* v___x_4819_; 
lean_dec(v___x_4796_);
v___x_4819_ = lean_box(0);
v_a_4784_ = v___x_4819_;
goto v___jp_4783_;
}
}
else
{
lean_object* v___x_4820_; 
v___x_4820_ = lean_box(0);
v_a_4784_ = v___x_4820_;
goto v___jp_4783_;
}
}
else
{
lean_object* v___x_4821_; 
v___x_4821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4821_, 0, v_b_4780_);
return v___x_4821_;
}
v___jp_4783_:
{
size_t v___x_4785_; size_t v___x_4786_; 
v___x_4785_ = ((size_t)1ULL);
v___x_4786_ = lean_usize_add(v_i_4778_, v___x_4785_);
v_i_4778_ = v___x_4786_;
v_b_4780_ = v_a_4784_;
goto _start;
}
v___jp_4788_:
{
if (lean_obj_tag(v___y_4789_) == 0)
{
lean_object* v_a_4790_; 
v_a_4790_ = lean_ctor_get(v___y_4789_, 0);
lean_inc(v_a_4790_);
lean_dec_ref_known(v___y_4789_, 1);
v_a_4784_ = v_a_4790_;
goto v___jp_4783_;
}
else
{
return v___y_4789_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0___boxed(lean_object* v_pkgEntries_4822_, lean_object* v_as_4823_, lean_object* v_i_4824_, lean_object* v_stop_4825_, lean_object* v_b_4826_, lean_object* v___y_4827_, lean_object* v___y_4828_){
_start:
{
size_t v_i_boxed_4829_; size_t v_stop_boxed_4830_; lean_object* v_res_4831_; 
v_i_boxed_4829_ = lean_unbox_usize(v_i_4824_);
lean_dec(v_i_4824_);
v_stop_boxed_4830_ = lean_unbox_usize(v_stop_4825_);
lean_dec(v_stop_4825_);
v_res_4831_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(v_pkgEntries_4822_, v_as_4823_, v_i_boxed_4829_, v_stop_boxed_4830_, v_b_4826_, v___y_4827_);
lean_dec_ref(v___y_4827_);
lean_dec_ref(v_as_4823_);
lean_dec(v_pkgEntries_4822_);
return v_res_4831_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_validateManifest(lean_object* v_pkgEntries_4832_, lean_object* v_deps_4833_, lean_object* v_a_4834_){
_start:
{
lean_object* v___x_4836_; lean_object* v___x_4837_; lean_object* v___x_4838_; uint8_t v___x_4839_; 
v___x_4836_ = lean_unsigned_to_nat(0u);
v___x_4837_ = lean_array_get_size(v_deps_4833_);
v___x_4838_ = lean_box(0);
v___x_4839_ = lean_nat_dec_lt(v___x_4836_, v___x_4837_);
if (v___x_4839_ == 0)
{
lean_object* v___x_4840_; 
v___x_4840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4840_, 0, v___x_4838_);
return v___x_4840_;
}
else
{
size_t v___x_4841_; size_t v___x_4842_; lean_object* v___x_4843_; 
v___x_4841_ = ((size_t)0ULL);
v___x_4842_ = lean_usize_of_nat(v___x_4837_);
v___x_4843_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_validateManifest_spec__0(v_pkgEntries_4832_, v_deps_4833_, v___x_4841_, v___x_4842_, v___x_4838_, v_a_4834_);
return v___x_4843_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_validateManifest___boxed(lean_object* v_pkgEntries_4844_, lean_object* v_deps_4845_, lean_object* v_a_4846_, lean_object* v_a_4847_){
_start:
{
lean_object* v_res_4848_; 
v_res_4848_ = l___private_Lake_Load_Resolve_0__Lake_validateManifest(v_pkgEntries_4844_, v_deps_4845_, v_a_4846_);
lean_dec_ref(v_a_4846_);
lean_dec_ref(v_deps_4845_);
lean_dec(v_pkgEntries_4844_);
return v_res_4848_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(lean_object* v_x_4849_, lean_object* v_x_4850_){
_start:
{
if (lean_obj_tag(v_x_4849_) == 0)
{
if (lean_obj_tag(v_x_4850_) == 0)
{
uint8_t v___x_4851_; 
v___x_4851_ = 1;
return v___x_4851_;
}
else
{
uint8_t v___x_4852_; 
v___x_4852_ = 0;
return v___x_4852_;
}
}
else
{
if (lean_obj_tag(v_x_4850_) == 0)
{
uint8_t v___x_4853_; 
v___x_4853_ = 0;
return v___x_4853_;
}
else
{
lean_object* v_val_4854_; lean_object* v_val_4855_; uint8_t v___x_4856_; 
v_val_4854_ = lean_ctor_get(v_x_4849_, 0);
v_val_4855_ = lean_ctor_get(v_x_4850_, 0);
v___x_4856_ = lean_string_dec_eq(v_val_4854_, v_val_4855_);
return v___x_4856_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2___boxed(lean_object* v_x_4857_, lean_object* v_x_4858_){
_start:
{
uint8_t v_res_4859_; lean_object* v_r_4860_; 
v_res_4859_ = l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(v_x_4857_, v_x_4858_);
lean_dec(v_x_4858_);
lean_dec(v_x_4857_);
v_r_4860_ = lean_box(v_res_4859_);
return v_r_4860_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(lean_object* v_pkg_4866_, lean_object* v___y_4867_, lean_object* v___y_4868_, lean_object* v_leanOpts_4869_, uint8_t v_reconfigure_4870_, lean_object* v_as_4871_, size_t v_i_4872_, size_t v_stop_4873_, lean_object* v_b_4874_, lean_object* v___y_4875_){
_start:
{
uint8_t v___x_4877_; 
v___x_4877_ = lean_usize_dec_eq(v_i_4872_, v_stop_4873_);
if (v___x_4877_ == 0)
{
lean_object* v_ws_4878_; lean_object* v_depIdxs_4879_; lean_object* v___x_4881_; uint8_t v_isShared_4882_; uint8_t v_isSharedCheck_5009_; 
v_ws_4878_ = lean_ctor_get(v_b_4874_, 0);
v_depIdxs_4879_ = lean_ctor_get(v_b_4874_, 1);
v_isSharedCheck_5009_ = !lean_is_exclusive(v_b_4874_);
if (v_isSharedCheck_5009_ == 0)
{
v___x_4881_ = v_b_4874_;
v_isShared_4882_ = v_isSharedCheck_5009_;
goto v_resetjp_4880_;
}
else
{
lean_inc(v_depIdxs_4879_);
lean_inc(v_ws_4878_);
lean_dec(v_b_4874_);
v___x_4881_ = lean_box(0);
v_isShared_4882_ = v_isSharedCheck_5009_;
goto v_resetjp_4880_;
}
v_resetjp_4880_:
{
lean_object* v_lakeEnv_4883_; lean_object* v_packages_4884_; size_t v___x_4885_; size_t v___x_4886_; lean_object* v___x_4887_; lean_object* v___f_4888_; lean_object* v___x_4889_; lean_object* v___x_4890_; 
v_lakeEnv_4883_ = lean_ctor_get(v_ws_4878_, 0);
v_packages_4884_ = lean_ctor_get(v_ws_4878_, 4);
v___x_4885_ = ((size_t)1ULL);
v___x_4886_ = lean_usize_sub(v_i_4872_, v___x_4885_);
v___x_4887_ = lean_array_uget_borrowed(v_as_4871_, v___x_4886_);
lean_inc(v___x_4887_);
v___f_4888_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4888_, 0, v___x_4887_);
v___x_4889_ = lean_unsigned_to_nat(0u);
v___x_4890_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_4888_, v_packages_4884_, v___x_4889_);
if (lean_obj_tag(v___x_4890_) == 1)
{
lean_object* v_val_4891_; lean_object* v___x_4892_; lean_object* v___x_4894_; 
v_val_4891_ = lean_ctor_get(v___x_4890_, 0);
lean_inc(v_val_4891_);
lean_dec_ref_known(v___x_4890_, 1);
v___x_4892_ = lean_array_push(v_depIdxs_4879_, v_val_4891_);
if (v_isShared_4882_ == 0)
{
lean_ctor_set(v___x_4881_, 1, v___x_4892_);
v___x_4894_ = v___x_4881_;
goto v_reusejp_4893_;
}
else
{
lean_object* v_reuseFailAlloc_4896_; 
v_reuseFailAlloc_4896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4896_, 0, v_ws_4878_);
lean_ctor_set(v_reuseFailAlloc_4896_, 1, v___x_4892_);
v___x_4894_ = v_reuseFailAlloc_4896_;
goto v_reusejp_4893_;
}
v_reusejp_4893_:
{
v_i_4872_ = v___x_4886_;
v_b_4874_ = v___x_4894_;
goto _start;
}
}
else
{
lean_object* v_wsIdx_4897_; lean_object* v_baseName_4898_; lean_object* v_name_4899_; lean_object* v_opts_4900_; uint8_t v___x_4901_; 
lean_dec(v___x_4890_);
v_wsIdx_4897_ = lean_ctor_get(v_pkg_4866_, 0);
v_baseName_4898_ = lean_ctor_get(v_pkg_4866_, 1);
v_name_4899_ = lean_ctor_get(v___x_4887_, 0);
v_opts_4900_ = lean_ctor_get(v___x_4887_, 4);
v___x_4901_ = lean_name_eq(v_baseName_4898_, v_name_4899_);
if (v___x_4901_ == 0)
{
lean_object* v___x_4902_; 
v___x_4902_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___y_4867_, v_name_4899_);
if (lean_obj_tag(v___x_4902_) == 1)
{
lean_object* v_val_4903_; lean_object* v___x_4904_; lean_object* v_dir_4905_; lean_object* v___x_4906_; 
v_val_4903_ = lean_ctor_get(v___x_4902_, 0);
lean_inc(v_val_4903_);
lean_dec_ref_known(v___x_4902_, 1);
v___x_4904_ = lean_array_fget_borrowed(v_packages_4884_, v___x_4889_);
v_dir_4905_ = lean_ctor_get(v___x_4904_, 4);
lean_inc_ref(v___y_4868_);
lean_inc_ref(v_dir_4905_);
v___x_4906_ = l_Lake_PackageEntry_materialize(v_val_4903_, v_lakeEnv_4883_, v_dir_4905_, v___y_4868_, v___y_4875_);
if (lean_obj_tag(v___x_4906_) == 0)
{
lean_object* v_a_4907_; lean_object* v___x_4909_; uint8_t v_isShared_4910_; uint8_t v_isSharedCheck_4963_; 
v_a_4907_ = lean_ctor_get(v___x_4906_, 0);
v_isSharedCheck_4963_ = !lean_is_exclusive(v___x_4906_);
if (v_isSharedCheck_4963_ == 0)
{
v___x_4909_ = v___x_4906_;
v_isShared_4910_ = v_isSharedCheck_4963_;
goto v_resetjp_4908_;
}
else
{
lean_inc(v_a_4907_);
lean_dec(v___x_4906_);
v___x_4909_ = lean_box(0);
v_isShared_4910_ = v_isSharedCheck_4963_;
goto v_resetjp_4908_;
}
v_resetjp_4908_:
{
lean_object* v___x_4911_; lean_object* v_wsIdx_4912_; lean_object* v___x_4913_; 
v___x_4911_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_4912_ = lean_array_get_size(v_packages_4884_);
lean_inc_ref(v_leanOpts_4869_);
lean_inc(v_opts_4900_);
v___x_4913_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_4878_, v_a_4907_, v_opts_4900_, v_leanOpts_4869_, v_reconfigure_4870_, v___x_4911_);
if (lean_obj_tag(v___x_4913_) == 0)
{
lean_object* v_a_4914_; lean_object* v_a_4915_; lean_object* v___x_4916_; lean_object* v___x_4918_; 
lean_del_object(v___x_4909_);
v_a_4914_ = lean_ctor_get(v___x_4913_, 0);
lean_inc(v_a_4914_);
v_a_4915_ = lean_ctor_get(v___x_4913_, 1);
lean_inc(v_a_4915_);
lean_dec_ref_known(v___x_4913_, 2);
v___x_4916_ = lean_array_push(v_depIdxs_4879_, v_wsIdx_4912_);
if (v_isShared_4882_ == 0)
{
lean_ctor_set(v___x_4881_, 1, v___x_4916_);
lean_ctor_set(v___x_4881_, 0, v_a_4914_);
v___x_4918_ = v___x_4881_;
goto v_reusejp_4917_;
}
else
{
lean_object* v_reuseFailAlloc_4935_; 
v_reuseFailAlloc_4935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4935_, 0, v_a_4914_);
lean_ctor_set(v_reuseFailAlloc_4935_, 1, v___x_4916_);
v___x_4918_ = v_reuseFailAlloc_4935_;
goto v_reusejp_4917_;
}
v_reusejp_4917_:
{
lean_object* v___x_4919_; uint8_t v___x_4920_; 
v___x_4919_ = lean_array_get_size(v_a_4915_);
v___x_4920_ = lean_nat_dec_lt(v___x_4889_, v___x_4919_);
if (v___x_4920_ == 0)
{
lean_dec(v_a_4915_);
v_i_4872_ = v___x_4886_;
v_b_4874_ = v___x_4918_;
goto _start;
}
else
{
lean_object* v___x_4922_; size_t v___x_4923_; size_t v___x_4924_; lean_object* v___x_4925_; 
v___x_4922_ = lean_box(0);
v___x_4923_ = ((size_t)0ULL);
v___x_4924_ = lean_usize_of_nat(v___x_4919_);
v___x_4925_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4915_, v___x_4923_, v___x_4924_, v___x_4922_, v___y_4875_);
lean_dec(v_a_4915_);
if (lean_obj_tag(v___x_4925_) == 0)
{
lean_dec_ref_known(v___x_4925_, 1);
v_i_4872_ = v___x_4886_;
v_b_4874_ = v___x_4918_;
goto _start;
}
else
{
lean_object* v_a_4927_; lean_object* v___x_4929_; uint8_t v_isShared_4930_; uint8_t v_isSharedCheck_4934_; 
lean_dec_ref(v___x_4918_);
lean_dec_ref(v_leanOpts_4869_);
lean_dec_ref(v___y_4868_);
lean_dec_ref(v_pkg_4866_);
v_a_4927_ = lean_ctor_get(v___x_4925_, 0);
v_isSharedCheck_4934_ = !lean_is_exclusive(v___x_4925_);
if (v_isSharedCheck_4934_ == 0)
{
v___x_4929_ = v___x_4925_;
v_isShared_4930_ = v_isSharedCheck_4934_;
goto v_resetjp_4928_;
}
else
{
lean_inc(v_a_4927_);
lean_dec(v___x_4925_);
v___x_4929_ = lean_box(0);
v_isShared_4930_ = v_isSharedCheck_4934_;
goto v_resetjp_4928_;
}
v_resetjp_4928_:
{
lean_object* v___x_4932_; 
if (v_isShared_4930_ == 0)
{
v___x_4932_ = v___x_4929_;
goto v_reusejp_4931_;
}
else
{
lean_object* v_reuseFailAlloc_4933_; 
v_reuseFailAlloc_4933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4933_, 0, v_a_4927_);
v___x_4932_ = v_reuseFailAlloc_4933_;
goto v_reusejp_4931_;
}
v_reusejp_4931_:
{
return v___x_4932_;
}
}
}
}
}
}
else
{
lean_object* v_a_4936_; lean_object* v___x_4937_; uint8_t v___x_4938_; 
lean_del_object(v___x_4881_);
lean_dec_ref(v_depIdxs_4879_);
lean_dec_ref(v_leanOpts_4869_);
lean_dec_ref(v___y_4868_);
lean_dec_ref(v_pkg_4866_);
v_a_4936_ = lean_ctor_get(v___x_4913_, 1);
lean_inc(v_a_4936_);
lean_dec_ref_known(v___x_4913_, 2);
v___x_4937_ = lean_array_get_size(v_a_4936_);
v___x_4938_ = lean_nat_dec_lt(v___x_4889_, v___x_4937_);
if (v___x_4938_ == 0)
{
lean_object* v___x_4939_; lean_object* v___x_4941_; 
lean_dec(v_a_4936_);
v___x_4939_ = lean_box(0);
if (v_isShared_4910_ == 0)
{
lean_ctor_set_tag(v___x_4909_, 1);
lean_ctor_set(v___x_4909_, 0, v___x_4939_);
v___x_4941_ = v___x_4909_;
goto v_reusejp_4940_;
}
else
{
lean_object* v_reuseFailAlloc_4942_; 
v_reuseFailAlloc_4942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4942_, 0, v___x_4939_);
v___x_4941_ = v_reuseFailAlloc_4942_;
goto v_reusejp_4940_;
}
v_reusejp_4940_:
{
return v___x_4941_;
}
}
else
{
lean_object* v___x_4943_; size_t v___x_4944_; size_t v___x_4945_; lean_object* v___x_4946_; 
lean_del_object(v___x_4909_);
v___x_4943_ = lean_box(0);
v___x_4944_ = ((size_t)0ULL);
v___x_4945_ = lean_usize_of_nat(v___x_4937_);
v___x_4946_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_4936_, v___x_4944_, v___x_4945_, v___x_4943_, v___y_4875_);
lean_dec(v_a_4936_);
if (lean_obj_tag(v___x_4946_) == 0)
{
lean_object* v___x_4948_; uint8_t v_isShared_4949_; uint8_t v_isSharedCheck_4953_; 
v_isSharedCheck_4953_ = !lean_is_exclusive(v___x_4946_);
if (v_isSharedCheck_4953_ == 0)
{
lean_object* v_unused_4954_; 
v_unused_4954_ = lean_ctor_get(v___x_4946_, 0);
lean_dec(v_unused_4954_);
v___x_4948_ = v___x_4946_;
v_isShared_4949_ = v_isSharedCheck_4953_;
goto v_resetjp_4947_;
}
else
{
lean_dec(v___x_4946_);
v___x_4948_ = lean_box(0);
v_isShared_4949_ = v_isSharedCheck_4953_;
goto v_resetjp_4947_;
}
v_resetjp_4947_:
{
lean_object* v___x_4951_; 
if (v_isShared_4949_ == 0)
{
lean_ctor_set_tag(v___x_4948_, 1);
lean_ctor_set(v___x_4948_, 0, v___x_4943_);
v___x_4951_ = v___x_4948_;
goto v_reusejp_4950_;
}
else
{
lean_object* v_reuseFailAlloc_4952_; 
v_reuseFailAlloc_4952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4952_, 0, v___x_4943_);
v___x_4951_ = v_reuseFailAlloc_4952_;
goto v_reusejp_4950_;
}
v_reusejp_4950_:
{
return v___x_4951_;
}
}
}
else
{
lean_object* v_a_4955_; lean_object* v___x_4957_; uint8_t v_isShared_4958_; uint8_t v_isSharedCheck_4962_; 
v_a_4955_ = lean_ctor_get(v___x_4946_, 0);
v_isSharedCheck_4962_ = !lean_is_exclusive(v___x_4946_);
if (v_isSharedCheck_4962_ == 0)
{
v___x_4957_ = v___x_4946_;
v_isShared_4958_ = v_isSharedCheck_4962_;
goto v_resetjp_4956_;
}
else
{
lean_inc(v_a_4955_);
lean_dec(v___x_4946_);
v___x_4957_ = lean_box(0);
v_isShared_4958_ = v_isSharedCheck_4962_;
goto v_resetjp_4956_;
}
v_resetjp_4956_:
{
lean_object* v___x_4960_; 
if (v_isShared_4958_ == 0)
{
v___x_4960_ = v___x_4957_;
goto v_reusejp_4959_;
}
else
{
lean_object* v_reuseFailAlloc_4961_; 
v_reuseFailAlloc_4961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4961_, 0, v_a_4955_);
v___x_4960_ = v_reuseFailAlloc_4961_;
goto v_reusejp_4959_;
}
v_reusejp_4959_:
{
return v___x_4960_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4964_; lean_object* v___x_4966_; uint8_t v_isShared_4967_; uint8_t v_isSharedCheck_4971_; 
lean_del_object(v___x_4881_);
lean_dec_ref(v_depIdxs_4879_);
lean_dec_ref(v_ws_4878_);
lean_dec_ref(v_leanOpts_4869_);
lean_dec_ref(v___y_4868_);
lean_dec_ref(v_pkg_4866_);
v_a_4964_ = lean_ctor_get(v___x_4906_, 0);
v_isSharedCheck_4971_ = !lean_is_exclusive(v___x_4906_);
if (v_isSharedCheck_4971_ == 0)
{
v___x_4966_ = v___x_4906_;
v_isShared_4967_ = v_isSharedCheck_4971_;
goto v_resetjp_4965_;
}
else
{
lean_inc(v_a_4964_);
lean_dec(v___x_4906_);
v___x_4966_ = lean_box(0);
v_isShared_4967_ = v_isSharedCheck_4971_;
goto v_resetjp_4965_;
}
v_resetjp_4965_:
{
lean_object* v___x_4969_; 
if (v_isShared_4967_ == 0)
{
v___x_4969_ = v___x_4966_;
goto v_reusejp_4968_;
}
else
{
lean_object* v_reuseFailAlloc_4970_; 
v_reuseFailAlloc_4970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4970_, 0, v_a_4964_);
v___x_4969_ = v_reuseFailAlloc_4970_;
goto v_reusejp_4968_;
}
v_reusejp_4968_:
{
return v___x_4969_;
}
}
}
}
else
{
uint8_t v___x_4972_; 
lean_inc(v_baseName_4898_);
lean_inc(v_wsIdx_4897_);
lean_dec(v___x_4902_);
lean_del_object(v___x_4881_);
lean_dec_ref(v_depIdxs_4879_);
lean_dec_ref(v_ws_4878_);
lean_dec_ref(v_leanOpts_4869_);
lean_dec_ref(v___y_4868_);
lean_dec_ref(v_pkg_4866_);
v___x_4972_ = lean_nat_dec_eq(v_wsIdx_4897_, v___x_4889_);
lean_dec(v_wsIdx_4897_);
if (v___x_4972_ == 0)
{
lean_object* v___x_4973_; uint8_t v___x_4974_; lean_object* v___x_4975_; lean_object* v___x_4976_; lean_object* v___x_4977_; lean_object* v___x_4978_; lean_object* v___x_4979_; lean_object* v___x_4980_; lean_object* v___x_4981_; lean_object* v___x_4982_; uint8_t v___x_4983_; lean_object* v___x_4984_; lean_object* v___x_4985_; lean_object* v___x_4986_; lean_object* v___x_4987_; 
v___x_4973_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
v___x_4974_ = 1;
lean_inc(v_name_4899_);
v___x_4975_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4899_, v___x_4974_);
v___x_4976_ = lean_string_append(v___x_4973_, v___x_4975_);
lean_dec_ref(v___x_4975_);
v___x_4977_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__1));
v___x_4978_ = lean_string_append(v___x_4976_, v___x_4977_);
v___x_4979_ = l_Lean_Name_toString(v_baseName_4898_, v___x_4972_);
v___x_4980_ = lean_string_append(v___x_4978_, v___x_4979_);
lean_dec_ref(v___x_4979_);
v___x_4981_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__2));
v___x_4982_ = lean_string_append(v___x_4980_, v___x_4981_);
v___x_4983_ = 3;
v___x_4984_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4984_, 0, v___x_4982_);
lean_ctor_set_uint8(v___x_4984_, sizeof(void*)*1, v___x_4983_);
lean_inc_ref(v___y_4875_);
v___x_4985_ = lean_apply_2(v___y_4875_, v___x_4984_, lean_box(0));
v___x_4986_ = lean_box(0);
v___x_4987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4987_, 0, v___x_4986_);
return v___x_4987_;
}
else
{
lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; lean_object* v___x_4991_; lean_object* v___x_4992_; lean_object* v___x_4993_; lean_object* v___x_4994_; lean_object* v___x_4995_; uint8_t v___x_4996_; lean_object* v___x_4997_; lean_object* v___x_4998_; lean_object* v___x_4999_; lean_object* v___x_5000_; 
lean_dec(v_baseName_4898_);
v___x_4988_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
lean_inc(v_name_4899_);
v___x_4989_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4899_, v___x_4972_);
v___x_4990_ = lean_string_append(v___x_4988_, v___x_4989_);
v___x_4991_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__3));
v___x_4992_ = lean_string_append(v___x_4990_, v___x_4991_);
v___x_4993_ = lean_string_append(v___x_4992_, v___x_4989_);
lean_dec_ref(v___x_4989_);
v___x_4994_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__4));
v___x_4995_ = lean_string_append(v___x_4993_, v___x_4994_);
v___x_4996_ = 3;
v___x_4997_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4997_, 0, v___x_4995_);
lean_ctor_set_uint8(v___x_4997_, sizeof(void*)*1, v___x_4996_);
lean_inc_ref(v___y_4875_);
v___x_4998_ = lean_apply_2(v___y_4875_, v___x_4997_, lean_box(0));
v___x_4999_ = lean_box(0);
v___x_5000_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5000_, 0, v___x_4999_);
return v___x_5000_;
}
}
}
else
{
lean_object* v___x_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; uint8_t v___x_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; lean_object* v___x_5008_; 
lean_inc(v_baseName_4898_);
lean_del_object(v___x_4881_);
lean_dec_ref(v_depIdxs_4879_);
lean_dec_ref(v_ws_4878_);
lean_dec_ref(v_leanOpts_4869_);
lean_dec_ref(v___y_4868_);
lean_dec_ref(v_pkg_4866_);
v___x_5001_ = l_Lean_Name_toString(v_baseName_4898_, v___x_4877_);
v___x_5002_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_5003_ = lean_string_append(v___x_5001_, v___x_5002_);
v___x_5004_ = 3;
v___x_5005_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5005_, 0, v___x_5003_);
lean_ctor_set_uint8(v___x_5005_, sizeof(void*)*1, v___x_5004_);
lean_inc_ref(v___y_4875_);
v___x_5006_ = lean_apply_2(v___y_4875_, v___x_5005_, lean_box(0));
v___x_5007_ = lean_box(0);
v___x_5008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5008_, 0, v___x_5007_);
return v___x_5008_;
}
}
}
}
else
{
lean_object* v___x_5010_; 
lean_dec_ref(v_leanOpts_4869_);
lean_dec_ref(v___y_4868_);
lean_dec_ref(v_pkg_4866_);
v___x_5010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5010_, 0, v_b_4874_);
return v___x_5010_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_pkg_5011_, lean_object* v___y_5012_, lean_object* v___y_5013_, lean_object* v_leanOpts_5014_, lean_object* v_reconfigure_5015_, lean_object* v_as_5016_, lean_object* v_i_5017_, lean_object* v_stop_5018_, lean_object* v_b_5019_, lean_object* v___y_5020_, lean_object* v___y_5021_){
_start:
{
uint8_t v_reconfigure_boxed_5022_; size_t v_i_boxed_5023_; size_t v_stop_boxed_5024_; lean_object* v_res_5025_; 
v_reconfigure_boxed_5022_ = lean_unbox(v_reconfigure_5015_);
v_i_boxed_5023_ = lean_unbox_usize(v_i_5017_);
lean_dec(v_i_5017_);
v_stop_boxed_5024_ = lean_unbox_usize(v_stop_5018_);
lean_dec(v_stop_5018_);
v_res_5025_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_5011_, v___y_5012_, v___y_5013_, v_leanOpts_5014_, v_reconfigure_boxed_5022_, v_as_5016_, v_i_boxed_5023_, v_stop_boxed_5024_, v_b_5019_, v___y_5020_);
lean_dec_ref(v___y_5020_);
lean_dec_ref(v_as_5016_);
lean_dec(v___y_5012_);
return v_res_5025_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(lean_object* v_start_5026_, lean_object* v_pkg_5027_, lean_object* v___y_5028_, lean_object* v___y_5029_, lean_object* v_leanOpts_5030_, uint8_t v_reconfigure_5031_, lean_object* v_as_5032_, size_t v_i_5033_, size_t v_stop_5034_, lean_object* v_b_5035_, lean_object* v___y_5036_){
_start:
{
uint8_t v___x_5038_; 
v___x_5038_ = lean_usize_dec_eq(v_i_5033_, v_stop_5034_);
if (v___x_5038_ == 0)
{
lean_object* v_ws_5039_; lean_object* v_depIdxs_5040_; lean_object* v___x_5042_; uint8_t v_isShared_5043_; uint8_t v_isSharedCheck_5170_; 
v_ws_5039_ = lean_ctor_get(v_b_5035_, 0);
v_depIdxs_5040_ = lean_ctor_get(v_b_5035_, 1);
v_isSharedCheck_5170_ = !lean_is_exclusive(v_b_5035_);
if (v_isSharedCheck_5170_ == 0)
{
v___x_5042_ = v_b_5035_;
v_isShared_5043_ = v_isSharedCheck_5170_;
goto v_resetjp_5041_;
}
else
{
lean_inc(v_depIdxs_5040_);
lean_inc(v_ws_5039_);
lean_dec(v_b_5035_);
v___x_5042_ = lean_box(0);
v_isShared_5043_ = v_isSharedCheck_5170_;
goto v_resetjp_5041_;
}
v_resetjp_5041_:
{
lean_object* v_lakeEnv_5044_; lean_object* v_packages_5045_; size_t v___x_5046_; size_t v___x_5047_; lean_object* v___x_5048_; lean_object* v___f_5049_; lean_object* v___x_5050_; lean_object* v___x_5051_; 
v_lakeEnv_5044_ = lean_ctor_get(v_ws_5039_, 0);
v_packages_5045_ = lean_ctor_get(v_ws_5039_, 4);
v___x_5046_ = ((size_t)1ULL);
v___x_5047_ = lean_usize_sub(v_i_5033_, v___x_5046_);
v___x_5048_ = lean_array_uget_borrowed(v_as_5032_, v___x_5047_);
lean_inc(v___x_5048_);
v___f_5049_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_updateAndMaterializeCore_spec__7_spec__9___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5049_, 0, v___x_5048_);
v___x_5050_ = lean_unsigned_to_nat(0u);
v___x_5051_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_5049_, v_packages_5045_, v___x_5050_);
if (lean_obj_tag(v___x_5051_) == 1)
{
lean_object* v_val_5052_; lean_object* v___x_5053_; lean_object* v___x_5055_; 
v_val_5052_ = lean_ctor_get(v___x_5051_, 0);
lean_inc(v_val_5052_);
lean_dec_ref_known(v___x_5051_, 1);
v___x_5053_ = lean_array_push(v_depIdxs_5040_, v_val_5052_);
if (v_isShared_5043_ == 0)
{
lean_ctor_set(v___x_5042_, 1, v___x_5053_);
v___x_5055_ = v___x_5042_;
goto v_reusejp_5054_;
}
else
{
lean_object* v_reuseFailAlloc_5057_; 
v_reuseFailAlloc_5057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5057_, 0, v_ws_5039_);
lean_ctor_set(v_reuseFailAlloc_5057_, 1, v___x_5053_);
v___x_5055_ = v_reuseFailAlloc_5057_;
goto v_reusejp_5054_;
}
v_reusejp_5054_:
{
lean_object* v___x_5056_; 
v___x_5056_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_5027_, v___y_5028_, v___y_5029_, v_leanOpts_5030_, v_reconfigure_5031_, v_as_5032_, v___x_5047_, v_stop_5034_, v___x_5055_, v___y_5036_);
return v___x_5056_;
}
}
else
{
lean_object* v_wsIdx_5058_; lean_object* v_baseName_5059_; lean_object* v_name_5060_; lean_object* v_opts_5061_; uint8_t v___x_5062_; 
lean_dec(v___x_5051_);
v_wsIdx_5058_ = lean_ctor_get(v_pkg_5027_, 0);
v_baseName_5059_ = lean_ctor_get(v_pkg_5027_, 1);
v_name_5060_ = lean_ctor_get(v___x_5048_, 0);
v_opts_5061_ = lean_ctor_get(v___x_5048_, 4);
v___x_5062_ = lean_name_eq(v_baseName_5059_, v_name_5060_);
if (v___x_5062_ == 0)
{
lean_object* v___x_5063_; 
v___x_5063_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___y_5028_, v_name_5060_);
if (lean_obj_tag(v___x_5063_) == 1)
{
lean_object* v_val_5064_; lean_object* v___x_5065_; lean_object* v_dir_5066_; lean_object* v___x_5067_; 
v_val_5064_ = lean_ctor_get(v___x_5063_, 0);
lean_inc(v_val_5064_);
lean_dec_ref_known(v___x_5063_, 1);
v___x_5065_ = lean_array_fget_borrowed(v_packages_5045_, v___x_5050_);
v_dir_5066_ = lean_ctor_get(v___x_5065_, 4);
lean_inc_ref(v___y_5029_);
lean_inc_ref(v_dir_5066_);
v___x_5067_ = l_Lake_PackageEntry_materialize(v_val_5064_, v_lakeEnv_5044_, v_dir_5066_, v___y_5029_, v___y_5036_);
if (lean_obj_tag(v___x_5067_) == 0)
{
lean_object* v_a_5068_; lean_object* v___x_5070_; uint8_t v_isShared_5071_; uint8_t v_isSharedCheck_5124_; 
v_a_5068_ = lean_ctor_get(v___x_5067_, 0);
v_isSharedCheck_5124_ = !lean_is_exclusive(v___x_5067_);
if (v_isSharedCheck_5124_ == 0)
{
v___x_5070_ = v___x_5067_;
v_isShared_5071_ = v_isSharedCheck_5124_;
goto v_resetjp_5069_;
}
else
{
lean_inc(v_a_5068_);
lean_dec(v___x_5067_);
v___x_5070_ = lean_box(0);
v_isShared_5071_ = v_isSharedCheck_5124_;
goto v_resetjp_5069_;
}
v_resetjp_5069_:
{
lean_object* v___x_5072_; lean_object* v_wsIdx_5073_; lean_object* v___x_5074_; 
v___x_5072_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_reuseManifest___closed__4));
v_wsIdx_5073_ = lean_array_get_size(v_packages_5045_);
lean_inc_ref(v_leanOpts_5030_);
lean_inc(v_opts_5061_);
v___x_5074_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_addDepPackage_x27(v_ws_5039_, v_a_5068_, v_opts_5061_, v_leanOpts_5030_, v_reconfigure_5031_, v___x_5072_);
if (lean_obj_tag(v___x_5074_) == 0)
{
lean_object* v_a_5075_; lean_object* v_a_5076_; lean_object* v___x_5077_; lean_object* v___x_5079_; 
lean_del_object(v___x_5070_);
v_a_5075_ = lean_ctor_get(v___x_5074_, 0);
lean_inc(v_a_5075_);
v_a_5076_ = lean_ctor_get(v___x_5074_, 1);
lean_inc(v_a_5076_);
lean_dec_ref_known(v___x_5074_, 2);
v___x_5077_ = lean_array_push(v_depIdxs_5040_, v_wsIdx_5073_);
if (v_isShared_5043_ == 0)
{
lean_ctor_set(v___x_5042_, 1, v___x_5077_);
lean_ctor_set(v___x_5042_, 0, v_a_5075_);
v___x_5079_ = v___x_5042_;
goto v_reusejp_5078_;
}
else
{
lean_object* v_reuseFailAlloc_5096_; 
v_reuseFailAlloc_5096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5096_, 0, v_a_5075_);
lean_ctor_set(v_reuseFailAlloc_5096_, 1, v___x_5077_);
v___x_5079_ = v_reuseFailAlloc_5096_;
goto v_reusejp_5078_;
}
v_reusejp_5078_:
{
lean_object* v___x_5080_; uint8_t v___x_5081_; 
v___x_5080_ = lean_array_get_size(v_a_5076_);
v___x_5081_ = lean_nat_dec_lt(v___x_5050_, v___x_5080_);
if (v___x_5081_ == 0)
{
lean_object* v___x_5082_; 
lean_dec(v_a_5076_);
v___x_5082_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_5027_, v___y_5028_, v___y_5029_, v_leanOpts_5030_, v_reconfigure_5031_, v_as_5032_, v___x_5047_, v_stop_5034_, v___x_5079_, v___y_5036_);
return v___x_5082_;
}
else
{
lean_object* v___x_5083_; size_t v___x_5084_; size_t v___x_5085_; lean_object* v___x_5086_; 
v___x_5083_ = lean_box(0);
v___x_5084_ = ((size_t)0ULL);
v___x_5085_ = lean_usize_of_nat(v___x_5080_);
v___x_5086_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_5076_, v___x_5084_, v___x_5085_, v___x_5083_, v___y_5036_);
lean_dec(v_a_5076_);
if (lean_obj_tag(v___x_5086_) == 0)
{
lean_object* v___x_5087_; 
lean_dec_ref_known(v___x_5086_, 1);
v___x_5087_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_5027_, v___y_5028_, v___y_5029_, v_leanOpts_5030_, v_reconfigure_5031_, v_as_5032_, v___x_5047_, v_stop_5034_, v___x_5079_, v___y_5036_);
return v___x_5087_;
}
else
{
lean_object* v_a_5088_; lean_object* v___x_5090_; uint8_t v_isShared_5091_; uint8_t v_isSharedCheck_5095_; 
lean_dec_ref(v___x_5079_);
lean_dec_ref(v_leanOpts_5030_);
lean_dec_ref(v___y_5029_);
lean_dec_ref(v_pkg_5027_);
v_a_5088_ = lean_ctor_get(v___x_5086_, 0);
v_isSharedCheck_5095_ = !lean_is_exclusive(v___x_5086_);
if (v_isSharedCheck_5095_ == 0)
{
v___x_5090_ = v___x_5086_;
v_isShared_5091_ = v_isSharedCheck_5095_;
goto v_resetjp_5089_;
}
else
{
lean_inc(v_a_5088_);
lean_dec(v___x_5086_);
v___x_5090_ = lean_box(0);
v_isShared_5091_ = v_isSharedCheck_5095_;
goto v_resetjp_5089_;
}
v_resetjp_5089_:
{
lean_object* v___x_5093_; 
if (v_isShared_5091_ == 0)
{
v___x_5093_ = v___x_5090_;
goto v_reusejp_5092_;
}
else
{
lean_object* v_reuseFailAlloc_5094_; 
v_reuseFailAlloc_5094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5094_, 0, v_a_5088_);
v___x_5093_ = v_reuseFailAlloc_5094_;
goto v_reusejp_5092_;
}
v_reusejp_5092_:
{
return v___x_5093_;
}
}
}
}
}
}
else
{
lean_object* v_a_5097_; lean_object* v___x_5098_; uint8_t v___x_5099_; 
lean_del_object(v___x_5042_);
lean_dec_ref(v_depIdxs_5040_);
lean_dec_ref(v_leanOpts_5030_);
lean_dec_ref(v___y_5029_);
lean_dec_ref(v_pkg_5027_);
v_a_5097_ = lean_ctor_get(v___x_5074_, 1);
lean_inc(v_a_5097_);
lean_dec_ref_known(v___x_5074_, 2);
v___x_5098_ = lean_array_get_size(v_a_5097_);
v___x_5099_ = lean_nat_dec_lt(v___x_5050_, v___x_5098_);
if (v___x_5099_ == 0)
{
lean_object* v___x_5100_; lean_object* v___x_5102_; 
lean_dec(v_a_5097_);
v___x_5100_ = lean_box(0);
if (v_isShared_5071_ == 0)
{
lean_ctor_set_tag(v___x_5070_, 1);
lean_ctor_set(v___x_5070_, 0, v___x_5100_);
v___x_5102_ = v___x_5070_;
goto v_reusejp_5101_;
}
else
{
lean_object* v_reuseFailAlloc_5103_; 
v_reuseFailAlloc_5103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5103_, 0, v___x_5100_);
v___x_5102_ = v_reuseFailAlloc_5103_;
goto v_reusejp_5101_;
}
v_reusejp_5101_:
{
return v___x_5102_;
}
}
else
{
lean_object* v___x_5104_; size_t v___x_5105_; size_t v___x_5106_; lean_object* v___x_5107_; 
lean_del_object(v___x_5070_);
v___x_5104_ = lean_box(0);
v___x_5105_ = ((size_t)0ULL);
v___x_5106_ = lean_usize_of_nat(v___x_5098_);
v___x_5107_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_reuseManifest_spec__3(v_a_5097_, v___x_5105_, v___x_5106_, v___x_5104_, v___y_5036_);
lean_dec(v_a_5097_);
if (lean_obj_tag(v___x_5107_) == 0)
{
lean_object* v___x_5109_; uint8_t v_isShared_5110_; uint8_t v_isSharedCheck_5114_; 
v_isSharedCheck_5114_ = !lean_is_exclusive(v___x_5107_);
if (v_isSharedCheck_5114_ == 0)
{
lean_object* v_unused_5115_; 
v_unused_5115_ = lean_ctor_get(v___x_5107_, 0);
lean_dec(v_unused_5115_);
v___x_5109_ = v___x_5107_;
v_isShared_5110_ = v_isSharedCheck_5114_;
goto v_resetjp_5108_;
}
else
{
lean_dec(v___x_5107_);
v___x_5109_ = lean_box(0);
v_isShared_5110_ = v_isSharedCheck_5114_;
goto v_resetjp_5108_;
}
v_resetjp_5108_:
{
lean_object* v___x_5112_; 
if (v_isShared_5110_ == 0)
{
lean_ctor_set_tag(v___x_5109_, 1);
lean_ctor_set(v___x_5109_, 0, v___x_5104_);
v___x_5112_ = v___x_5109_;
goto v_reusejp_5111_;
}
else
{
lean_object* v_reuseFailAlloc_5113_; 
v_reuseFailAlloc_5113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5113_, 0, v___x_5104_);
v___x_5112_ = v_reuseFailAlloc_5113_;
goto v_reusejp_5111_;
}
v_reusejp_5111_:
{
return v___x_5112_;
}
}
}
else
{
lean_object* v_a_5116_; lean_object* v___x_5118_; uint8_t v_isShared_5119_; uint8_t v_isSharedCheck_5123_; 
v_a_5116_ = lean_ctor_get(v___x_5107_, 0);
v_isSharedCheck_5123_ = !lean_is_exclusive(v___x_5107_);
if (v_isSharedCheck_5123_ == 0)
{
v___x_5118_ = v___x_5107_;
v_isShared_5119_ = v_isSharedCheck_5123_;
goto v_resetjp_5117_;
}
else
{
lean_inc(v_a_5116_);
lean_dec(v___x_5107_);
v___x_5118_ = lean_box(0);
v_isShared_5119_ = v_isSharedCheck_5123_;
goto v_resetjp_5117_;
}
v_resetjp_5117_:
{
lean_object* v___x_5121_; 
if (v_isShared_5119_ == 0)
{
v___x_5121_ = v___x_5118_;
goto v_reusejp_5120_;
}
else
{
lean_object* v_reuseFailAlloc_5122_; 
v_reuseFailAlloc_5122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5122_, 0, v_a_5116_);
v___x_5121_ = v_reuseFailAlloc_5122_;
goto v_reusejp_5120_;
}
v_reusejp_5120_:
{
return v___x_5121_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5125_; lean_object* v___x_5127_; uint8_t v_isShared_5128_; uint8_t v_isSharedCheck_5132_; 
lean_del_object(v___x_5042_);
lean_dec_ref(v_depIdxs_5040_);
lean_dec_ref(v_ws_5039_);
lean_dec_ref(v_leanOpts_5030_);
lean_dec_ref(v___y_5029_);
lean_dec_ref(v_pkg_5027_);
v_a_5125_ = lean_ctor_get(v___x_5067_, 0);
v_isSharedCheck_5132_ = !lean_is_exclusive(v___x_5067_);
if (v_isSharedCheck_5132_ == 0)
{
v___x_5127_ = v___x_5067_;
v_isShared_5128_ = v_isSharedCheck_5132_;
goto v_resetjp_5126_;
}
else
{
lean_inc(v_a_5125_);
lean_dec(v___x_5067_);
v___x_5127_ = lean_box(0);
v_isShared_5128_ = v_isSharedCheck_5132_;
goto v_resetjp_5126_;
}
v_resetjp_5126_:
{
lean_object* v___x_5130_; 
if (v_isShared_5128_ == 0)
{
v___x_5130_ = v___x_5127_;
goto v_reusejp_5129_;
}
else
{
lean_object* v_reuseFailAlloc_5131_; 
v_reuseFailAlloc_5131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5131_, 0, v_a_5125_);
v___x_5130_ = v_reuseFailAlloc_5131_;
goto v_reusejp_5129_;
}
v_reusejp_5129_:
{
return v___x_5130_;
}
}
}
}
else
{
uint8_t v___x_5133_; 
lean_inc(v_baseName_5059_);
lean_inc(v_wsIdx_5058_);
lean_dec(v___x_5063_);
lean_del_object(v___x_5042_);
lean_dec_ref(v_depIdxs_5040_);
lean_dec_ref(v_ws_5039_);
lean_dec_ref(v_leanOpts_5030_);
lean_dec_ref(v___y_5029_);
lean_dec_ref(v_pkg_5027_);
v___x_5133_ = lean_nat_dec_eq(v_wsIdx_5058_, v___x_5050_);
lean_dec(v_wsIdx_5058_);
if (v___x_5133_ == 0)
{
lean_object* v___x_5134_; uint8_t v___x_5135_; lean_object* v___x_5136_; lean_object* v___x_5137_; lean_object* v___x_5138_; lean_object* v___x_5139_; lean_object* v___x_5140_; lean_object* v___x_5141_; lean_object* v___x_5142_; lean_object* v___x_5143_; uint8_t v___x_5144_; lean_object* v___x_5145_; lean_object* v___x_5146_; lean_object* v___x_5147_; lean_object* v___x_5148_; 
v___x_5134_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
v___x_5135_ = 1;
lean_inc(v_name_5060_);
v___x_5136_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_5060_, v___x_5135_);
v___x_5137_ = lean_string_append(v___x_5134_, v___x_5136_);
lean_dec_ref(v___x_5136_);
v___x_5138_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__1));
v___x_5139_ = lean_string_append(v___x_5137_, v___x_5138_);
v___x_5140_ = l_Lean_Name_toString(v_baseName_5059_, v___x_5133_);
v___x_5141_ = lean_string_append(v___x_5139_, v___x_5140_);
lean_dec_ref(v___x_5140_);
v___x_5142_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__2));
v___x_5143_ = lean_string_append(v___x_5141_, v___x_5142_);
v___x_5144_ = 3;
v___x_5145_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5145_, 0, v___x_5143_);
lean_ctor_set_uint8(v___x_5145_, sizeof(void*)*1, v___x_5144_);
lean_inc_ref(v___y_5036_);
v___x_5146_ = lean_apply_2(v___y_5036_, v___x_5145_, lean_box(0));
v___x_5147_ = lean_box(0);
v___x_5148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5148_, 0, v___x_5147_);
return v___x_5148_;
}
else
{
lean_object* v___x_5149_; lean_object* v___x_5150_; lean_object* v___x_5151_; lean_object* v___x_5152_; lean_object* v___x_5153_; lean_object* v___x_5154_; lean_object* v___x_5155_; lean_object* v___x_5156_; uint8_t v___x_5157_; lean_object* v___x_5158_; lean_object* v___x_5159_; lean_object* v___x_5160_; lean_object* v___x_5161_; 
lean_dec(v_baseName_5059_);
v___x_5149_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__0));
lean_inc(v_name_5060_);
v___x_5150_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_5060_, v___x_5133_);
v___x_5151_ = lean_string_append(v___x_5149_, v___x_5150_);
v___x_5152_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__3));
v___x_5153_ = lean_string_append(v___x_5151_, v___x_5152_);
v___x_5154_ = lean_string_append(v___x_5153_, v___x_5150_);
lean_dec_ref(v___x_5150_);
v___x_5155_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg___closed__4));
v___x_5156_ = lean_string_append(v___x_5154_, v___x_5155_);
v___x_5157_ = 3;
v___x_5158_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5158_, 0, v___x_5156_);
lean_ctor_set_uint8(v___x_5158_, sizeof(void*)*1, v___x_5157_);
lean_inc_ref(v___y_5036_);
v___x_5159_ = lean_apply_2(v___y_5036_, v___x_5158_, lean_box(0));
v___x_5160_ = lean_box(0);
v___x_5161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5161_, 0, v___x_5160_);
return v___x_5161_;
}
}
}
else
{
lean_object* v___x_5162_; lean_object* v___x_5163_; lean_object* v___x_5164_; uint8_t v___x_5165_; lean_object* v___x_5166_; lean_object* v___x_5167_; lean_object* v___x_5168_; lean_object* v___x_5169_; 
lean_inc(v_baseName_5059_);
lean_del_object(v___x_5042_);
lean_dec_ref(v_depIdxs_5040_);
lean_dec_ref(v_ws_5039_);
lean_dec_ref(v_leanOpts_5030_);
lean_dec_ref(v___y_5029_);
lean_dec_ref(v_pkg_5027_);
v___x_5162_ = l_Lean_Name_toString(v_baseName_5059_, v___x_5038_);
v___x_5163_ = ((lean_object*)(l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___redArg___lam__6___closed__0));
v___x_5164_ = lean_string_append(v___x_5162_, v___x_5163_);
v___x_5165_ = 3;
v___x_5166_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5166_, 0, v___x_5164_);
lean_ctor_set_uint8(v___x_5166_, sizeof(void*)*1, v___x_5165_);
lean_inc_ref(v___y_5036_);
v___x_5167_ = lean_apply_2(v___y_5036_, v___x_5166_, lean_box(0));
v___x_5168_ = lean_box(0);
v___x_5169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5169_, 0, v___x_5168_);
return v___x_5169_;
}
}
}
}
else
{
lean_object* v___x_5171_; 
lean_dec_ref(v_leanOpts_5030_);
lean_dec_ref(v___y_5029_);
lean_dec_ref(v_pkg_5027_);
v___x_5171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5171_, 0, v_b_5035_);
return v___x_5171_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0___boxed(lean_object* v_start_5172_, lean_object* v_pkg_5173_, lean_object* v___y_5174_, lean_object* v___y_5175_, lean_object* v_leanOpts_5176_, lean_object* v_reconfigure_5177_, lean_object* v_as_5178_, lean_object* v_i_5179_, lean_object* v_stop_5180_, lean_object* v_b_5181_, lean_object* v___y_5182_, lean_object* v___y_5183_){
_start:
{
uint8_t v_reconfigure_boxed_5184_; size_t v_i_boxed_5185_; size_t v_stop_boxed_5186_; lean_object* v_res_5187_; 
v_reconfigure_boxed_5184_ = lean_unbox(v_reconfigure_5177_);
v_i_boxed_5185_ = lean_unbox_usize(v_i_5179_);
lean_dec(v_i_5179_);
v_stop_boxed_5186_ = lean_unbox_usize(v_stop_5180_);
lean_dec(v_stop_5180_);
v_res_5187_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_start_5172_, v_pkg_5173_, v___y_5174_, v___y_5175_, v_leanOpts_5176_, v_reconfigure_boxed_5184_, v_as_5178_, v_i_boxed_5185_, v_stop_boxed_5186_, v_b_5181_, v___y_5182_);
lean_dec_ref(v___y_5182_);
lean_dec_ref(v_as_5178_);
lean_dec(v___y_5174_);
lean_dec(v_start_5172_);
return v_res_5187_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(lean_object* v___y_5188_, lean_object* v___y_5189_, lean_object* v_leanOpts_5190_, uint8_t v_reconfigure_5191_, lean_object* v_ws_5192_, lean_object* v_i_5193_, lean_object* v_next_5194_, lean_object* v___y_5195_){
_start:
{
lean_object* v_packages_5197_; lean_object* v_pkg_5198_; lean_object* v_ws_5200_; lean_object* v_depIdxs_5201_; lean_object* v___y_5202_; lean_object* v_____x_5212_; lean_object* v___y_5213_; lean_object* v_depConfigs_5216_; lean_object* v_start_5217_; lean_object* v___x_5218_; lean_object* v___x_5219_; lean_object* v_s_5220_; lean_object* v___x_5221_; uint8_t v___x_5222_; 
v_packages_5197_ = lean_ctor_get(v_ws_5192_, 4);
v_pkg_5198_ = lean_array_fget(v_packages_5197_, v_i_5193_);
lean_dec(v_i_5193_);
v_depConfigs_5216_ = lean_ctor_get(v_pkg_5198_, 12);
v_start_5217_ = lean_array_get_size(v_packages_5197_);
v___x_5218_ = lean_array_get_size(v_depConfigs_5216_);
v___x_5219_ = lean_mk_empty_array_with_capacity(v___x_5218_);
lean_inc_ref(v___x_5219_);
lean_inc_ref(v_ws_5192_);
v_s_5220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_s_5220_, 0, v_ws_5192_);
lean_ctor_set(v_s_5220_, 1, v___x_5219_);
v___x_5221_ = lean_unsigned_to_nat(0u);
v___x_5222_ = lean_nat_dec_le(v___x_5218_, v___x_5218_);
if (v___x_5222_ == 0)
{
uint8_t v___x_5223_; 
v___x_5223_ = lean_nat_dec_lt(v___x_5221_, v___x_5218_);
if (v___x_5223_ == 0)
{
lean_object* v_ws_5224_; lean_object* v_packages_5225_; lean_object* v___x_5226_; uint8_t v___x_5227_; 
lean_dec_ref_known(v_s_5220_, 2);
v_ws_5224_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_5192_, v_pkg_5198_, v___x_5219_);
v_packages_5225_ = lean_ctor_get(v_ws_5224_, 4);
v___x_5226_ = lean_array_get_size(v_packages_5225_);
v___x_5227_ = lean_nat_dec_lt(v_next_5194_, v___x_5226_);
if (v___x_5227_ == 0)
{
lean_object* v___x_5228_; 
lean_dec(v_next_5194_);
lean_dec_ref(v_leanOpts_5190_);
lean_dec_ref(v___y_5189_);
v___x_5228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5228_, 0, v_ws_5224_);
return v___x_5228_;
}
else
{
lean_object* v___x_5229_; lean_object* v___x_5230_; 
v___x_5229_ = lean_unsigned_to_nat(1u);
v___x_5230_ = lean_nat_add(v_next_5194_, v___x_5229_);
v_ws_5192_ = v_ws_5224_;
v_i_5193_ = v_next_5194_;
v_next_5194_ = v___x_5230_;
goto _start;
}
}
else
{
size_t v___x_5232_; size_t v___x_5233_; lean_object* v___x_5234_; 
lean_dec_ref(v___x_5219_);
lean_dec_ref(v_ws_5192_);
v___x_5232_ = lean_usize_of_nat(v___x_5218_);
v___x_5233_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_5190_);
lean_inc_ref(v___y_5189_);
lean_inc(v_pkg_5198_);
v___x_5234_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_start_5217_, v_pkg_5198_, v___y_5188_, v___y_5189_, v_leanOpts_5190_, v_reconfigure_5191_, v_depConfigs_5216_, v___x_5232_, v___x_5233_, v_s_5220_, v___y_5195_);
if (lean_obj_tag(v___x_5234_) == 0)
{
lean_object* v_a_5235_; 
v_a_5235_ = lean_ctor_get(v___x_5234_, 0);
lean_inc(v_a_5235_);
lean_dec_ref_known(v___x_5234_, 1);
v_____x_5212_ = v_a_5235_;
v___y_5213_ = v___y_5195_;
goto v___jp_5211_;
}
else
{
lean_object* v_a_5236_; lean_object* v___x_5238_; uint8_t v_isShared_5239_; uint8_t v_isSharedCheck_5243_; 
lean_dec(v_pkg_5198_);
lean_dec(v_next_5194_);
lean_dec_ref(v_leanOpts_5190_);
lean_dec_ref(v___y_5189_);
v_a_5236_ = lean_ctor_get(v___x_5234_, 0);
v_isSharedCheck_5243_ = !lean_is_exclusive(v___x_5234_);
if (v_isSharedCheck_5243_ == 0)
{
v___x_5238_ = v___x_5234_;
v_isShared_5239_ = v_isSharedCheck_5243_;
goto v_resetjp_5237_;
}
else
{
lean_inc(v_a_5236_);
lean_dec(v___x_5234_);
v___x_5238_ = lean_box(0);
v_isShared_5239_ = v_isSharedCheck_5243_;
goto v_resetjp_5237_;
}
v_resetjp_5237_:
{
lean_object* v___x_5241_; 
if (v_isShared_5239_ == 0)
{
v___x_5241_ = v___x_5238_;
goto v_reusejp_5240_;
}
else
{
lean_object* v_reuseFailAlloc_5242_; 
v_reuseFailAlloc_5242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5242_, 0, v_a_5236_);
v___x_5241_ = v_reuseFailAlloc_5242_;
goto v_reusejp_5240_;
}
v_reusejp_5240_:
{
return v___x_5241_;
}
}
}
}
}
else
{
uint8_t v___x_5244_; 
v___x_5244_ = lean_nat_dec_lt(v___x_5221_, v___x_5218_);
if (v___x_5244_ == 0)
{
lean_dec_ref_known(v_s_5220_, 2);
v_ws_5200_ = v_ws_5192_;
v_depIdxs_5201_ = v___x_5219_;
v___y_5202_ = v___y_5195_;
goto v___jp_5199_;
}
else
{
size_t v___x_5245_; size_t v___x_5246_; lean_object* v___x_5247_; 
lean_dec_ref(v___x_5219_);
lean_dec_ref(v_ws_5192_);
v___x_5245_ = lean_usize_of_nat(v___x_5218_);
v___x_5246_ = ((size_t)0ULL);
lean_inc_ref(v_leanOpts_5190_);
lean_inc_ref(v___y_5189_);
lean_inc(v_pkg_5198_);
v___x_5247_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0(v_start_5217_, v_pkg_5198_, v___y_5188_, v___y_5189_, v_leanOpts_5190_, v_reconfigure_5191_, v_depConfigs_5216_, v___x_5245_, v___x_5246_, v_s_5220_, v___y_5195_);
if (lean_obj_tag(v___x_5247_) == 0)
{
lean_object* v_a_5248_; 
v_a_5248_ = lean_ctor_get(v___x_5247_, 0);
lean_inc(v_a_5248_);
lean_dec_ref_known(v___x_5247_, 1);
v_____x_5212_ = v_a_5248_;
v___y_5213_ = v___y_5195_;
goto v___jp_5211_;
}
else
{
lean_object* v_a_5249_; lean_object* v___x_5251_; uint8_t v_isShared_5252_; uint8_t v_isSharedCheck_5256_; 
lean_dec(v_pkg_5198_);
lean_dec(v_next_5194_);
lean_dec_ref(v_leanOpts_5190_);
lean_dec_ref(v___y_5189_);
v_a_5249_ = lean_ctor_get(v___x_5247_, 0);
v_isSharedCheck_5256_ = !lean_is_exclusive(v___x_5247_);
if (v_isSharedCheck_5256_ == 0)
{
v___x_5251_ = v___x_5247_;
v_isShared_5252_ = v_isSharedCheck_5256_;
goto v_resetjp_5250_;
}
else
{
lean_inc(v_a_5249_);
lean_dec(v___x_5247_);
v___x_5251_ = lean_box(0);
v_isShared_5252_ = v_isSharedCheck_5256_;
goto v_resetjp_5250_;
}
v_resetjp_5250_:
{
lean_object* v___x_5254_; 
if (v_isShared_5252_ == 0)
{
v___x_5254_ = v___x_5251_;
goto v_reusejp_5253_;
}
else
{
lean_object* v_reuseFailAlloc_5255_; 
v_reuseFailAlloc_5255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5255_, 0, v_a_5249_);
v___x_5254_ = v_reuseFailAlloc_5255_;
goto v_reusejp_5253_;
}
v_reusejp_5253_:
{
return v___x_5254_;
}
}
}
}
}
v___jp_5199_:
{
lean_object* v_ws_5203_; lean_object* v_packages_5204_; lean_object* v___x_5205_; uint8_t v___x_5206_; 
v_ws_5203_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_setDepIdxs___redArg(v_ws_5200_, v_pkg_5198_, v_depIdxs_5201_);
v_packages_5204_ = lean_ctor_get(v_ws_5203_, 4);
v___x_5205_ = lean_array_get_size(v_packages_5204_);
v___x_5206_ = lean_nat_dec_lt(v_next_5194_, v___x_5205_);
if (v___x_5206_ == 0)
{
lean_object* v___x_5207_; 
lean_dec(v_next_5194_);
lean_dec_ref(v_leanOpts_5190_);
lean_dec_ref(v___y_5189_);
v___x_5207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5207_, 0, v_ws_5203_);
return v___x_5207_;
}
else
{
lean_object* v___x_5208_; lean_object* v___x_5209_; 
v___x_5208_ = lean_unsigned_to_nat(1u);
v___x_5209_ = lean_nat_add(v_next_5194_, v___x_5208_);
v_ws_5192_ = v_ws_5203_;
v_i_5193_ = v_next_5194_;
v_next_5194_ = v___x_5209_;
v___y_5195_ = v___y_5202_;
goto _start;
}
}
v___jp_5211_:
{
lean_object* v_ws_5214_; lean_object* v_depIdxs_5215_; 
v_ws_5214_ = lean_ctor_get(v_____x_5212_, 0);
lean_inc_ref(v_ws_5214_);
v_depIdxs_5215_ = lean_ctor_get(v_____x_5212_, 1);
lean_inc_ref(v_depIdxs_5215_);
lean_dec_ref(v_____x_5212_);
v_ws_5200_ = v_ws_5214_;
v_depIdxs_5201_ = v_depIdxs_5215_;
v___y_5202_ = v___y_5213_;
goto v___jp_5199_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg___boxed(lean_object* v___y_5257_, lean_object* v___y_5258_, lean_object* v_leanOpts_5259_, lean_object* v_reconfigure_5260_, lean_object* v_ws_5261_, lean_object* v_i_5262_, lean_object* v_next_5263_, lean_object* v___y_5264_, lean_object* v___y_5265_){
_start:
{
uint8_t v_reconfigure_boxed_5266_; lean_object* v_res_5267_; 
v_reconfigure_boxed_5266_ = lean_unbox(v_reconfigure_5260_);
v_res_5267_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_5257_, v___y_5258_, v_leanOpts_5259_, v_reconfigure_boxed_5266_, v_ws_5261_, v_i_5262_, v_next_5263_, v___y_5264_);
lean_dec_ref(v___y_5264_);
lean_dec(v___y_5257_);
return v_res_5267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(lean_object* v_as_5268_, size_t v_i_5269_, size_t v_stop_5270_, lean_object* v_b_5271_){
_start:
{
uint8_t v___x_5272_; 
v___x_5272_ = lean_usize_dec_eq(v_i_5269_, v_stop_5270_);
if (v___x_5272_ == 0)
{
lean_object* v___x_5273_; lean_object* v_name_5274_; lean_object* v___x_5275_; size_t v___x_5276_; size_t v___x_5277_; 
v___x_5273_ = lean_array_uget_borrowed(v_as_5268_, v_i_5269_);
v_name_5274_ = lean_ctor_get(v___x_5273_, 0);
lean_inc(v___x_5273_);
lean_inc(v_name_5274_);
v___x_5275_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_5274_, v___x_5273_, v_b_5271_);
v___x_5276_ = ((size_t)1ULL);
v___x_5277_ = lean_usize_add(v_i_5269_, v___x_5276_);
v_i_5269_ = v___x_5277_;
v_b_5271_ = v___x_5275_;
goto _start;
}
else
{
return v_b_5271_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2___boxed(lean_object* v_as_5279_, lean_object* v_i_5280_, lean_object* v_stop_5281_, lean_object* v_b_5282_){
_start:
{
size_t v_i_boxed_5283_; size_t v_stop_boxed_5284_; lean_object* v_res_5285_; 
v_i_boxed_5283_ = lean_unbox_usize(v_i_5280_);
lean_dec(v_i_5280_);
v_stop_boxed_5284_ = lean_unbox_usize(v_stop_5281_);
lean_dec(v_stop_5281_);
v_res_5285_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(v_as_5279_, v_i_boxed_5283_, v_stop_boxed_5284_, v_b_5282_);
lean_dec_ref(v_as_5279_);
return v_res_5285_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(lean_object* v_as_5286_, size_t v_i_5287_, size_t v_stop_5288_, lean_object* v_b_5289_){
_start:
{
uint8_t v___x_5290_; 
v___x_5290_ = lean_usize_dec_eq(v_i_5287_, v_stop_5288_);
if (v___x_5290_ == 0)
{
lean_object* v___x_5291_; lean_object* v_name_5292_; lean_object* v___x_5293_; size_t v___x_5294_; size_t v___x_5295_; lean_object* v___x_5296_; 
v___x_5291_ = lean_array_uget_borrowed(v_as_5286_, v_i_5287_);
v_name_5292_ = lean_ctor_get(v___x_5291_, 0);
lean_inc(v___x_5291_);
lean_inc(v_name_5292_);
v___x_5293_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_5292_, v___x_5291_, v_b_5289_);
v___x_5294_ = ((size_t)1ULL);
v___x_5295_ = lean_usize_add(v_i_5287_, v___x_5294_);
v___x_5296_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1_spec__2(v_as_5286_, v___x_5295_, v_stop_5288_, v___x_5293_);
return v___x_5296_;
}
else
{
return v_b_5289_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1___boxed(lean_object* v_as_5297_, lean_object* v_i_5298_, lean_object* v_stop_5299_, lean_object* v_b_5300_){
_start:
{
size_t v_i_boxed_5301_; size_t v_stop_boxed_5302_; lean_object* v_res_5303_; 
v_i_boxed_5301_ = lean_unbox_usize(v_i_5298_);
lean_dec(v_i_5298_);
v_stop_boxed_5302_ = lean_unbox_usize(v_stop_5299_);
lean_dec(v_stop_5299_);
v_res_5303_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_as_5297_, v_i_boxed_5301_, v_stop_boxed_5302_, v_b_5300_);
lean_dec_ref(v_as_5297_);
return v_res_5303_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_materializeDeps(lean_object* v_ws_5313_, lean_object* v_manifest_5314_, lean_object* v_leanOpts_5315_, uint8_t v_reconfigure_5316_, lean_object* v_overrides_5317_, lean_object* v_a_5318_){
_start:
{
lean_object* v___y_5321_; lean_object* v___y_5322_; lean_object* v___y_5323_; lean_object* v___y_5324_; lean_object* v___y_5325_; lean_object* v___y_5338_; lean_object* v___y_5339_; lean_object* v___y_5340_; lean_object* v___y_5341_; lean_object* v___y_5342_; lean_object* v___y_5343_; lean_object* v___y_5344_; lean_object* v___y_5352_; lean_object* v___y_5353_; lean_object* v___y_5354_; lean_object* v___y_5355_; lean_object* v___y_5356_; lean_object* v___y_5357_; lean_object* v___y_5358_; lean_object* v___y_5365_; lean_object* v___y_5366_; lean_object* v___y_5367_; lean_object* v___y_5368_; lean_object* v_packagesDir_x3f_5407_; lean_object* v_packages_5408_; lean_object* v___y_5410_; lean_object* v___y_5411_; lean_object* v___y_5420_; lean_object* v___x_5428_; lean_object* v___x_5429_; uint8_t v___x_5430_; 
v_packagesDir_x3f_5407_ = lean_ctor_get(v_manifest_5314_, 2);
lean_inc(v_packagesDir_x3f_5407_);
v_packages_5408_ = lean_ctor_get(v_manifest_5314_, 3);
lean_inc_ref(v_packages_5408_);
lean_dec_ref(v_manifest_5314_);
v___x_5428_ = lean_array_get_size(v_packages_5408_);
v___x_5429_ = lean_unsigned_to_nat(0u);
v___x_5430_ = lean_nat_dec_eq(v___x_5428_, v___x_5429_);
if (v___x_5430_ == 0)
{
lean_object* v_packages_5431_; lean_object* v___x_5432_; lean_object* v_config_5433_; lean_object* v_toWorkspaceConfig_5434_; lean_object* v___x_5435_; lean_object* v___x_5436_; lean_object* v___x_5437_; uint8_t v___x_5438_; 
v_packages_5431_ = lean_ctor_get(v_ws_5313_, 4);
v___x_5432_ = lean_array_fget_borrowed(v_packages_5431_, v___x_5429_);
v_config_5433_ = lean_ctor_get(v___x_5432_, 6);
v_toWorkspaceConfig_5434_ = lean_ctor_get(v_config_5433_, 0);
lean_inc_ref(v_toWorkspaceConfig_5434_);
v___x_5435_ = l_System_FilePath_normalize(v_toWorkspaceConfig_5434_);
v___x_5436_ = l_Lake_mkRelPathString(v___x_5435_);
v___x_5437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5437_, 0, v___x_5436_);
v___x_5438_ = l_instBEqOption_beq___at___00Lake_Workspace_materializeDeps_spec__2(v_packagesDir_x3f_5407_, v___x_5437_);
lean_dec_ref_known(v___x_5437_, 1);
if (v___x_5438_ == 0)
{
lean_object* v___x_5439_; lean_object* v___x_5440_; 
v___x_5439_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__4));
lean_inc_ref(v_a_5318_);
v___x_5440_ = lean_apply_2(v_a_5318_, v___x_5439_, lean_box(0));
v___y_5420_ = v_a_5318_;
goto v___jp_5419_;
}
else
{
v___y_5420_ = v_a_5318_;
goto v___jp_5419_;
}
}
else
{
v___y_5420_ = v_a_5318_;
goto v___jp_5419_;
}
v___jp_5320_:
{
lean_object* v___x_5326_; lean_object* v___x_5327_; 
v___x_5326_ = lean_array_get_size(v___y_5324_);
lean_dec_ref(v___y_5324_);
v___x_5327_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_5321_, v___y_5322_, v_leanOpts_5315_, v_reconfigure_5316_, v_ws_5313_, v___y_5323_, v___x_5326_, v___y_5325_);
lean_dec(v___y_5321_);
if (lean_obj_tag(v___x_5327_) == 0)
{
lean_object* v_a_5328_; lean_object* v___x_5330_; uint8_t v_isShared_5331_; uint8_t v_isSharedCheck_5336_; 
v_a_5328_ = lean_ctor_get(v___x_5327_, 0);
v_isSharedCheck_5336_ = !lean_is_exclusive(v___x_5327_);
if (v_isSharedCheck_5336_ == 0)
{
v___x_5330_ = v___x_5327_;
v_isShared_5331_ = v_isSharedCheck_5336_;
goto v_resetjp_5329_;
}
else
{
lean_inc(v_a_5328_);
lean_dec(v___x_5327_);
v___x_5330_ = lean_box(0);
v_isShared_5331_ = v_isSharedCheck_5336_;
goto v_resetjp_5329_;
}
v_resetjp_5329_:
{
lean_object* v___x_5332_; lean_object* v___x_5334_; 
v___x_5332_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_updateDepPkgs(v_a_5328_);
if (v_isShared_5331_ == 0)
{
lean_ctor_set(v___x_5330_, 0, v___x_5332_);
v___x_5334_ = v___x_5330_;
goto v_reusejp_5333_;
}
else
{
lean_object* v_reuseFailAlloc_5335_; 
v_reuseFailAlloc_5335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5335_, 0, v___x_5332_);
v___x_5334_ = v_reuseFailAlloc_5335_;
goto v_reusejp_5333_;
}
v_reusejp_5333_:
{
return v___x_5334_;
}
}
}
else
{
return v___x_5327_;
}
}
v___jp_5337_:
{
if (lean_obj_tag(v___y_5344_) == 0)
{
lean_dec_ref(v___y_5342_);
v___y_5321_ = v___y_5344_;
v___y_5322_ = v___y_5339_;
v___y_5323_ = v___y_5341_;
v___y_5324_ = v___y_5340_;
v___y_5325_ = v___y_5343_;
goto v___jp_5320_;
}
else
{
lean_object* v___x_5345_; uint8_t v___x_5346_; 
v___x_5345_ = lean_array_get_size(v___y_5342_);
lean_dec_ref(v___y_5342_);
v___x_5346_ = lean_nat_dec_eq(v___x_5345_, v___y_5338_);
if (v___x_5346_ == 0)
{
lean_object* v___x_5347_; lean_object* v___x_5348_; lean_object* v___x_5349_; lean_object* v___x_5350_; 
lean_dec(v___y_5341_);
lean_dec_ref(v___y_5340_);
lean_dec_ref(v___y_5339_);
lean_dec_ref(v_leanOpts_5315_);
lean_dec_ref(v_ws_5313_);
v___x_5347_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__1));
lean_inc_ref(v___y_5343_);
v___x_5348_ = lean_apply_2(v___y_5343_, v___x_5347_, lean_box(0));
v___x_5349_ = lean_box(0);
v___x_5350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5350_, 0, v___x_5349_);
return v___x_5350_;
}
else
{
v___y_5321_ = v___y_5344_;
v___y_5322_ = v___y_5339_;
v___y_5323_ = v___y_5341_;
v___y_5324_ = v___y_5340_;
v___y_5325_ = v___y_5343_;
goto v___jp_5320_;
}
}
}
v___jp_5351_:
{
lean_object* v___x_5359_; uint8_t v___x_5360_; 
v___x_5359_ = lean_array_get_size(v_overrides_5317_);
v___x_5360_ = lean_nat_dec_lt(v___y_5353_, v___x_5359_);
if (v___x_5360_ == 0)
{
v___y_5338_ = v___y_5353_;
v___y_5339_ = v___y_5352_;
v___y_5340_ = v___y_5355_;
v___y_5341_ = v___y_5354_;
v___y_5342_ = v___y_5357_;
v___y_5343_ = v___y_5356_;
v___y_5344_ = v___y_5358_;
goto v___jp_5337_;
}
else
{
size_t v___x_5361_; size_t v___x_5362_; lean_object* v___x_5363_; 
v___x_5361_ = ((size_t)0ULL);
v___x_5362_ = lean_usize_of_nat(v___x_5359_);
v___x_5363_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_overrides_5317_, v___x_5361_, v___x_5362_, v___y_5358_);
v___y_5338_ = v___y_5353_;
v___y_5339_ = v___y_5352_;
v___y_5340_ = v___y_5355_;
v___y_5341_ = v___y_5354_;
v___y_5342_ = v___y_5357_;
v___y_5343_ = v___y_5356_;
v___y_5344_ = v___x_5363_;
goto v___jp_5337_;
}
}
v___jp_5364_:
{
lean_object* v_packages_5369_; lean_object* v___x_5370_; lean_object* v_wsIdx_5371_; lean_object* v_dir_5372_; lean_object* v_depConfigs_5373_; lean_object* v___x_5374_; 
v_packages_5369_ = lean_ctor_get(v_ws_5313_, 4);
v___x_5370_ = lean_array_fget_borrowed(v_packages_5369_, v___y_5366_);
v_wsIdx_5371_ = lean_ctor_get(v___x_5370_, 0);
v_dir_5372_ = lean_ctor_get(v___x_5370_, 4);
v_depConfigs_5373_ = lean_ctor_get(v___x_5370_, 12);
v___x_5374_ = l___private_Lake_Load_Resolve_0__Lake_validateManifest(v___y_5368_, v_depConfigs_5373_, v___y_5367_);
if (lean_obj_tag(v___x_5374_) == 0)
{
lean_object* v___x_5375_; lean_object* v___x_5376_; lean_object* v___x_5377_; lean_object* v___x_5378_; lean_object* v___x_5379_; 
lean_dec_ref_known(v___x_5374_, 1);
v___x_5375_ = l_Lake_defaultLakeDir;
lean_inc_ref(v_dir_5372_);
v___x_5376_ = l_Lake_joinRelative(v_dir_5372_, v___x_5375_);
v___x_5377_ = ((lean_object*)(l_Lake_Workspace_materializeDeps___closed__2));
v___x_5378_ = l_Lake_joinRelative(v___x_5376_, v___x_5377_);
v___x_5379_ = l_Lake_Manifest_tryLoadEntries(v___x_5378_);
if (lean_obj_tag(v___x_5379_) == 0)
{
lean_object* v_a_5380_; lean_object* v___x_5381_; uint8_t v___x_5382_; 
v_a_5380_ = lean_ctor_get(v___x_5379_, 0);
lean_inc(v_a_5380_);
lean_dec_ref_known(v___x_5379_, 1);
v___x_5381_ = lean_array_get_size(v_a_5380_);
v___x_5382_ = lean_nat_dec_lt(v___y_5366_, v___x_5381_);
if (v___x_5382_ == 0)
{
lean_dec(v_a_5380_);
lean_inc_ref(v_depConfigs_5373_);
lean_inc_ref(v_packages_5369_);
lean_inc(v_wsIdx_5371_);
v___y_5352_ = v___y_5365_;
v___y_5353_ = v___y_5366_;
v___y_5354_ = v_wsIdx_5371_;
v___y_5355_ = v_packages_5369_;
v___y_5356_ = v___y_5367_;
v___y_5357_ = v_depConfigs_5373_;
v___y_5358_ = v___y_5368_;
goto v___jp_5351_;
}
else
{
size_t v___x_5383_; size_t v___x_5384_; lean_object* v___x_5385_; 
v___x_5383_ = ((size_t)0ULL);
v___x_5384_ = lean_usize_of_nat(v___x_5381_);
v___x_5385_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_a_5380_, v___x_5383_, v___x_5384_, v___y_5368_);
lean_dec(v_a_5380_);
lean_inc_ref(v_depConfigs_5373_);
lean_inc_ref(v_packages_5369_);
lean_inc(v_wsIdx_5371_);
v___y_5352_ = v___y_5365_;
v___y_5353_ = v___y_5366_;
v___y_5354_ = v_wsIdx_5371_;
v___y_5355_ = v_packages_5369_;
v___y_5356_ = v___y_5367_;
v___y_5357_ = v_depConfigs_5373_;
v___y_5358_ = v___x_5385_;
goto v___jp_5351_;
}
}
else
{
lean_object* v_a_5386_; lean_object* v___x_5388_; uint8_t v_isShared_5389_; uint8_t v_isSharedCheck_5398_; 
lean_dec(v___y_5368_);
lean_dec_ref(v___y_5365_);
lean_dec_ref(v_leanOpts_5315_);
lean_dec_ref(v_ws_5313_);
v_a_5386_ = lean_ctor_get(v___x_5379_, 0);
v_isSharedCheck_5398_ = !lean_is_exclusive(v___x_5379_);
if (v_isSharedCheck_5398_ == 0)
{
v___x_5388_ = v___x_5379_;
v_isShared_5389_ = v_isSharedCheck_5398_;
goto v_resetjp_5387_;
}
else
{
lean_inc(v_a_5386_);
lean_dec(v___x_5379_);
v___x_5388_ = lean_box(0);
v_isShared_5389_ = v_isSharedCheck_5398_;
goto v_resetjp_5387_;
}
v_resetjp_5387_:
{
lean_object* v___x_5390_; uint8_t v___x_5391_; lean_object* v___x_5392_; lean_object* v___x_5393_; lean_object* v___x_5394_; lean_object* v___x_5396_; 
v___x_5390_ = lean_io_error_to_string(v_a_5386_);
v___x_5391_ = 3;
v___x_5392_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5392_, 0, v___x_5390_);
lean_ctor_set_uint8(v___x_5392_, sizeof(void*)*1, v___x_5391_);
lean_inc_ref(v___y_5367_);
v___x_5393_ = lean_apply_2(v___y_5367_, v___x_5392_, lean_box(0));
v___x_5394_ = lean_box(0);
if (v_isShared_5389_ == 0)
{
lean_ctor_set(v___x_5388_, 0, v___x_5394_);
v___x_5396_ = v___x_5388_;
goto v_reusejp_5395_;
}
else
{
lean_object* v_reuseFailAlloc_5397_; 
v_reuseFailAlloc_5397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5397_, 0, v___x_5394_);
v___x_5396_ = v_reuseFailAlloc_5397_;
goto v_reusejp_5395_;
}
v_reusejp_5395_:
{
return v___x_5396_;
}
}
}
}
else
{
lean_object* v_a_5399_; lean_object* v___x_5401_; uint8_t v_isShared_5402_; uint8_t v_isSharedCheck_5406_; 
lean_dec(v___y_5368_);
lean_dec_ref(v___y_5365_);
lean_dec_ref(v_leanOpts_5315_);
lean_dec_ref(v_ws_5313_);
v_a_5399_ = lean_ctor_get(v___x_5374_, 0);
v_isSharedCheck_5406_ = !lean_is_exclusive(v___x_5374_);
if (v_isSharedCheck_5406_ == 0)
{
v___x_5401_ = v___x_5374_;
v_isShared_5402_ = v_isSharedCheck_5406_;
goto v_resetjp_5400_;
}
else
{
lean_inc(v_a_5399_);
lean_dec(v___x_5374_);
v___x_5401_ = lean_box(0);
v_isShared_5402_ = v_isSharedCheck_5406_;
goto v_resetjp_5400_;
}
v_resetjp_5400_:
{
lean_object* v___x_5404_; 
if (v_isShared_5402_ == 0)
{
v___x_5404_ = v___x_5401_;
goto v_reusejp_5403_;
}
else
{
lean_object* v_reuseFailAlloc_5405_; 
v_reuseFailAlloc_5405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5405_, 0, v_a_5399_);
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
v___jp_5409_:
{
lean_object* v_pkgEntries_5412_; lean_object* v___x_5413_; lean_object* v___x_5414_; uint8_t v___x_5415_; 
v_pkgEntries_5412_ = lean_box(1);
v___x_5413_ = lean_unsigned_to_nat(0u);
v___x_5414_ = lean_array_get_size(v_packages_5408_);
v___x_5415_ = lean_nat_dec_lt(v___x_5413_, v___x_5414_);
if (v___x_5415_ == 0)
{
lean_dec_ref(v_packages_5408_);
v___y_5365_ = v___y_5411_;
v___y_5366_ = v___x_5413_;
v___y_5367_ = v___y_5410_;
v___y_5368_ = v_pkgEntries_5412_;
goto v___jp_5364_;
}
else
{
size_t v___x_5416_; size_t v___x_5417_; lean_object* v___x_5418_; 
v___x_5416_ = ((size_t)0ULL);
v___x_5417_ = lean_usize_of_nat(v___x_5414_);
v___x_5418_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Workspace_materializeDeps_spec__1(v_packages_5408_, v___x_5416_, v___x_5417_, v_pkgEntries_5412_);
lean_dec_ref(v_packages_5408_);
v___y_5365_ = v___y_5411_;
v___y_5366_ = v___x_5413_;
v___y_5367_ = v___y_5410_;
v___y_5368_ = v___x_5418_;
goto v___jp_5364_;
}
}
v___jp_5419_:
{
if (lean_obj_tag(v_packagesDir_x3f_5407_) == 0)
{
lean_object* v_packages_5421_; lean_object* v___x_5422_; lean_object* v___x_5423_; lean_object* v_config_5424_; lean_object* v_toWorkspaceConfig_5425_; lean_object* v___x_5426_; 
v_packages_5421_ = lean_ctor_get(v_ws_5313_, 4);
v___x_5422_ = lean_unsigned_to_nat(0u);
v___x_5423_ = lean_array_fget_borrowed(v_packages_5421_, v___x_5422_);
v_config_5424_ = lean_ctor_get(v___x_5423_, 6);
v_toWorkspaceConfig_5425_ = lean_ctor_get(v_config_5424_, 0);
lean_inc_ref(v_toWorkspaceConfig_5425_);
v___x_5426_ = l_System_FilePath_normalize(v_toWorkspaceConfig_5425_);
v___y_5410_ = v___y_5420_;
v___y_5411_ = v___x_5426_;
goto v___jp_5409_;
}
else
{
lean_object* v_val_5427_; 
v_val_5427_ = lean_ctor_get(v_packagesDir_x3f_5407_, 0);
lean_inc(v_val_5427_);
lean_dec_ref_known(v_packagesDir_x3f_5407_, 1);
v___y_5410_ = v___y_5420_;
v___y_5411_ = v_val_5427_;
goto v___jp_5409_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_materializeDeps___boxed(lean_object* v_ws_5441_, lean_object* v_manifest_5442_, lean_object* v_leanOpts_5443_, lean_object* v_reconfigure_5444_, lean_object* v_overrides_5445_, lean_object* v_a_5446_, lean_object* v_a_5447_){
_start:
{
uint8_t v_reconfigure_boxed_5448_; lean_object* v_res_5449_; 
v_reconfigure_boxed_5448_ = lean_unbox(v_reconfigure_5444_);
v_res_5449_ = l_Lake_Workspace_materializeDeps(v_ws_5441_, v_manifest_5442_, v_leanOpts_5443_, v_reconfigure_boxed_5448_, v_overrides_5445_, v_a_5446_);
lean_dec_ref(v_a_5446_);
lean_dec_ref(v_overrides_5445_);
return v_res_5449_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0(lean_object* v___y_5450_, lean_object* v___y_5451_, lean_object* v_leanOpts_5452_, uint8_t v_reconfigure_5453_, lean_object* v_ws_5454_, lean_object* v_i_5455_, lean_object* v_i__lt_5456_, lean_object* v_next_5457_, lean_object* v_lt__next_5458_, lean_object* v___y_5459_){
_start:
{
lean_object* v___x_5461_; 
v___x_5461_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___redArg(v___y_5450_, v___y_5451_, v_leanOpts_5452_, v_reconfigure_5453_, v_ws_5454_, v_i_5455_, v_next_5457_, v___y_5459_);
return v___x_5461_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0___boxed(lean_object* v___y_5462_, lean_object* v___y_5463_, lean_object* v_leanOpts_5464_, lean_object* v_reconfigure_5465_, lean_object* v_ws_5466_, lean_object* v_i_5467_, lean_object* v_i__lt_5468_, lean_object* v_next_5469_, lean_object* v_lt__next_5470_, lean_object* v___y_5471_, lean_object* v___y_5472_){
_start:
{
uint8_t v_reconfigure_boxed_5473_; lean_object* v_res_5474_; 
v_reconfigure_boxed_5473_ = lean_unbox(v_reconfigure_5465_);
v_res_5474_ = l___private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0(v___y_5462_, v___y_5463_, v_leanOpts_5464_, v_reconfigure_boxed_5473_, v_ws_5466_, v_i_5467_, v_i__lt_5468_, v_next_5469_, v_lt__next_5470_, v___y_5471_);
lean_dec_ref(v___y_5471_);
lean_dec(v___y_5462_);
return v_res_5474_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2(lean_object* v_start_5475_, lean_object* v_pkg_5476_, lean_object* v___y_5477_, lean_object* v___y_5478_, lean_object* v_leanOpts_5479_, uint8_t v_reconfigure_5480_, lean_object* v_as_5481_, size_t v_i_5482_, size_t v_stop_5483_, lean_object* v_b_5484_, lean_object* v___y_5485_){
_start:
{
lean_object* v___x_5487_; 
v___x_5487_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___redArg(v_pkg_5476_, v___y_5477_, v___y_5478_, v_leanOpts_5479_, v_reconfigure_5480_, v_as_5481_, v_i_5482_, v_stop_5483_, v_b_5484_, v___y_5485_);
return v___x_5487_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2___boxed(lean_object* v_start_5488_, lean_object* v_pkg_5489_, lean_object* v___y_5490_, lean_object* v___y_5491_, lean_object* v_leanOpts_5492_, lean_object* v_reconfigure_5493_, lean_object* v_as_5494_, lean_object* v_i_5495_, lean_object* v_stop_5496_, lean_object* v_b_5497_, lean_object* v___y_5498_, lean_object* v___y_5499_){
_start:
{
uint8_t v_reconfigure_boxed_5500_; size_t v_i_boxed_5501_; size_t v_stop_boxed_5502_; lean_object* v_res_5503_; 
v_reconfigure_boxed_5500_ = lean_unbox(v_reconfigure_5493_);
v_i_boxed_5501_ = lean_unbox_usize(v_i_5495_);
lean_dec(v_i_5495_);
v_stop_boxed_5502_ = lean_unbox_usize(v_stop_5496_);
lean_dec(v_stop_5496_);
v_res_5503_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lake_Load_Resolve_0__Lake_Workspace_resolveDepsCore_go___at___00Lake_Workspace_materializeDeps_spec__0_spec__0_spec__2(v_start_5488_, v_pkg_5489_, v___y_5490_, v___y_5491_, v_leanOpts_5492_, v_reconfigure_boxed_5500_, v_as_5494_, v_i_boxed_5501_, v_stop_boxed_5502_, v_b_5497_, v___y_5498_);
lean_dec_ref(v___y_5498_);
lean_dec_ref(v_as_5494_);
lean_dec(v___y_5490_);
lean_dec(v_start_5488_);
return v_res_5503_;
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
