// Lean compiler output
// Module: Lake.Load.Materialize
// Imports: public import Lake.Config.Env public import Lake.Load.Manifest public import Lake.Config.Package import Lake.Util.Git import Lake.Util.IO import Lake.Reservoir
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
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
extern lean_object* l_Lake_defaultConfigFile;
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
extern lean_object* l_Lake_defaultManifestFile;
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lake_Manifest_load(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lake_resolvePath(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lake_GitRepo_gcAuto(lean_object*, lean_object*);
lean_object* l_Lake_GitRepo_pruneRemote(lean_object*, lean_object*, lean_object*);
uint8_t l_Lake_GitRepo_hasNoDiff(lean_object*);
lean_object* l_Lake_GitRepo_clean(lean_object*, lean_object*);
lean_object* l_instDecidableEqString___boxed(lean_object*, lean_object*);
uint8_t l_Option_instDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_GitRepo_checkoutDetach(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_GitRepo_resolveRevision_x3f(lean_object*, lean_object*);
lean_object* l_Lake_GitRepo_fetchRevision_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_GitRepo_addRemote(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lake_GitRev_isFullSha1(lean_object*);
lean_object* l_Lake_GitRepo_findCommit_x3f(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lake_GitRepo_setRemoteUrl(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_IO_FS_createDirAll(lean_object*);
lean_object* l_Lake_GitRepo_quietInit(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lake_GitRepo_getRemoteUrl_x3f(lean_object*, lean_object*);
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
uint8_t l_System_FilePath_pathExists(lean_object*);
extern lean_object* l_Lake_Git_defaultRemote;
extern lean_object* l_Lake_Git_upstreamBranch;
lean_object* l_Lake_GitRepo_getHeadRevision(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
struct lean_results_1 l_Lake_removeDirAllIfExists(lean_object*);
struct lean_results_1 l_Lake_copyDirAll(lean_object*, lean_object*);
lean_object* l_Lake_Git_filterUrl_x3f(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t l_Lake_VerRange_test(lean_object*, lean_object*);
lean_object* l_Lake_StdVer_toString(lean_object*);
lean_object* l_String_quote(lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_RegistryPkg_gitSrc_x3f(lean_object*);
lean_object* l_Lake_Reservoir_fetchPkgVersions(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_Reservoir_fetchPkg_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
extern lean_object* l_Lake_instInhabitedPackageEntry_default;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = ": failed to resolve path:\n  "};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__0 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__0_value;
static const lean_closure_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__1 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__1_value;
static lean_once_cell_t l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__2;
static lean_once_cell_t l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3;
static const lean_array_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4_value;
static lean_once_cell_t l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__5;
static lean_once_cell_t l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6;
static lean_once_cell_t l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = ": repository has local changes:\n  "};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___closed__0 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = ": checking out revision '"};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__0 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__0_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__1 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HEAD"};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__0 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__0_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = ": failed to fetch the package revision\n  "};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__1 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__1_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "\nfrom the Git repository at\n  "};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__2 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__2_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = ": fetching revision '"};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__3 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__3_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "' from "};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__4 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__4_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = ": remote URL changed\n  old: "};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__5 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__5_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\n  new: "};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__6 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__6_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = ": materializing new dependency"};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__7 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__7_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = ".git"};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__8 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_instInhabitedMaterializedDep_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_instInhabitedMaterializedDep_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedMaterializedDep_default___closed__0_value;
static const lean_string_object l_Lake_instInhabitedMaterializedDep_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "(`Inhabited.default` for `IO.Error`)"};
static const lean_object* l_Lake_instInhabitedMaterializedDep_default___closed__1 = (const lean_object*)&l_Lake_instInhabitedMaterializedDep_default___closed__1_value;
static const lean_ctor_object l_Lake_instInhabitedMaterializedDep_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Lake_instInhabitedMaterializedDep_default___closed__1_value)}};
static const lean_object* l_Lake_instInhabitedMaterializedDep_default___closed__2 = (const lean_object*)&l_Lake_instInhabitedMaterializedDep_default___closed__2_value;
static const lean_ctor_object l_Lake_instInhabitedMaterializedDep_default___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instInhabitedMaterializedDep_default___closed__2_value)}};
static const lean_object* l_Lake_instInhabitedMaterializedDep_default___closed__3 = (const lean_object*)&l_Lake_instInhabitedMaterializedDep_default___closed__3_value;
static lean_once_cell_t l_Lake_instInhabitedMaterializedDep_default___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instInhabitedMaterializedDep_default___closed__4;
LEAN_EXPORT lean_object* l_Lake_instInhabitedMaterializedDep_default;
LEAN_EXPORT lean_object* l_Lake_instInhabitedMaterializedDep;
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_name(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_name___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_prettyName(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_scope(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_scope___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_relManifestFile_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_relManifestFile_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_relManifestFile(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_relManifestFile___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_manifestFile(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_relConfigFile(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_relConfigFile___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_configFile(lean_object*);
LEAN_EXPORT uint8_t l_Lake_MaterializedDep_fixedToolchain(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_fixedToolchain___boxed(lean_object*);
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__0 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__0_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 158, .m_capacity = 158, .m_length = 157, .m_data = ": package not found on Reservoir.\n\n  If the package is on GitHub, you can add a Git source. For example:\n\n    require ...\n      from git \"https://github.com/"};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__1 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__1_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\""};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__2 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__2_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = "\n\n  or, if using TOML:\n\n    [[require]]\n    git = \"https://github.com/"};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__3 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__3_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "\n    ...\n"};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__4 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__4_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " @ "};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__5 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__5_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "\n    rev = "};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__6 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__6_value;
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "\n    version = "};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__7 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__7_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_mkPath(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_mkPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = ": package directory not found: "};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep___closed__0 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___at___00__private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___at___00__private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit___at___00Lake_Dependency_materialize_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit___at___00Lake_Dependency_materialize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Dependency_materialize_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Dependency_materialize_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Dependency_materialize_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Dependency_materialize_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Dependency_materialize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Dependency_materialize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = ": Git source not found on Reservoir"};
static const lean_object* l_Lake_Dependency_materialize___closed__0 = (const lean_object*)&l_Lake_Dependency_materialize___closed__0_value;
static const lean_string_object l_Lake_Dependency_materialize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = ": version `"};
static const lean_object* l_Lake_Dependency_materialize___closed__1 = (const lean_object*)&l_Lake_Dependency_materialize___closed__1_value;
static const lean_string_object l_Lake_Dependency_materialize___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "` not found on Reservoir"};
static const lean_object* l_Lake_Dependency_materialize___closed__2 = (const lean_object*)&l_Lake_Dependency_materialize___closed__2_value;
static const lean_string_object l_Lake_Dependency_materialize___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 96, .m_capacity = 96, .m_length = 95, .m_data = ": could not fetch package versions: this may be a transient error or a bug in Lake or Reservoir"};
static const lean_object* l_Lake_Dependency_materialize___closed__3 = (const lean_object*)&l_Lake_Dependency_materialize___closed__3_value;
static const lean_string_object l_Lake_Dependency_materialize___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = ": using version `"};
static const lean_object* l_Lake_Dependency_materialize___closed__4 = (const lean_object*)&l_Lake_Dependency_materialize___closed__4_value;
static const lean_string_object l_Lake_Dependency_materialize___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "` at revision `"};
static const lean_object* l_Lake_Dependency_materialize___closed__5 = (const lean_object*)&l_Lake_Dependency_materialize___closed__5_value;
static const lean_string_object l_Lake_Dependency_materialize___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lake_Dependency_materialize___closed__6 = (const lean_object*)&l_Lake_Dependency_materialize___closed__6_value;
static const lean_string_object l_Lake_Dependency_materialize___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 93, .m_capacity = 93, .m_length = 92, .m_data = ": could not materialize package: this may be a transient error or a bug in Lake or Reservoir"};
static const lean_object* l_Lake_Dependency_materialize___closed__7 = (const lean_object*)&l_Lake_Dependency_materialize___closed__7_value;
static const lean_string_object l_Lake_Dependency_materialize___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 93, .m_capacity = 93, .m_length = 92, .m_data = ": ill-formed dependency: dependency is missing a source and is missing a scope for Reservoir"};
static const lean_object* l_Lake_Dependency_materialize___closed__8 = (const lean_object*)&l_Lake_Dependency_materialize___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Dependency_materialize(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Dependency_materialize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lake_Load_Materialize_0__Lake_PackageEntry_materialize_mkDep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 11}, .m_objs = {((lean_object*)&l_Lake_instInhabitedMaterializedDep_default___closed__0_value),((lean_object*)&l_Lake_instInhabitedMaterializedDep_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_PackageEntry_materialize_mkDep___closed__0 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_PackageEntry_materialize_mkDep___closed__0_value;
static const lean_ctor_object l___private_Lake_Load_Materialize_0__Lake_PackageEntry_materialize_mkDep___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Materialize_0__Lake_PackageEntry_materialize_mkDep___closed__0_value)}};
static const lean_object* l___private_Lake_Load_Materialize_0__Lake_PackageEntry_materialize_mkDep___closed__1 = (const lean_object*)&l___private_Lake_Load_Materialize_0__Lake_PackageEntry_materialize_mkDep___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_PackageEntry_materialize_mkDep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_PackageEntry_materialize_mkDep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lake_PackageEntry_materialize_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lake_PackageEntry_materialize_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_PackageEntry_materialize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntry_materialize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lake_PackageEntry_materialize_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lake_PackageEntry_materialize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___lam__0(lean_object* v_x_1_, lean_object* v___y_2_, lean_object* v___y_3_){
_start:
{
lean_object* v___x_5_; uint8_t v_tag_6_; 
lean_inc_ref(v___y_3_);
v___x_5_ = lean_apply_2(v___y_3_, v___y_2_, lean_box(0));
v_tag_6_ = 0;
struct lean_results_1 _res = {v___x_5_, v_tag_6_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___lam__0___boxed(lean_object* v_x_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_res_11_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___lam__0(v_x_7_, v___y_8_, v___y_9_);
v_res_11_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_11_, 0, _res.v0);
}
lean_dec_ref(v___y_9_);
return v_res_11_;
}
}
static lean_object* _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__2(void){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_instMonadEIO___redArg();
return v___x_14_;
}
}
static lean_object* _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3(void){
_start:
{
lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_15_ = lean_obj_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__2, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__2_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__2);
v___x_16_ = l_ReaderT_instMonad___redArg(v___x_15_);
return v___x_16_;
}
}
static lean_object* _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__5(void){
_start:
{
lean_object* v___x_19_; lean_object* v___x_20_; 
v___x_19_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_20_ = lean_array_get_size(v___x_19_);
return v___x_20_;
}
}
static uint8_t _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6(void){
_start:
{
lean_object* v___x_21_; lean_object* v___x_22_; uint8_t v___x_23_; 
v___x_21_ = lean_obj_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__5, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__5_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__5);
v___x_22_ = lean_unsigned_to_nat(0u);
v___x_23_ = lean_nat_dec_lt(v___x_22_, v___x_21_);
return v___x_23_;
}
}
static size_t _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7(void){
_start:
{
lean_object* v___x_24_; size_t v___x_25_; 
v___x_24_ = lean_obj_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__5, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__5_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__5);
v___x_25_ = lean_usize_of_nat(v___x_24_);
return v___x_25_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl(lean_object* v_name_26_, lean_object* v_url_27_, lean_object* v_a_28_){
_start:
{
lean_object* v_a_31_; lean_object* v___f_42_; lean_object* v___y_44_; lean_object* v___y_45_; lean_object* v___y_46_; lean_object* v_val_47_; uint8_t v_a_58_; lean_object* v___x_68_; lean_object* v___x_69_; uint8_t v___x_70_; uint8_t v___x_71_; 
v___f_42_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__1));
v___x_68_ = lean_obj_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3);
v___x_69_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_70_ = l_System_FilePath_pathExists(v_url_27_);
v___x_71_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_71_ == 0)
{
v_a_58_ = v___x_70_;
goto v___jp_57_;
}
else
{
lean_object* v___x_72_; size_t v___x_73_; size_t v___x_74_; lean_object* v___x_1117__overap_75_; lean_object* v___x_76_; 
v___x_72_ = lean_box(0);
v___x_73_ = ((size_t)0ULL);
v___x_74_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
v___x_1117__overap_75_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_68_, v___f_42_, v___x_69_, v___x_73_, v___x_74_, v___x_72_);
lean_inc_ref(v_a_28_);
v___x_76_ = lean_apply_2(v___x_1117__overap_75_, v_a_28_, lean_box(0));
if (lean_ptr_tag(v___x_76_) == 0)
{
lean_dec_ref_known(v___x_76_, 1);
v_a_58_ = v___x_70_;
goto v___jp_57_;
}
else
{
lean_object* v_a_77_; uint8_t v_tag_78_; 
lean_dec_ref(v_url_27_);
lean_dec_ref(v_name_26_);
v_a_77_ = lean_ctor_get(v___x_76_, 0);
lean_inc(v_a_77_);
lean_dec_ref_known(v___x_76_, 1);
v_tag_78_ = 1;
struct lean_results_1 _res = {v_a_77_, v_tag_78_};
return _res;
}
}
v___jp_30_:
{
if (lean_obj_tag(v_a_31_) == 1)
{
lean_object* v_val_32_; uint8_t v_tag_33_; 
lean_dec_ref(v_url_27_);
lean_dec_ref(v_name_26_);
v_val_32_ = lean_ctor_get(v_a_31_, 0);
lean_inc(v_val_32_);
lean_dec_ref_known(v_a_31_, 1);
v_tag_33_ = 0;
struct lean_results_1 _res = {v_val_32_, v_tag_33_};
return _res;
}
else
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; uint8_t v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; uint8_t v_tag_41_; 
lean_dec(v_a_31_);
v___x_34_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__0));
v___x_35_ = lean_string_append(v_name_26_, v___x_34_);
v___x_36_ = lean_string_append(v___x_35_, v_url_27_);
lean_dec_ref(v_url_27_);
v___x_37_ = 3;
v___x_38_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_38_, 0, v___x_36_);
lean_ctor_set_uint8(v___x_38_, sizeof(void*)*1, v___x_37_);
lean_inc_ref(v_a_28_);
v___x_39_ = lean_apply_2(v_a_28_, v___x_38_, lean_box(0));
v___x_40_ = lean_box(0);
v_tag_41_ = 1;
struct lean_results_1 _res = {v___x_40_, v_tag_41_};
return _res;
}
}
v___jp_43_:
{
lean_object* v___x_48_; uint8_t v___x_49_; 
v___x_48_ = lean_array_get_size(v___y_45_);
v___x_49_ = lean_nat_dec_lt(v___y_44_, v___x_48_);
if (v___x_49_ == 0)
{
v_a_31_ = v_val_47_;
goto v___jp_30_;
}
else
{
lean_object* v___x_50_; size_t v___x_51_; size_t v___x_52_; lean_object* v___x_1394__overap_53_; lean_object* v___x_54_; 
v___x_50_ = lean_box(0);
v___x_51_ = ((size_t)0ULL);
v___x_52_ = lean_usize_of_nat(v___x_48_);
lean_inc_ref(v___y_45_);
lean_inc_ref(v___y_46_);
v___x_1394__overap_53_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___y_46_, v___f_42_, v___y_45_, v___x_51_, v___x_52_, v___x_50_);
lean_inc_ref(v_a_28_);
v___x_54_ = lean_apply_2(v___x_1394__overap_53_, v_a_28_, lean_box(0));
if (lean_ptr_tag(v___x_54_) == 0)
{
lean_dec_ref_known(v___x_54_, 1);
v_a_31_ = v_val_47_;
goto v___jp_30_;
}
else
{
lean_object* v_a_55_; uint8_t v_tag_56_; 
lean_dec(v_val_47_);
lean_dec_ref(v_url_27_);
lean_dec_ref(v_name_26_);
v_a_55_ = lean_ctor_get(v___x_54_, 0);
lean_inc(v_a_55_);
lean_dec_ref_known(v___x_54_, 1);
v_tag_56_ = 1;
struct lean_results_1 _res = {v_a_55_, v_tag_56_};
return _res;
}
}
}
v___jp_57_:
{
if (v_a_58_ == 0)
{
uint8_t v_tag_59_; 
lean_dec_ref(v_name_26_);
v_tag_59_ = 0;
struct lean_results_1 _res = {v_url_27_, v_tag_59_};
return _res;
}
else
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; uint8_t v___x_65_; 
v___x_60_ = lean_obj_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3);
v___x_61_ = lean_unsigned_to_nat(0u);
v___x_62_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_url_27_);
v___x_63_ = l_Lake_resolvePath(v_url_27_);
v___x_64_ = lean_string_utf8_byte_size(v___x_63_);
v___x_65_ = lean_nat_dec_eq(v___x_64_, v___x_61_);
if (v___x_65_ == 0)
{
lean_object* v___x_66_; 
v___x_66_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_66_, 0, v___x_63_);
v___y_44_ = v___x_61_;
v___y_45_ = v___x_62_;
v___y_46_ = v___x_60_;
v_val_47_ = v___x_66_;
goto v___jp_43_;
}
else
{
lean_object* v___x_67_; 
lean_dec_ref(v___x_63_);
v___x_67_ = lean_box(0);
v___y_44_ = v___x_61_;
v___y_45_ = v___x_62_;
v___y_46_ = v___x_60_;
v_val_47_ = v___x_67_;
goto v___jp_43_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___boxed(lean_object* v_name_79_, lean_object* v_url_80_, lean_object* v_a_81_, lean_object* v_a_82_){
_start:
{
lean_object* v_res_83_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl(v_name_79_, v_url_80_, v_a_81_);
v_res_83_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_83_, 0, _res.v0);
}
lean_dec_ref(v_a_81_);
return v_res_83_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff(lean_object* v_name_85_, lean_object* v_repo_86_, lean_object* v_a_87_){
_start:
{
uint8_t v_a_90_; lean_object* v___f_100_; lean_object* v___x_101_; lean_object* v___x_102_; uint8_t v_val_104_; uint8_t v___x_111_; 
v___f_100_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__1));
v___x_101_ = lean_obj_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3);
v___x_102_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_86_);
v___x_111_ = l_Lake_GitRepo_hasNoDiff(v_repo_86_);
if (v___x_111_ == 0)
{
uint8_t v___x_112_; 
v___x_112_ = 1;
v_val_104_ = v___x_112_;
goto v___jp_103_;
}
else
{
uint8_t v___x_113_; 
v___x_113_ = 0;
v_val_104_ = v___x_113_;
goto v___jp_103_;
}
v___jp_89_:
{
if (v_a_90_ == 0)
{
lean_object* v___x_91_; uint8_t v_tag_92_; 
lean_dec_ref(v_repo_86_);
lean_dec_ref(v_name_85_);
v___x_91_ = lean_box(0);
v_tag_92_ = 0;
struct lean_results_1 _res = {v___x_91_, v_tag_92_};
return _res;
}
else
{
lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; uint8_t v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; uint8_t v_tag_99_; 
v___x_93_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___closed__0));
v___x_94_ = lean_string_append(v_name_85_, v___x_93_);
v___x_95_ = lean_string_append(v___x_94_, v_repo_86_);
lean_dec_ref(v_repo_86_);
v___x_96_ = 2;
v___x_97_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_97_, 0, v___x_95_);
lean_ctor_set_uint8(v___x_97_, sizeof(void*)*1, v___x_96_);
lean_inc_ref(v_a_87_);
v___x_98_ = lean_apply_2(v_a_87_, v___x_97_, lean_box(0));
v_tag_99_ = 0;
struct lean_results_1 _res = {v___x_98_, v_tag_99_};
return _res;
}
}
v___jp_103_:
{
uint8_t v___x_105_; 
v___x_105_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_105_ == 0)
{
v_a_90_ = v_val_104_;
goto v___jp_89_;
}
else
{
lean_object* v___x_106_; size_t v___x_107_; size_t v___x_108_; lean_object* v___x_678__overap_109_; lean_object* v___x_110_; 
v___x_106_ = lean_box(0);
v___x_107_ = ((size_t)0ULL);
v___x_108_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
v___x_678__overap_109_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_101_, v___f_100_, v___x_102_, v___x_107_, v___x_108_, v___x_106_);
lean_inc_ref(v_a_87_);
v___x_110_ = lean_apply_2(v___x_678__overap_109_, v_a_87_, lean_box(0));
if (lean_ptr_tag(v___x_110_) == 0)
{
lean_dec_ref_known(v___x_110_, 1);
v_a_90_ = v_val_104_;
goto v___jp_89_;
}
else
{
lean_dec_ref(v_repo_86_);
lean_dec_ref(v_name_85_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_110_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_110_);
lean_dec_ref(v___x_110_);
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___boxed(lean_object* v_name_114_, lean_object* v_repo_115_, lean_object* v_a_116_, lean_object* v_a_117_){
_start:
{
lean_object* v_res_118_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff(v_name_114_, v_repo_115_, v_a_116_);
v_res_118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_118_, 0, _res.v0);
}
lean_dec_ref(v_a_116_);
return v_res_118_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout(lean_object* v_name_121_, lean_object* v_repo_122_, lean_object* v_rev_123_, lean_object* v_a_124_){
_start:
{
uint8_t v_a_127_; lean_object* v___f_137_; lean_object* v___y_139_; lean_object* v___y_140_; lean_object* v___y_141_; uint8_t v_val_142_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; uint8_t v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; 
v___f_137_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__1));
v___x_181_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__0));
lean_inc_ref(v_name_121_);
v___x_182_ = lean_string_append(v_name_121_, v___x_181_);
v___x_183_ = lean_string_append(v___x_182_, v_rev_123_);
v___x_184_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__1));
v___x_185_ = lean_string_append(v___x_183_, v___x_184_);
v___x_186_ = 1;
v___x_187_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_187_, 0, v___x_185_);
lean_ctor_set_uint8(v___x_187_, sizeof(void*)*1, v___x_186_);
lean_inc_ref(v_a_124_);
v___x_188_ = lean_apply_2(v_a_124_, v___x_187_, lean_box(0));
v___x_189_ = lean_obj_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3);
v___x_190_ = lean_unsigned_to_nat(0u);
v___x_191_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_122_);
v___x_192_ = l_Lake_GitRepo_checkoutDetach(v_rev_123_, v_repo_122_, v___x_191_);
if (lean_ptr_tag(v___x_192_) == 0)
{
lean_object* v_a_193_; lean_object* v___x_194_; uint8_t v___x_195_; 
v_a_193_ = lean_ctor_get(v___x_192_, 1);
lean_inc(v_a_193_);
lean_dec_ref_known(v___x_192_, 2);
v___x_194_ = lean_array_get_size(v_a_193_);
v___x_195_ = lean_nat_dec_lt(v___x_190_, v___x_194_);
if (v___x_195_ == 0)
{
lean_dec(v_a_193_);
goto v___jp_157_;
}
else
{
lean_object* v___x_196_; size_t v___x_197_; size_t v___x_198_; lean_object* v___x_2259__overap_199_; lean_object* v___x_200_; 
v___x_196_ = lean_box(0);
v___x_197_ = ((size_t)0ULL);
v___x_198_ = lean_usize_of_nat(v___x_194_);
v___x_2259__overap_199_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_189_, v___f_137_, v_a_193_, v___x_197_, v___x_198_, v___x_196_);
lean_inc_ref(v_a_124_);
v___x_200_ = lean_apply_2(v___x_2259__overap_199_, v_a_124_, lean_box(0));
if (lean_ptr_tag(v___x_200_) == 0)
{
lean_dec_ref_known(v___x_200_, 1);
goto v___jp_157_;
}
else
{
lean_dec_ref(v_repo_122_);
lean_dec_ref(v_name_121_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_200_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_200_);
lean_dec_ref(v___x_200_);
return _res;
}
}
}
else
{
lean_object* v_a_201_; lean_object* v___x_202_; uint8_t v___x_203_; 
lean_dec_ref(v_repo_122_);
lean_dec_ref(v_name_121_);
v_a_201_ = lean_ctor_get(v___x_192_, 1);
lean_inc(v_a_201_);
lean_dec_ref_known(v___x_192_, 2);
v___x_202_ = lean_array_get_size(v_a_201_);
v___x_203_ = lean_nat_dec_lt(v___x_190_, v___x_202_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; uint8_t v_tag_205_; 
lean_dec(v_a_201_);
v___x_204_ = lean_box(0);
v_tag_205_ = 1;
struct lean_results_1 _res = {v___x_204_, v_tag_205_};
return _res;
}
else
{
lean_object* v___x_206_; size_t v___x_207_; size_t v___x_208_; lean_object* v___x_2276__overap_209_; lean_object* v___x_210_; 
v___x_206_ = lean_box(0);
v___x_207_ = ((size_t)0ULL);
v___x_208_ = lean_usize_of_nat(v___x_202_);
v___x_2276__overap_209_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_189_, v___f_137_, v_a_201_, v___x_207_, v___x_208_, v___x_206_);
lean_inc_ref(v_a_124_);
v___x_210_ = lean_apply_2(v___x_2276__overap_209_, v_a_124_, lean_box(0));
if (lean_ptr_tag(v___x_210_) == 0)
{
uint8_t v_tag_211_; 
lean_dec_ref_known(v___x_210_, 1);
v_tag_211_ = 1;
struct lean_results_1 _res = {v___x_206_, v_tag_211_};
return _res;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_210_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_210_);
lean_dec_ref(v___x_210_);
return _res;
}
}
}
v___jp_126_:
{
if (v_a_127_ == 0)
{
lean_object* v___x_128_; uint8_t v_tag_129_; 
lean_dec_ref(v_repo_122_);
lean_dec_ref(v_name_121_);
v___x_128_ = lean_box(0);
v_tag_129_ = 0;
struct lean_results_1 _res = {v___x_128_, v_tag_129_};
return _res;
}
else
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; uint8_t v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; uint8_t v_tag_136_; 
v___x_130_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___closed__0));
v___x_131_ = lean_string_append(v_name_121_, v___x_130_);
v___x_132_ = lean_string_append(v___x_131_, v_repo_122_);
lean_dec_ref(v_repo_122_);
v___x_133_ = 2;
v___x_134_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_134_, 0, v___x_132_);
lean_ctor_set_uint8(v___x_134_, sizeof(void*)*1, v___x_133_);
lean_inc_ref(v_a_124_);
v___x_135_ = lean_apply_2(v_a_124_, v___x_134_, lean_box(0));
v_tag_136_ = 0;
struct lean_results_1 _res = {v___x_135_, v_tag_136_};
return _res;
}
}
v___jp_138_:
{
lean_object* v___x_143_; uint8_t v___x_144_; 
v___x_143_ = lean_array_get_size(v___y_140_);
v___x_144_ = lean_nat_dec_lt(v___y_139_, v___x_143_);
if (v___x_144_ == 0)
{
v_a_127_ = v_val_142_;
goto v___jp_126_;
}
else
{
lean_object* v___x_145_; size_t v___x_146_; size_t v___x_147_; lean_object* v___x_2596__overap_148_; lean_object* v___x_149_; 
v___x_145_ = lean_box(0);
v___x_146_ = ((size_t)0ULL);
v___x_147_ = lean_usize_of_nat(v___x_143_);
lean_inc_ref(v___y_140_);
lean_inc_ref(v___y_141_);
v___x_2596__overap_148_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___y_141_, v___f_137_, v___y_140_, v___x_146_, v___x_147_, v___x_145_);
lean_inc_ref(v_a_124_);
v___x_149_ = lean_apply_2(v___x_2596__overap_148_, v_a_124_, lean_box(0));
if (lean_ptr_tag(v___x_149_) == 0)
{
lean_dec_ref_known(v___x_149_, 1);
v_a_127_ = v_val_142_;
goto v___jp_126_;
}
else
{
lean_dec_ref(v_repo_122_);
lean_dec_ref(v_name_121_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_149_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_149_);
lean_dec_ref(v___x_149_);
return _res;
}
}
}
v___jp_150_:
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; uint8_t v___x_154_; 
v___x_151_ = lean_obj_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3);
v___x_152_ = lean_unsigned_to_nat(0u);
v___x_153_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_122_);
v___x_154_ = l_Lake_GitRepo_hasNoDiff(v_repo_122_);
if (v___x_154_ == 0)
{
uint8_t v___x_155_; 
v___x_155_ = 1;
v___y_139_ = v___x_152_;
v___y_140_ = v___x_153_;
v___y_141_ = v___x_151_;
v_val_142_ = v___x_155_;
goto v___jp_138_;
}
else
{
uint8_t v___x_156_; 
v___x_156_ = 0;
v___y_139_ = v___x_152_;
v___y_140_ = v___x_153_;
v___y_141_ = v___x_151_;
v_val_142_ = v___x_156_;
goto v___jp_138_;
}
}
v___jp_157_:
{
lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
v___x_158_ = lean_obj_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3);
v___x_159_ = lean_unsigned_to_nat(0u);
v___x_160_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_122_);
v___x_161_ = l_Lake_GitRepo_clean(v_repo_122_, v___x_160_);
if (lean_ptr_tag(v___x_161_) == 0)
{
lean_object* v_a_162_; lean_object* v___x_163_; uint8_t v___x_164_; 
v_a_162_ = lean_ctor_get(v___x_161_, 1);
lean_inc(v_a_162_);
lean_dec_ref_known(v___x_161_, 2);
v___x_163_ = lean_array_get_size(v_a_162_);
v___x_164_ = lean_nat_dec_lt(v___x_159_, v___x_163_);
if (v___x_164_ == 0)
{
lean_dec(v_a_162_);
goto v___jp_150_;
}
else
{
lean_object* v___x_165_; size_t v___x_166_; size_t v___x_167_; lean_object* v___x_2632__overap_168_; lean_object* v___x_169_; 
v___x_165_ = lean_box(0);
v___x_166_ = ((size_t)0ULL);
v___x_167_ = lean_usize_of_nat(v___x_163_);
v___x_2632__overap_168_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_158_, v___f_137_, v_a_162_, v___x_166_, v___x_167_, v___x_165_);
lean_inc_ref(v_a_124_);
v___x_169_ = lean_apply_2(v___x_2632__overap_168_, v_a_124_, lean_box(0));
if (lean_ptr_tag(v___x_169_) == 0)
{
lean_dec_ref_known(v___x_169_, 1);
goto v___jp_150_;
}
else
{
lean_dec_ref(v_repo_122_);
lean_dec_ref(v_name_121_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_169_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_169_);
lean_dec_ref(v___x_169_);
return _res;
}
}
}
else
{
lean_object* v_a_170_; lean_object* v___x_171_; uint8_t v___x_172_; 
lean_dec_ref(v_repo_122_);
lean_dec_ref(v_name_121_);
v_a_170_ = lean_ctor_get(v___x_161_, 1);
lean_inc(v_a_170_);
lean_dec_ref_known(v___x_161_, 2);
v___x_171_ = lean_array_get_size(v_a_170_);
v___x_172_ = lean_nat_dec_lt(v___x_159_, v___x_171_);
if (v___x_172_ == 0)
{
lean_object* v___x_173_; uint8_t v_tag_174_; 
lean_dec(v_a_170_);
v___x_173_ = lean_box(0);
v_tag_174_ = 1;
struct lean_results_1 _res = {v___x_173_, v_tag_174_};
return _res;
}
else
{
lean_object* v___x_175_; size_t v___x_176_; size_t v___x_177_; lean_object* v___x_2649__overap_178_; lean_object* v___x_179_; 
v___x_175_ = lean_box(0);
v___x_176_ = ((size_t)0ULL);
v___x_177_ = lean_usize_of_nat(v___x_171_);
v___x_2649__overap_178_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_158_, v___f_137_, v_a_170_, v___x_176_, v___x_177_, v___x_175_);
lean_inc_ref(v_a_124_);
v___x_179_ = lean_apply_2(v___x_2649__overap_178_, v_a_124_, lean_box(0));
if (lean_ptr_tag(v___x_179_) == 0)
{
uint8_t v_tag_180_; 
lean_dec_ref_known(v___x_179_, 1);
v_tag_180_ = 1;
struct lean_results_1 _res = {v___x_175_, v_tag_180_};
return _res;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_179_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_179_);
lean_dec_ref(v___x_179_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___boxed(lean_object* v_name_212_, lean_object* v_repo_213_, lean_object* v_rev_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
lean_object* v_res_217_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout(v_name_212_, v_repo_213_, v_rev_214_, v_a_215_);
v_res_217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_217_, 0, _res.v0);
}
lean_dec_ref(v_a_215_);
return v_res_217_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(lean_object* v_as_218_, size_t v_i_219_, size_t v_stop_220_, lean_object* v_b_221_, lean_object* v___y_222_){
_start:
{
uint8_t v___x_224_; 
v___x_224_ = lean_usize_dec_eq(v_i_219_, v_stop_220_);
if (v___x_224_ == 0)
{
lean_object* v___x_225_; lean_object* v___x_226_; size_t v___x_227_; size_t v___x_228_; 
v___x_225_ = lean_array_uget_borrowed(v_as_218_, v_i_219_);
lean_inc_ref(v___y_222_);
lean_inc(v___x_225_);
v___x_226_ = lean_apply_2(v___y_222_, v___x_225_, lean_box(0));
v___x_227_ = ((size_t)1ULL);
v___x_228_ = lean_usize_add(v_i_219_, v___x_227_);
v_i_219_ = v___x_228_;
v_b_221_ = v___x_226_;
goto _start;
}
else
{
uint8_t v_tag_231_; 
v_tag_231_ = 0;
struct lean_results_1 _res = {v_b_221_, v_tag_231_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0___boxed(lean_object* v_as_232_, lean_object* v_i_233_, lean_object* v_stop_234_, lean_object* v_b_235_, lean_object* v___y_236_, lean_object* v___y_237_){
_start:
{
size_t v_i_boxed_238_; size_t v_stop_boxed_239_; lean_object* v_res_240_; 
v_i_boxed_238_ = lean_unbox_usize(v_i_233_);
lean_dec(v_i_233_);
v_stop_boxed_239_ = lean_unbox_usize(v_stop_234_);
lean_dec(v_stop_234_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_as_232_, v_i_boxed_238_, v_stop_boxed_239_, v_b_235_, v___y_236_);
v_res_240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_240_, 0, _res.v0);
}
lean_dec_ref(v___y_236_);
lean_dec_ref(v_as_232_);
return v_res_240_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo(lean_object* v_name_250_, lean_object* v_repo_251_, lean_object* v_url_252_, lean_object* v_rev_x3f_253_, lean_object* v_a_254_){
_start:
{
lean_object* v___y_266_; uint8_t v_a_267_; lean_object* v___y_275_; lean_object* v___y_302_; lean_object* v___y_303_; lean_object* v___y_327_; lean_object* v___y_328_; uint8_t v_a_329_; lean_object* v___y_337_; lean_object* v___y_338_; lean_object* v___y_339_; lean_object* v___y_340_; uint8_t v_val_341_; lean_object* v___y_350_; uint8_t v___y_351_; lean_object* v___y_352_; lean_object* v___y_358_; uint8_t v___y_359_; lean_object* v___y_360_; lean_object* v___y_384_; lean_object* v___y_385_; lean_object* v___y_386_; uint8_t v_val_387_; lean_object* v___y_396_; lean_object* v___y_397_; lean_object* v___y_398_; lean_object* v___y_399_; lean_object* v_a_400_; lean_object* v___y_438_; lean_object* v___y_439_; lean_object* v___y_440_; lean_object* v___y_441_; lean_object* v_a_442_; lean_object* v___y_465_; lean_object* v___y_466_; lean_object* v___y_467_; lean_object* v___y_468_; lean_object* v___y_502_; lean_object* v___y_503_; lean_object* v___y_504_; lean_object* v___y_528_; uint8_t v_a_529_; lean_object* v___y_537_; uint8_t v_a_538_; lean_object* v___y_546_; lean_object* v___y_547_; lean_object* v___y_548_; uint8_t v_val_549_; lean_object* v___y_558_; uint8_t v___y_559_; uint8_t v___y_560_; lean_object* v___y_565_; uint8_t v___y_566_; uint8_t v___y_567_; lean_object* v___y_591_; lean_object* v___y_592_; lean_object* v___y_593_; uint8_t v___y_594_; lean_object* v___y_595_; uint8_t v___y_596_; lean_object* v_a_597_; lean_object* v___y_629_; lean_object* v___y_630_; lean_object* v___y_631_; uint8_t v_val_632_; lean_object* v___y_641_; lean_object* v___y_642_; lean_object* v___y_643_; lean_object* v___y_644_; lean_object* v_a_645_; lean_object* v___y_663_; lean_object* v___y_664_; lean_object* v___y_665_; lean_object* v___y_666_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v_a_680_; lean_object* v___y_737_; lean_object* v___y_738_; lean_object* v___y_739_; uint8_t v_a_740_; lean_object* v___y_785_; lean_object* v___y_786_; lean_object* v_a_787_; lean_object* v___y_799_; lean_object* v___y_800_; lean_object* v_a_801_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v_val_816_; lean_object* v___y_825_; lean_object* v___y_826_; uint8_t v_a_827_; lean_object* v___y_836_; 
if (!lean_is_scalar(v_rev_x3f_253_))
{
lean_object* v_val_847_; 
v_val_847_ = lean_ctor_get(v_rev_x3f_253_, 0);
lean_inc(v_val_847_);
lean_dec_ref_known(v_rev_x3f_253_, 1);
v___y_836_ = v_val_847_;
goto v___jp_835_;
}
else
{
lean_object* v___x_846_; 
v___x_846_ = l_Lake_Git_upstreamBranch;
v___y_836_ = v___x_846_;
goto v___jp_835_;
}
v___jp_256_:
{
lean_object* v___x_257_; uint8_t v_tag_258_; 
v___x_257_ = lean_box(0);
v_tag_258_ = 0;
struct lean_results_1 _res = {v___x_257_, v_tag_258_};
return _res;
}
v___jp_259_:
{
lean_object* v___x_260_; uint8_t v_tag_261_; 
v___x_260_ = lean_box(0);
v_tag_261_ = 0;
struct lean_results_1 _res = {v___x_260_, v_tag_261_};
return _res;
}
v___jp_262_:
{
lean_object* v___x_263_; uint8_t v_tag_264_; 
v___x_263_ = lean_box(0);
v_tag_264_ = 0;
struct lean_results_1 _res = {v___x_263_, v_tag_264_};
return _res;
}
v___jp_265_:
{
if (v_a_267_ == 0)
{
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
goto v___jp_256_;
}
else
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; uint8_t v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_268_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___closed__0));
v___x_269_ = lean_string_append(v_name_250_, v___x_268_);
v___x_270_ = lean_string_append(v___x_269_, v_repo_251_);
lean_dec_ref(v_repo_251_);
v___x_271_ = 2;
v___x_272_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_272_, 0, v___x_270_);
lean_ctor_set_uint8(v___x_272_, sizeof(void*)*1, v___x_271_);
lean_inc_ref(v___y_266_);
v___x_273_ = lean_apply_2(v___y_266_, v___x_272_, lean_box(0));
goto v___jp_256_;
}
}
v___jp_274_:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_276_ = lean_unsigned_to_nat(0u);
v___x_277_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_278_ = l_Lake_GitRepo_gcAuto(v_repo_251_, v___x_277_);
if (lean_ptr_tag(v___x_278_) == 0)
{
lean_object* v_a_279_; lean_object* v_a_280_; lean_object* v___x_281_; uint8_t v___x_282_; 
v_a_279_ = lean_ctor_get(v___x_278_, 0);
lean_inc(v_a_279_);
v_a_280_ = lean_ctor_get(v___x_278_, 1);
lean_inc(v_a_280_);
lean_dec_ref_known(v___x_278_, 2);
v___x_281_ = lean_array_get_size(v_a_280_);
v___x_282_ = lean_nat_dec_lt(v___x_276_, v___x_281_);
if (v___x_282_ == 0)
{
uint8_t v_tag_283_; 
lean_dec(v_a_280_);
v_tag_283_ = 0;
struct lean_results_1 _res = {v_a_279_, v_tag_283_};
return _res;
}
else
{
lean_object* v___x_284_; size_t v___x_285_; size_t v___x_286_; lean_object* v___y_287_; uint8_t v___y_288_; 
v___x_284_ = lean_box(0);
v___x_285_ = ((size_t)0ULL);
v___x_286_ = lean_usize_of_nat(v___x_281_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_280_, v___x_285_, v___x_286_, v___x_284_, v___y_275_);
v___y_287_ = _res.v0;
v___y_288_ = _res.v1;
}
lean_dec(v_a_280_);
if (v___y_288_ == 0)
{
uint8_t v_tag_289_; 
lean_dec(v___y_287_);
v_tag_289_ = 0;
struct lean_results_1 _res = {v_a_279_, v_tag_289_};
return _res;
}
else
{
lean_dec(v_a_279_);
struct lean_results_1 _res = {v___y_287_, v___y_288_};
return _res;
}
}
}
else
{
lean_object* v_a_290_; lean_object* v___x_291_; uint8_t v___x_292_; 
v_a_290_ = lean_ctor_get(v___x_278_, 1);
lean_inc(v_a_290_);
lean_dec_ref_known(v___x_278_, 2);
v___x_291_ = lean_array_get_size(v_a_290_);
v___x_292_ = lean_nat_dec_lt(v___x_276_, v___x_291_);
if (v___x_292_ == 0)
{
lean_object* v___x_293_; uint8_t v_tag_294_; 
lean_dec(v_a_290_);
v___x_293_ = lean_box(0);
v_tag_294_ = 1;
struct lean_results_1 _res = {v___x_293_, v_tag_294_};
return _res;
}
else
{
lean_object* v___x_295_; size_t v___x_296_; size_t v___x_297_; lean_object* v___y_298_; uint8_t v___y_299_; 
v___x_295_ = lean_box(0);
v___x_296_ = ((size_t)0ULL);
v___x_297_ = lean_usize_of_nat(v___x_291_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_290_, v___x_296_, v___x_297_, v___x_295_, v___y_275_);
v___y_298_ = _res.v0;
v___y_299_ = _res.v1;
}
lean_dec(v_a_290_);
if (v___y_299_ == 0)
{
uint8_t v_tag_300_; 
lean_dec(v___y_298_);
v_tag_300_ = 1;
struct lean_results_1 _res = {v___x_295_, v_tag_300_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_298_, v___y_299_};
return _res;
}
}
}
}
v___jp_301_:
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_304_ = lean_unsigned_to_nat(0u);
v___x_305_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
lean_inc_ref(v___y_302_);
v___x_306_ = l_Lake_GitRepo_pruneRemote(v___y_302_, v_repo_251_, v___x_305_);
if (lean_ptr_tag(v___x_306_) == 0)
{
lean_object* v_a_307_; lean_object* v___x_308_; uint8_t v___x_309_; 
v_a_307_ = lean_ctor_get(v___x_306_, 1);
lean_inc(v_a_307_);
lean_dec_ref_known(v___x_306_, 2);
v___x_308_ = lean_array_get_size(v_a_307_);
v___x_309_ = lean_nat_dec_lt(v___x_304_, v___x_308_);
if (v___x_309_ == 0)
{
lean_dec(v_a_307_);
v___y_275_ = v___y_303_;
goto v___jp_274_;
}
else
{
lean_object* v___x_310_; size_t v___x_311_; size_t v___x_312_; lean_object* v___y_313_; uint8_t v___y_314_; 
v___x_310_ = lean_box(0);
v___x_311_ = ((size_t)0ULL);
v___x_312_ = lean_usize_of_nat(v___x_308_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_307_, v___x_311_, v___x_312_, v___x_310_, v___y_303_);
v___y_313_ = _res.v0;
v___y_314_ = _res.v1;
}
lean_dec(v_a_307_);
if (v___y_314_ == 0)
{
lean_dec(v___y_313_);
v___y_275_ = v___y_303_;
goto v___jp_274_;
}
else
{
lean_dec_ref(v_repo_251_);
struct lean_results_1 _res = {v___y_313_, v___y_314_};
return _res;
}
}
}
else
{
lean_object* v_a_315_; lean_object* v___x_316_; uint8_t v___x_317_; 
lean_dec_ref(v_repo_251_);
v_a_315_ = lean_ctor_get(v___x_306_, 1);
lean_inc(v_a_315_);
lean_dec_ref_known(v___x_306_, 2);
v___x_316_ = lean_array_get_size(v_a_315_);
v___x_317_ = lean_nat_dec_lt(v___x_304_, v___x_316_);
if (v___x_317_ == 0)
{
lean_object* v___x_318_; uint8_t v_tag_319_; 
lean_dec(v_a_315_);
v___x_318_ = lean_box(0);
v_tag_319_ = 1;
struct lean_results_1 _res = {v___x_318_, v_tag_319_};
return _res;
}
else
{
lean_object* v___x_320_; size_t v___x_321_; size_t v___x_322_; lean_object* v___y_323_; uint8_t v___y_324_; 
v___x_320_ = lean_box(0);
v___x_321_ = ((size_t)0ULL);
v___x_322_ = lean_usize_of_nat(v___x_316_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_315_, v___x_321_, v___x_322_, v___x_320_, v___y_303_);
v___y_323_ = _res.v0;
v___y_324_ = _res.v1;
}
lean_dec(v_a_315_);
if (v___y_324_ == 0)
{
uint8_t v_tag_325_; 
lean_dec(v___y_323_);
v_tag_325_ = 1;
struct lean_results_1 _res = {v___x_320_, v_tag_325_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_323_, v___y_324_};
return _res;
}
}
}
}
v___jp_326_:
{
if (v_a_329_ == 0)
{
lean_dec_ref(v_name_250_);
v___y_302_ = v___y_327_;
v___y_303_ = v___y_328_;
goto v___jp_301_;
}
else
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; uint8_t v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_330_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___closed__0));
v___x_331_ = lean_string_append(v_name_250_, v___x_330_);
v___x_332_ = lean_string_append(v___x_331_, v_repo_251_);
v___x_333_ = 2;
v___x_334_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_334_, 0, v___x_332_);
lean_ctor_set_uint8(v___x_334_, sizeof(void*)*1, v___x_333_);
lean_inc_ref(v___y_328_);
v___x_335_ = lean_apply_2(v___y_328_, v___x_334_, lean_box(0));
v___y_302_ = v___y_327_;
v___y_303_ = v___y_328_;
goto v___jp_301_;
}
}
v___jp_336_:
{
lean_object* v___x_342_; uint8_t v___x_343_; 
v___x_342_ = lean_array_get_size(v___y_339_);
v___x_343_ = lean_nat_dec_lt(v___y_337_, v___x_342_);
if (v___x_343_ == 0)
{
v___y_327_ = v___y_338_;
v___y_328_ = v___y_340_;
v_a_329_ = v_val_341_;
goto v___jp_326_;
}
else
{
lean_object* v___x_344_; size_t v___x_345_; size_t v___x_346_; lean_object* v___y_347_; uint8_t v___y_348_; 
v___x_344_ = lean_box(0);
v___x_345_ = ((size_t)0ULL);
v___x_346_ = lean_usize_of_nat(v___x_342_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_339_, v___x_345_, v___x_346_, v___x_344_, v___y_340_);
v___y_347_ = _res.v0;
v___y_348_ = _res.v1;
}
if (v___y_348_ == 0)
{
lean_dec(v___y_347_);
v___y_327_ = v___y_338_;
v___y_328_ = v___y_340_;
v_a_329_ = v_val_341_;
goto v___jp_326_;
}
else
{
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_347_, v___y_348_};
return _res;
}
}
}
v___jp_349_:
{
lean_object* v___x_353_; lean_object* v___x_354_; uint8_t v___x_355_; 
v___x_353_ = lean_unsigned_to_nat(0u);
v___x_354_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
v___x_355_ = l_Lake_GitRepo_hasNoDiff(v_repo_251_);
if (v___x_355_ == 0)
{
uint8_t v___x_356_; 
v___x_356_ = 1;
v___y_337_ = v___x_353_;
v___y_338_ = v___y_350_;
v___y_339_ = v___x_354_;
v___y_340_ = v___y_352_;
v_val_341_ = v___x_356_;
goto v___jp_336_;
}
else
{
v___y_337_ = v___x_353_;
v___y_338_ = v___y_350_;
v___y_339_ = v___x_354_;
v___y_340_ = v___y_352_;
v_val_341_ = v___y_351_;
goto v___jp_336_;
}
}
v___jp_357_:
{
lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; 
v___x_361_ = lean_unsigned_to_nat(0u);
v___x_362_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
v___x_363_ = l_Lake_GitRepo_clean(v_repo_251_, v___x_362_);
if (lean_ptr_tag(v___x_363_) == 0)
{
lean_object* v_a_364_; lean_object* v___x_365_; uint8_t v___x_366_; 
v_a_364_ = lean_ctor_get(v___x_363_, 1);
lean_inc(v_a_364_);
lean_dec_ref_known(v___x_363_, 2);
v___x_365_ = lean_array_get_size(v_a_364_);
v___x_366_ = lean_nat_dec_lt(v___x_361_, v___x_365_);
if (v___x_366_ == 0)
{
lean_dec(v_a_364_);
v___y_350_ = v___y_358_;
v___y_351_ = v___y_359_;
v___y_352_ = v___y_360_;
goto v___jp_349_;
}
else
{
lean_object* v___x_367_; size_t v___x_368_; size_t v___x_369_; lean_object* v___y_370_; uint8_t v___y_371_; 
v___x_367_ = lean_box(0);
v___x_368_ = ((size_t)0ULL);
v___x_369_ = lean_usize_of_nat(v___x_365_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_364_, v___x_368_, v___x_369_, v___x_367_, v___y_360_);
v___y_370_ = _res.v0;
v___y_371_ = _res.v1;
}
lean_dec(v_a_364_);
if (v___y_371_ == 0)
{
lean_dec(v___y_370_);
v___y_350_ = v___y_358_;
v___y_351_ = v___y_359_;
v___y_352_ = v___y_360_;
goto v___jp_349_;
}
else
{
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_370_, v___y_371_};
return _res;
}
}
}
else
{
lean_object* v_a_372_; lean_object* v___x_373_; uint8_t v___x_374_; 
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
v_a_372_ = lean_ctor_get(v___x_363_, 1);
lean_inc(v_a_372_);
lean_dec_ref_known(v___x_363_, 2);
v___x_373_ = lean_array_get_size(v_a_372_);
v___x_374_ = lean_nat_dec_lt(v___x_361_, v___x_373_);
if (v___x_374_ == 0)
{
lean_object* v___x_375_; uint8_t v_tag_376_; 
lean_dec(v_a_372_);
v___x_375_ = lean_box(0);
v_tag_376_ = 1;
struct lean_results_1 _res = {v___x_375_, v_tag_376_};
return _res;
}
else
{
lean_object* v___x_377_; size_t v___x_378_; size_t v___x_379_; lean_object* v___y_380_; uint8_t v___y_381_; 
v___x_377_ = lean_box(0);
v___x_378_ = ((size_t)0ULL);
v___x_379_ = lean_usize_of_nat(v___x_373_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_372_, v___x_378_, v___x_379_, v___x_377_, v___y_360_);
v___y_380_ = _res.v0;
v___y_381_ = _res.v1;
}
lean_dec(v_a_372_);
if (v___y_381_ == 0)
{
uint8_t v_tag_382_; 
lean_dec(v___y_380_);
v_tag_382_ = 1;
struct lean_results_1 _res = {v___x_377_, v_tag_382_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_380_, v___y_381_};
return _res;
}
}
}
}
v___jp_383_:
{
lean_object* v___x_388_; uint8_t v___x_389_; 
v___x_388_ = lean_array_get_size(v___y_386_);
v___x_389_ = lean_nat_dec_lt(v___y_384_, v___x_388_);
if (v___x_389_ == 0)
{
v___y_266_ = v___y_385_;
v_a_267_ = v_val_387_;
goto v___jp_265_;
}
else
{
lean_object* v___x_390_; size_t v___x_391_; size_t v___x_392_; lean_object* v___y_393_; uint8_t v___y_394_; 
v___x_390_ = lean_box(0);
v___x_391_ = ((size_t)0ULL);
v___x_392_ = lean_usize_of_nat(v___x_388_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_386_, v___x_391_, v___x_392_, v___x_390_, v___y_385_);
v___y_393_ = _res.v0;
v___y_394_ = _res.v1;
}
if (v___y_394_ == 0)
{
lean_dec(v___y_393_);
v___y_266_ = v___y_385_;
v_a_267_ = v_val_387_;
goto v___jp_265_;
}
else
{
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_393_, v___y_394_};
return _res;
}
}
}
v___jp_395_:
{
lean_object* v___x_401_; uint8_t v___x_402_; 
v___x_401_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
v___x_402_ = l_Option_instDecidableEq___redArg(v___x_401_, v_a_400_, v___y_398_);
if (v___x_402_ == 0)
{
lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; uint8_t v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_403_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__0));
lean_inc_ref(v_name_250_);
v___x_404_ = lean_string_append(v_name_250_, v___x_403_);
v___x_405_ = lean_string_append(v___x_404_, v___y_396_);
v___x_406_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__1));
v___x_407_ = lean_string_append(v___x_405_, v___x_406_);
v___x_408_ = 1;
v___x_409_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_409_, 0, v___x_407_);
lean_ctor_set_uint8(v___x_409_, sizeof(void*)*1, v___x_408_);
lean_inc_ref(v___y_399_);
v___x_410_ = lean_apply_2(v___y_399_, v___x_409_, lean_box(0));
v___x_411_ = lean_unsigned_to_nat(0u);
v___x_412_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
v___x_413_ = l_Lake_GitRepo_checkoutDetach(v___y_396_, v_repo_251_, v___x_412_);
if (lean_ptr_tag(v___x_413_) == 0)
{
lean_object* v_a_414_; lean_object* v___x_415_; uint8_t v___x_416_; 
v_a_414_ = lean_ctor_get(v___x_413_, 1);
lean_inc(v_a_414_);
lean_dec_ref_known(v___x_413_, 2);
v___x_415_ = lean_array_get_size(v_a_414_);
v___x_416_ = lean_nat_dec_lt(v___x_411_, v___x_415_);
if (v___x_416_ == 0)
{
lean_dec(v_a_414_);
v___y_358_ = v___y_397_;
v___y_359_ = v___x_402_;
v___y_360_ = v___y_399_;
goto v___jp_357_;
}
else
{
lean_object* v___x_417_; size_t v___x_418_; size_t v___x_419_; lean_object* v___y_420_; uint8_t v___y_421_; 
v___x_417_ = lean_box(0);
v___x_418_ = ((size_t)0ULL);
v___x_419_ = lean_usize_of_nat(v___x_415_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_414_, v___x_418_, v___x_419_, v___x_417_, v___y_399_);
v___y_420_ = _res.v0;
v___y_421_ = _res.v1;
}
lean_dec(v_a_414_);
if (v___y_421_ == 0)
{
lean_dec(v___y_420_);
v___y_358_ = v___y_397_;
v___y_359_ = v___x_402_;
v___y_360_ = v___y_399_;
goto v___jp_357_;
}
else
{
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_420_, v___y_421_};
return _res;
}
}
}
else
{
lean_object* v_a_422_; lean_object* v___x_423_; uint8_t v___x_424_; 
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
v_a_422_ = lean_ctor_get(v___x_413_, 1);
lean_inc(v_a_422_);
lean_dec_ref_known(v___x_413_, 2);
v___x_423_ = lean_array_get_size(v_a_422_);
v___x_424_ = lean_nat_dec_lt(v___x_411_, v___x_423_);
if (v___x_424_ == 0)
{
lean_object* v___x_425_; uint8_t v_tag_426_; 
lean_dec(v_a_422_);
v___x_425_ = lean_box(0);
v_tag_426_ = 1;
struct lean_results_1 _res = {v___x_425_, v_tag_426_};
return _res;
}
else
{
lean_object* v___x_427_; size_t v___x_428_; size_t v___x_429_; lean_object* v___y_430_; uint8_t v___y_431_; 
v___x_427_ = lean_box(0);
v___x_428_ = ((size_t)0ULL);
v___x_429_ = lean_usize_of_nat(v___x_423_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_422_, v___x_428_, v___x_429_, v___x_427_, v___y_399_);
v___y_430_ = _res.v0;
v___y_431_ = _res.v1;
}
lean_dec(v_a_422_);
if (v___y_431_ == 0)
{
uint8_t v_tag_432_; 
lean_dec(v___y_430_);
v_tag_432_ = 1;
struct lean_results_1 _res = {v___x_427_, v_tag_432_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_430_, v___y_431_};
return _res;
}
}
}
}
else
{
lean_object* v___x_433_; lean_object* v___x_434_; uint8_t v___x_435_; 
lean_dec_ref(v___y_396_);
v___x_433_ = lean_unsigned_to_nat(0u);
v___x_434_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
v___x_435_ = l_Lake_GitRepo_hasNoDiff(v_repo_251_);
if (v___x_435_ == 0)
{
v___y_384_ = v___x_433_;
v___y_385_ = v___y_399_;
v___y_386_ = v___x_434_;
v_val_387_ = v___x_402_;
goto v___jp_383_;
}
else
{
uint8_t v___x_436_; 
v___x_436_ = 0;
v___y_384_ = v___x_433_;
v___y_385_ = v___y_399_;
v___y_386_ = v___x_434_;
v_val_387_ = v___x_436_;
goto v___jp_383_;
}
}
}
v___jp_437_:
{
if (lean_obj_tag(v_a_442_) == 1)
{
lean_object* v_val_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; uint8_t v___x_447_; 
lean_dec_ref(v___y_440_);
lean_dec_ref(v___y_438_);
v_val_443_ = lean_ctor_get(v_a_442_, 0);
lean_inc(v_val_443_);
v___x_444_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_445_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__0));
lean_inc_ref(v_repo_251_);
v___x_446_ = l_Lake_GitRepo_resolveRevision_x3f(v___x_445_, v_repo_251_);
v___x_447_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_447_ == 0)
{
v___y_396_ = v_val_443_;
v___y_397_ = v___y_439_;
v___y_398_ = v_a_442_;
v___y_399_ = v___y_441_;
v_a_400_ = v___x_446_;
goto v___jp_395_;
}
else
{
lean_object* v___x_448_; size_t v___x_449_; size_t v___x_450_; lean_object* v___y_451_; uint8_t v___y_452_; 
v___x_448_ = lean_box(0);
v___x_449_ = ((size_t)0ULL);
v___x_450_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_444_, v___x_449_, v___x_450_, v___x_448_, v___y_441_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
lean_dec(v___y_451_);
v___y_396_ = v_val_443_;
v___y_397_ = v___y_439_;
v___y_398_ = v_a_442_;
v___y_399_ = v___y_441_;
v_a_400_ = v___x_446_;
goto v___jp_395_;
}
else
{
lean_dec(v___x_446_);
lean_dec_ref_known(v_a_442_, 1);
lean_dec(v_val_443_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_451_, v___y_452_};
return _res;
}
}
}
else
{
lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; uint8_t v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; uint8_t v_tag_463_; 
lean_dec(v_a_442_);
lean_dec_ref(v_repo_251_);
v___x_453_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__1));
v___x_454_ = lean_string_append(v_name_250_, v___x_453_);
v___x_455_ = lean_string_append(v___x_454_, v___y_438_);
lean_dec_ref(v___y_438_);
v___x_456_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__2));
v___x_457_ = lean_string_append(v___x_455_, v___x_456_);
v___x_458_ = lean_string_append(v___x_457_, v___y_440_);
lean_dec_ref(v___y_440_);
v___x_459_ = 3;
v___x_460_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_460_, 0, v___x_458_);
lean_ctor_set_uint8(v___x_460_, sizeof(void*)*1, v___x_459_);
lean_inc_ref(v___y_441_);
v___x_461_ = lean_apply_2(v___y_441_, v___x_460_, lean_box(0));
v___x_462_ = lean_box(0);
v_tag_463_ = 1;
struct lean_results_1 _res = {v___x_462_, v_tag_463_};
return _res;
}
}
v___jp_464_:
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; uint8_t v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_469_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__3));
lean_inc_ref(v_name_250_);
v___x_470_ = lean_string_append(v_name_250_, v___x_469_);
v___x_471_ = lean_string_append(v___x_470_, v___y_465_);
v___x_472_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__4));
v___x_473_ = lean_string_append(v___x_471_, v___x_472_);
v___x_474_ = lean_string_append(v___x_473_, v___y_467_);
v___x_475_ = 1;
v___x_476_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_476_, 0, v___x_474_);
lean_ctor_set_uint8(v___x_476_, sizeof(void*)*1, v___x_475_);
lean_inc_ref(v___y_468_);
v___x_477_ = lean_apply_2(v___y_468_, v___x_476_, lean_box(0));
v___x_478_ = lean_unsigned_to_nat(0u);
v___x_479_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v___y_465_);
lean_inc_ref(v___y_466_);
lean_inc_ref(v_repo_251_);
v___x_480_ = l_Lake_GitRepo_fetchRevision_x3f(v_repo_251_, v___y_466_, v___y_465_, v___x_479_);
if (lean_ptr_tag(v___x_480_) == 0)
{
lean_object* v_a_481_; lean_object* v_a_482_; lean_object* v___x_483_; uint8_t v___x_484_; 
v_a_481_ = lean_ctor_get(v___x_480_, 0);
lean_inc(v_a_481_);
v_a_482_ = lean_ctor_get(v___x_480_, 1);
lean_inc(v_a_482_);
lean_dec_ref_known(v___x_480_, 2);
v___x_483_ = lean_array_get_size(v_a_482_);
v___x_484_ = lean_nat_dec_lt(v___x_478_, v___x_483_);
if (v___x_484_ == 0)
{
lean_dec(v_a_482_);
v___y_438_ = v___y_465_;
v___y_439_ = v___y_466_;
v___y_440_ = v___y_467_;
v___y_441_ = v___y_468_;
v_a_442_ = v_a_481_;
goto v___jp_437_;
}
else
{
lean_object* v___x_485_; size_t v___x_486_; size_t v___x_487_; lean_object* v___y_488_; uint8_t v___y_489_; 
v___x_485_ = lean_box(0);
v___x_486_ = ((size_t)0ULL);
v___x_487_ = lean_usize_of_nat(v___x_483_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_482_, v___x_486_, v___x_487_, v___x_485_, v___y_468_);
v___y_488_ = _res.v0;
v___y_489_ = _res.v1;
}
lean_dec(v_a_482_);
if (v___y_489_ == 0)
{
lean_dec(v___y_488_);
v___y_438_ = v___y_465_;
v___y_439_ = v___y_466_;
v___y_440_ = v___y_467_;
v___y_441_ = v___y_468_;
v_a_442_ = v_a_481_;
goto v___jp_437_;
}
else
{
lean_dec(v_a_481_);
lean_dec_ref(v___y_467_);
lean_dec_ref(v___y_465_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_488_, v___y_489_};
return _res;
}
}
}
else
{
lean_object* v_a_490_; lean_object* v___x_491_; uint8_t v___x_492_; 
lean_dec_ref(v___y_467_);
lean_dec_ref(v___y_465_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
v_a_490_ = lean_ctor_get(v___x_480_, 1);
lean_inc(v_a_490_);
lean_dec_ref_known(v___x_480_, 2);
v___x_491_ = lean_array_get_size(v_a_490_);
v___x_492_ = lean_nat_dec_lt(v___x_478_, v___x_491_);
if (v___x_492_ == 0)
{
lean_object* v___x_493_; uint8_t v_tag_494_; 
lean_dec(v_a_490_);
v___x_493_ = lean_box(0);
v_tag_494_ = 1;
struct lean_results_1 _res = {v___x_493_, v_tag_494_};
return _res;
}
else
{
lean_object* v___x_495_; size_t v___x_496_; size_t v___x_497_; lean_object* v___y_498_; uint8_t v___y_499_; 
v___x_495_ = lean_box(0);
v___x_496_ = ((size_t)0ULL);
v___x_497_ = lean_usize_of_nat(v___x_491_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_490_, v___x_496_, v___x_497_, v___x_495_, v___y_468_);
v___y_498_ = _res.v0;
v___y_499_ = _res.v1;
}
lean_dec(v_a_490_);
if (v___y_499_ == 0)
{
uint8_t v_tag_500_; 
lean_dec(v___y_498_);
v_tag_500_ = 1;
struct lean_results_1 _res = {v___x_495_, v_tag_500_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_498_, v___y_499_};
return _res;
}
}
}
}
v___jp_501_:
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_505_ = lean_unsigned_to_nat(0u);
v___x_506_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
lean_inc_ref(v___y_504_);
lean_inc_ref(v___y_503_);
v___x_507_ = l_Lake_GitRepo_addRemote(v___y_503_, v___y_504_, v_repo_251_, v___x_506_);
if (lean_ptr_tag(v___x_507_) == 0)
{
lean_object* v_a_508_; lean_object* v___x_509_; uint8_t v___x_510_; 
v_a_508_ = lean_ctor_get(v___x_507_, 1);
lean_inc(v_a_508_);
lean_dec_ref_known(v___x_507_, 2);
v___x_509_ = lean_array_get_size(v_a_508_);
v___x_510_ = lean_nat_dec_lt(v___x_505_, v___x_509_);
if (v___x_510_ == 0)
{
lean_dec(v_a_508_);
v___y_465_ = v___y_502_;
v___y_466_ = v___y_503_;
v___y_467_ = v___y_504_;
v___y_468_ = v_a_254_;
goto v___jp_464_;
}
else
{
lean_object* v___x_511_; size_t v___x_512_; size_t v___x_513_; lean_object* v___y_514_; uint8_t v___y_515_; 
v___x_511_ = lean_box(0);
v___x_512_ = ((size_t)0ULL);
v___x_513_ = lean_usize_of_nat(v___x_509_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_508_, v___x_512_, v___x_513_, v___x_511_, v_a_254_);
v___y_514_ = _res.v0;
v___y_515_ = _res.v1;
}
lean_dec(v_a_508_);
if (v___y_515_ == 0)
{
lean_dec(v___y_514_);
v___y_465_ = v___y_502_;
v___y_466_ = v___y_503_;
v___y_467_ = v___y_504_;
v___y_468_ = v_a_254_;
goto v___jp_464_;
}
else
{
lean_dec_ref(v___y_504_);
lean_dec_ref(v___y_502_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_514_, v___y_515_};
return _res;
}
}
}
else
{
lean_object* v_a_516_; lean_object* v___x_517_; uint8_t v___x_518_; 
lean_dec_ref(v___y_504_);
lean_dec_ref(v___y_502_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
v_a_516_ = lean_ctor_get(v___x_507_, 1);
lean_inc(v_a_516_);
lean_dec_ref_known(v___x_507_, 2);
v___x_517_ = lean_array_get_size(v_a_516_);
v___x_518_ = lean_nat_dec_lt(v___x_505_, v___x_517_);
if (v___x_518_ == 0)
{
lean_object* v___x_519_; uint8_t v_tag_520_; 
lean_dec(v_a_516_);
v___x_519_ = lean_box(0);
v_tag_520_ = 1;
struct lean_results_1 _res = {v___x_519_, v_tag_520_};
return _res;
}
else
{
lean_object* v___x_521_; size_t v___x_522_; size_t v___x_523_; lean_object* v___y_524_; uint8_t v___y_525_; 
v___x_521_ = lean_box(0);
v___x_522_ = ((size_t)0ULL);
v___x_523_ = lean_usize_of_nat(v___x_517_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_516_, v___x_522_, v___x_523_, v___x_521_, v_a_254_);
v___y_524_ = _res.v0;
v___y_525_ = _res.v1;
}
lean_dec(v_a_516_);
if (v___y_525_ == 0)
{
uint8_t v_tag_526_; 
lean_dec(v___y_524_);
v_tag_526_ = 1;
struct lean_results_1 _res = {v___x_521_, v_tag_526_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_524_, v___y_525_};
return _res;
}
}
}
}
v___jp_527_:
{
if (v_a_529_ == 0)
{
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
goto v___jp_259_;
}
else
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; uint8_t v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; 
v___x_530_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___closed__0));
v___x_531_ = lean_string_append(v_name_250_, v___x_530_);
v___x_532_ = lean_string_append(v___x_531_, v_repo_251_);
lean_dec_ref(v_repo_251_);
v___x_533_ = 2;
v___x_534_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_534_, 0, v___x_532_);
lean_ctor_set_uint8(v___x_534_, sizeof(void*)*1, v___x_533_);
lean_inc_ref(v___y_528_);
v___x_535_ = lean_apply_2(v___y_528_, v___x_534_, lean_box(0));
goto v___jp_259_;
}
}
v___jp_536_:
{
if (v_a_538_ == 0)
{
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
goto v___jp_262_;
}
else
{
lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; uint8_t v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; 
v___x_539_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___closed__0));
v___x_540_ = lean_string_append(v_name_250_, v___x_539_);
v___x_541_ = lean_string_append(v___x_540_, v_repo_251_);
lean_dec_ref(v_repo_251_);
v___x_542_ = 2;
v___x_543_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_543_, 0, v___x_541_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*1, v___x_542_);
lean_inc_ref(v___y_537_);
v___x_544_ = lean_apply_2(v___y_537_, v___x_543_, lean_box(0));
goto v___jp_262_;
}
}
v___jp_545_:
{
lean_object* v___x_550_; uint8_t v___x_551_; 
v___x_550_ = lean_array_get_size(v___y_548_);
v___x_551_ = lean_nat_dec_lt(v___y_547_, v___x_550_);
if (v___x_551_ == 0)
{
v___y_528_ = v___y_546_;
v_a_529_ = v_val_549_;
goto v___jp_527_;
}
else
{
lean_object* v___x_552_; size_t v___x_553_; size_t v___x_554_; lean_object* v___y_555_; uint8_t v___y_556_; 
v___x_552_ = lean_box(0);
v___x_553_ = ((size_t)0ULL);
v___x_554_ = lean_usize_of_nat(v___x_550_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_548_, v___x_553_, v___x_554_, v___x_552_, v___y_546_);
v___y_555_ = _res.v0;
v___y_556_ = _res.v1;
}
if (v___y_556_ == 0)
{
lean_dec(v___y_555_);
v___y_528_ = v___y_546_;
v_a_529_ = v_val_549_;
goto v___jp_527_;
}
else
{
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_555_, v___y_556_};
return _res;
}
}
}
v___jp_557_:
{
lean_object* v___x_561_; lean_object* v___x_562_; uint8_t v___x_563_; 
v___x_561_ = lean_unsigned_to_nat(0u);
v___x_562_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
v___x_563_ = l_Lake_GitRepo_hasNoDiff(v_repo_251_);
if (v___x_563_ == 0)
{
v___y_546_ = v___y_558_;
v___y_547_ = v___x_561_;
v___y_548_ = v___x_562_;
v_val_549_ = v___y_559_;
goto v___jp_545_;
}
else
{
v___y_546_ = v___y_558_;
v___y_547_ = v___x_561_;
v___y_548_ = v___x_562_;
v_val_549_ = v___y_560_;
goto v___jp_545_;
}
}
v___jp_564_:
{
lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; 
v___x_568_ = lean_unsigned_to_nat(0u);
v___x_569_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
v___x_570_ = l_Lake_GitRepo_clean(v_repo_251_, v___x_569_);
if (lean_ptr_tag(v___x_570_) == 0)
{
lean_object* v_a_571_; lean_object* v___x_572_; uint8_t v___x_573_; 
v_a_571_ = lean_ctor_get(v___x_570_, 1);
lean_inc(v_a_571_);
lean_dec_ref_known(v___x_570_, 2);
v___x_572_ = lean_array_get_size(v_a_571_);
v___x_573_ = lean_nat_dec_lt(v___x_568_, v___x_572_);
if (v___x_573_ == 0)
{
lean_dec(v_a_571_);
v___y_558_ = v___y_565_;
v___y_559_ = v___y_566_;
v___y_560_ = v___y_567_;
goto v___jp_557_;
}
else
{
lean_object* v___x_574_; size_t v___x_575_; size_t v___x_576_; lean_object* v___y_577_; uint8_t v___y_578_; 
v___x_574_ = lean_box(0);
v___x_575_ = ((size_t)0ULL);
v___x_576_ = lean_usize_of_nat(v___x_572_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_571_, v___x_575_, v___x_576_, v___x_574_, v___y_565_);
v___y_577_ = _res.v0;
v___y_578_ = _res.v1;
}
lean_dec(v_a_571_);
if (v___y_578_ == 0)
{
lean_dec(v___y_577_);
v___y_558_ = v___y_565_;
v___y_559_ = v___y_566_;
v___y_560_ = v___y_567_;
goto v___jp_557_;
}
else
{
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_577_, v___y_578_};
return _res;
}
}
}
else
{
lean_object* v_a_579_; lean_object* v___x_580_; uint8_t v___x_581_; 
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
v_a_579_ = lean_ctor_get(v___x_570_, 1);
lean_inc(v_a_579_);
lean_dec_ref_known(v___x_570_, 2);
v___x_580_ = lean_array_get_size(v_a_579_);
v___x_581_ = lean_nat_dec_lt(v___x_568_, v___x_580_);
if (v___x_581_ == 0)
{
lean_object* v___x_582_; uint8_t v_tag_583_; 
lean_dec(v_a_579_);
v___x_582_ = lean_box(0);
v_tag_583_ = 1;
struct lean_results_1 _res = {v___x_582_, v_tag_583_};
return _res;
}
else
{
lean_object* v___x_584_; size_t v___x_585_; size_t v___x_586_; lean_object* v___y_587_; uint8_t v___y_588_; 
v___x_584_ = lean_box(0);
v___x_585_ = ((size_t)0ULL);
v___x_586_ = lean_usize_of_nat(v___x_580_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_579_, v___x_585_, v___x_586_, v___x_584_, v___y_565_);
v___y_587_ = _res.v0;
v___y_588_ = _res.v1;
}
lean_dec(v_a_579_);
if (v___y_588_ == 0)
{
uint8_t v_tag_589_; 
lean_dec(v___y_587_);
v_tag_589_ = 1;
struct lean_results_1 _res = {v___x_584_, v_tag_589_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_587_, v___y_588_};
return _res;
}
}
}
}
v___jp_590_:
{
if (!lean_is_scalar(v_a_597_))
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; uint8_t v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; 
lean_dec_ref_known(v_a_597_, 1);
lean_dec_ref(v___y_595_);
v___x_598_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__0));
lean_inc_ref(v_name_250_);
v___x_599_ = lean_string_append(v_name_250_, v___x_598_);
v___x_600_ = lean_string_append(v___x_599_, v___y_591_);
v___x_601_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__1));
v___x_602_ = lean_string_append(v___x_600_, v___x_601_);
v___x_603_ = 1;
v___x_604_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_604_, 0, v___x_602_);
lean_ctor_set_uint8(v___x_604_, sizeof(void*)*1, v___x_603_);
lean_inc_ref(v___y_592_);
v___x_605_ = lean_apply_2(v___y_592_, v___x_604_, lean_box(0));
v___x_606_ = lean_unsigned_to_nat(0u);
v___x_607_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
v___x_608_ = l_Lake_GitRepo_checkoutDetach(v___y_591_, v_repo_251_, v___x_607_);
if (lean_ptr_tag(v___x_608_) == 0)
{
lean_object* v_a_609_; lean_object* v___x_610_; uint8_t v___x_611_; 
v_a_609_ = lean_ctor_get(v___x_608_, 1);
lean_inc(v_a_609_);
lean_dec_ref_known(v___x_608_, 2);
v___x_610_ = lean_array_get_size(v_a_609_);
v___x_611_ = lean_nat_dec_lt(v___x_606_, v___x_610_);
if (v___x_611_ == 0)
{
lean_dec(v_a_609_);
v___y_565_ = v___y_592_;
v___y_566_ = v___y_594_;
v___y_567_ = v___y_596_;
goto v___jp_564_;
}
else
{
lean_object* v___x_612_; size_t v___x_613_; size_t v___x_614_; lean_object* v___y_615_; uint8_t v___y_616_; 
v___x_612_ = lean_box(0);
v___x_613_ = ((size_t)0ULL);
v___x_614_ = lean_usize_of_nat(v___x_610_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_609_, v___x_613_, v___x_614_, v___x_612_, v___y_592_);
v___y_615_ = _res.v0;
v___y_616_ = _res.v1;
}
lean_dec(v_a_609_);
if (v___y_616_ == 0)
{
lean_dec(v___y_615_);
v___y_565_ = v___y_592_;
v___y_566_ = v___y_594_;
v___y_567_ = v___y_596_;
goto v___jp_564_;
}
else
{
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_615_, v___y_616_};
return _res;
}
}
}
else
{
lean_object* v_a_617_; lean_object* v___x_618_; uint8_t v___x_619_; 
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
v_a_617_ = lean_ctor_get(v___x_608_, 1);
lean_inc(v_a_617_);
lean_dec_ref_known(v___x_608_, 2);
v___x_618_ = lean_array_get_size(v_a_617_);
v___x_619_ = lean_nat_dec_lt(v___x_606_, v___x_618_);
if (v___x_619_ == 0)
{
lean_object* v___x_620_; uint8_t v_tag_621_; 
lean_dec(v_a_617_);
v___x_620_ = lean_box(0);
v_tag_621_ = 1;
struct lean_results_1 _res = {v___x_620_, v_tag_621_};
return _res;
}
else
{
lean_object* v___x_622_; size_t v___x_623_; size_t v___x_624_; lean_object* v___y_625_; uint8_t v___y_626_; 
v___x_622_ = lean_box(0);
v___x_623_ = ((size_t)0ULL);
v___x_624_ = lean_usize_of_nat(v___x_618_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_617_, v___x_623_, v___x_624_, v___x_622_, v___y_592_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
lean_dec(v_a_617_);
if (v___y_626_ == 0)
{
uint8_t v_tag_627_; 
lean_dec(v___y_625_);
v_tag_627_ = 1;
struct lean_results_1 _res = {v___x_622_, v_tag_627_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_625_, v___y_626_};
return _res;
}
}
}
}
else
{
v___y_465_ = v___y_591_;
v___y_466_ = v___y_593_;
v___y_467_ = v___y_595_;
v___y_468_ = v___y_592_;
goto v___jp_464_;
}
}
v___jp_628_:
{
lean_object* v___x_633_; uint8_t v___x_634_; 
v___x_633_ = lean_array_get_size(v___y_631_);
v___x_634_ = lean_nat_dec_lt(v___y_630_, v___x_633_);
if (v___x_634_ == 0)
{
v___y_537_ = v___y_629_;
v_a_538_ = v_val_632_;
goto v___jp_536_;
}
else
{
lean_object* v___x_635_; size_t v___x_636_; size_t v___x_637_; lean_object* v___y_638_; uint8_t v___y_639_; 
v___x_635_ = lean_box(0);
v___x_636_ = ((size_t)0ULL);
v___x_637_ = lean_usize_of_nat(v___x_633_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_631_, v___x_636_, v___x_637_, v___x_635_, v___y_629_);
v___y_638_ = _res.v0;
v___y_639_ = _res.v1;
}
if (v___y_639_ == 0)
{
lean_dec(v___y_638_);
v___y_537_ = v___y_629_;
v_a_538_ = v_val_632_;
goto v___jp_536_;
}
else
{
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_638_, v___y_639_};
return _res;
}
}
}
v___jp_640_:
{
lean_object* v___x_646_; lean_object* v___x_647_; uint8_t v___x_648_; 
v___x_646_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
lean_inc_ref(v___y_642_);
v___x_647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_647_, 0, v___y_642_);
v___x_648_ = l_Option_instDecidableEq___redArg(v___x_646_, v_a_645_, v___x_647_);
if (v___x_648_ == 0)
{
uint8_t v___x_649_; 
v___x_649_ = l_Lake_GitRev_isFullSha1(v___y_642_);
if (v___x_649_ == 0)
{
v___y_465_ = v___y_642_;
v___y_466_ = v___y_643_;
v___y_467_ = v___y_644_;
v___y_468_ = v___y_641_;
goto v___jp_464_;
}
else
{
lean_object* v___x_650_; lean_object* v___x_651_; uint8_t v___x_652_; 
v___x_650_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
lean_inc_ref(v___y_642_);
v___x_651_ = l_Lake_GitRepo_findCommit_x3f(v___y_642_, v_repo_251_);
v___x_652_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_652_ == 0)
{
v___y_591_ = v___y_642_;
v___y_592_ = v___y_641_;
v___y_593_ = v___y_643_;
v___y_594_ = v___x_649_;
v___y_595_ = v___y_644_;
v___y_596_ = v___x_648_;
v_a_597_ = v___x_651_;
goto v___jp_590_;
}
else
{
lean_object* v___x_653_; size_t v___x_654_; size_t v___x_655_; lean_object* v___y_656_; uint8_t v___y_657_; 
v___x_653_ = lean_box(0);
v___x_654_ = ((size_t)0ULL);
v___x_655_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_650_, v___x_654_, v___x_655_, v___x_653_, v___y_641_);
v___y_656_ = _res.v0;
v___y_657_ = _res.v1;
}
if (v___y_657_ == 0)
{
lean_dec(v___y_656_);
v___y_591_ = v___y_642_;
v___y_592_ = v___y_641_;
v___y_593_ = v___y_643_;
v___y_594_ = v___x_649_;
v___y_595_ = v___y_644_;
v___y_596_ = v___x_648_;
v_a_597_ = v___x_651_;
goto v___jp_590_;
}
else
{
lean_dec(v___x_651_);
lean_dec_ref(v___y_644_);
lean_dec_ref(v___y_642_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_656_, v___y_657_};
return _res;
}
}
}
}
else
{
lean_object* v___x_658_; lean_object* v___x_659_; uint8_t v___x_660_; 
lean_dec_ref(v___y_644_);
lean_dec_ref(v___y_642_);
v___x_658_ = lean_unsigned_to_nat(0u);
v___x_659_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
v___x_660_ = l_Lake_GitRepo_hasNoDiff(v_repo_251_);
if (v___x_660_ == 0)
{
v___y_629_ = v___y_641_;
v___y_630_ = v___x_658_;
v___y_631_ = v___x_659_;
v_val_632_ = v___x_648_;
goto v___jp_628_;
}
else
{
uint8_t v___x_661_; 
v___x_661_ = 0;
v___y_629_ = v___y_641_;
v___y_630_ = v___x_658_;
v___y_631_ = v___x_659_;
v_val_632_ = v___x_661_;
goto v___jp_628_;
}
}
}
v___jp_662_:
{
lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; uint8_t v___x_670_; 
v___x_667_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_668_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__0));
lean_inc_ref(v_repo_251_);
v___x_669_ = l_Lake_GitRepo_resolveRevision_x3f(v___x_668_, v_repo_251_);
v___x_670_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_670_ == 0)
{
v___y_641_ = v___y_666_;
v___y_642_ = v___y_663_;
v___y_643_ = v___y_664_;
v___y_644_ = v___y_665_;
v_a_645_ = v___x_669_;
goto v___jp_640_;
}
else
{
lean_object* v___x_671_; size_t v___x_672_; size_t v___x_673_; lean_object* v___y_674_; uint8_t v___y_675_; 
v___x_671_ = lean_box(0);
v___x_672_ = ((size_t)0ULL);
v___x_673_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_667_, v___x_672_, v___x_673_, v___x_671_, v___y_666_);
v___y_674_ = _res.v0;
v___y_675_ = _res.v1;
}
if (v___y_675_ == 0)
{
lean_dec(v___y_674_);
v___y_641_ = v___y_666_;
v___y_642_ = v___y_663_;
v___y_643_ = v___y_664_;
v___y_644_ = v___y_665_;
v_a_645_ = v___x_669_;
goto v___jp_640_;
}
else
{
lean_dec(v___x_669_);
lean_dec_ref(v___y_665_);
lean_dec_ref(v___y_663_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_674_, v___y_675_};
return _res;
}
}
}
v___jp_676_:
{
if (lean_obj_tag(v_a_680_) == 1)
{
lean_object* v_val_681_; uint8_t v___x_682_; 
v_val_681_ = lean_ctor_get(v_a_680_, 0);
lean_inc(v_val_681_);
lean_dec_ref_known(v_a_680_, 1);
v___x_682_ = lean_string_dec_eq(v_val_681_, v___y_679_);
if (v___x_682_ == 0)
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; uint8_t v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_683_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__5));
lean_inc_ref(v_name_250_);
v___x_684_ = lean_string_append(v_name_250_, v___x_683_);
v___x_685_ = lean_string_append(v___x_684_, v_val_681_);
lean_dec(v_val_681_);
v___x_686_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__6));
v___x_687_ = lean_string_append(v___x_685_, v___x_686_);
v___x_688_ = lean_string_append(v___x_687_, v___y_679_);
v___x_689_ = 1;
v___x_690_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_690_, 0, v___x_688_);
lean_ctor_set_uint8(v___x_690_, sizeof(void*)*1, v___x_689_);
lean_inc_ref(v_a_254_);
v___x_691_ = lean_apply_2(v_a_254_, v___x_690_, lean_box(0));
v___x_692_ = lean_unsigned_to_nat(0u);
v___x_693_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
lean_inc_ref(v___y_679_);
lean_inc_ref(v___y_678_);
v___x_694_ = l_Lake_GitRepo_setRemoteUrl(v___y_678_, v___y_679_, v_repo_251_, v___x_693_);
if (lean_ptr_tag(v___x_694_) == 0)
{
lean_object* v_a_695_; lean_object* v___x_696_; uint8_t v___x_697_; 
v_a_695_ = lean_ctor_get(v___x_694_, 1);
lean_inc(v_a_695_);
lean_dec_ref_known(v___x_694_, 2);
v___x_696_ = lean_array_get_size(v_a_695_);
v___x_697_ = lean_nat_dec_lt(v___x_692_, v___x_696_);
if (v___x_697_ == 0)
{
lean_dec(v_a_695_);
v___y_663_ = v___y_677_;
v___y_664_ = v___y_678_;
v___y_665_ = v___y_679_;
v___y_666_ = v_a_254_;
goto v___jp_662_;
}
else
{
lean_object* v___x_698_; size_t v___x_699_; size_t v___x_700_; lean_object* v___y_701_; uint8_t v___y_702_; 
v___x_698_ = lean_box(0);
v___x_699_ = ((size_t)0ULL);
v___x_700_ = lean_usize_of_nat(v___x_696_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_695_, v___x_699_, v___x_700_, v___x_698_, v_a_254_);
v___y_701_ = _res.v0;
v___y_702_ = _res.v1;
}
lean_dec(v_a_695_);
if (v___y_702_ == 0)
{
lean_dec(v___y_701_);
v___y_663_ = v___y_677_;
v___y_664_ = v___y_678_;
v___y_665_ = v___y_679_;
v___y_666_ = v_a_254_;
goto v___jp_662_;
}
else
{
lean_dec_ref(v___y_679_);
lean_dec_ref(v___y_677_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_701_, v___y_702_};
return _res;
}
}
}
else
{
lean_object* v_a_703_; lean_object* v___x_704_; uint8_t v___x_705_; 
lean_dec_ref(v___y_679_);
lean_dec_ref(v___y_677_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
v_a_703_ = lean_ctor_get(v___x_694_, 1);
lean_inc(v_a_703_);
lean_dec_ref_known(v___x_694_, 2);
v___x_704_ = lean_array_get_size(v_a_703_);
v___x_705_ = lean_nat_dec_lt(v___x_692_, v___x_704_);
if (v___x_705_ == 0)
{
lean_object* v___x_706_; uint8_t v_tag_707_; 
lean_dec(v_a_703_);
v___x_706_ = lean_box(0);
v_tag_707_ = 1;
struct lean_results_1 _res = {v___x_706_, v_tag_707_};
return _res;
}
else
{
lean_object* v___x_708_; size_t v___x_709_; size_t v___x_710_; lean_object* v___y_711_; uint8_t v___y_712_; 
v___x_708_ = lean_box(0);
v___x_709_ = ((size_t)0ULL);
v___x_710_ = lean_usize_of_nat(v___x_704_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_703_, v___x_709_, v___x_710_, v___x_708_, v_a_254_);
v___y_711_ = _res.v0;
v___y_712_ = _res.v1;
}
lean_dec(v_a_703_);
if (v___y_712_ == 0)
{
uint8_t v_tag_713_; 
lean_dec(v___y_711_);
v_tag_713_ = 1;
struct lean_results_1 _res = {v___x_708_, v_tag_713_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_711_, v___y_712_};
return _res;
}
}
}
}
else
{
lean_dec(v_val_681_);
v___y_663_ = v___y_677_;
v___y_664_ = v___y_678_;
v___y_665_ = v___y_679_;
v___y_666_ = v_a_254_;
goto v___jp_662_;
}
}
else
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; 
lean_dec(v_a_680_);
v___x_714_ = lean_unsigned_to_nat(0u);
v___x_715_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
lean_inc_ref(v___y_679_);
lean_inc_ref(v___y_678_);
v___x_716_ = l_Lake_GitRepo_addRemote(v___y_678_, v___y_679_, v_repo_251_, v___x_715_);
if (lean_ptr_tag(v___x_716_) == 0)
{
lean_object* v_a_717_; lean_object* v___x_718_; uint8_t v___x_719_; 
v_a_717_ = lean_ctor_get(v___x_716_, 1);
lean_inc(v_a_717_);
lean_dec_ref_known(v___x_716_, 2);
v___x_718_ = lean_array_get_size(v_a_717_);
v___x_719_ = lean_nat_dec_lt(v___x_714_, v___x_718_);
if (v___x_719_ == 0)
{
lean_dec(v_a_717_);
v___y_663_ = v___y_677_;
v___y_664_ = v___y_678_;
v___y_665_ = v___y_679_;
v___y_666_ = v_a_254_;
goto v___jp_662_;
}
else
{
lean_object* v___x_720_; size_t v___x_721_; size_t v___x_722_; lean_object* v___y_723_; uint8_t v___y_724_; 
v___x_720_ = lean_box(0);
v___x_721_ = ((size_t)0ULL);
v___x_722_ = lean_usize_of_nat(v___x_718_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_717_, v___x_721_, v___x_722_, v___x_720_, v_a_254_);
v___y_723_ = _res.v0;
v___y_724_ = _res.v1;
}
lean_dec(v_a_717_);
if (v___y_724_ == 0)
{
lean_dec(v___y_723_);
v___y_663_ = v___y_677_;
v___y_664_ = v___y_678_;
v___y_665_ = v___y_679_;
v___y_666_ = v_a_254_;
goto v___jp_662_;
}
else
{
lean_dec_ref(v___y_679_);
lean_dec_ref(v___y_677_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_723_, v___y_724_};
return _res;
}
}
}
else
{
lean_object* v_a_725_; lean_object* v___x_726_; uint8_t v___x_727_; 
lean_dec_ref(v___y_679_);
lean_dec_ref(v___y_677_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
v_a_725_ = lean_ctor_get(v___x_716_, 1);
lean_inc(v_a_725_);
lean_dec_ref_known(v___x_716_, 2);
v___x_726_ = lean_array_get_size(v_a_725_);
v___x_727_ = lean_nat_dec_lt(v___x_714_, v___x_726_);
if (v___x_727_ == 0)
{
lean_object* v___x_728_; uint8_t v_tag_729_; 
lean_dec(v_a_725_);
v___x_728_ = lean_box(0);
v_tag_729_ = 1;
struct lean_results_1 _res = {v___x_728_, v_tag_729_};
return _res;
}
else
{
lean_object* v___x_730_; size_t v___x_731_; size_t v___x_732_; lean_object* v___y_733_; uint8_t v___y_734_; 
v___x_730_ = lean_box(0);
v___x_731_ = ((size_t)0ULL);
v___x_732_ = lean_usize_of_nat(v___x_726_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_725_, v___x_731_, v___x_732_, v___x_730_, v_a_254_);
v___y_733_ = _res.v0;
v___y_734_ = _res.v1;
}
lean_dec(v_a_725_);
if (v___y_734_ == 0)
{
uint8_t v_tag_735_; 
lean_dec(v___y_733_);
v_tag_735_ = 1;
struct lean_results_1 _res = {v___x_730_, v_tag_735_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_733_, v___y_734_};
return _res;
}
}
}
}
}
v___jp_736_:
{
if (v_a_740_ == 0)
{
lean_object* v___x_741_; lean_object* v___x_742_; uint8_t v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___y_746_; uint8_t v___y_747_; 
v___x_741_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__7));
lean_inc_ref(v_name_250_);
v___x_742_ = lean_string_append(v_name_250_, v___x_741_);
v___x_743_ = 1;
v___x_744_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_744_, 0, v___x_742_);
lean_ctor_set_uint8(v___x_744_, sizeof(void*)*1, v___x_743_);
lean_inc_ref(v_a_254_);
v___x_745_ = lean_apply_2(v_a_254_, v___x_744_, lean_box(0));
lean_inc_ref(v_repo_251_);
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v_repo_251_);
v___y_746_ = _res.v0;
v___y_747_ = _res.v1;
}
if (v___y_747_ == 0)
{
lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; 
lean_dec(v___y_746_);
v___x_748_ = lean_unsigned_to_nat(0u);
v___x_749_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
v___x_750_ = l_Lake_GitRepo_quietInit(v_repo_251_, v___x_749_);
if (lean_ptr_tag(v___x_750_) == 0)
{
lean_object* v_a_751_; lean_object* v___x_752_; uint8_t v___x_753_; 
v_a_751_ = lean_ctor_get(v___x_750_, 1);
lean_inc(v_a_751_);
lean_dec_ref_known(v___x_750_, 2);
v___x_752_ = lean_array_get_size(v_a_751_);
v___x_753_ = lean_nat_dec_lt(v___x_748_, v___x_752_);
if (v___x_753_ == 0)
{
lean_dec(v_a_751_);
v___y_502_ = v___y_737_;
v___y_503_ = v___y_738_;
v___y_504_ = v___y_739_;
goto v___jp_501_;
}
else
{
lean_object* v___x_754_; size_t v___x_755_; size_t v___x_756_; lean_object* v___y_757_; uint8_t v___y_758_; 
v___x_754_ = lean_box(0);
v___x_755_ = ((size_t)0ULL);
v___x_756_ = lean_usize_of_nat(v___x_752_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_751_, v___x_755_, v___x_756_, v___x_754_, v_a_254_);
v___y_757_ = _res.v0;
v___y_758_ = _res.v1;
}
lean_dec(v_a_751_);
if (v___y_758_ == 0)
{
lean_dec(v___y_757_);
v___y_502_ = v___y_737_;
v___y_503_ = v___y_738_;
v___y_504_ = v___y_739_;
goto v___jp_501_;
}
else
{
lean_dec_ref(v___y_739_);
lean_dec_ref(v___y_737_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_757_, v___y_758_};
return _res;
}
}
}
else
{
lean_object* v_a_759_; lean_object* v___x_760_; uint8_t v___x_761_; 
lean_dec_ref(v___y_739_);
lean_dec_ref(v___y_737_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
v_a_759_ = lean_ctor_get(v___x_750_, 1);
lean_inc(v_a_759_);
lean_dec_ref_known(v___x_750_, 2);
v___x_760_ = lean_array_get_size(v_a_759_);
v___x_761_ = lean_nat_dec_lt(v___x_748_, v___x_760_);
if (v___x_761_ == 0)
{
lean_object* v___x_762_; uint8_t v_tag_763_; 
lean_dec(v_a_759_);
v___x_762_ = lean_box(0);
v_tag_763_ = 1;
struct lean_results_1 _res = {v___x_762_, v_tag_763_};
return _res;
}
else
{
lean_object* v___x_764_; size_t v___x_765_; size_t v___x_766_; lean_object* v___y_767_; uint8_t v___y_768_; 
v___x_764_ = lean_box(0);
v___x_765_ = ((size_t)0ULL);
v___x_766_ = lean_usize_of_nat(v___x_760_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_759_, v___x_765_, v___x_766_, v___x_764_, v_a_254_);
v___y_767_ = _res.v0;
v___y_768_ = _res.v1;
}
lean_dec(v_a_759_);
if (v___y_768_ == 0)
{
uint8_t v_tag_769_; 
lean_dec(v___y_767_);
v_tag_769_ = 1;
struct lean_results_1 _res = {v___x_764_, v_tag_769_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_767_, v___y_768_};
return _res;
}
}
}
}
else
{
lean_object* v___x_770_; uint8_t v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; uint8_t v_tag_775_; 
lean_dec_ref(v___y_739_);
lean_dec_ref(v___y_737_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
v___x_770_ = lean_io_error_to_string(v___y_746_);
v___x_771_ = 3;
v___x_772_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_772_, 0, v___x_770_);
lean_ctor_set_uint8(v___x_772_, sizeof(void*)*1, v___x_771_);
lean_inc_ref(v_a_254_);
v___x_773_ = lean_apply_2(v_a_254_, v___x_772_, lean_box(0));
v___x_774_ = lean_box(0);
v_tag_775_ = 1;
struct lean_results_1 _res = {v___x_774_, v_tag_775_};
return _res;
}
}
else
{
lean_object* v___x_776_; lean_object* v___x_777_; uint8_t v___x_778_; 
v___x_776_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_251_);
lean_inc_ref(v___y_738_);
v___x_777_ = l_Lake_GitRepo_getRemoteUrl_x3f(v___y_738_, v_repo_251_);
v___x_778_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_778_ == 0)
{
v___y_677_ = v___y_737_;
v___y_678_ = v___y_738_;
v___y_679_ = v___y_739_;
v_a_680_ = v___x_777_;
goto v___jp_676_;
}
else
{
lean_object* v___x_779_; size_t v___x_780_; size_t v___x_781_; lean_object* v___y_782_; uint8_t v___y_783_; 
v___x_779_ = lean_box(0);
v___x_780_ = ((size_t)0ULL);
v___x_781_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_776_, v___x_780_, v___x_781_, v___x_779_, v_a_254_);
v___y_782_ = _res.v0;
v___y_783_ = _res.v1;
}
if (v___y_783_ == 0)
{
lean_dec(v___y_782_);
v___y_677_ = v___y_737_;
v___y_678_ = v___y_738_;
v___y_679_ = v___y_739_;
v_a_680_ = v___x_777_;
goto v___jp_676_;
}
else
{
lean_dec(v___x_777_);
lean_dec_ref(v___y_739_);
lean_dec_ref(v___y_737_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_782_, v___y_783_};
return _res;
}
}
}
}
v___jp_784_:
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; uint8_t v___x_791_; uint8_t v___x_792_; 
v___x_788_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_789_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__8));
lean_inc_ref(v_repo_251_);
v___x_790_ = l_System_FilePath_join(v_repo_251_, v___x_789_);
v___x_791_ = l_System_FilePath_pathExists(v___x_790_);
lean_dec_ref(v___x_790_);
v___x_792_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_792_ == 0)
{
v___y_737_ = v___y_785_;
v___y_738_ = v___y_786_;
v___y_739_ = v_a_787_;
v_a_740_ = v___x_791_;
goto v___jp_736_;
}
else
{
lean_object* v___x_793_; size_t v___x_794_; size_t v___x_795_; lean_object* v___y_796_; uint8_t v___y_797_; 
v___x_793_ = lean_box(0);
v___x_794_ = ((size_t)0ULL);
v___x_795_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_788_, v___x_794_, v___x_795_, v___x_793_, v_a_254_);
v___y_796_ = _res.v0;
v___y_797_ = _res.v1;
}
if (v___y_797_ == 0)
{
lean_dec(v___y_796_);
v___y_737_ = v___y_785_;
v___y_738_ = v___y_786_;
v___y_739_ = v_a_787_;
v_a_740_ = v___x_791_;
goto v___jp_736_;
}
else
{
lean_dec_ref(v_a_787_);
lean_dec_ref(v___y_785_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_796_, v___y_797_};
return _res;
}
}
}
v___jp_798_:
{
if (lean_obj_tag(v_a_801_) == 1)
{
lean_object* v_val_802_; 
lean_dec_ref(v_url_252_);
v_val_802_ = lean_ctor_get(v_a_801_, 0);
lean_inc(v_val_802_);
lean_dec_ref_known(v_a_801_, 1);
v___y_785_ = v___y_799_;
v___y_786_ = v___y_800_;
v_a_787_ = v_val_802_;
goto v___jp_784_;
}
else
{
lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; uint8_t v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; uint8_t v_tag_810_; 
lean_dec(v_a_801_);
lean_dec_ref(v___y_799_);
lean_dec_ref(v_repo_251_);
v___x_803_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__0));
v___x_804_ = lean_string_append(v_name_250_, v___x_803_);
v___x_805_ = lean_string_append(v___x_804_, v_url_252_);
lean_dec_ref(v_url_252_);
v___x_806_ = 3;
v___x_807_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_807_, 0, v___x_805_);
lean_ctor_set_uint8(v___x_807_, sizeof(void*)*1, v___x_806_);
lean_inc_ref(v_a_254_);
v___x_808_ = lean_apply_2(v_a_254_, v___x_807_, lean_box(0));
v___x_809_ = lean_box(0);
v_tag_810_ = 1;
struct lean_results_1 _res = {v___x_809_, v_tag_810_};
return _res;
}
}
v___jp_811_:
{
lean_object* v___x_817_; uint8_t v___x_818_; 
v___x_817_ = lean_array_get_size(v___y_813_);
v___x_818_ = lean_nat_dec_lt(v___y_815_, v___x_817_);
if (v___x_818_ == 0)
{
v___y_799_ = v___y_812_;
v___y_800_ = v___y_814_;
v_a_801_ = v_val_816_;
goto v___jp_798_;
}
else
{
lean_object* v___x_819_; size_t v___x_820_; size_t v___x_821_; lean_object* v___y_822_; uint8_t v___y_823_; 
v___x_819_ = lean_box(0);
v___x_820_ = ((size_t)0ULL);
v___x_821_ = lean_usize_of_nat(v___x_817_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_813_, v___x_820_, v___x_821_, v___x_819_, v_a_254_);
v___y_822_ = _res.v0;
v___y_823_ = _res.v1;
}
if (v___y_823_ == 0)
{
lean_dec(v___y_822_);
v___y_799_ = v___y_812_;
v___y_800_ = v___y_814_;
v_a_801_ = v_val_816_;
goto v___jp_798_;
}
else
{
lean_dec(v_val_816_);
lean_dec_ref(v___y_812_);
lean_dec_ref(v_url_252_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_822_, v___y_823_};
return _res;
}
}
}
v___jp_824_:
{
if (v_a_827_ == 0)
{
v___y_785_ = v___y_825_;
v___y_786_ = v___y_826_;
v_a_787_ = v_url_252_;
goto v___jp_784_;
}
else
{
lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; uint8_t v___x_832_; 
v___x_828_ = lean_unsigned_to_nat(0u);
v___x_829_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_url_252_);
v___x_830_ = l_Lake_resolvePath(v_url_252_);
v___x_831_ = lean_string_utf8_byte_size(v___x_830_);
v___x_832_ = lean_nat_dec_eq(v___x_831_, v___x_828_);
if (v___x_832_ == 0)
{
lean_object* v___x_833_; 
v___x_833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_833_, 0, v___x_830_);
v___y_812_ = v___y_825_;
v___y_813_ = v___x_829_;
v___y_814_ = v___y_826_;
v___y_815_ = v___x_828_;
v_val_816_ = v___x_833_;
goto v___jp_811_;
}
else
{
lean_object* v___x_834_; 
lean_dec_ref(v___x_830_);
v___x_834_ = lean_box(0);
v___y_812_ = v___y_825_;
v___y_813_ = v___x_829_;
v___y_814_ = v___y_826_;
v___y_815_ = v___x_828_;
v_val_816_ = v___x_834_;
goto v___jp_811_;
}
}
}
v___jp_835_:
{
lean_object* v_remote_837_; lean_object* v___x_838_; uint8_t v___x_839_; uint8_t v___x_840_; 
v_remote_837_ = l_Lake_Git_defaultRemote;
v___x_838_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_839_ = l_System_FilePath_pathExists(v_url_252_);
v___x_840_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_840_ == 0)
{
v___y_825_ = v___y_836_;
v___y_826_ = v_remote_837_;
v_a_827_ = v___x_839_;
goto v___jp_824_;
}
else
{
lean_object* v___x_841_; size_t v___x_842_; size_t v___x_843_; lean_object* v___y_844_; uint8_t v___y_845_; 
v___x_841_ = lean_box(0);
v___x_842_ = ((size_t)0ULL);
v___x_843_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_838_, v___x_842_, v___x_843_, v___x_841_, v_a_254_);
v___y_844_ = _res.v0;
v___y_845_ = _res.v1;
}
if (v___y_845_ == 0)
{
lean_dec(v___y_844_);
v___y_825_ = v___y_836_;
v___y_826_ = v_remote_837_;
v_a_827_ = v___x_839_;
goto v___jp_824_;
}
else
{
lean_dec_ref(v___y_836_);
lean_dec_ref(v_url_252_);
lean_dec_ref(v_repo_251_);
lean_dec_ref(v_name_250_);
struct lean_results_1 _res = {v___y_844_, v___y_845_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___boxed(lean_object* v_name_848_, lean_object* v_repo_849_, lean_object* v_url_850_, lean_object* v_rev_x3f_851_, lean_object* v_a_852_, lean_object* v_a_853_){
_start:
{
lean_object* v_res_854_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo(v_name_848_, v_repo_849_, v_url_850_, v_rev_x3f_851_, v_a_852_);
v_res_854_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_854_, 0, _res.v0);
}
lean_dec_ref(v_a_852_);
return v_res_854_;
}
}
static lean_object* _init_l_Lake_instInhabitedMaterializedDep_default___closed__4(void){
_start:
{
lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_861_ = l_Lake_instInhabitedPackageEntry_default;
v___x_862_ = ((lean_object*)(l_Lake_instInhabitedMaterializedDep_default___closed__3));
v___x_863_ = ((lean_object*)(l_Lake_instInhabitedMaterializedDep_default___closed__0));
v___x_864_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_864_, 0, v___x_863_);
lean_ctor_set(v___x_864_, 1, v___x_863_);
lean_ctor_set(v___x_864_, 2, v___x_863_);
lean_ctor_set(v___x_864_, 3, v___x_862_);
lean_ctor_set(v___x_864_, 4, v___x_861_);
return v___x_864_;
}
}
static lean_object* _init_l_Lake_instInhabitedMaterializedDep_default(void){
_start:
{
lean_object* v___x_865_; 
v___x_865_ = lean_obj_once(&l_Lake_instInhabitedMaterializedDep_default___closed__4, &l_Lake_instInhabitedMaterializedDep_default___closed__4_once, _init_l_Lake_instInhabitedMaterializedDep_default___closed__4);
return v___x_865_;
}
}
static lean_object* _init_l_Lake_instInhabitedMaterializedDep(void){
_start:
{
lean_object* v___x_866_; 
v___x_866_ = l_Lake_instInhabitedMaterializedDep_default;
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_name(lean_object* v_self_867_){
_start:
{
lean_object* v_manifestEntry_868_; lean_object* v_name_869_; 
v_manifestEntry_868_ = lean_ctor_get(v_self_867_, 4);
v_name_869_ = lean_ctor_get(v_manifestEntry_868_, 0);
lean_inc(v_name_869_);
return v_name_869_;
}
}
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_name___boxed(lean_object* v_self_870_){
_start:
{
lean_object* v_res_871_; 
v_res_871_ = l_Lake_MaterializedDep_name(v_self_870_);
lean_dec_ref(v_self_870_);
return v_res_871_;
}
}
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_prettyName(lean_object* v_self_872_){
_start:
{
lean_object* v_manifestEntry_873_; lean_object* v_name_874_; uint8_t v___x_875_; lean_object* v___x_876_; 
v_manifestEntry_873_ = lean_ctor_get(v_self_872_, 4);
lean_inc_ref(v_manifestEntry_873_);
lean_dec_ref(v_self_872_);
v_name_874_ = lean_ctor_get(v_manifestEntry_873_, 0);
lean_inc(v_name_874_);
lean_dec_ref(v_manifestEntry_873_);
v___x_875_ = 0;
v___x_876_ = l_Lean_Name_toString(v_name_874_, v___x_875_);
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_scope(lean_object* v_self_877_){
_start:
{
lean_object* v_manifestEntry_878_; lean_object* v_scope_879_; 
v_manifestEntry_878_ = lean_ctor_get(v_self_877_, 4);
v_scope_879_ = lean_ctor_get(v_manifestEntry_878_, 1);
lean_inc_ref(v_scope_879_);
return v_scope_879_;
}
}
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_scope___boxed(lean_object* v_self_880_){
_start:
{
lean_object* v_res_881_; 
v_res_881_ = l_Lake_MaterializedDep_scope(v_self_880_);
lean_dec_ref(v_self_880_);
return v_res_881_;
}
}
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_relManifestFile_x3f(lean_object* v_self_882_){
_start:
{
lean_object* v_manifestEntry_883_; lean_object* v_manifestFile_x3f_884_; 
v_manifestEntry_883_ = lean_ctor_get(v_self_882_, 4);
v_manifestFile_x3f_884_ = lean_ctor_get(v_manifestEntry_883_, 3);
lean_inc(v_manifestFile_x3f_884_);
return v_manifestFile_x3f_884_;
}
}
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_relManifestFile_x3f___boxed(lean_object* v_self_885_){
_start:
{
lean_object* v_res_886_; 
v_res_886_ = l_Lake_MaterializedDep_relManifestFile_x3f(v_self_885_);
lean_dec_ref(v_self_885_);
return v_res_886_;
}
}
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_relManifestFile(lean_object* v_self_887_){
_start:
{
lean_object* v_manifestEntry_888_; lean_object* v_manifestFile_x3f_889_; 
v_manifestEntry_888_ = lean_ctor_get(v_self_887_, 4);
v_manifestFile_x3f_889_ = lean_ctor_get(v_manifestEntry_888_, 3);
if (!lean_is_scalar(v_manifestFile_x3f_889_))
{
lean_object* v_val_891_; 
v_val_891_ = lean_ctor_get(v_manifestFile_x3f_889_, 0);
lean_inc(v_val_891_);
return v_val_891_;
}
else
{
lean_object* v___x_890_; 
v___x_890_ = l_Lake_defaultManifestFile;
return v___x_890_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_relManifestFile___boxed(lean_object* v_self_892_){
_start:
{
lean_object* v_res_893_; 
v_res_893_ = l_Lake_MaterializedDep_relManifestFile(v_self_892_);
lean_dec_ref(v_self_892_);
return v_res_893_;
}
}
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_manifestFile(lean_object* v_self_894_){
_start:
{
lean_object* v_manifestEntry_895_; lean_object* v_manifestFile_x3f_896_; 
v_manifestEntry_895_ = lean_ctor_get(v_self_894_, 4);
v_manifestFile_x3f_896_ = lean_ctor_get(v_manifestEntry_895_, 3);
if (!lean_is_scalar(v_manifestFile_x3f_896_))
{
lean_object* v_pkgDir_900_; lean_object* v_val_901_; lean_object* v___x_902_; 
lean_inc_ref(v_manifestFile_x3f_896_);
v_pkgDir_900_ = lean_ctor_get(v_self_894_, 0);
lean_inc_ref(v_pkgDir_900_);
lean_dec_ref(v_self_894_);
v_val_901_ = lean_ctor_get(v_manifestFile_x3f_896_, 0);
lean_inc(v_val_901_);
lean_dec_ref_known(v_manifestFile_x3f_896_, 1);
v___x_902_ = l_Lake_joinRelative(v_pkgDir_900_, v_val_901_);
return v___x_902_;
}
else
{
lean_object* v_pkgDir_897_; lean_object* v___x_898_; lean_object* v___x_899_; 
v_pkgDir_897_ = lean_ctor_get(v_self_894_, 0);
lean_inc_ref(v_pkgDir_897_);
lean_dec_ref(v_self_894_);
v___x_898_ = l_Lake_defaultManifestFile;
v___x_899_ = l_Lake_joinRelative(v_pkgDir_897_, v___x_898_);
return v___x_899_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_relConfigFile(lean_object* v_self_903_){
_start:
{
lean_object* v_manifestEntry_904_; lean_object* v_configFile_905_; 
v_manifestEntry_904_ = lean_ctor_get(v_self_903_, 4);
v_configFile_905_ = lean_ctor_get(v_manifestEntry_904_, 2);
lean_inc_ref(v_configFile_905_);
return v_configFile_905_;
}
}
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_relConfigFile___boxed(lean_object* v_self_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l_Lake_MaterializedDep_relConfigFile(v_self_906_);
lean_dec_ref(v_self_906_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_configFile(lean_object* v_self_908_){
_start:
{
lean_object* v_manifestEntry_909_; lean_object* v_pkgDir_910_; lean_object* v_configFile_911_; lean_object* v___x_912_; 
v_manifestEntry_909_ = lean_ctor_get(v_self_908_, 4);
lean_inc_ref(v_manifestEntry_909_);
v_pkgDir_910_ = lean_ctor_get(v_self_908_, 0);
lean_inc_ref(v_pkgDir_910_);
lean_dec_ref(v_self_908_);
v_configFile_911_ = lean_ctor_get(v_manifestEntry_909_, 2);
lean_inc_ref(v_configFile_911_);
lean_dec_ref(v_manifestEntry_909_);
v___x_912_ = l_Lake_joinRelative(v_pkgDir_910_, v_configFile_911_);
return v___x_912_;
}
}
LEAN_EXPORT uint8_t l_Lake_MaterializedDep_fixedToolchain(lean_object* v_self_913_){
_start:
{
lean_object* v_manifest_x3f_914_; 
v_manifest_x3f_914_ = lean_ctor_get(v_self_913_, 3);
if (lean_ptr_tag(v_manifest_x3f_914_) == 1)
{
lean_object* v_a_915_; uint8_t v_fixedToolchain_916_; 
v_a_915_ = lean_ctor_get(v_manifest_x3f_914_, 0);
v_fixedToolchain_916_ = lean_ctor_get_uint8(v_a_915_, sizeof(void*)*4);
return v_fixedToolchain_916_;
}
else
{
uint8_t v___x_917_; 
v___x_917_ = 0;
return v___x_917_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MaterializedDep_fixedToolchain___boxed(lean_object* v_self_918_){
_start:
{
uint8_t v_res_919_; lean_object* v_r_920_; 
v_res_919_ = l_Lake_MaterializedDep_fixedToolchain(v_self_918_);
lean_dec_ref(v_self_918_);
v_r_920_ = lean_box(v_res_919_);
return v_r_920_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed(lean_object* v_dep_929_){
_start:
{
lean_object* v_name_930_; lean_object* v_scope_931_; lean_object* v_version_932_; lean_object* v_fst_934_; lean_object* v_snd_935_; 
v_name_930_ = lean_ctor_get(v_dep_929_, 0);
lean_inc(v_name_930_);
v_scope_931_ = lean_ctor_get(v_dep_929_, 1);
lean_inc_ref(v_scope_931_);
v_version_932_ = lean_ctor_get(v_dep_929_, 2);
lean_inc(v_version_932_);
lean_dec_ref(v_dep_929_);
switch(lean_obj_tag(v_version_932_))
{
case 0:
{
lean_object* v___x_958_; 
v___x_958_ = ((lean_object*)(l_Lake_instInhabitedMaterializedDep_default___closed__0));
v_fst_934_ = v___x_958_;
v_snd_935_ = v___x_958_;
goto v___jp_933_;
}
case 1:
{
lean_object* v_rev_959_; lean_object* v___x_961_; uint8_t v_isShared_962_; uint8_t v_isSharedCheck_974_; 
v_rev_959_ = lean_ctor_get(v_version_932_, 0);
v_isSharedCheck_974_ = !lean_is_exclusive(v_version_932_);
if (v_isSharedCheck_974_ == 0)
{
v___x_961_ = v_version_932_;
v_isShared_962_ = v_isSharedCheck_974_;
goto v_resetjp_960_;
}
else
{
lean_inc(v_rev_959_);
lean_dec(v_version_932_);
v___x_961_ = lean_box(0);
v_isShared_962_ = v_isSharedCheck_974_;
goto v_resetjp_960_;
}
v_resetjp_960_:
{
lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_966_; 
v___x_963_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__5));
v___x_964_ = l_String_quote(v_rev_959_);
if (v_isShared_962_ == 0)
{
lean_ctor_set_tag(v___x_961_, 3);
lean_ctor_set(v___x_961_, 0, v___x_964_);
v___x_966_ = v___x_961_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v___x_964_);
v___x_966_ = v_reuseFailAlloc_973_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; 
v___x_967_ = l_Std_Format_defWidth;
v___x_968_ = lean_unsigned_to_nat(0u);
v___x_969_ = l_Std_Format_pretty(v___x_966_, v___x_967_, v___x_968_, v___x_968_);
v___x_970_ = lean_string_append(v___x_963_, v___x_969_);
v___x_971_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__6));
v___x_972_ = lean_string_append(v___x_971_, v___x_969_);
lean_dec_ref(v___x_969_);
v_fst_934_ = v___x_970_;
v_snd_935_ = v___x_972_;
goto v___jp_933_;
}
}
}
case 2:
{
lean_object* v_ver_975_; lean_object* v___x_977_; uint8_t v_isShared_978_; uint8_t v_isSharedCheck_991_; 
v_ver_975_ = lean_ctor_get(v_version_932_, 0);
v_isSharedCheck_991_ = !lean_is_exclusive(v_version_932_);
if (v_isSharedCheck_991_ == 0)
{
v___x_977_ = v_version_932_;
v_isShared_978_ = v_isSharedCheck_991_;
goto v_resetjp_976_;
}
else
{
lean_inc(v_ver_975_);
lean_dec(v_version_932_);
v___x_977_ = lean_box(0);
v_isShared_978_ = v_isSharedCheck_991_;
goto v_resetjp_976_;
}
v_resetjp_976_:
{
lean_object* v_toString_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_983_; 
v_toString_979_ = lean_ctor_get(v_ver_975_, 0);
lean_inc_ref(v_toString_979_);
lean_dec_ref(v_ver_975_);
v___x_980_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__5));
v___x_981_ = l_String_quote(v_toString_979_);
if (v_isShared_978_ == 0)
{
lean_ctor_set_tag(v___x_977_, 3);
lean_ctor_set(v___x_977_, 0, v___x_981_);
v___x_983_ = v___x_977_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v___x_981_);
v___x_983_ = v_reuseFailAlloc_990_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; 
v___x_984_ = l_Std_Format_defWidth;
v___x_985_ = lean_unsigned_to_nat(0u);
v___x_986_ = l_Std_Format_pretty(v___x_983_, v___x_984_, v___x_985_, v___x_985_);
v___x_987_ = lean_string_append(v___x_980_, v___x_986_);
v___x_988_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__7));
v___x_989_ = lean_string_append(v___x_988_, v___x_986_);
lean_dec_ref(v___x_986_);
v_fst_934_ = v___x_987_;
v_snd_935_ = v___x_989_;
goto v___jp_933_;
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_933_:
{
lean_object* v___x_936_; lean_object* v___x_937_; uint8_t v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; 
v___x_936_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__0));
lean_inc_ref(v_scope_931_);
v___x_937_ = lean_string_append(v_scope_931_, v___x_936_);
v___x_938_ = 0;
v___x_939_ = l_Lean_Name_toString(v_name_930_, v___x_938_);
v___x_940_ = lean_string_append(v___x_937_, v___x_939_);
v___x_941_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__1));
v___x_942_ = lean_string_append(v___x_940_, v___x_941_);
v___x_943_ = lean_string_append(v___x_942_, v_scope_931_);
v___x_944_ = lean_string_append(v___x_943_, v___x_936_);
v___x_945_ = lean_string_append(v___x_944_, v___x_939_);
v___x_946_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__2));
v___x_947_ = lean_string_append(v___x_945_, v___x_946_);
v___x_948_ = lean_string_append(v___x_947_, v_fst_934_);
lean_dec_ref(v_fst_934_);
v___x_949_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__3));
v___x_950_ = lean_string_append(v___x_948_, v___x_949_);
v___x_951_ = lean_string_append(v___x_950_, v_scope_931_);
lean_dec_ref(v_scope_931_);
v___x_952_ = lean_string_append(v___x_951_, v___x_936_);
v___x_953_ = lean_string_append(v___x_952_, v___x_939_);
lean_dec_ref(v___x_939_);
v___x_954_ = lean_string_append(v___x_953_, v___x_946_);
v___x_955_ = lean_string_append(v___x_954_, v_snd_935_);
lean_dec_ref(v_snd_935_);
v___x_956_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__4));
v___x_957_ = lean_string_append(v___x_955_, v___x_956_);
return v___x_957_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_mkPath(lean_object* v_wsDir_992_, lean_object* v_relPkgsDir_993_, lean_object* v_relSrc_994_, lean_object* v_dirName_995_, uint8_t v_copy_996_, uint8_t v_update_997_){
_start:
{
if (v_copy_996_ == 0)
{
uint8_t v_tag_999_; 
lean_dec_ref(v_dirName_995_);
lean_dec_ref(v_relPkgsDir_993_);
lean_dec_ref(v_wsDir_992_);
v_tag_999_ = 0;
struct lean_results_1 _res = {v_relSrc_994_, v_tag_999_};
return _res;
}
else
{
lean_object* v_relDst_1000_; lean_object* v_dst_1001_; 
v_relDst_1000_ = l_Lake_joinRelative(v_relPkgsDir_993_, v_dirName_995_);
lean_inc_ref(v_relDst_1000_);
lean_inc_ref(v_wsDir_992_);
v_dst_1001_ = l_Lake_joinRelative(v_wsDir_992_, v_relDst_1000_);
if (v_update_997_ == 0)
{
uint8_t v___x_1008_; 
v___x_1008_ = l_System_FilePath_pathExists(v_dst_1001_);
if (v___x_1008_ == 0)
{
goto v___jp_1002_;
}
else
{
uint8_t v_tag_1009_; 
lean_dec_ref(v_dst_1001_);
lean_dec_ref(v_relSrc_994_);
lean_dec_ref(v_wsDir_992_);
v_tag_1009_ = 0;
struct lean_results_1 _res = {v_relDst_1000_, v_tag_1009_};
return _res;
}
}
else
{
lean_object* v___y_1010_; uint8_t v___y_1011_; 
{
struct lean_results_1 _res = l_Lake_removeDirAllIfExists(v_dst_1001_);
v___y_1010_ = _res.v0;
v___y_1011_ = _res.v1;
}
if (v___y_1011_ == 0)
{
lean_dec(v___y_1010_);
goto v___jp_1002_;
}
else
{
uint8_t v_tag_1012_; 
lean_dec_ref(v_dst_1001_);
lean_dec_ref(v_relDst_1000_);
lean_dec_ref(v_relSrc_994_);
lean_dec_ref(v_wsDir_992_);
v_tag_1012_ = 1;
struct lean_results_1 _res = {v___y_1010_, v_tag_1012_};
return _res;
}
}
v___jp_1002_:
{
lean_object* v_src_1003_; lean_object* v___y_1004_; uint8_t v___y_1005_; 
v_src_1003_ = l_Lake_joinRelative(v_wsDir_992_, v_relSrc_994_);
{
struct lean_results_1 _res = l_Lake_copyDirAll(v_src_1003_, v_dst_1001_);
v___y_1004_ = _res.v0;
v___y_1005_ = _res.v1;
}
if (v___y_1005_ == 0)
{
uint8_t v_tag_1006_; 
lean_dec(v___y_1004_);
v_tag_1006_ = 0;
struct lean_results_1 _res = {v_relDst_1000_, v_tag_1006_};
return _res;
}
else
{
uint8_t v_tag_1007_; 
lean_dec_ref(v_relDst_1000_);
v_tag_1007_ = 1;
struct lean_results_1 _res = {v___y_1004_, v_tag_1007_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_mkPath___boxed(lean_object* v_wsDir_1013_, lean_object* v_relPkgsDir_1014_, lean_object* v_relSrc_1015_, lean_object* v_dirName_1016_, lean_object* v_copy_1017_, lean_object* v_update_1018_, lean_object* v_a_1019_){
_start:
{
uint8_t v_copy_boxed_1020_; uint8_t v_update_boxed_1021_; lean_object* v_res_1022_; 
v_copy_boxed_1020_ = lean_unbox(v_copy_1017_);
v_update_boxed_1021_ = lean_unbox(v_update_1018_);
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_mkPath(v_wsDir_1013_, v_relPkgsDir_1014_, v_relSrc_1015_, v_dirName_1016_, v_copy_boxed_1020_, v_update_boxed_1021_);
v_res_1022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1022_, 0, _res.v0);
}
return v_res_1022_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep(lean_object* v_dep_1024_, uint8_t v_inherited_1025_, lean_object* v_wsDir_1026_, lean_object* v_name_1027_, lean_object* v_relPkgDir_1028_, lean_object* v_remoteUrl_1029_, lean_object* v_src_1030_, lean_object* v_a_1031_){
_start:
{
lean_object* v___y_1034_; lean_object* v_a_1035_; lean_object* v___f_1052_; lean_object* v___y_1054_; lean_object* v___y_1055_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v_val_1058_; lean_object* v_pkgDir_1068_; lean_object* v_a_1070_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v_val_1101_; lean_object* v___x_1110_; lean_object* v___x_1111_; uint8_t v___x_1112_; 
v___f_1052_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__1));
lean_inc_ref(v_relPkgDir_1028_);
v_pkgDir_1068_ = l_Lake_joinRelative(v_wsDir_1026_, v_relPkgDir_1028_);
v___x_1097_ = lean_obj_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3);
v___x_1098_ = lean_unsigned_to_nat(0u);
v___x_1099_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_pkgDir_1068_);
v___x_1110_ = l_Lake_resolvePath(v_pkgDir_1068_);
v___x_1111_ = lean_string_utf8_byte_size(v___x_1110_);
v___x_1112_ = lean_nat_dec_eq(v___x_1111_, v___x_1098_);
if (v___x_1112_ == 0)
{
lean_object* v___x_1113_; 
v___x_1113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1113_, 0, v___x_1110_);
v_val_1101_ = v___x_1113_;
goto v___jp_1100_;
}
else
{
lean_object* v___x_1114_; 
lean_dec_ref(v___x_1110_);
v___x_1114_ = lean_box(0);
v_val_1101_ = v___x_1114_;
goto v___jp_1100_;
}
v___jp_1033_:
{
lean_object* v_name_1036_; lean_object* v_scope_1037_; lean_object* v___x_1039_; uint8_t v_isShared_1040_; uint8_t v_isSharedCheck_1048_; 
v_name_1036_ = lean_ctor_get(v_dep_1024_, 0);
v_scope_1037_ = lean_ctor_get(v_dep_1024_, 1);
v_isSharedCheck_1048_ = !lean_is_exclusive(v_dep_1024_);
if (v_isSharedCheck_1048_ == 0)
{
lean_object* v_unused_1049_; lean_object* v_unused_1050_; lean_object* v_unused_1051_; 
v_unused_1049_ = lean_ctor_get(v_dep_1024_, 4);
lean_dec(v_unused_1049_);
v_unused_1050_ = lean_ctor_get(v_dep_1024_, 3);
lean_dec(v_unused_1050_);
v_unused_1051_ = lean_ctor_get(v_dep_1024_, 2);
lean_dec(v_unused_1051_);
v___x_1039_ = v_dep_1024_;
v_isShared_1040_ = v_isSharedCheck_1048_;
goto v_resetjp_1038_;
}
else
{
lean_inc(v_scope_1037_);
lean_inc(v_name_1036_);
lean_dec(v_dep_1024_);
v___x_1039_ = lean_box(0);
v_isShared_1040_ = v_isSharedCheck_1048_;
goto v_resetjp_1038_;
}
v_resetjp_1038_:
{
lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1045_; 
v___x_1041_ = l_Lake_defaultConfigFile;
v___x_1042_ = lean_box(0);
v___x_1043_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1043_, 0, v_name_1036_);
lean_ctor_set(v___x_1043_, 1, v_scope_1037_);
lean_ctor_set(v___x_1043_, 2, v___x_1041_);
lean_ctor_set(v___x_1043_, 3, v___x_1042_);
lean_ctor_set(v___x_1043_, 4, v_src_1030_);
lean_ctor_set_uint8(v___x_1043_, sizeof(void*)*5, v_inherited_1025_);
if (v_isShared_1040_ == 0)
{
lean_ctor_set(v___x_1039_, 4, v___x_1043_);
lean_ctor_set(v___x_1039_, 3, v_a_1035_);
lean_ctor_set(v___x_1039_, 2, v_remoteUrl_1029_);
lean_ctor_set(v___x_1039_, 1, v_relPkgDir_1028_);
lean_ctor_set(v___x_1039_, 0, v___y_1034_);
v___x_1045_ = v___x_1039_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1047_; 
v_reuseFailAlloc_1047_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1047_, 0, v___y_1034_);
lean_ctor_set(v_reuseFailAlloc_1047_, 1, v_relPkgDir_1028_);
lean_ctor_set(v_reuseFailAlloc_1047_, 2, v_remoteUrl_1029_);
lean_ctor_set(v_reuseFailAlloc_1047_, 3, v_a_1035_);
lean_ctor_set(v_reuseFailAlloc_1047_, 4, v___x_1043_);
v___x_1045_ = v_reuseFailAlloc_1047_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
uint8_t v_tag_1046_; 
v_tag_1046_ = 0;
struct lean_results_1 _res = {v___x_1045_, v_tag_1046_};
return _res;
}
}
}
v___jp_1053_:
{
lean_object* v___x_1059_; uint8_t v___x_1060_; 
v___x_1059_ = lean_array_get_size(v___y_1056_);
v___x_1060_ = lean_nat_dec_lt(v___y_1054_, v___x_1059_);
if (v___x_1060_ == 0)
{
v___y_1034_ = v___y_1055_;
v_a_1035_ = v_val_1058_;
goto v___jp_1033_;
}
else
{
lean_object* v___x_1061_; size_t v___x_1062_; size_t v___x_1063_; lean_object* v___x_1699__overap_1064_; lean_object* v___x_1065_; 
v___x_1061_ = lean_box(0);
v___x_1062_ = ((size_t)0ULL);
v___x_1063_ = lean_usize_of_nat(v___x_1059_);
lean_inc_ref(v___y_1056_);
lean_inc_ref(v___y_1057_);
v___x_1699__overap_1064_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___y_1057_, v___f_1052_, v___y_1056_, v___x_1062_, v___x_1063_, v___x_1061_);
lean_inc_ref(v_a_1031_);
v___x_1065_ = lean_apply_2(v___x_1699__overap_1064_, v_a_1031_, lean_box(0));
if (lean_ptr_tag(v___x_1065_) == 0)
{
lean_dec_ref_known(v___x_1065_, 1);
v___y_1034_ = v___y_1055_;
v_a_1035_ = v_val_1058_;
goto v___jp_1033_;
}
else
{
lean_object* v_a_1066_; uint8_t v_tag_1067_; 
lean_dec_ref(v_val_1058_);
lean_dec_ref(v___y_1055_);
lean_dec_ref(v_src_1030_);
lean_dec_ref(v_remoteUrl_1029_);
lean_dec_ref(v_relPkgDir_1028_);
lean_dec_ref(v_dep_1024_);
v_a_1066_ = lean_ctor_get(v___x_1065_, 0);
lean_inc(v_a_1066_);
lean_dec_ref_known(v___x_1065_, 1);
v_tag_1067_ = 1;
struct lean_results_1 _res = {v_a_1066_, v_tag_1067_};
return _res;
}
}
}
v___jp_1069_:
{
if (lean_obj_tag(v_a_1070_) == 1)
{
lean_object* v_val_1071_; lean_object* v___x_1073_; uint8_t v_isShared_1074_; uint8_t v_isSharedCheck_1088_; 
lean_dec_ref(v_pkgDir_1068_);
lean_dec_ref(v_name_1027_);
v_val_1071_ = lean_ctor_get(v_a_1070_, 0);
v_isSharedCheck_1088_ = !lean_is_exclusive(v_a_1070_);
if (v_isSharedCheck_1088_ == 0)
{
v___x_1073_ = v_a_1070_;
v_isShared_1074_ = v_isSharedCheck_1088_;
goto v_resetjp_1072_;
}
else
{
lean_inc(v_val_1071_);
lean_dec(v_a_1070_);
v___x_1073_ = lean_box(0);
v_isShared_1074_ = v_isSharedCheck_1088_;
goto v_resetjp_1072_;
}
v_resetjp_1072_:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___y_1080_; uint8_t v___y_1081_; 
v___x_1075_ = l_Lake_defaultManifestFile;
lean_inc(v_val_1071_);
v___x_1076_ = l_Lake_joinRelative(v_val_1071_, v___x_1075_);
v___x_1077_ = lean_obj_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3);
v___x_1078_ = lean_unsigned_to_nat(0u);
v___x_1079_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
{
struct lean_results_1 _res = l_Lake_Manifest_load(v___x_1076_);
v___y_1080_ = _res.v0;
v___y_1081_ = _res.v1;
}
if (v___y_1081_ == 0)
{
lean_object* v___x_1083_; 
if (v_isShared_1074_ == 0)
{
lean_ctor_set(v___x_1073_, 0, v___y_1080_);
v___x_1083_ = v___x_1073_;
goto v_reusejp_1082_;
}
else
{
lean_object* v_reuseFailAlloc_1084_; 
v_reuseFailAlloc_1084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1084_, 0, v___y_1080_);
v___x_1083_ = v_reuseFailAlloc_1084_;
goto v_reusejp_1082_;
}
v_reusejp_1082_:
{
v___y_1054_ = v___x_1078_;
v___y_1055_ = v_val_1071_;
v___y_1056_ = v___x_1079_;
v___y_1057_ = v___x_1077_;
v_val_1058_ = v___x_1083_;
goto v___jp_1053_;
}
}
else
{
lean_object* v___x_1086_; 
if (v_isShared_1074_ == 0)
{
lean_ctor_set_tag(v___x_1073_, 0);
lean_ctor_set(v___x_1073_, 0, v___y_1080_);
v___x_1086_ = v___x_1073_;
goto v_reusejp_1085_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v___y_1080_);
v___x_1086_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1085_;
}
v_reusejp_1085_:
{
v___y_1054_ = v___x_1078_;
v___y_1055_ = v_val_1071_;
v___y_1056_ = v___x_1079_;
v___y_1057_ = v___x_1077_;
v_val_1058_ = v___x_1086_;
goto v___jp_1053_;
}
}
}
}
else
{
lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; uint8_t v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; uint8_t v_tag_1096_; 
lean_dec(v_a_1070_);
lean_dec_ref(v_src_1030_);
lean_dec_ref(v_remoteUrl_1029_);
lean_dec_ref(v_relPkgDir_1028_);
lean_dec_ref(v_dep_1024_);
v___x_1089_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep___closed__0));
v___x_1090_ = lean_string_append(v_name_1027_, v___x_1089_);
v___x_1091_ = lean_string_append(v___x_1090_, v_pkgDir_1068_);
lean_dec_ref(v_pkgDir_1068_);
v___x_1092_ = 3;
v___x_1093_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1093_, 0, v___x_1091_);
lean_ctor_set_uint8(v___x_1093_, sizeof(void*)*1, v___x_1092_);
lean_inc_ref(v_a_1031_);
v___x_1094_ = lean_apply_2(v_a_1031_, v___x_1093_, lean_box(0));
v___x_1095_ = lean_box(0);
v_tag_1096_ = 1;
struct lean_results_1 _res = {v___x_1095_, v_tag_1096_};
return _res;
}
}
v___jp_1100_:
{
uint8_t v___x_1102_; 
v___x_1102_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_1102_ == 0)
{
v_a_1070_ = v_val_1101_;
goto v___jp_1069_;
}
else
{
lean_object* v___x_1103_; size_t v___x_1104_; size_t v___x_1105_; lean_object* v___x_1745__overap_1106_; lean_object* v___x_1107_; 
v___x_1103_ = lean_box(0);
v___x_1104_ = ((size_t)0ULL);
v___x_1105_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
v___x_1745__overap_1106_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1097_, v___f_1052_, v___x_1099_, v___x_1104_, v___x_1105_, v___x_1103_);
lean_inc_ref(v_a_1031_);
v___x_1107_ = lean_apply_2(v___x_1745__overap_1106_, v_a_1031_, lean_box(0));
if (lean_ptr_tag(v___x_1107_) == 0)
{
lean_dec_ref_known(v___x_1107_, 1);
v_a_1070_ = v_val_1101_;
goto v___jp_1069_;
}
else
{
lean_object* v_a_1108_; uint8_t v_tag_1109_; 
lean_dec(v_val_1101_);
lean_dec_ref(v_pkgDir_1068_);
lean_dec_ref(v_src_1030_);
lean_dec_ref(v_remoteUrl_1029_);
lean_dec_ref(v_relPkgDir_1028_);
lean_dec_ref(v_name_1027_);
lean_dec_ref(v_dep_1024_);
v_a_1108_ = lean_ctor_get(v___x_1107_, 0);
lean_inc(v_a_1108_);
lean_dec_ref_known(v___x_1107_, 1);
v_tag_1109_ = 1;
struct lean_results_1 _res = {v_a_1108_, v_tag_1109_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep___boxed(lean_object* v_dep_1115_, lean_object* v_inherited_1116_, lean_object* v_wsDir_1117_, lean_object* v_name_1118_, lean_object* v_relPkgDir_1119_, lean_object* v_remoteUrl_1120_, lean_object* v_src_1121_, lean_object* v_a_1122_, lean_object* v_a_1123_){
_start:
{
uint8_t v_inherited_boxed_1124_; lean_object* v_res_1125_; 
v_inherited_boxed_1124_ = lean_unbox(v_inherited_1116_);
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep(v_dep_1115_, v_inherited_boxed_1124_, v_wsDir_1117_, v_name_1118_, v_relPkgDir_1119_, v_remoteUrl_1120_, v_src_1121_, v_a_1122_);
v_res_1125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1125_, 0, _res.v0);
}
lean_dec_ref(v_a_1122_);
return v_res_1125_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___at___00__private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit_spec__0(lean_object* v_a_1126_, lean_object* v_name_1127_, lean_object* v_repo_1128_, lean_object* v_url_1129_, lean_object* v_rev_x3f_1130_){
_start:
{
lean_object* v___y_1142_; uint8_t v_a_1143_; lean_object* v___y_1151_; lean_object* v___y_1178_; lean_object* v___y_1179_; lean_object* v___y_1203_; lean_object* v___y_1204_; uint8_t v_a_1205_; lean_object* v___y_1213_; lean_object* v___y_1214_; lean_object* v___y_1215_; lean_object* v___y_1216_; uint8_t v_val_1217_; uint8_t v___y_1226_; lean_object* v___y_1227_; lean_object* v___y_1228_; lean_object* v___y_1234_; uint8_t v___y_1235_; lean_object* v___y_1236_; lean_object* v___y_1260_; lean_object* v___y_1261_; lean_object* v___y_1262_; uint8_t v_val_1263_; lean_object* v___y_1272_; lean_object* v___y_1273_; lean_object* v___y_1274_; lean_object* v___y_1275_; lean_object* v_a_1276_; lean_object* v___y_1314_; lean_object* v___y_1315_; lean_object* v___y_1316_; lean_object* v___y_1317_; lean_object* v_a_1318_; lean_object* v___y_1341_; lean_object* v___y_1342_; lean_object* v___y_1343_; lean_object* v___y_1344_; lean_object* v___y_1378_; lean_object* v___y_1379_; lean_object* v___y_1380_; lean_object* v___y_1404_; uint8_t v_a_1405_; lean_object* v___y_1413_; uint8_t v_a_1414_; lean_object* v___y_1422_; lean_object* v___y_1423_; lean_object* v___y_1424_; uint8_t v_val_1425_; uint8_t v___y_1434_; lean_object* v___y_1435_; uint8_t v___y_1436_; uint8_t v___y_1441_; lean_object* v___y_1442_; uint8_t v___y_1443_; lean_object* v___y_1467_; lean_object* v___y_1468_; uint8_t v___y_1469_; lean_object* v___y_1470_; uint8_t v___y_1471_; lean_object* v___y_1472_; lean_object* v_a_1473_; lean_object* v___y_1505_; lean_object* v___y_1506_; lean_object* v___y_1507_; uint8_t v_val_1508_; lean_object* v___y_1517_; lean_object* v___y_1518_; lean_object* v___y_1519_; lean_object* v___y_1520_; lean_object* v_a_1521_; lean_object* v___y_1539_; lean_object* v___y_1540_; lean_object* v___y_1541_; lean_object* v___y_1542_; lean_object* v___y_1553_; lean_object* v___y_1554_; lean_object* v___y_1555_; lean_object* v_a_1556_; lean_object* v___y_1613_; lean_object* v___y_1614_; lean_object* v___y_1615_; uint8_t v_a_1616_; lean_object* v___y_1661_; lean_object* v___y_1662_; lean_object* v_a_1663_; lean_object* v___y_1675_; lean_object* v___y_1676_; lean_object* v_a_1677_; lean_object* v___y_1688_; lean_object* v___y_1689_; lean_object* v___y_1690_; lean_object* v___y_1691_; lean_object* v_val_1692_; lean_object* v___y_1701_; lean_object* v___y_1702_; uint8_t v_a_1703_; lean_object* v___y_1712_; 
if (!lean_is_scalar(v_rev_x3f_1130_))
{
lean_object* v_val_1723_; 
v_val_1723_ = lean_ctor_get(v_rev_x3f_1130_, 0);
lean_inc(v_val_1723_);
lean_dec_ref_known(v_rev_x3f_1130_, 1);
v___y_1712_ = v_val_1723_;
goto v___jp_1711_;
}
else
{
lean_object* v___x_1722_; 
v___x_1722_ = l_Lake_Git_upstreamBranch;
v___y_1712_ = v___x_1722_;
goto v___jp_1711_;
}
v___jp_1132_:
{
lean_object* v___x_1133_; uint8_t v_tag_1134_; 
v___x_1133_ = lean_box(0);
v_tag_1134_ = 0;
struct lean_results_1 _res = {v___x_1133_, v_tag_1134_};
return _res;
}
v___jp_1135_:
{
lean_object* v___x_1136_; uint8_t v_tag_1137_; 
v___x_1136_ = lean_box(0);
v_tag_1137_ = 0;
struct lean_results_1 _res = {v___x_1136_, v_tag_1137_};
return _res;
}
v___jp_1138_:
{
lean_object* v___x_1139_; uint8_t v_tag_1140_; 
v___x_1139_ = lean_box(0);
v_tag_1140_ = 0;
struct lean_results_1 _res = {v___x_1139_, v_tag_1140_};
return _res;
}
v___jp_1141_:
{
if (v_a_1143_ == 0)
{
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
goto v___jp_1132_;
}
else
{
lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; uint8_t v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; 
v___x_1144_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___closed__0));
v___x_1145_ = lean_string_append(v_name_1127_, v___x_1144_);
v___x_1146_ = lean_string_append(v___x_1145_, v_repo_1128_);
lean_dec_ref(v_repo_1128_);
v___x_1147_ = 2;
v___x_1148_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1148_, 0, v___x_1146_);
lean_ctor_set_uint8(v___x_1148_, sizeof(void*)*1, v___x_1147_);
lean_inc_ref(v___y_1142_);
v___x_1149_ = lean_apply_2(v___y_1142_, v___x_1148_, lean_box(0));
goto v___jp_1132_;
}
}
v___jp_1150_:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1152_ = lean_unsigned_to_nat(0u);
v___x_1153_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_1154_ = l_Lake_GitRepo_gcAuto(v_repo_1128_, v___x_1153_);
if (lean_ptr_tag(v___x_1154_) == 0)
{
lean_object* v_a_1155_; lean_object* v_a_1156_; lean_object* v___x_1157_; uint8_t v___x_1158_; 
v_a_1155_ = lean_ctor_get(v___x_1154_, 0);
lean_inc(v_a_1155_);
v_a_1156_ = lean_ctor_get(v___x_1154_, 1);
lean_inc(v_a_1156_);
lean_dec_ref_known(v___x_1154_, 2);
v___x_1157_ = lean_array_get_size(v_a_1156_);
v___x_1158_ = lean_nat_dec_lt(v___x_1152_, v___x_1157_);
if (v___x_1158_ == 0)
{
uint8_t v_tag_1159_; 
lean_dec(v_a_1156_);
v_tag_1159_ = 0;
struct lean_results_1 _res = {v_a_1155_, v_tag_1159_};
return _res;
}
else
{
lean_object* v___x_1160_; size_t v___x_1161_; size_t v___x_1162_; lean_object* v___y_1163_; uint8_t v___y_1164_; 
v___x_1160_ = lean_box(0);
v___x_1161_ = ((size_t)0ULL);
v___x_1162_ = lean_usize_of_nat(v___x_1157_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1156_, v___x_1161_, v___x_1162_, v___x_1160_, v___y_1151_);
v___y_1163_ = _res.v0;
v___y_1164_ = _res.v1;
}
lean_dec(v_a_1156_);
if (v___y_1164_ == 0)
{
uint8_t v_tag_1165_; 
lean_dec(v___y_1163_);
v_tag_1165_ = 0;
struct lean_results_1 _res = {v_a_1155_, v_tag_1165_};
return _res;
}
else
{
lean_dec(v_a_1155_);
struct lean_results_1 _res = {v___y_1163_, v___y_1164_};
return _res;
}
}
}
else
{
lean_object* v_a_1166_; lean_object* v___x_1167_; uint8_t v___x_1168_; 
v_a_1166_ = lean_ctor_get(v___x_1154_, 1);
lean_inc(v_a_1166_);
lean_dec_ref_known(v___x_1154_, 2);
v___x_1167_ = lean_array_get_size(v_a_1166_);
v___x_1168_ = lean_nat_dec_lt(v___x_1152_, v___x_1167_);
if (v___x_1168_ == 0)
{
lean_object* v___x_1169_; uint8_t v_tag_1170_; 
lean_dec(v_a_1166_);
v___x_1169_ = lean_box(0);
v_tag_1170_ = 1;
struct lean_results_1 _res = {v___x_1169_, v_tag_1170_};
return _res;
}
else
{
lean_object* v___x_1171_; size_t v___x_1172_; size_t v___x_1173_; lean_object* v___y_1174_; uint8_t v___y_1175_; 
v___x_1171_ = lean_box(0);
v___x_1172_ = ((size_t)0ULL);
v___x_1173_ = lean_usize_of_nat(v___x_1167_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1166_, v___x_1172_, v___x_1173_, v___x_1171_, v___y_1151_);
v___y_1174_ = _res.v0;
v___y_1175_ = _res.v1;
}
lean_dec(v_a_1166_);
if (v___y_1175_ == 0)
{
uint8_t v_tag_1176_; 
lean_dec(v___y_1174_);
v_tag_1176_ = 1;
struct lean_results_1 _res = {v___x_1171_, v_tag_1176_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1174_, v___y_1175_};
return _res;
}
}
}
}
v___jp_1177_:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; 
v___x_1180_ = lean_unsigned_to_nat(0u);
v___x_1181_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
lean_inc_ref(v___y_1178_);
v___x_1182_ = l_Lake_GitRepo_pruneRemote(v___y_1178_, v_repo_1128_, v___x_1181_);
if (lean_ptr_tag(v___x_1182_) == 0)
{
lean_object* v_a_1183_; lean_object* v___x_1184_; uint8_t v___x_1185_; 
v_a_1183_ = lean_ctor_get(v___x_1182_, 1);
lean_inc(v_a_1183_);
lean_dec_ref_known(v___x_1182_, 2);
v___x_1184_ = lean_array_get_size(v_a_1183_);
v___x_1185_ = lean_nat_dec_lt(v___x_1180_, v___x_1184_);
if (v___x_1185_ == 0)
{
lean_dec(v_a_1183_);
v___y_1151_ = v___y_1179_;
goto v___jp_1150_;
}
else
{
lean_object* v___x_1186_; size_t v___x_1187_; size_t v___x_1188_; lean_object* v___y_1189_; uint8_t v___y_1190_; 
v___x_1186_ = lean_box(0);
v___x_1187_ = ((size_t)0ULL);
v___x_1188_ = lean_usize_of_nat(v___x_1184_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1183_, v___x_1187_, v___x_1188_, v___x_1186_, v___y_1179_);
v___y_1189_ = _res.v0;
v___y_1190_ = _res.v1;
}
lean_dec(v_a_1183_);
if (v___y_1190_ == 0)
{
lean_dec(v___y_1189_);
v___y_1151_ = v___y_1179_;
goto v___jp_1150_;
}
else
{
lean_dec_ref(v_repo_1128_);
struct lean_results_1 _res = {v___y_1189_, v___y_1190_};
return _res;
}
}
}
else
{
lean_object* v_a_1191_; lean_object* v___x_1192_; uint8_t v___x_1193_; 
lean_dec_ref(v_repo_1128_);
v_a_1191_ = lean_ctor_get(v___x_1182_, 1);
lean_inc(v_a_1191_);
lean_dec_ref_known(v___x_1182_, 2);
v___x_1192_ = lean_array_get_size(v_a_1191_);
v___x_1193_ = lean_nat_dec_lt(v___x_1180_, v___x_1192_);
if (v___x_1193_ == 0)
{
lean_object* v___x_1194_; uint8_t v_tag_1195_; 
lean_dec(v_a_1191_);
v___x_1194_ = lean_box(0);
v_tag_1195_ = 1;
struct lean_results_1 _res = {v___x_1194_, v_tag_1195_};
return _res;
}
else
{
lean_object* v___x_1196_; size_t v___x_1197_; size_t v___x_1198_; lean_object* v___y_1199_; uint8_t v___y_1200_; 
v___x_1196_ = lean_box(0);
v___x_1197_ = ((size_t)0ULL);
v___x_1198_ = lean_usize_of_nat(v___x_1192_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1191_, v___x_1197_, v___x_1198_, v___x_1196_, v___y_1179_);
v___y_1199_ = _res.v0;
v___y_1200_ = _res.v1;
}
lean_dec(v_a_1191_);
if (v___y_1200_ == 0)
{
uint8_t v_tag_1201_; 
lean_dec(v___y_1199_);
v_tag_1201_ = 1;
struct lean_results_1 _res = {v___x_1196_, v_tag_1201_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1199_, v___y_1200_};
return _res;
}
}
}
}
v___jp_1202_:
{
if (v_a_1205_ == 0)
{
lean_dec_ref(v_name_1127_);
v___y_1178_ = v___y_1203_;
v___y_1179_ = v___y_1204_;
goto v___jp_1177_;
}
else
{
lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; uint8_t v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; 
v___x_1206_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___closed__0));
v___x_1207_ = lean_string_append(v_name_1127_, v___x_1206_);
v___x_1208_ = lean_string_append(v___x_1207_, v_repo_1128_);
v___x_1209_ = 2;
v___x_1210_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1210_, 0, v___x_1208_);
lean_ctor_set_uint8(v___x_1210_, sizeof(void*)*1, v___x_1209_);
lean_inc_ref(v___y_1204_);
v___x_1211_ = lean_apply_2(v___y_1204_, v___x_1210_, lean_box(0));
v___y_1178_ = v___y_1203_;
v___y_1179_ = v___y_1204_;
goto v___jp_1177_;
}
}
v___jp_1212_:
{
lean_object* v___x_1218_; uint8_t v___x_1219_; 
v___x_1218_ = lean_array_get_size(v___y_1214_);
v___x_1219_ = lean_nat_dec_lt(v___y_1215_, v___x_1218_);
if (v___x_1219_ == 0)
{
v___y_1203_ = v___y_1213_;
v___y_1204_ = v___y_1216_;
v_a_1205_ = v_val_1217_;
goto v___jp_1202_;
}
else
{
lean_object* v___x_1220_; size_t v___x_1221_; size_t v___x_1222_; lean_object* v___y_1223_; uint8_t v___y_1224_; 
v___x_1220_ = lean_box(0);
v___x_1221_ = ((size_t)0ULL);
v___x_1222_ = lean_usize_of_nat(v___x_1218_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_1214_, v___x_1221_, v___x_1222_, v___x_1220_, v___y_1216_);
v___y_1223_ = _res.v0;
v___y_1224_ = _res.v1;
}
if (v___y_1224_ == 0)
{
lean_dec(v___y_1223_);
v___y_1203_ = v___y_1213_;
v___y_1204_ = v___y_1216_;
v_a_1205_ = v_val_1217_;
goto v___jp_1202_;
}
else
{
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1223_, v___y_1224_};
return _res;
}
}
}
v___jp_1225_:
{
lean_object* v___x_1229_; lean_object* v___x_1230_; uint8_t v___x_1231_; 
v___x_1229_ = lean_unsigned_to_nat(0u);
v___x_1230_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
v___x_1231_ = l_Lake_GitRepo_hasNoDiff(v_repo_1128_);
if (v___x_1231_ == 0)
{
uint8_t v___x_1232_; 
v___x_1232_ = 1;
v___y_1213_ = v___y_1227_;
v___y_1214_ = v___x_1230_;
v___y_1215_ = v___x_1229_;
v___y_1216_ = v___y_1228_;
v_val_1217_ = v___x_1232_;
goto v___jp_1212_;
}
else
{
v___y_1213_ = v___y_1227_;
v___y_1214_ = v___x_1230_;
v___y_1215_ = v___x_1229_;
v___y_1216_ = v___y_1228_;
v_val_1217_ = v___y_1226_;
goto v___jp_1212_;
}
}
v___jp_1233_:
{
lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; 
v___x_1237_ = lean_unsigned_to_nat(0u);
v___x_1238_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
v___x_1239_ = l_Lake_GitRepo_clean(v_repo_1128_, v___x_1238_);
if (lean_ptr_tag(v___x_1239_) == 0)
{
lean_object* v_a_1240_; lean_object* v___x_1241_; uint8_t v___x_1242_; 
v_a_1240_ = lean_ctor_get(v___x_1239_, 1);
lean_inc(v_a_1240_);
lean_dec_ref_known(v___x_1239_, 2);
v___x_1241_ = lean_array_get_size(v_a_1240_);
v___x_1242_ = lean_nat_dec_lt(v___x_1237_, v___x_1241_);
if (v___x_1242_ == 0)
{
lean_dec(v_a_1240_);
v___y_1226_ = v___y_1235_;
v___y_1227_ = v___y_1234_;
v___y_1228_ = v___y_1236_;
goto v___jp_1225_;
}
else
{
lean_object* v___x_1243_; size_t v___x_1244_; size_t v___x_1245_; lean_object* v___y_1246_; uint8_t v___y_1247_; 
v___x_1243_ = lean_box(0);
v___x_1244_ = ((size_t)0ULL);
v___x_1245_ = lean_usize_of_nat(v___x_1241_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1240_, v___x_1244_, v___x_1245_, v___x_1243_, v___y_1236_);
v___y_1246_ = _res.v0;
v___y_1247_ = _res.v1;
}
lean_dec(v_a_1240_);
if (v___y_1247_ == 0)
{
lean_dec(v___y_1246_);
v___y_1226_ = v___y_1235_;
v___y_1227_ = v___y_1234_;
v___y_1228_ = v___y_1236_;
goto v___jp_1225_;
}
else
{
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1246_, v___y_1247_};
return _res;
}
}
}
else
{
lean_object* v_a_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; 
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
v_a_1248_ = lean_ctor_get(v___x_1239_, 1);
lean_inc(v_a_1248_);
lean_dec_ref_known(v___x_1239_, 2);
v___x_1249_ = lean_array_get_size(v_a_1248_);
v___x_1250_ = lean_nat_dec_lt(v___x_1237_, v___x_1249_);
if (v___x_1250_ == 0)
{
lean_object* v___x_1251_; uint8_t v_tag_1252_; 
lean_dec(v_a_1248_);
v___x_1251_ = lean_box(0);
v_tag_1252_ = 1;
struct lean_results_1 _res = {v___x_1251_, v_tag_1252_};
return _res;
}
else
{
lean_object* v___x_1253_; size_t v___x_1254_; size_t v___x_1255_; lean_object* v___y_1256_; uint8_t v___y_1257_; 
v___x_1253_ = lean_box(0);
v___x_1254_ = ((size_t)0ULL);
v___x_1255_ = lean_usize_of_nat(v___x_1249_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1248_, v___x_1254_, v___x_1255_, v___x_1253_, v___y_1236_);
v___y_1256_ = _res.v0;
v___y_1257_ = _res.v1;
}
lean_dec(v_a_1248_);
if (v___y_1257_ == 0)
{
uint8_t v_tag_1258_; 
lean_dec(v___y_1256_);
v_tag_1258_ = 1;
struct lean_results_1 _res = {v___x_1253_, v_tag_1258_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1256_, v___y_1257_};
return _res;
}
}
}
}
v___jp_1259_:
{
lean_object* v___x_1264_; uint8_t v___x_1265_; 
v___x_1264_ = lean_array_get_size(v___y_1261_);
v___x_1265_ = lean_nat_dec_lt(v___y_1260_, v___x_1264_);
if (v___x_1265_ == 0)
{
v___y_1142_ = v___y_1262_;
v_a_1143_ = v_val_1263_;
goto v___jp_1141_;
}
else
{
lean_object* v___x_1266_; size_t v___x_1267_; size_t v___x_1268_; lean_object* v___y_1269_; uint8_t v___y_1270_; 
v___x_1266_ = lean_box(0);
v___x_1267_ = ((size_t)0ULL);
v___x_1268_ = lean_usize_of_nat(v___x_1264_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_1261_, v___x_1267_, v___x_1268_, v___x_1266_, v___y_1262_);
v___y_1269_ = _res.v0;
v___y_1270_ = _res.v1;
}
if (v___y_1270_ == 0)
{
lean_dec(v___y_1269_);
v___y_1142_ = v___y_1262_;
v_a_1143_ = v_val_1263_;
goto v___jp_1141_;
}
else
{
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1269_, v___y_1270_};
return _res;
}
}
}
v___jp_1271_:
{
lean_object* v___x_1277_; uint8_t v___x_1278_; 
v___x_1277_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
v___x_1278_ = l_Option_instDecidableEq___redArg(v___x_1277_, v_a_1276_, v___y_1275_);
if (v___x_1278_ == 0)
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; uint8_t v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; 
v___x_1279_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__0));
lean_inc_ref(v_name_1127_);
v___x_1280_ = lean_string_append(v_name_1127_, v___x_1279_);
v___x_1281_ = lean_string_append(v___x_1280_, v___y_1273_);
v___x_1282_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__1));
v___x_1283_ = lean_string_append(v___x_1281_, v___x_1282_);
v___x_1284_ = 1;
v___x_1285_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1285_, 0, v___x_1283_);
lean_ctor_set_uint8(v___x_1285_, sizeof(void*)*1, v___x_1284_);
lean_inc_ref(v___y_1274_);
v___x_1286_ = lean_apply_2(v___y_1274_, v___x_1285_, lean_box(0));
v___x_1287_ = lean_unsigned_to_nat(0u);
v___x_1288_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
v___x_1289_ = l_Lake_GitRepo_checkoutDetach(v___y_1273_, v_repo_1128_, v___x_1288_);
if (lean_ptr_tag(v___x_1289_) == 0)
{
lean_object* v_a_1290_; lean_object* v___x_1291_; uint8_t v___x_1292_; 
v_a_1290_ = lean_ctor_get(v___x_1289_, 1);
lean_inc(v_a_1290_);
lean_dec_ref_known(v___x_1289_, 2);
v___x_1291_ = lean_array_get_size(v_a_1290_);
v___x_1292_ = lean_nat_dec_lt(v___x_1287_, v___x_1291_);
if (v___x_1292_ == 0)
{
lean_dec(v_a_1290_);
v___y_1234_ = v___y_1272_;
v___y_1235_ = v___x_1278_;
v___y_1236_ = v___y_1274_;
goto v___jp_1233_;
}
else
{
lean_object* v___x_1293_; size_t v___x_1294_; size_t v___x_1295_; lean_object* v___y_1296_; uint8_t v___y_1297_; 
v___x_1293_ = lean_box(0);
v___x_1294_ = ((size_t)0ULL);
v___x_1295_ = lean_usize_of_nat(v___x_1291_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1290_, v___x_1294_, v___x_1295_, v___x_1293_, v___y_1274_);
v___y_1296_ = _res.v0;
v___y_1297_ = _res.v1;
}
lean_dec(v_a_1290_);
if (v___y_1297_ == 0)
{
lean_dec(v___y_1296_);
v___y_1234_ = v___y_1272_;
v___y_1235_ = v___x_1278_;
v___y_1236_ = v___y_1274_;
goto v___jp_1233_;
}
else
{
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1296_, v___y_1297_};
return _res;
}
}
}
else
{
lean_object* v_a_1298_; lean_object* v___x_1299_; uint8_t v___x_1300_; 
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
v_a_1298_ = lean_ctor_get(v___x_1289_, 1);
lean_inc(v_a_1298_);
lean_dec_ref_known(v___x_1289_, 2);
v___x_1299_ = lean_array_get_size(v_a_1298_);
v___x_1300_ = lean_nat_dec_lt(v___x_1287_, v___x_1299_);
if (v___x_1300_ == 0)
{
lean_object* v___x_1301_; uint8_t v_tag_1302_; 
lean_dec(v_a_1298_);
v___x_1301_ = lean_box(0);
v_tag_1302_ = 1;
struct lean_results_1 _res = {v___x_1301_, v_tag_1302_};
return _res;
}
else
{
lean_object* v___x_1303_; size_t v___x_1304_; size_t v___x_1305_; lean_object* v___y_1306_; uint8_t v___y_1307_; 
v___x_1303_ = lean_box(0);
v___x_1304_ = ((size_t)0ULL);
v___x_1305_ = lean_usize_of_nat(v___x_1299_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1298_, v___x_1304_, v___x_1305_, v___x_1303_, v___y_1274_);
v___y_1306_ = _res.v0;
v___y_1307_ = _res.v1;
}
lean_dec(v_a_1298_);
if (v___y_1307_ == 0)
{
uint8_t v_tag_1308_; 
lean_dec(v___y_1306_);
v_tag_1308_ = 1;
struct lean_results_1 _res = {v___x_1303_, v_tag_1308_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1306_, v___y_1307_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1309_; lean_object* v___x_1310_; uint8_t v___x_1311_; 
lean_dec_ref(v___y_1273_);
v___x_1309_ = lean_unsigned_to_nat(0u);
v___x_1310_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
v___x_1311_ = l_Lake_GitRepo_hasNoDiff(v_repo_1128_);
if (v___x_1311_ == 0)
{
v___y_1260_ = v___x_1309_;
v___y_1261_ = v___x_1310_;
v___y_1262_ = v___y_1274_;
v_val_1263_ = v___x_1278_;
goto v___jp_1259_;
}
else
{
uint8_t v___x_1312_; 
v___x_1312_ = 0;
v___y_1260_ = v___x_1309_;
v___y_1261_ = v___x_1310_;
v___y_1262_ = v___y_1274_;
v_val_1263_ = v___x_1312_;
goto v___jp_1259_;
}
}
}
v___jp_1313_:
{
if (lean_obj_tag(v_a_1318_) == 1)
{
lean_object* v_val_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; uint8_t v___x_1323_; 
lean_dec_ref(v___y_1316_);
lean_dec_ref(v___y_1315_);
v_val_1319_ = lean_ctor_get(v_a_1318_, 0);
lean_inc(v_val_1319_);
v___x_1320_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_1321_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__0));
lean_inc_ref(v_repo_1128_);
v___x_1322_ = l_Lake_GitRepo_resolveRevision_x3f(v___x_1321_, v_repo_1128_);
v___x_1323_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_1323_ == 0)
{
v___y_1272_ = v___y_1314_;
v___y_1273_ = v_val_1319_;
v___y_1274_ = v___y_1317_;
v___y_1275_ = v_a_1318_;
v_a_1276_ = v___x_1322_;
goto v___jp_1271_;
}
else
{
lean_object* v___x_1324_; size_t v___x_1325_; size_t v___x_1326_; lean_object* v___y_1327_; uint8_t v___y_1328_; 
v___x_1324_ = lean_box(0);
v___x_1325_ = ((size_t)0ULL);
v___x_1326_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_1320_, v___x_1325_, v___x_1326_, v___x_1324_, v___y_1317_);
v___y_1327_ = _res.v0;
v___y_1328_ = _res.v1;
}
if (v___y_1328_ == 0)
{
lean_dec(v___y_1327_);
v___y_1272_ = v___y_1314_;
v___y_1273_ = v_val_1319_;
v___y_1274_ = v___y_1317_;
v___y_1275_ = v_a_1318_;
v_a_1276_ = v___x_1322_;
goto v___jp_1271_;
}
else
{
lean_dec(v___x_1322_);
lean_dec_ref_known(v_a_1318_, 1);
lean_dec(v_val_1319_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1327_, v___y_1328_};
return _res;
}
}
}
else
{
lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; uint8_t v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; uint8_t v_tag_1339_; 
lean_dec(v_a_1318_);
lean_dec_ref(v_repo_1128_);
v___x_1329_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__1));
v___x_1330_ = lean_string_append(v_name_1127_, v___x_1329_);
v___x_1331_ = lean_string_append(v___x_1330_, v___y_1316_);
lean_dec_ref(v___y_1316_);
v___x_1332_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__2));
v___x_1333_ = lean_string_append(v___x_1331_, v___x_1332_);
v___x_1334_ = lean_string_append(v___x_1333_, v___y_1315_);
lean_dec_ref(v___y_1315_);
v___x_1335_ = 3;
v___x_1336_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1336_, 0, v___x_1334_);
lean_ctor_set_uint8(v___x_1336_, sizeof(void*)*1, v___x_1335_);
lean_inc_ref(v___y_1317_);
v___x_1337_ = lean_apply_2(v___y_1317_, v___x_1336_, lean_box(0));
v___x_1338_ = lean_box(0);
v_tag_1339_ = 1;
struct lean_results_1 _res = {v___x_1338_, v_tag_1339_};
return _res;
}
}
v___jp_1340_:
{
lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; uint8_t v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; 
v___x_1345_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__3));
lean_inc_ref(v_name_1127_);
v___x_1346_ = lean_string_append(v_name_1127_, v___x_1345_);
v___x_1347_ = lean_string_append(v___x_1346_, v___y_1343_);
v___x_1348_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__4));
v___x_1349_ = lean_string_append(v___x_1347_, v___x_1348_);
v___x_1350_ = lean_string_append(v___x_1349_, v___y_1342_);
v___x_1351_ = 1;
v___x_1352_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1352_, 0, v___x_1350_);
lean_ctor_set_uint8(v___x_1352_, sizeof(void*)*1, v___x_1351_);
lean_inc_ref(v___y_1344_);
v___x_1353_ = lean_apply_2(v___y_1344_, v___x_1352_, lean_box(0));
v___x_1354_ = lean_unsigned_to_nat(0u);
v___x_1355_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v___y_1343_);
lean_inc_ref(v___y_1341_);
lean_inc_ref(v_repo_1128_);
v___x_1356_ = l_Lake_GitRepo_fetchRevision_x3f(v_repo_1128_, v___y_1341_, v___y_1343_, v___x_1355_);
if (lean_ptr_tag(v___x_1356_) == 0)
{
lean_object* v_a_1357_; lean_object* v_a_1358_; lean_object* v___x_1359_; uint8_t v___x_1360_; 
v_a_1357_ = lean_ctor_get(v___x_1356_, 0);
lean_inc(v_a_1357_);
v_a_1358_ = lean_ctor_get(v___x_1356_, 1);
lean_inc(v_a_1358_);
lean_dec_ref_known(v___x_1356_, 2);
v___x_1359_ = lean_array_get_size(v_a_1358_);
v___x_1360_ = lean_nat_dec_lt(v___x_1354_, v___x_1359_);
if (v___x_1360_ == 0)
{
lean_dec(v_a_1358_);
v___y_1314_ = v___y_1341_;
v___y_1315_ = v___y_1342_;
v___y_1316_ = v___y_1343_;
v___y_1317_ = v___y_1344_;
v_a_1318_ = v_a_1357_;
goto v___jp_1313_;
}
else
{
lean_object* v___x_1361_; size_t v___x_1362_; size_t v___x_1363_; lean_object* v___y_1364_; uint8_t v___y_1365_; 
v___x_1361_ = lean_box(0);
v___x_1362_ = ((size_t)0ULL);
v___x_1363_ = lean_usize_of_nat(v___x_1359_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1358_, v___x_1362_, v___x_1363_, v___x_1361_, v___y_1344_);
v___y_1364_ = _res.v0;
v___y_1365_ = _res.v1;
}
lean_dec(v_a_1358_);
if (v___y_1365_ == 0)
{
lean_dec(v___y_1364_);
v___y_1314_ = v___y_1341_;
v___y_1315_ = v___y_1342_;
v___y_1316_ = v___y_1343_;
v___y_1317_ = v___y_1344_;
v_a_1318_ = v_a_1357_;
goto v___jp_1313_;
}
else
{
lean_dec(v_a_1357_);
lean_dec_ref(v___y_1343_);
lean_dec_ref(v___y_1342_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1364_, v___y_1365_};
return _res;
}
}
}
else
{
lean_object* v_a_1366_; lean_object* v___x_1367_; uint8_t v___x_1368_; 
lean_dec_ref(v___y_1343_);
lean_dec_ref(v___y_1342_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
v_a_1366_ = lean_ctor_get(v___x_1356_, 1);
lean_inc(v_a_1366_);
lean_dec_ref_known(v___x_1356_, 2);
v___x_1367_ = lean_array_get_size(v_a_1366_);
v___x_1368_ = lean_nat_dec_lt(v___x_1354_, v___x_1367_);
if (v___x_1368_ == 0)
{
lean_object* v___x_1369_; uint8_t v_tag_1370_; 
lean_dec(v_a_1366_);
v___x_1369_ = lean_box(0);
v_tag_1370_ = 1;
struct lean_results_1 _res = {v___x_1369_, v_tag_1370_};
return _res;
}
else
{
lean_object* v___x_1371_; size_t v___x_1372_; size_t v___x_1373_; lean_object* v___y_1374_; uint8_t v___y_1375_; 
v___x_1371_ = lean_box(0);
v___x_1372_ = ((size_t)0ULL);
v___x_1373_ = lean_usize_of_nat(v___x_1367_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1366_, v___x_1372_, v___x_1373_, v___x_1371_, v___y_1344_);
v___y_1374_ = _res.v0;
v___y_1375_ = _res.v1;
}
lean_dec(v_a_1366_);
if (v___y_1375_ == 0)
{
uint8_t v_tag_1376_; 
lean_dec(v___y_1374_);
v_tag_1376_ = 1;
struct lean_results_1 _res = {v___x_1371_, v_tag_1376_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1374_, v___y_1375_};
return _res;
}
}
}
}
v___jp_1377_:
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1381_ = lean_unsigned_to_nat(0u);
v___x_1382_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
lean_inc_ref(v___y_1379_);
lean_inc_ref(v___y_1378_);
v___x_1383_ = l_Lake_GitRepo_addRemote(v___y_1378_, v___y_1379_, v_repo_1128_, v___x_1382_);
if (lean_ptr_tag(v___x_1383_) == 0)
{
lean_object* v_a_1384_; lean_object* v___x_1385_; uint8_t v___x_1386_; 
v_a_1384_ = lean_ctor_get(v___x_1383_, 1);
lean_inc(v_a_1384_);
lean_dec_ref_known(v___x_1383_, 2);
v___x_1385_ = lean_array_get_size(v_a_1384_);
v___x_1386_ = lean_nat_dec_lt(v___x_1381_, v___x_1385_);
if (v___x_1386_ == 0)
{
lean_dec(v_a_1384_);
v___y_1341_ = v___y_1378_;
v___y_1342_ = v___y_1379_;
v___y_1343_ = v___y_1380_;
v___y_1344_ = v_a_1126_;
goto v___jp_1340_;
}
else
{
lean_object* v___x_1387_; size_t v___x_1388_; size_t v___x_1389_; lean_object* v___y_1390_; uint8_t v___y_1391_; 
v___x_1387_ = lean_box(0);
v___x_1388_ = ((size_t)0ULL);
v___x_1389_ = lean_usize_of_nat(v___x_1385_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1384_, v___x_1388_, v___x_1389_, v___x_1387_, v_a_1126_);
v___y_1390_ = _res.v0;
v___y_1391_ = _res.v1;
}
lean_dec(v_a_1384_);
if (v___y_1391_ == 0)
{
lean_dec(v___y_1390_);
v___y_1341_ = v___y_1378_;
v___y_1342_ = v___y_1379_;
v___y_1343_ = v___y_1380_;
v___y_1344_ = v_a_1126_;
goto v___jp_1340_;
}
else
{
lean_dec_ref(v___y_1380_);
lean_dec_ref(v___y_1379_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1390_, v___y_1391_};
return _res;
}
}
}
else
{
lean_object* v_a_1392_; lean_object* v___x_1393_; uint8_t v___x_1394_; 
lean_dec_ref(v___y_1380_);
lean_dec_ref(v___y_1379_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
v_a_1392_ = lean_ctor_get(v___x_1383_, 1);
lean_inc(v_a_1392_);
lean_dec_ref_known(v___x_1383_, 2);
v___x_1393_ = lean_array_get_size(v_a_1392_);
v___x_1394_ = lean_nat_dec_lt(v___x_1381_, v___x_1393_);
if (v___x_1394_ == 0)
{
lean_object* v___x_1395_; uint8_t v_tag_1396_; 
lean_dec(v_a_1392_);
v___x_1395_ = lean_box(0);
v_tag_1396_ = 1;
struct lean_results_1 _res = {v___x_1395_, v_tag_1396_};
return _res;
}
else
{
lean_object* v___x_1397_; size_t v___x_1398_; size_t v___x_1399_; lean_object* v___y_1400_; uint8_t v___y_1401_; 
v___x_1397_ = lean_box(0);
v___x_1398_ = ((size_t)0ULL);
v___x_1399_ = lean_usize_of_nat(v___x_1393_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1392_, v___x_1398_, v___x_1399_, v___x_1397_, v_a_1126_);
v___y_1400_ = _res.v0;
v___y_1401_ = _res.v1;
}
lean_dec(v_a_1392_);
if (v___y_1401_ == 0)
{
uint8_t v_tag_1402_; 
lean_dec(v___y_1400_);
v_tag_1402_ = 1;
struct lean_results_1 _res = {v___x_1397_, v_tag_1402_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1400_, v___y_1401_};
return _res;
}
}
}
}
v___jp_1403_:
{
if (v_a_1405_ == 0)
{
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
goto v___jp_1135_;
}
else
{
lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; uint8_t v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1406_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___closed__0));
v___x_1407_ = lean_string_append(v_name_1127_, v___x_1406_);
v___x_1408_ = lean_string_append(v___x_1407_, v_repo_1128_);
lean_dec_ref(v_repo_1128_);
v___x_1409_ = 2;
v___x_1410_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1410_, 0, v___x_1408_);
lean_ctor_set_uint8(v___x_1410_, sizeof(void*)*1, v___x_1409_);
lean_inc_ref(v___y_1404_);
v___x_1411_ = lean_apply_2(v___y_1404_, v___x_1410_, lean_box(0));
goto v___jp_1135_;
}
}
v___jp_1412_:
{
if (v_a_1414_ == 0)
{
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
goto v___jp_1138_;
}
else
{
lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; uint8_t v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; 
v___x_1415_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkDiff___closed__0));
v___x_1416_ = lean_string_append(v_name_1127_, v___x_1415_);
v___x_1417_ = lean_string_append(v___x_1416_, v_repo_1128_);
lean_dec_ref(v_repo_1128_);
v___x_1418_ = 2;
v___x_1419_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1419_, 0, v___x_1417_);
lean_ctor_set_uint8(v___x_1419_, sizeof(void*)*1, v___x_1418_);
lean_inc_ref(v___y_1413_);
v___x_1420_ = lean_apply_2(v___y_1413_, v___x_1419_, lean_box(0));
goto v___jp_1138_;
}
}
v___jp_1421_:
{
lean_object* v___x_1426_; uint8_t v___x_1427_; 
v___x_1426_ = lean_array_get_size(v___y_1424_);
v___x_1427_ = lean_nat_dec_lt(v___y_1422_, v___x_1426_);
if (v___x_1427_ == 0)
{
v___y_1404_ = v___y_1423_;
v_a_1405_ = v_val_1425_;
goto v___jp_1403_;
}
else
{
lean_object* v___x_1428_; size_t v___x_1429_; size_t v___x_1430_; lean_object* v___y_1431_; uint8_t v___y_1432_; 
v___x_1428_ = lean_box(0);
v___x_1429_ = ((size_t)0ULL);
v___x_1430_ = lean_usize_of_nat(v___x_1426_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_1424_, v___x_1429_, v___x_1430_, v___x_1428_, v___y_1423_);
v___y_1431_ = _res.v0;
v___y_1432_ = _res.v1;
}
if (v___y_1432_ == 0)
{
lean_dec(v___y_1431_);
v___y_1404_ = v___y_1423_;
v_a_1405_ = v_val_1425_;
goto v___jp_1403_;
}
else
{
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1431_, v___y_1432_};
return _res;
}
}
}
v___jp_1433_:
{
lean_object* v___x_1437_; lean_object* v___x_1438_; uint8_t v___x_1439_; 
v___x_1437_ = lean_unsigned_to_nat(0u);
v___x_1438_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
v___x_1439_ = l_Lake_GitRepo_hasNoDiff(v_repo_1128_);
if (v___x_1439_ == 0)
{
v___y_1422_ = v___x_1437_;
v___y_1423_ = v___y_1435_;
v___y_1424_ = v___x_1438_;
v_val_1425_ = v___y_1434_;
goto v___jp_1421_;
}
else
{
v___y_1422_ = v___x_1437_;
v___y_1423_ = v___y_1435_;
v___y_1424_ = v___x_1438_;
v_val_1425_ = v___y_1436_;
goto v___jp_1421_;
}
}
v___jp_1440_:
{
lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; 
v___x_1444_ = lean_unsigned_to_nat(0u);
v___x_1445_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
v___x_1446_ = l_Lake_GitRepo_clean(v_repo_1128_, v___x_1445_);
if (lean_ptr_tag(v___x_1446_) == 0)
{
lean_object* v_a_1447_; lean_object* v___x_1448_; uint8_t v___x_1449_; 
v_a_1447_ = lean_ctor_get(v___x_1446_, 1);
lean_inc(v_a_1447_);
lean_dec_ref_known(v___x_1446_, 2);
v___x_1448_ = lean_array_get_size(v_a_1447_);
v___x_1449_ = lean_nat_dec_lt(v___x_1444_, v___x_1448_);
if (v___x_1449_ == 0)
{
lean_dec(v_a_1447_);
v___y_1434_ = v___y_1441_;
v___y_1435_ = v___y_1442_;
v___y_1436_ = v___y_1443_;
goto v___jp_1433_;
}
else
{
lean_object* v___x_1450_; size_t v___x_1451_; size_t v___x_1452_; lean_object* v___y_1453_; uint8_t v___y_1454_; 
v___x_1450_ = lean_box(0);
v___x_1451_ = ((size_t)0ULL);
v___x_1452_ = lean_usize_of_nat(v___x_1448_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1447_, v___x_1451_, v___x_1452_, v___x_1450_, v___y_1442_);
v___y_1453_ = _res.v0;
v___y_1454_ = _res.v1;
}
lean_dec(v_a_1447_);
if (v___y_1454_ == 0)
{
lean_dec(v___y_1453_);
v___y_1434_ = v___y_1441_;
v___y_1435_ = v___y_1442_;
v___y_1436_ = v___y_1443_;
goto v___jp_1433_;
}
else
{
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1453_, v___y_1454_};
return _res;
}
}
}
else
{
lean_object* v_a_1455_; lean_object* v___x_1456_; uint8_t v___x_1457_; 
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
v_a_1455_ = lean_ctor_get(v___x_1446_, 1);
lean_inc(v_a_1455_);
lean_dec_ref_known(v___x_1446_, 2);
v___x_1456_ = lean_array_get_size(v_a_1455_);
v___x_1457_ = lean_nat_dec_lt(v___x_1444_, v___x_1456_);
if (v___x_1457_ == 0)
{
lean_object* v___x_1458_; uint8_t v_tag_1459_; 
lean_dec(v_a_1455_);
v___x_1458_ = lean_box(0);
v_tag_1459_ = 1;
struct lean_results_1 _res = {v___x_1458_, v_tag_1459_};
return _res;
}
else
{
lean_object* v___x_1460_; size_t v___x_1461_; size_t v___x_1462_; lean_object* v___y_1463_; uint8_t v___y_1464_; 
v___x_1460_ = lean_box(0);
v___x_1461_ = ((size_t)0ULL);
v___x_1462_ = lean_usize_of_nat(v___x_1456_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1455_, v___x_1461_, v___x_1462_, v___x_1460_, v___y_1442_);
v___y_1463_ = _res.v0;
v___y_1464_ = _res.v1;
}
lean_dec(v_a_1455_);
if (v___y_1464_ == 0)
{
uint8_t v_tag_1465_; 
lean_dec(v___y_1463_);
v_tag_1465_ = 1;
struct lean_results_1 _res = {v___x_1460_, v_tag_1465_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1463_, v___y_1464_};
return _res;
}
}
}
}
v___jp_1466_:
{
if (!lean_is_scalar(v_a_1473_))
{
lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; uint8_t v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; 
lean_dec_ref_known(v_a_1473_, 1);
lean_dec_ref(v___y_1468_);
v___x_1474_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__0));
lean_inc_ref(v_name_1127_);
v___x_1475_ = lean_string_append(v_name_1127_, v___x_1474_);
v___x_1476_ = lean_string_append(v___x_1475_, v___y_1472_);
v___x_1477_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_checkout___closed__1));
v___x_1478_ = lean_string_append(v___x_1476_, v___x_1477_);
v___x_1479_ = 1;
v___x_1480_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1480_, 0, v___x_1478_);
lean_ctor_set_uint8(v___x_1480_, sizeof(void*)*1, v___x_1479_);
lean_inc_ref(v___y_1470_);
v___x_1481_ = lean_apply_2(v___y_1470_, v___x_1480_, lean_box(0));
v___x_1482_ = lean_unsigned_to_nat(0u);
v___x_1483_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
v___x_1484_ = l_Lake_GitRepo_checkoutDetach(v___y_1472_, v_repo_1128_, v___x_1483_);
if (lean_ptr_tag(v___x_1484_) == 0)
{
lean_object* v_a_1485_; lean_object* v___x_1486_; uint8_t v___x_1487_; 
v_a_1485_ = lean_ctor_get(v___x_1484_, 1);
lean_inc(v_a_1485_);
lean_dec_ref_known(v___x_1484_, 2);
v___x_1486_ = lean_array_get_size(v_a_1485_);
v___x_1487_ = lean_nat_dec_lt(v___x_1482_, v___x_1486_);
if (v___x_1487_ == 0)
{
lean_dec(v_a_1485_);
v___y_1441_ = v___y_1469_;
v___y_1442_ = v___y_1470_;
v___y_1443_ = v___y_1471_;
goto v___jp_1440_;
}
else
{
lean_object* v___x_1488_; size_t v___x_1489_; size_t v___x_1490_; lean_object* v___y_1491_; uint8_t v___y_1492_; 
v___x_1488_ = lean_box(0);
v___x_1489_ = ((size_t)0ULL);
v___x_1490_ = lean_usize_of_nat(v___x_1486_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1485_, v___x_1489_, v___x_1490_, v___x_1488_, v___y_1470_);
v___y_1491_ = _res.v0;
v___y_1492_ = _res.v1;
}
lean_dec(v_a_1485_);
if (v___y_1492_ == 0)
{
lean_dec(v___y_1491_);
v___y_1441_ = v___y_1469_;
v___y_1442_ = v___y_1470_;
v___y_1443_ = v___y_1471_;
goto v___jp_1440_;
}
else
{
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1491_, v___y_1492_};
return _res;
}
}
}
else
{
lean_object* v_a_1493_; lean_object* v___x_1494_; uint8_t v___x_1495_; 
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
v_a_1493_ = lean_ctor_get(v___x_1484_, 1);
lean_inc(v_a_1493_);
lean_dec_ref_known(v___x_1484_, 2);
v___x_1494_ = lean_array_get_size(v_a_1493_);
v___x_1495_ = lean_nat_dec_lt(v___x_1482_, v___x_1494_);
if (v___x_1495_ == 0)
{
lean_object* v___x_1496_; uint8_t v_tag_1497_; 
lean_dec(v_a_1493_);
v___x_1496_ = lean_box(0);
v_tag_1497_ = 1;
struct lean_results_1 _res = {v___x_1496_, v_tag_1497_};
return _res;
}
else
{
lean_object* v___x_1498_; size_t v___x_1499_; size_t v___x_1500_; lean_object* v___y_1501_; uint8_t v___y_1502_; 
v___x_1498_ = lean_box(0);
v___x_1499_ = ((size_t)0ULL);
v___x_1500_ = lean_usize_of_nat(v___x_1494_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1493_, v___x_1499_, v___x_1500_, v___x_1498_, v___y_1470_);
v___y_1501_ = _res.v0;
v___y_1502_ = _res.v1;
}
lean_dec(v_a_1493_);
if (v___y_1502_ == 0)
{
uint8_t v_tag_1503_; 
lean_dec(v___y_1501_);
v_tag_1503_ = 1;
struct lean_results_1 _res = {v___x_1498_, v_tag_1503_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1501_, v___y_1502_};
return _res;
}
}
}
}
else
{
v___y_1341_ = v___y_1467_;
v___y_1342_ = v___y_1468_;
v___y_1343_ = v___y_1472_;
v___y_1344_ = v___y_1470_;
goto v___jp_1340_;
}
}
v___jp_1504_:
{
lean_object* v___x_1509_; uint8_t v___x_1510_; 
v___x_1509_ = lean_array_get_size(v___y_1507_);
v___x_1510_ = lean_nat_dec_lt(v___y_1506_, v___x_1509_);
if (v___x_1510_ == 0)
{
v___y_1413_ = v___y_1505_;
v_a_1414_ = v_val_1508_;
goto v___jp_1412_;
}
else
{
lean_object* v___x_1511_; size_t v___x_1512_; size_t v___x_1513_; lean_object* v___y_1514_; uint8_t v___y_1515_; 
v___x_1511_ = lean_box(0);
v___x_1512_ = ((size_t)0ULL);
v___x_1513_ = lean_usize_of_nat(v___x_1509_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_1507_, v___x_1512_, v___x_1513_, v___x_1511_, v___y_1505_);
v___y_1514_ = _res.v0;
v___y_1515_ = _res.v1;
}
if (v___y_1515_ == 0)
{
lean_dec(v___y_1514_);
v___y_1413_ = v___y_1505_;
v_a_1414_ = v_val_1508_;
goto v___jp_1412_;
}
else
{
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1514_, v___y_1515_};
return _res;
}
}
}
v___jp_1516_:
{
lean_object* v___x_1522_; lean_object* v___x_1523_; uint8_t v___x_1524_; 
v___x_1522_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
lean_inc_ref(v___y_1520_);
v___x_1523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1523_, 0, v___y_1520_);
v___x_1524_ = l_Option_instDecidableEq___redArg(v___x_1522_, v_a_1521_, v___x_1523_);
if (v___x_1524_ == 0)
{
uint8_t v___x_1525_; 
v___x_1525_ = l_Lake_GitRev_isFullSha1(v___y_1520_);
if (v___x_1525_ == 0)
{
v___y_1341_ = v___y_1517_;
v___y_1342_ = v___y_1518_;
v___y_1343_ = v___y_1520_;
v___y_1344_ = v___y_1519_;
goto v___jp_1340_;
}
else
{
lean_object* v___x_1526_; lean_object* v___x_1527_; uint8_t v___x_1528_; 
v___x_1526_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
lean_inc_ref(v___y_1520_);
v___x_1527_ = l_Lake_GitRepo_findCommit_x3f(v___y_1520_, v_repo_1128_);
v___x_1528_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_1528_ == 0)
{
v___y_1467_ = v___y_1517_;
v___y_1468_ = v___y_1518_;
v___y_1469_ = v___x_1525_;
v___y_1470_ = v___y_1519_;
v___y_1471_ = v___x_1524_;
v___y_1472_ = v___y_1520_;
v_a_1473_ = v___x_1527_;
goto v___jp_1466_;
}
else
{
lean_object* v___x_1529_; size_t v___x_1530_; size_t v___x_1531_; lean_object* v___y_1532_; uint8_t v___y_1533_; 
v___x_1529_ = lean_box(0);
v___x_1530_ = ((size_t)0ULL);
v___x_1531_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_1526_, v___x_1530_, v___x_1531_, v___x_1529_, v___y_1519_);
v___y_1532_ = _res.v0;
v___y_1533_ = _res.v1;
}
if (v___y_1533_ == 0)
{
lean_dec(v___y_1532_);
v___y_1467_ = v___y_1517_;
v___y_1468_ = v___y_1518_;
v___y_1469_ = v___x_1525_;
v___y_1470_ = v___y_1519_;
v___y_1471_ = v___x_1524_;
v___y_1472_ = v___y_1520_;
v_a_1473_ = v___x_1527_;
goto v___jp_1466_;
}
else
{
lean_dec(v___x_1527_);
lean_dec_ref(v___y_1520_);
lean_dec_ref(v___y_1518_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1532_, v___y_1533_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1534_; lean_object* v___x_1535_; uint8_t v___x_1536_; 
lean_dec_ref(v___y_1520_);
lean_dec_ref(v___y_1518_);
v___x_1534_ = lean_unsigned_to_nat(0u);
v___x_1535_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
v___x_1536_ = l_Lake_GitRepo_hasNoDiff(v_repo_1128_);
if (v___x_1536_ == 0)
{
v___y_1505_ = v___y_1519_;
v___y_1506_ = v___x_1534_;
v___y_1507_ = v___x_1535_;
v_val_1508_ = v___x_1524_;
goto v___jp_1504_;
}
else
{
uint8_t v___x_1537_; 
v___x_1537_ = 0;
v___y_1505_ = v___y_1519_;
v___y_1506_ = v___x_1534_;
v___y_1507_ = v___x_1535_;
v_val_1508_ = v___x_1537_;
goto v___jp_1504_;
}
}
}
v___jp_1538_:
{
lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; uint8_t v___x_1546_; 
v___x_1543_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_1544_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__0));
lean_inc_ref(v_repo_1128_);
v___x_1545_ = l_Lake_GitRepo_resolveRevision_x3f(v___x_1544_, v_repo_1128_);
v___x_1546_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_1546_ == 0)
{
v___y_1517_ = v___y_1539_;
v___y_1518_ = v___y_1540_;
v___y_1519_ = v___y_1542_;
v___y_1520_ = v___y_1541_;
v_a_1521_ = v___x_1545_;
goto v___jp_1516_;
}
else
{
lean_object* v___x_1547_; size_t v___x_1548_; size_t v___x_1549_; lean_object* v___y_1550_; uint8_t v___y_1551_; 
v___x_1547_ = lean_box(0);
v___x_1548_ = ((size_t)0ULL);
v___x_1549_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_1543_, v___x_1548_, v___x_1549_, v___x_1547_, v___y_1542_);
v___y_1550_ = _res.v0;
v___y_1551_ = _res.v1;
}
if (v___y_1551_ == 0)
{
lean_dec(v___y_1550_);
v___y_1517_ = v___y_1539_;
v___y_1518_ = v___y_1540_;
v___y_1519_ = v___y_1542_;
v___y_1520_ = v___y_1541_;
v_a_1521_ = v___x_1545_;
goto v___jp_1516_;
}
else
{
lean_dec(v___x_1545_);
lean_dec_ref(v___y_1541_);
lean_dec_ref(v___y_1540_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1550_, v___y_1551_};
return _res;
}
}
}
v___jp_1552_:
{
if (lean_obj_tag(v_a_1556_) == 1)
{
lean_object* v_val_1557_; uint8_t v___x_1558_; 
v_val_1557_ = lean_ctor_get(v_a_1556_, 0);
lean_inc(v_val_1557_);
lean_dec_ref_known(v_a_1556_, 1);
v___x_1558_ = lean_string_dec_eq(v_val_1557_, v___y_1554_);
if (v___x_1558_ == 0)
{
lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; uint8_t v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; 
v___x_1559_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__5));
lean_inc_ref(v_name_1127_);
v___x_1560_ = lean_string_append(v_name_1127_, v___x_1559_);
v___x_1561_ = lean_string_append(v___x_1560_, v_val_1557_);
lean_dec(v_val_1557_);
v___x_1562_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__6));
v___x_1563_ = lean_string_append(v___x_1561_, v___x_1562_);
v___x_1564_ = lean_string_append(v___x_1563_, v___y_1554_);
v___x_1565_ = 1;
v___x_1566_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1566_, 0, v___x_1564_);
lean_ctor_set_uint8(v___x_1566_, sizeof(void*)*1, v___x_1565_);
lean_inc_ref(v_a_1126_);
v___x_1567_ = lean_apply_2(v_a_1126_, v___x_1566_, lean_box(0));
v___x_1568_ = lean_unsigned_to_nat(0u);
v___x_1569_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
lean_inc_ref(v___y_1554_);
lean_inc_ref(v___y_1553_);
v___x_1570_ = l_Lake_GitRepo_setRemoteUrl(v___y_1553_, v___y_1554_, v_repo_1128_, v___x_1569_);
if (lean_ptr_tag(v___x_1570_) == 0)
{
lean_object* v_a_1571_; lean_object* v___x_1572_; uint8_t v___x_1573_; 
v_a_1571_ = lean_ctor_get(v___x_1570_, 1);
lean_inc(v_a_1571_);
lean_dec_ref_known(v___x_1570_, 2);
v___x_1572_ = lean_array_get_size(v_a_1571_);
v___x_1573_ = lean_nat_dec_lt(v___x_1568_, v___x_1572_);
if (v___x_1573_ == 0)
{
lean_dec(v_a_1571_);
v___y_1539_ = v___y_1553_;
v___y_1540_ = v___y_1554_;
v___y_1541_ = v___y_1555_;
v___y_1542_ = v_a_1126_;
goto v___jp_1538_;
}
else
{
lean_object* v___x_1574_; size_t v___x_1575_; size_t v___x_1576_; lean_object* v___y_1577_; uint8_t v___y_1578_; 
v___x_1574_ = lean_box(0);
v___x_1575_ = ((size_t)0ULL);
v___x_1576_ = lean_usize_of_nat(v___x_1572_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1571_, v___x_1575_, v___x_1576_, v___x_1574_, v_a_1126_);
v___y_1577_ = _res.v0;
v___y_1578_ = _res.v1;
}
lean_dec(v_a_1571_);
if (v___y_1578_ == 0)
{
lean_dec(v___y_1577_);
v___y_1539_ = v___y_1553_;
v___y_1540_ = v___y_1554_;
v___y_1541_ = v___y_1555_;
v___y_1542_ = v_a_1126_;
goto v___jp_1538_;
}
else
{
lean_dec_ref(v___y_1555_);
lean_dec_ref(v___y_1554_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1577_, v___y_1578_};
return _res;
}
}
}
else
{
lean_object* v_a_1579_; lean_object* v___x_1580_; uint8_t v___x_1581_; 
lean_dec_ref(v___y_1555_);
lean_dec_ref(v___y_1554_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
v_a_1579_ = lean_ctor_get(v___x_1570_, 1);
lean_inc(v_a_1579_);
lean_dec_ref_known(v___x_1570_, 2);
v___x_1580_ = lean_array_get_size(v_a_1579_);
v___x_1581_ = lean_nat_dec_lt(v___x_1568_, v___x_1580_);
if (v___x_1581_ == 0)
{
lean_object* v___x_1582_; uint8_t v_tag_1583_; 
lean_dec(v_a_1579_);
v___x_1582_ = lean_box(0);
v_tag_1583_ = 1;
struct lean_results_1 _res = {v___x_1582_, v_tag_1583_};
return _res;
}
else
{
lean_object* v___x_1584_; size_t v___x_1585_; size_t v___x_1586_; lean_object* v___y_1587_; uint8_t v___y_1588_; 
v___x_1584_ = lean_box(0);
v___x_1585_ = ((size_t)0ULL);
v___x_1586_ = lean_usize_of_nat(v___x_1580_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1579_, v___x_1585_, v___x_1586_, v___x_1584_, v_a_1126_);
v___y_1587_ = _res.v0;
v___y_1588_ = _res.v1;
}
lean_dec(v_a_1579_);
if (v___y_1588_ == 0)
{
uint8_t v_tag_1589_; 
lean_dec(v___y_1587_);
v_tag_1589_ = 1;
struct lean_results_1 _res = {v___x_1584_, v_tag_1589_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1587_, v___y_1588_};
return _res;
}
}
}
}
else
{
lean_dec(v_val_1557_);
v___y_1539_ = v___y_1553_;
v___y_1540_ = v___y_1554_;
v___y_1541_ = v___y_1555_;
v___y_1542_ = v_a_1126_;
goto v___jp_1538_;
}
}
else
{
lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; 
lean_dec(v_a_1556_);
v___x_1590_ = lean_unsigned_to_nat(0u);
v___x_1591_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
lean_inc_ref(v___y_1554_);
lean_inc_ref(v___y_1553_);
v___x_1592_ = l_Lake_GitRepo_addRemote(v___y_1553_, v___y_1554_, v_repo_1128_, v___x_1591_);
if (lean_ptr_tag(v___x_1592_) == 0)
{
lean_object* v_a_1593_; lean_object* v___x_1594_; uint8_t v___x_1595_; 
v_a_1593_ = lean_ctor_get(v___x_1592_, 1);
lean_inc(v_a_1593_);
lean_dec_ref_known(v___x_1592_, 2);
v___x_1594_ = lean_array_get_size(v_a_1593_);
v___x_1595_ = lean_nat_dec_lt(v___x_1590_, v___x_1594_);
if (v___x_1595_ == 0)
{
lean_dec(v_a_1593_);
v___y_1539_ = v___y_1553_;
v___y_1540_ = v___y_1554_;
v___y_1541_ = v___y_1555_;
v___y_1542_ = v_a_1126_;
goto v___jp_1538_;
}
else
{
lean_object* v___x_1596_; size_t v___x_1597_; size_t v___x_1598_; lean_object* v___y_1599_; uint8_t v___y_1600_; 
v___x_1596_ = lean_box(0);
v___x_1597_ = ((size_t)0ULL);
v___x_1598_ = lean_usize_of_nat(v___x_1594_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1593_, v___x_1597_, v___x_1598_, v___x_1596_, v_a_1126_);
v___y_1599_ = _res.v0;
v___y_1600_ = _res.v1;
}
lean_dec(v_a_1593_);
if (v___y_1600_ == 0)
{
lean_dec(v___y_1599_);
v___y_1539_ = v___y_1553_;
v___y_1540_ = v___y_1554_;
v___y_1541_ = v___y_1555_;
v___y_1542_ = v_a_1126_;
goto v___jp_1538_;
}
else
{
lean_dec_ref(v___y_1555_);
lean_dec_ref(v___y_1554_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1599_, v___y_1600_};
return _res;
}
}
}
else
{
lean_object* v_a_1601_; lean_object* v___x_1602_; uint8_t v___x_1603_; 
lean_dec_ref(v___y_1555_);
lean_dec_ref(v___y_1554_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
v_a_1601_ = lean_ctor_get(v___x_1592_, 1);
lean_inc(v_a_1601_);
lean_dec_ref_known(v___x_1592_, 2);
v___x_1602_ = lean_array_get_size(v_a_1601_);
v___x_1603_ = lean_nat_dec_lt(v___x_1590_, v___x_1602_);
if (v___x_1603_ == 0)
{
lean_object* v___x_1604_; uint8_t v_tag_1605_; 
lean_dec(v_a_1601_);
v___x_1604_ = lean_box(0);
v_tag_1605_ = 1;
struct lean_results_1 _res = {v___x_1604_, v_tag_1605_};
return _res;
}
else
{
lean_object* v___x_1606_; size_t v___x_1607_; size_t v___x_1608_; lean_object* v___y_1609_; uint8_t v___y_1610_; 
v___x_1606_ = lean_box(0);
v___x_1607_ = ((size_t)0ULL);
v___x_1608_ = lean_usize_of_nat(v___x_1602_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1601_, v___x_1607_, v___x_1608_, v___x_1606_, v_a_1126_);
v___y_1609_ = _res.v0;
v___y_1610_ = _res.v1;
}
lean_dec(v_a_1601_);
if (v___y_1610_ == 0)
{
uint8_t v_tag_1611_; 
lean_dec(v___y_1609_);
v_tag_1611_ = 1;
struct lean_results_1 _res = {v___x_1606_, v_tag_1611_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1609_, v___y_1610_};
return _res;
}
}
}
}
}
v___jp_1612_:
{
if (v_a_1616_ == 0)
{
lean_object* v___x_1617_; lean_object* v___x_1618_; uint8_t v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___y_1622_; uint8_t v___y_1623_; 
v___x_1617_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__7));
lean_inc_ref(v_name_1127_);
v___x_1618_ = lean_string_append(v_name_1127_, v___x_1617_);
v___x_1619_ = 1;
v___x_1620_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1620_, 0, v___x_1618_);
lean_ctor_set_uint8(v___x_1620_, sizeof(void*)*1, v___x_1619_);
lean_inc_ref(v_a_1126_);
v___x_1621_ = lean_apply_2(v_a_1126_, v___x_1620_, lean_box(0));
lean_inc_ref(v_repo_1128_);
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v_repo_1128_);
v___y_1622_ = _res.v0;
v___y_1623_ = _res.v1;
}
if (v___y_1623_ == 0)
{
lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; 
lean_dec(v___y_1622_);
v___x_1624_ = lean_unsigned_to_nat(0u);
v___x_1625_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
v___x_1626_ = l_Lake_GitRepo_quietInit(v_repo_1128_, v___x_1625_);
if (lean_ptr_tag(v___x_1626_) == 0)
{
lean_object* v_a_1627_; lean_object* v___x_1628_; uint8_t v___x_1629_; 
v_a_1627_ = lean_ctor_get(v___x_1626_, 1);
lean_inc(v_a_1627_);
lean_dec_ref_known(v___x_1626_, 2);
v___x_1628_ = lean_array_get_size(v_a_1627_);
v___x_1629_ = lean_nat_dec_lt(v___x_1624_, v___x_1628_);
if (v___x_1629_ == 0)
{
lean_dec(v_a_1627_);
v___y_1378_ = v___y_1613_;
v___y_1379_ = v___y_1614_;
v___y_1380_ = v___y_1615_;
goto v___jp_1377_;
}
else
{
lean_object* v___x_1630_; size_t v___x_1631_; size_t v___x_1632_; lean_object* v___y_1633_; uint8_t v___y_1634_; 
v___x_1630_ = lean_box(0);
v___x_1631_ = ((size_t)0ULL);
v___x_1632_ = lean_usize_of_nat(v___x_1628_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1627_, v___x_1631_, v___x_1632_, v___x_1630_, v_a_1126_);
v___y_1633_ = _res.v0;
v___y_1634_ = _res.v1;
}
lean_dec(v_a_1627_);
if (v___y_1634_ == 0)
{
lean_dec(v___y_1633_);
v___y_1378_ = v___y_1613_;
v___y_1379_ = v___y_1614_;
v___y_1380_ = v___y_1615_;
goto v___jp_1377_;
}
else
{
lean_dec_ref(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1633_, v___y_1634_};
return _res;
}
}
}
else
{
lean_object* v_a_1635_; lean_object* v___x_1636_; uint8_t v___x_1637_; 
lean_dec_ref(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
v_a_1635_ = lean_ctor_get(v___x_1626_, 1);
lean_inc(v_a_1635_);
lean_dec_ref_known(v___x_1626_, 2);
v___x_1636_ = lean_array_get_size(v_a_1635_);
v___x_1637_ = lean_nat_dec_lt(v___x_1624_, v___x_1636_);
if (v___x_1637_ == 0)
{
lean_object* v___x_1638_; uint8_t v_tag_1639_; 
lean_dec(v_a_1635_);
v___x_1638_ = lean_box(0);
v_tag_1639_ = 1;
struct lean_results_1 _res = {v___x_1638_, v_tag_1639_};
return _res;
}
else
{
lean_object* v___x_1640_; size_t v___x_1641_; size_t v___x_1642_; lean_object* v___y_1643_; uint8_t v___y_1644_; 
v___x_1640_ = lean_box(0);
v___x_1641_ = ((size_t)0ULL);
v___x_1642_ = lean_usize_of_nat(v___x_1636_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1635_, v___x_1641_, v___x_1642_, v___x_1640_, v_a_1126_);
v___y_1643_ = _res.v0;
v___y_1644_ = _res.v1;
}
lean_dec(v_a_1635_);
if (v___y_1644_ == 0)
{
uint8_t v_tag_1645_; 
lean_dec(v___y_1643_);
v_tag_1645_ = 1;
struct lean_results_1 _res = {v___x_1640_, v_tag_1645_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1643_, v___y_1644_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1646_; uint8_t v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; uint8_t v_tag_1651_; 
lean_dec_ref(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
v___x_1646_ = lean_io_error_to_string(v___y_1622_);
v___x_1647_ = 3;
v___x_1648_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1648_, 0, v___x_1646_);
lean_ctor_set_uint8(v___x_1648_, sizeof(void*)*1, v___x_1647_);
lean_inc_ref(v_a_1126_);
v___x_1649_ = lean_apply_2(v_a_1126_, v___x_1648_, lean_box(0));
v___x_1650_ = lean_box(0);
v_tag_1651_ = 1;
struct lean_results_1 _res = {v___x_1650_, v_tag_1651_};
return _res;
}
}
else
{
lean_object* v___x_1652_; lean_object* v___x_1653_; uint8_t v___x_1654_; 
v___x_1652_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_repo_1128_);
lean_inc_ref(v___y_1613_);
v___x_1653_ = l_Lake_GitRepo_getRemoteUrl_x3f(v___y_1613_, v_repo_1128_);
v___x_1654_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_1654_ == 0)
{
v___y_1553_ = v___y_1613_;
v___y_1554_ = v___y_1614_;
v___y_1555_ = v___y_1615_;
v_a_1556_ = v___x_1653_;
goto v___jp_1552_;
}
else
{
lean_object* v___x_1655_; size_t v___x_1656_; size_t v___x_1657_; lean_object* v___y_1658_; uint8_t v___y_1659_; 
v___x_1655_ = lean_box(0);
v___x_1656_ = ((size_t)0ULL);
v___x_1657_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_1652_, v___x_1656_, v___x_1657_, v___x_1655_, v_a_1126_);
v___y_1658_ = _res.v0;
v___y_1659_ = _res.v1;
}
if (v___y_1659_ == 0)
{
lean_dec(v___y_1658_);
v___y_1553_ = v___y_1613_;
v___y_1554_ = v___y_1614_;
v___y_1555_ = v___y_1615_;
v_a_1556_ = v___x_1653_;
goto v___jp_1552_;
}
else
{
lean_dec(v___x_1653_);
lean_dec_ref(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1658_, v___y_1659_};
return _res;
}
}
}
}
v___jp_1660_:
{
lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; uint8_t v___x_1667_; uint8_t v___x_1668_; 
v___x_1664_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_1665_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___closed__8));
lean_inc_ref(v_repo_1128_);
v___x_1666_ = l_System_FilePath_join(v_repo_1128_, v___x_1665_);
v___x_1667_ = l_System_FilePath_pathExists(v___x_1666_);
lean_dec_ref(v___x_1666_);
v___x_1668_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_1668_ == 0)
{
v___y_1613_ = v___y_1661_;
v___y_1614_ = v_a_1663_;
v___y_1615_ = v___y_1662_;
v_a_1616_ = v___x_1667_;
goto v___jp_1612_;
}
else
{
lean_object* v___x_1669_; size_t v___x_1670_; size_t v___x_1671_; lean_object* v___y_1672_; uint8_t v___y_1673_; 
v___x_1669_ = lean_box(0);
v___x_1670_ = ((size_t)0ULL);
v___x_1671_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_1664_, v___x_1670_, v___x_1671_, v___x_1669_, v_a_1126_);
v___y_1672_ = _res.v0;
v___y_1673_ = _res.v1;
}
if (v___y_1673_ == 0)
{
lean_dec(v___y_1672_);
v___y_1613_ = v___y_1661_;
v___y_1614_ = v_a_1663_;
v___y_1615_ = v___y_1662_;
v_a_1616_ = v___x_1667_;
goto v___jp_1612_;
}
else
{
lean_dec_ref(v_a_1663_);
lean_dec_ref(v___y_1662_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1672_, v___y_1673_};
return _res;
}
}
}
v___jp_1674_:
{
if (lean_obj_tag(v_a_1677_) == 1)
{
lean_object* v_val_1678_; 
lean_dec_ref(v_url_1129_);
v_val_1678_ = lean_ctor_get(v_a_1677_, 0);
lean_inc(v_val_1678_);
lean_dec_ref_known(v_a_1677_, 1);
v___y_1661_ = v___y_1675_;
v___y_1662_ = v___y_1676_;
v_a_1663_ = v_val_1678_;
goto v___jp_1660_;
}
else
{
lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; uint8_t v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; uint8_t v_tag_1686_; 
lean_dec(v_a_1677_);
lean_dec_ref(v___y_1676_);
lean_dec_ref(v_repo_1128_);
v___x_1679_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__0));
v___x_1680_ = lean_string_append(v_name_1127_, v___x_1679_);
v___x_1681_ = lean_string_append(v___x_1680_, v_url_1129_);
lean_dec_ref(v_url_1129_);
v___x_1682_ = 3;
v___x_1683_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1683_, 0, v___x_1681_);
lean_ctor_set_uint8(v___x_1683_, sizeof(void*)*1, v___x_1682_);
lean_inc_ref(v_a_1126_);
v___x_1684_ = lean_apply_2(v_a_1126_, v___x_1683_, lean_box(0));
v___x_1685_ = lean_box(0);
v_tag_1686_ = 1;
struct lean_results_1 _res = {v___x_1685_, v_tag_1686_};
return _res;
}
}
v___jp_1687_:
{
lean_object* v___x_1693_; uint8_t v___x_1694_; 
v___x_1693_ = lean_array_get_size(v___y_1690_);
v___x_1694_ = lean_nat_dec_lt(v___y_1689_, v___x_1693_);
if (v___x_1694_ == 0)
{
v___y_1675_ = v___y_1688_;
v___y_1676_ = v___y_1691_;
v_a_1677_ = v_val_1692_;
goto v___jp_1674_;
}
else
{
lean_object* v___x_1695_; size_t v___x_1696_; size_t v___x_1697_; lean_object* v___y_1698_; uint8_t v___y_1699_; 
v___x_1695_ = lean_box(0);
v___x_1696_ = ((size_t)0ULL);
v___x_1697_ = lean_usize_of_nat(v___x_1693_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_1690_, v___x_1696_, v___x_1697_, v___x_1695_, v_a_1126_);
v___y_1698_ = _res.v0;
v___y_1699_ = _res.v1;
}
if (v___y_1699_ == 0)
{
lean_dec(v___y_1698_);
v___y_1675_ = v___y_1688_;
v___y_1676_ = v___y_1691_;
v_a_1677_ = v_val_1692_;
goto v___jp_1674_;
}
else
{
lean_dec(v_val_1692_);
lean_dec_ref(v___y_1691_);
lean_dec_ref(v_url_1129_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1698_, v___y_1699_};
return _res;
}
}
}
v___jp_1700_:
{
if (v_a_1703_ == 0)
{
v___y_1661_ = v___y_1701_;
v___y_1662_ = v___y_1702_;
v_a_1663_ = v_url_1129_;
goto v___jp_1660_;
}
else
{
lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; uint8_t v___x_1708_; 
v___x_1704_ = lean_unsigned_to_nat(0u);
v___x_1705_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_url_1129_);
v___x_1706_ = l_Lake_resolvePath(v_url_1129_);
v___x_1707_ = lean_string_utf8_byte_size(v___x_1706_);
v___x_1708_ = lean_nat_dec_eq(v___x_1707_, v___x_1704_);
if (v___x_1708_ == 0)
{
lean_object* v___x_1709_; 
v___x_1709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1709_, 0, v___x_1706_);
v___y_1688_ = v___y_1701_;
v___y_1689_ = v___x_1704_;
v___y_1690_ = v___x_1705_;
v___y_1691_ = v___y_1702_;
v_val_1692_ = v___x_1709_;
goto v___jp_1687_;
}
else
{
lean_object* v___x_1710_; 
lean_dec_ref(v___x_1706_);
v___x_1710_ = lean_box(0);
v___y_1688_ = v___y_1701_;
v___y_1689_ = v___x_1704_;
v___y_1690_ = v___x_1705_;
v___y_1691_ = v___y_1702_;
v_val_1692_ = v___x_1710_;
goto v___jp_1687_;
}
}
}
v___jp_1711_:
{
lean_object* v_remote_1713_; lean_object* v___x_1714_; uint8_t v___x_1715_; uint8_t v___x_1716_; 
v_remote_1713_ = l_Lake_Git_defaultRemote;
v___x_1714_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_1715_ = l_System_FilePath_pathExists(v_url_1129_);
v___x_1716_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_1716_ == 0)
{
v___y_1701_ = v_remote_1713_;
v___y_1702_ = v___y_1712_;
v_a_1703_ = v___x_1715_;
goto v___jp_1700_;
}
else
{
lean_object* v___x_1717_; size_t v___x_1718_; size_t v___x_1719_; lean_object* v___y_1720_; uint8_t v___y_1721_; 
v___x_1717_ = lean_box(0);
v___x_1718_ = ((size_t)0ULL);
v___x_1719_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_1714_, v___x_1718_, v___x_1719_, v___x_1717_, v_a_1126_);
v___y_1720_ = _res.v0;
v___y_1721_ = _res.v1;
}
if (v___y_1721_ == 0)
{
lean_dec(v___y_1720_);
v___y_1701_ = v_remote_1713_;
v___y_1702_ = v___y_1712_;
v_a_1703_ = v___x_1715_;
goto v___jp_1700_;
}
else
{
lean_dec_ref(v___y_1712_);
lean_dec_ref(v_url_1129_);
lean_dec_ref(v_repo_1128_);
lean_dec_ref(v_name_1127_);
struct lean_results_1 _res = {v___y_1720_, v___y_1721_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___at___00__private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit_spec__0___boxed(lean_object* v_a_1724_, lean_object* v_name_1725_, lean_object* v_repo_1726_, lean_object* v_url_1727_, lean_object* v_rev_x3f_1728_, lean_object* v_a_1729_){
_start:
{
lean_object* v_res_1730_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___at___00__private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit_spec__0(v_a_1724_, v_name_1725_, v_repo_1726_, v_url_1727_, v_rev_x3f_1728_);
v_res_1730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1730_, 0, _res.v0);
}
lean_dec_ref(v_a_1724_);
return v_res_1730_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit(lean_object* v_dep_1731_, uint8_t v_inherited_1732_, lean_object* v_lakeEnv_1733_, lean_object* v_wsDir_1734_, lean_object* v_name_1735_, lean_object* v_relPkgDir_1736_, lean_object* v_gitUrl_1737_, lean_object* v_remoteUrl_1738_, lean_object* v_inputRev_x3f_1739_, lean_object* v_subDir_x3f_1740_, lean_object* v_a_1741_){
_start:
{
lean_object* v_pkgUrlMap_1743_; lean_object* v_name_1744_; lean_object* v_scope_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1872_; 
v_pkgUrlMap_1743_ = lean_ctor_get(v_lakeEnv_1733_, 5);
v_name_1744_ = lean_ctor_get(v_dep_1731_, 0);
v_scope_1745_ = lean_ctor_get(v_dep_1731_, 1);
v_isSharedCheck_1872_ = !lean_is_exclusive(v_dep_1731_);
if (v_isSharedCheck_1872_ == 0)
{
lean_object* v_unused_1873_; lean_object* v_unused_1874_; lean_object* v_unused_1875_; 
v_unused_1873_ = lean_ctor_get(v_dep_1731_, 4);
lean_dec(v_unused_1873_);
v_unused_1874_ = lean_ctor_get(v_dep_1731_, 3);
lean_dec(v_unused_1874_);
v_unused_1875_ = lean_ctor_get(v_dep_1731_, 2);
lean_dec(v_unused_1875_);
v___x_1747_ = v_dep_1731_;
v_isShared_1748_ = v_isSharedCheck_1872_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_scope_1745_);
lean_inc(v_name_1744_);
lean_dec(v_dep_1731_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1872_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___y_1750_; lean_object* v___y_1751_; lean_object* v___y_1752_; lean_object* v_a_1753_; lean_object* v___y_1762_; lean_object* v___y_1763_; lean_object* v___y_1764_; lean_object* v___y_1765_; lean_object* v___y_1766_; lean_object* v_val_1767_; lean_object* v___y_1777_; lean_object* v___y_1778_; lean_object* v___y_1779_; lean_object* v_a_1780_; lean_object* v___y_1807_; lean_object* v___y_1808_; lean_object* v___y_1809_; lean_object* v___y_1810_; lean_object* v___y_1811_; lean_object* v_val_1812_; lean_object* v___y_1822_; lean_object* v___y_1823_; lean_object* v___y_1824_; lean_object* v___y_1835_; lean_object* v_a_1836_; lean_object* v_gitDir_1839_; lean_object* v___y_1841_; lean_object* v___x_1870_; 
lean_inc_ref(v_relPkgDir_1736_);
lean_inc_ref(v_wsDir_1734_);
v_gitDir_1839_ = l_Lake_joinRelative(v_wsDir_1734_, v_relPkgDir_1736_);
v___x_1870_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_pkgUrlMap_1743_, v_name_1744_);
if (!lean_is_scalar(v___x_1870_))
{
lean_object* v_val_1871_; 
lean_dec_ref(v_gitUrl_1737_);
v_val_1871_ = lean_ctor_get(v___x_1870_, 0);
lean_inc(v_val_1871_);
lean_dec_ref_known(v___x_1870_, 1);
v___y_1841_ = v_val_1871_;
goto v___jp_1840_;
}
else
{
v___y_1841_ = v_gitUrl_1737_;
goto v___jp_1840_;
}
v___jp_1749_:
{
lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1758_; 
v___x_1754_ = l_Lake_defaultConfigFile;
v___x_1755_ = lean_box(0);
v___x_1756_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1756_, 0, v_name_1744_);
lean_ctor_set(v___x_1756_, 1, v_scope_1745_);
lean_ctor_set(v___x_1756_, 2, v___x_1754_);
lean_ctor_set(v___x_1756_, 3, v___x_1755_);
lean_ctor_set(v___x_1756_, 4, v___y_1752_);
lean_ctor_set_uint8(v___x_1756_, sizeof(void*)*5, v_inherited_1732_);
if (v_isShared_1748_ == 0)
{
lean_ctor_set(v___x_1747_, 4, v___x_1756_);
lean_ctor_set(v___x_1747_, 3, v_a_1753_);
lean_ctor_set(v___x_1747_, 2, v_remoteUrl_1738_);
lean_ctor_set(v___x_1747_, 1, v___y_1751_);
lean_ctor_set(v___x_1747_, 0, v___y_1750_);
v___x_1758_ = v___x_1747_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1760_; 
v_reuseFailAlloc_1760_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1760_, 0, v___y_1750_);
lean_ctor_set(v_reuseFailAlloc_1760_, 1, v___y_1751_);
lean_ctor_set(v_reuseFailAlloc_1760_, 2, v_remoteUrl_1738_);
lean_ctor_set(v_reuseFailAlloc_1760_, 3, v_a_1753_);
lean_ctor_set(v_reuseFailAlloc_1760_, 4, v___x_1756_);
v___x_1758_ = v_reuseFailAlloc_1760_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
uint8_t v_tag_1759_; 
v_tag_1759_ = 0;
struct lean_results_1 _res = {v___x_1758_, v_tag_1759_};
return _res;
}
}
v___jp_1761_:
{
lean_object* v___x_1768_; uint8_t v___x_1769_; 
v___x_1768_ = lean_array_get_size(v___y_1763_);
v___x_1769_ = lean_nat_dec_lt(v___y_1766_, v___x_1768_);
if (v___x_1769_ == 0)
{
v___y_1750_ = v___y_1762_;
v___y_1751_ = v___y_1764_;
v___y_1752_ = v___y_1765_;
v_a_1753_ = v_val_1767_;
goto v___jp_1749_;
}
else
{
lean_object* v___x_1770_; size_t v___x_1771_; size_t v___x_1772_; lean_object* v___y_1773_; uint8_t v___y_1774_; 
v___x_1770_ = lean_box(0);
v___x_1771_ = ((size_t)0ULL);
v___x_1772_ = lean_usize_of_nat(v___x_1768_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_1763_, v___x_1771_, v___x_1772_, v___x_1770_, v_a_1741_);
v___y_1773_ = _res.v0;
v___y_1774_ = _res.v1;
}
if (v___y_1774_ == 0)
{
lean_dec(v___y_1773_);
v___y_1750_ = v___y_1762_;
v___y_1751_ = v___y_1764_;
v___y_1752_ = v___y_1765_;
v_a_1753_ = v_val_1767_;
goto v___jp_1749_;
}
else
{
uint8_t v_tag_1775_; 
lean_dec_ref(v_val_1767_);
lean_dec_ref(v___y_1765_);
lean_dec_ref(v___y_1764_);
lean_dec_ref(v___y_1762_);
lean_del_object(v___x_1747_);
lean_dec_ref(v_scope_1745_);
lean_dec(v_name_1744_);
lean_dec_ref(v_remoteUrl_1738_);
v_tag_1775_ = 1;
struct lean_results_1 _res = {v___y_1773_, v_tag_1775_};
return _res;
}
}
}
v___jp_1776_:
{
if (lean_obj_tag(v_a_1780_) == 1)
{
lean_object* v_val_1781_; lean_object* v___x_1783_; uint8_t v_isShared_1784_; uint8_t v_isSharedCheck_1797_; 
lean_dec_ref(v___y_1777_);
lean_dec_ref(v_name_1735_);
v_val_1781_ = lean_ctor_get(v_a_1780_, 0);
v_isSharedCheck_1797_ = !lean_is_exclusive(v_a_1780_);
if (v_isSharedCheck_1797_ == 0)
{
v___x_1783_ = v_a_1780_;
v_isShared_1784_ = v_isSharedCheck_1797_;
goto v_resetjp_1782_;
}
else
{
lean_inc(v_val_1781_);
lean_dec(v_a_1780_);
v___x_1783_ = lean_box(0);
v_isShared_1784_ = v_isSharedCheck_1797_;
goto v_resetjp_1782_;
}
v_resetjp_1782_:
{
lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___y_1789_; uint8_t v___y_1790_; 
v___x_1785_ = l_Lake_defaultManifestFile;
lean_inc(v_val_1781_);
v___x_1786_ = l_Lake_joinRelative(v_val_1781_, v___x_1785_);
v___x_1787_ = lean_unsigned_to_nat(0u);
v___x_1788_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
{
struct lean_results_1 _res = l_Lake_Manifest_load(v___x_1786_);
v___y_1789_ = _res.v0;
v___y_1790_ = _res.v1;
}
if (v___y_1790_ == 0)
{
lean_object* v___x_1792_; 
if (v_isShared_1784_ == 0)
{
lean_ctor_set(v___x_1783_, 0, v___y_1789_);
v___x_1792_ = v___x_1783_;
goto v_reusejp_1791_;
}
else
{
lean_object* v_reuseFailAlloc_1793_; 
v_reuseFailAlloc_1793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1793_, 0, v___y_1789_);
v___x_1792_ = v_reuseFailAlloc_1793_;
goto v_reusejp_1791_;
}
v_reusejp_1791_:
{
v___y_1762_ = v_val_1781_;
v___y_1763_ = v___x_1788_;
v___y_1764_ = v___y_1778_;
v___y_1765_ = v___y_1779_;
v___y_1766_ = v___x_1787_;
v_val_1767_ = v___x_1792_;
goto v___jp_1761_;
}
}
else
{
lean_object* v___x_1795_; 
if (v_isShared_1784_ == 0)
{
lean_ctor_set_tag(v___x_1783_, 0);
lean_ctor_set(v___x_1783_, 0, v___y_1789_);
v___x_1795_ = v___x_1783_;
goto v_reusejp_1794_;
}
else
{
lean_object* v_reuseFailAlloc_1796_; 
v_reuseFailAlloc_1796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1796_, 0, v___y_1789_);
v___x_1795_ = v_reuseFailAlloc_1796_;
goto v_reusejp_1794_;
}
v_reusejp_1794_:
{
v___y_1762_ = v_val_1781_;
v___y_1763_ = v___x_1788_;
v___y_1764_ = v___y_1778_;
v___y_1765_ = v___y_1779_;
v___y_1766_ = v___x_1787_;
v_val_1767_ = v___x_1795_;
goto v___jp_1761_;
}
}
}
}
else
{
lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; uint8_t v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; uint8_t v_tag_1805_; 
lean_dec(v_a_1780_);
lean_dec_ref(v___y_1779_);
lean_dec_ref(v___y_1778_);
lean_del_object(v___x_1747_);
lean_dec_ref(v_scope_1745_);
lean_dec(v_name_1744_);
lean_dec_ref(v_remoteUrl_1738_);
v___x_1798_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep___closed__0));
v___x_1799_ = lean_string_append(v_name_1735_, v___x_1798_);
v___x_1800_ = lean_string_append(v___x_1799_, v___y_1777_);
lean_dec_ref(v___y_1777_);
v___x_1801_ = 3;
v___x_1802_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1802_, 0, v___x_1800_);
lean_ctor_set_uint8(v___x_1802_, sizeof(void*)*1, v___x_1801_);
lean_inc_ref(v_a_1741_);
v___x_1803_ = lean_apply_2(v_a_1741_, v___x_1802_, lean_box(0));
v___x_1804_ = lean_box(0);
v_tag_1805_ = 1;
struct lean_results_1 _res = {v___x_1804_, v_tag_1805_};
return _res;
}
}
v___jp_1806_:
{
lean_object* v___x_1813_; uint8_t v___x_1814_; 
v___x_1813_ = lean_array_get_size(v___y_1807_);
v___x_1814_ = lean_nat_dec_lt(v___y_1808_, v___x_1813_);
if (v___x_1814_ == 0)
{
v___y_1777_ = v___y_1809_;
v___y_1778_ = v___y_1810_;
v___y_1779_ = v___y_1811_;
v_a_1780_ = v_val_1812_;
goto v___jp_1776_;
}
else
{
lean_object* v___x_1815_; size_t v___x_1816_; size_t v___x_1817_; lean_object* v___y_1818_; uint8_t v___y_1819_; 
v___x_1815_ = lean_box(0);
v___x_1816_ = ((size_t)0ULL);
v___x_1817_ = lean_usize_of_nat(v___x_1813_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_1807_, v___x_1816_, v___x_1817_, v___x_1815_, v_a_1741_);
v___y_1818_ = _res.v0;
v___y_1819_ = _res.v1;
}
if (v___y_1819_ == 0)
{
lean_dec(v___y_1818_);
v___y_1777_ = v___y_1809_;
v___y_1778_ = v___y_1810_;
v___y_1779_ = v___y_1811_;
v_a_1780_ = v_val_1812_;
goto v___jp_1776_;
}
else
{
uint8_t v_tag_1820_; 
lean_dec(v_val_1812_);
lean_dec_ref(v___y_1811_);
lean_dec_ref(v___y_1810_);
lean_dec_ref(v___y_1809_);
lean_del_object(v___x_1747_);
lean_dec_ref(v_scope_1745_);
lean_dec(v_name_1744_);
lean_dec_ref(v_remoteUrl_1738_);
lean_dec_ref(v_name_1735_);
v_tag_1820_ = 1;
struct lean_results_1 _res = {v___y_1818_, v_tag_1820_};
return _res;
}
}
}
v___jp_1821_:
{
lean_object* v___x_1825_; lean_object* v_pkgDir_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; uint8_t v___x_1831_; 
v___x_1825_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1825_, 0, v___y_1823_);
lean_ctor_set(v___x_1825_, 1, v___y_1822_);
lean_ctor_set(v___x_1825_, 2, v_inputRev_x3f_1739_);
lean_ctor_set(v___x_1825_, 3, v_subDir_x3f_1740_);
lean_inc_ref(v___y_1824_);
v_pkgDir_1826_ = l_Lake_joinRelative(v_wsDir_1734_, v___y_1824_);
v___x_1827_ = lean_unsigned_to_nat(0u);
v___x_1828_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_pkgDir_1826_);
v___x_1829_ = l_Lake_resolvePath(v_pkgDir_1826_);
v___x_1830_ = lean_string_utf8_byte_size(v___x_1829_);
v___x_1831_ = lean_nat_dec_eq(v___x_1830_, v___x_1827_);
if (v___x_1831_ == 0)
{
lean_object* v___x_1832_; 
v___x_1832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1832_, 0, v___x_1829_);
v___y_1807_ = v___x_1828_;
v___y_1808_ = v___x_1827_;
v___y_1809_ = v_pkgDir_1826_;
v___y_1810_ = v___y_1824_;
v___y_1811_ = v___x_1825_;
v_val_1812_ = v___x_1832_;
goto v___jp_1806_;
}
else
{
lean_object* v___x_1833_; 
lean_dec_ref(v___x_1829_);
v___x_1833_ = lean_box(0);
v___y_1807_ = v___x_1828_;
v___y_1808_ = v___x_1827_;
v___y_1809_ = v_pkgDir_1826_;
v___y_1810_ = v___y_1824_;
v___y_1811_ = v___x_1825_;
v_val_1812_ = v___x_1833_;
goto v___jp_1806_;
}
}
v___jp_1834_:
{
if (lean_obj_tag(v_subDir_x3f_1740_) == 1)
{
lean_object* v_val_1837_; lean_object* v___x_1838_; 
v_val_1837_ = lean_ctor_get(v_subDir_x3f_1740_, 0);
lean_inc(v_val_1837_);
v___x_1838_ = l_Lake_joinRelative(v_relPkgDir_1736_, v_val_1837_);
v___y_1822_ = v_a_1836_;
v___y_1823_ = v___y_1835_;
v___y_1824_ = v___x_1838_;
goto v___jp_1821_;
}
else
{
v___y_1822_ = v_a_1836_;
v___y_1823_ = v___y_1835_;
v___y_1824_ = v_relPkgDir_1736_;
goto v___jp_1821_;
}
}
v___jp_1840_:
{
lean_object* v___y_1842_; uint8_t v___y_1843_; 
lean_inc(v_inputRev_x3f_1739_);
lean_inc_ref(v___y_1841_);
lean_inc_ref(v_gitDir_1839_);
lean_inc_ref(v_name_1735_);
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___at___00__private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit_spec__0(v_a_1741_, v_name_1735_, v_gitDir_1839_, v___y_1841_, v_inputRev_x3f_1739_);
v___y_1842_ = _res.v0;
v___y_1843_ = _res.v1;
}
if (v___y_1843_ == 0)
{
lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; 
lean_dec(v___y_1842_);
v___x_1844_ = lean_unsigned_to_nat(0u);
v___x_1845_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_1846_ = l_Lake_GitRepo_getHeadRevision(v_gitDir_1839_, v___x_1845_);
if (lean_ptr_tag(v___x_1846_) == 0)
{
lean_object* v_a_1847_; lean_object* v_a_1848_; lean_object* v___x_1849_; uint8_t v___x_1850_; 
v_a_1847_ = lean_ctor_get(v___x_1846_, 0);
lean_inc(v_a_1847_);
v_a_1848_ = lean_ctor_get(v___x_1846_, 1);
lean_inc(v_a_1848_);
lean_dec_ref_known(v___x_1846_, 2);
v___x_1849_ = lean_array_get_size(v_a_1848_);
v___x_1850_ = lean_nat_dec_lt(v___x_1844_, v___x_1849_);
if (v___x_1850_ == 0)
{
lean_dec(v_a_1848_);
v___y_1835_ = v___y_1841_;
v_a_1836_ = v_a_1847_;
goto v___jp_1834_;
}
else
{
lean_object* v___x_1851_; size_t v___x_1852_; size_t v___x_1853_; lean_object* v___y_1854_; uint8_t v___y_1855_; 
v___x_1851_ = lean_box(0);
v___x_1852_ = ((size_t)0ULL);
v___x_1853_ = lean_usize_of_nat(v___x_1849_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1848_, v___x_1852_, v___x_1853_, v___x_1851_, v_a_1741_);
v___y_1854_ = _res.v0;
v___y_1855_ = _res.v1;
}
lean_dec(v_a_1848_);
if (v___y_1855_ == 0)
{
lean_dec(v___y_1854_);
v___y_1835_ = v___y_1841_;
v_a_1836_ = v_a_1847_;
goto v___jp_1834_;
}
else
{
uint8_t v_tag_1856_; 
lean_dec(v_a_1847_);
lean_dec_ref(v___y_1841_);
lean_del_object(v___x_1747_);
lean_dec_ref(v_scope_1745_);
lean_dec(v_name_1744_);
lean_dec(v_subDir_x3f_1740_);
lean_dec(v_inputRev_x3f_1739_);
lean_dec_ref(v_remoteUrl_1738_);
lean_dec_ref(v_relPkgDir_1736_);
lean_dec_ref(v_name_1735_);
lean_dec_ref(v_wsDir_1734_);
v_tag_1856_ = 1;
struct lean_results_1 _res = {v___y_1854_, v_tag_1856_};
return _res;
}
}
}
else
{
lean_object* v_a_1857_; lean_object* v___x_1858_; uint8_t v___x_1859_; 
lean_dec_ref(v___y_1841_);
lean_del_object(v___x_1747_);
lean_dec_ref(v_scope_1745_);
lean_dec(v_name_1744_);
lean_dec(v_subDir_x3f_1740_);
lean_dec(v_inputRev_x3f_1739_);
lean_dec_ref(v_remoteUrl_1738_);
lean_dec_ref(v_relPkgDir_1736_);
lean_dec_ref(v_name_1735_);
lean_dec_ref(v_wsDir_1734_);
v_a_1857_ = lean_ctor_get(v___x_1846_, 1);
lean_inc(v_a_1857_);
lean_dec_ref_known(v___x_1846_, 2);
v___x_1858_ = lean_array_get_size(v_a_1857_);
v___x_1859_ = lean_nat_dec_lt(v___x_1844_, v___x_1858_);
if (v___x_1859_ == 0)
{
lean_object* v___x_1860_; uint8_t v_tag_1861_; 
lean_dec(v_a_1857_);
v___x_1860_ = lean_box(0);
v_tag_1861_ = 1;
struct lean_results_1 _res = {v___x_1860_, v_tag_1861_};
return _res;
}
else
{
lean_object* v___x_1862_; size_t v___x_1863_; size_t v___x_1864_; lean_object* v___y_1865_; uint8_t v___y_1866_; 
v___x_1862_ = lean_box(0);
v___x_1863_ = ((size_t)0ULL);
v___x_1864_ = lean_usize_of_nat(v___x_1858_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_1857_, v___x_1863_, v___x_1864_, v___x_1862_, v_a_1741_);
v___y_1865_ = _res.v0;
v___y_1866_ = _res.v1;
}
lean_dec(v_a_1857_);
if (v___y_1866_ == 0)
{
uint8_t v_tag_1867_; 
lean_dec(v___y_1865_);
v_tag_1867_ = 1;
struct lean_results_1 _res = {v___x_1862_, v_tag_1867_};
return _res;
}
else
{
uint8_t v_tag_1868_; 
v_tag_1868_ = 1;
struct lean_results_1 _res = {v___y_1865_, v_tag_1868_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1869_; 
lean_dec_ref(v___y_1841_);
lean_dec_ref(v_gitDir_1839_);
lean_del_object(v___x_1747_);
lean_dec_ref(v_scope_1745_);
lean_dec(v_name_1744_);
lean_dec(v_subDir_x3f_1740_);
lean_dec(v_inputRev_x3f_1739_);
lean_dec_ref(v_remoteUrl_1738_);
lean_dec_ref(v_relPkgDir_1736_);
lean_dec_ref(v_name_1735_);
lean_dec_ref(v_wsDir_1734_);
v_tag_1869_ = 1;
struct lean_results_1 _res = {v___y_1842_, v_tag_1869_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit___boxed(lean_object* v_dep_1876_, lean_object* v_inherited_1877_, lean_object* v_lakeEnv_1878_, lean_object* v_wsDir_1879_, lean_object* v_name_1880_, lean_object* v_relPkgDir_1881_, lean_object* v_gitUrl_1882_, lean_object* v_remoteUrl_1883_, lean_object* v_inputRev_x3f_1884_, lean_object* v_subDir_x3f_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_){
_start:
{
uint8_t v_inherited_boxed_1888_; lean_object* v_res_1889_; 
v_inherited_boxed_1888_ = lean_unbox(v_inherited_1877_);
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit(v_dep_1876_, v_inherited_boxed_1888_, v_lakeEnv_1878_, v_wsDir_1879_, v_name_1880_, v_relPkgDir_1881_, v_gitUrl_1882_, v_remoteUrl_1883_, v_inputRev_x3f_1884_, v_subDir_x3f_1885_, v_a_1886_);
v_res_1889_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1889_, 0, _res.v0);
}
lean_dec_ref(v_a_1886_);
lean_dec_ref(v_lakeEnv_1878_);
return v_res_1889_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit___at___00Lake_Dependency_materialize_spec__0(lean_object* v_a_1890_, lean_object* v_dep_1891_, uint8_t v_inherited_1892_, lean_object* v_lakeEnv_1893_, lean_object* v_wsDir_1894_, lean_object* v_name_1895_, lean_object* v_relPkgDir_1896_, lean_object* v_gitUrl_1897_, lean_object* v_remoteUrl_1898_, lean_object* v_inputRev_x3f_1899_, lean_object* v_subDir_x3f_1900_){
_start:
{
lean_object* v_pkgUrlMap_1902_; lean_object* v_name_1903_; lean_object* v_scope_1904_; lean_object* v___x_1906_; uint8_t v_isShared_1907_; uint8_t v_isSharedCheck_2031_; 
v_pkgUrlMap_1902_ = lean_ctor_get(v_lakeEnv_1893_, 5);
v_name_1903_ = lean_ctor_get(v_dep_1891_, 0);
v_scope_1904_ = lean_ctor_get(v_dep_1891_, 1);
v_isSharedCheck_2031_ = !lean_is_exclusive(v_dep_1891_);
if (v_isSharedCheck_2031_ == 0)
{
lean_object* v_unused_2032_; lean_object* v_unused_2033_; lean_object* v_unused_2034_; 
v_unused_2032_ = lean_ctor_get(v_dep_1891_, 4);
lean_dec(v_unused_2032_);
v_unused_2033_ = lean_ctor_get(v_dep_1891_, 3);
lean_dec(v_unused_2033_);
v_unused_2034_ = lean_ctor_get(v_dep_1891_, 2);
lean_dec(v_unused_2034_);
v___x_1906_ = v_dep_1891_;
v_isShared_1907_ = v_isSharedCheck_2031_;
goto v_resetjp_1905_;
}
else
{
lean_inc(v_scope_1904_);
lean_inc(v_name_1903_);
lean_dec(v_dep_1891_);
v___x_1906_ = lean_box(0);
v_isShared_1907_ = v_isSharedCheck_2031_;
goto v_resetjp_1905_;
}
v_resetjp_1905_:
{
lean_object* v___y_1909_; lean_object* v___y_1910_; lean_object* v___y_1911_; lean_object* v_a_1912_; lean_object* v___y_1921_; lean_object* v___y_1922_; lean_object* v___y_1923_; lean_object* v___y_1924_; lean_object* v___y_1925_; lean_object* v_val_1926_; lean_object* v___y_1936_; lean_object* v___y_1937_; lean_object* v___y_1938_; lean_object* v_a_1939_; lean_object* v___y_1966_; lean_object* v___y_1967_; lean_object* v___y_1968_; lean_object* v___y_1969_; lean_object* v___y_1970_; lean_object* v_val_1971_; lean_object* v___y_1981_; lean_object* v___y_1982_; lean_object* v___y_1983_; lean_object* v___y_1994_; lean_object* v_a_1995_; lean_object* v_gitDir_1998_; lean_object* v___y_2000_; lean_object* v___x_2029_; 
lean_inc_ref(v_relPkgDir_1896_);
lean_inc_ref(v_wsDir_1894_);
v_gitDir_1998_ = l_Lake_joinRelative(v_wsDir_1894_, v_relPkgDir_1896_);
v___x_2029_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_pkgUrlMap_1902_, v_name_1903_);
if (!lean_is_scalar(v___x_2029_))
{
lean_object* v_val_2030_; 
lean_dec_ref(v_gitUrl_1897_);
v_val_2030_ = lean_ctor_get(v___x_2029_, 0);
lean_inc(v_val_2030_);
lean_dec_ref_known(v___x_2029_, 1);
v___y_2000_ = v_val_2030_;
goto v___jp_1999_;
}
else
{
v___y_2000_ = v_gitUrl_1897_;
goto v___jp_1999_;
}
v___jp_1908_:
{
lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1917_; 
v___x_1913_ = l_Lake_defaultConfigFile;
v___x_1914_ = lean_box(0);
v___x_1915_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1915_, 0, v_name_1903_);
lean_ctor_set(v___x_1915_, 1, v_scope_1904_);
lean_ctor_set(v___x_1915_, 2, v___x_1913_);
lean_ctor_set(v___x_1915_, 3, v___x_1914_);
lean_ctor_set(v___x_1915_, 4, v___y_1910_);
lean_ctor_set_uint8(v___x_1915_, sizeof(void*)*5, v_inherited_1892_);
if (v_isShared_1907_ == 0)
{
lean_ctor_set(v___x_1906_, 4, v___x_1915_);
lean_ctor_set(v___x_1906_, 3, v_a_1912_);
lean_ctor_set(v___x_1906_, 2, v_remoteUrl_1898_);
lean_ctor_set(v___x_1906_, 1, v___y_1911_);
lean_ctor_set(v___x_1906_, 0, v___y_1909_);
v___x_1917_ = v___x_1906_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v___y_1909_);
lean_ctor_set(v_reuseFailAlloc_1919_, 1, v___y_1911_);
lean_ctor_set(v_reuseFailAlloc_1919_, 2, v_remoteUrl_1898_);
lean_ctor_set(v_reuseFailAlloc_1919_, 3, v_a_1912_);
lean_ctor_set(v_reuseFailAlloc_1919_, 4, v___x_1915_);
v___x_1917_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
uint8_t v_tag_1918_; 
v_tag_1918_ = 0;
struct lean_results_1 _res = {v___x_1917_, v_tag_1918_};
return _res;
}
}
v___jp_1920_:
{
lean_object* v___x_1927_; uint8_t v___x_1928_; 
v___x_1927_ = lean_array_get_size(v___y_1922_);
v___x_1928_ = lean_nat_dec_lt(v___y_1925_, v___x_1927_);
if (v___x_1928_ == 0)
{
v___y_1909_ = v___y_1921_;
v___y_1910_ = v___y_1923_;
v___y_1911_ = v___y_1924_;
v_a_1912_ = v_val_1926_;
goto v___jp_1908_;
}
else
{
lean_object* v___x_1929_; size_t v___x_1930_; size_t v___x_1931_; lean_object* v___y_1932_; uint8_t v___y_1933_; 
v___x_1929_ = lean_box(0);
v___x_1930_ = ((size_t)0ULL);
v___x_1931_ = lean_usize_of_nat(v___x_1927_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_1922_, v___x_1930_, v___x_1931_, v___x_1929_, v_a_1890_);
v___y_1932_ = _res.v0;
v___y_1933_ = _res.v1;
}
if (v___y_1933_ == 0)
{
lean_dec(v___y_1932_);
v___y_1909_ = v___y_1921_;
v___y_1910_ = v___y_1923_;
v___y_1911_ = v___y_1924_;
v_a_1912_ = v_val_1926_;
goto v___jp_1908_;
}
else
{
uint8_t v_tag_1934_; 
lean_dec_ref(v_val_1926_);
lean_dec_ref(v___y_1924_);
lean_dec_ref(v___y_1923_);
lean_dec_ref(v___y_1921_);
lean_del_object(v___x_1906_);
lean_dec_ref(v_scope_1904_);
lean_dec(v_name_1903_);
lean_dec_ref(v_remoteUrl_1898_);
v_tag_1934_ = 1;
struct lean_results_1 _res = {v___y_1932_, v_tag_1934_};
return _res;
}
}
}
v___jp_1935_:
{
if (lean_obj_tag(v_a_1939_) == 1)
{
lean_object* v_val_1940_; lean_object* v___x_1942_; uint8_t v_isShared_1943_; uint8_t v_isSharedCheck_1956_; 
lean_dec_ref(v___y_1937_);
lean_dec_ref(v_name_1895_);
v_val_1940_ = lean_ctor_get(v_a_1939_, 0);
v_isSharedCheck_1956_ = !lean_is_exclusive(v_a_1939_);
if (v_isSharedCheck_1956_ == 0)
{
v___x_1942_ = v_a_1939_;
v_isShared_1943_ = v_isSharedCheck_1956_;
goto v_resetjp_1941_;
}
else
{
lean_inc(v_val_1940_);
lean_dec(v_a_1939_);
v___x_1942_ = lean_box(0);
v_isShared_1943_ = v_isSharedCheck_1956_;
goto v_resetjp_1941_;
}
v_resetjp_1941_:
{
lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___y_1948_; uint8_t v___y_1949_; 
v___x_1944_ = l_Lake_defaultManifestFile;
lean_inc(v_val_1940_);
v___x_1945_ = l_Lake_joinRelative(v_val_1940_, v___x_1944_);
v___x_1946_ = lean_unsigned_to_nat(0u);
v___x_1947_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
{
struct lean_results_1 _res = l_Lake_Manifest_load(v___x_1945_);
v___y_1948_ = _res.v0;
v___y_1949_ = _res.v1;
}
if (v___y_1949_ == 0)
{
lean_object* v___x_1951_; 
if (v_isShared_1943_ == 0)
{
lean_ctor_set(v___x_1942_, 0, v___y_1948_);
v___x_1951_ = v___x_1942_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1952_; 
v_reuseFailAlloc_1952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1952_, 0, v___y_1948_);
v___x_1951_ = v_reuseFailAlloc_1952_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
v___y_1921_ = v_val_1940_;
v___y_1922_ = v___x_1947_;
v___y_1923_ = v___y_1936_;
v___y_1924_ = v___y_1938_;
v___y_1925_ = v___x_1946_;
v_val_1926_ = v___x_1951_;
goto v___jp_1920_;
}
}
else
{
lean_object* v___x_1954_; 
if (v_isShared_1943_ == 0)
{
lean_ctor_set_tag(v___x_1942_, 0);
lean_ctor_set(v___x_1942_, 0, v___y_1948_);
v___x_1954_ = v___x_1942_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v___y_1948_);
v___x_1954_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
v___y_1921_ = v_val_1940_;
v___y_1922_ = v___x_1947_;
v___y_1923_ = v___y_1936_;
v___y_1924_ = v___y_1938_;
v___y_1925_ = v___x_1946_;
v_val_1926_ = v___x_1954_;
goto v___jp_1920_;
}
}
}
}
else
{
lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; uint8_t v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; uint8_t v_tag_1964_; 
lean_dec(v_a_1939_);
lean_dec_ref(v___y_1938_);
lean_dec_ref(v___y_1936_);
lean_del_object(v___x_1906_);
lean_dec_ref(v_scope_1904_);
lean_dec(v_name_1903_);
lean_dec_ref(v_remoteUrl_1898_);
v___x_1957_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep___closed__0));
v___x_1958_ = lean_string_append(v_name_1895_, v___x_1957_);
v___x_1959_ = lean_string_append(v___x_1958_, v___y_1937_);
lean_dec_ref(v___y_1937_);
v___x_1960_ = 3;
v___x_1961_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1961_, 0, v___x_1959_);
lean_ctor_set_uint8(v___x_1961_, sizeof(void*)*1, v___x_1960_);
lean_inc_ref(v_a_1890_);
v___x_1962_ = lean_apply_2(v_a_1890_, v___x_1961_, lean_box(0));
v___x_1963_ = lean_box(0);
v_tag_1964_ = 1;
struct lean_results_1 _res = {v___x_1963_, v_tag_1964_};
return _res;
}
}
v___jp_1965_:
{
lean_object* v___x_1972_; uint8_t v___x_1973_; 
v___x_1972_ = lean_array_get_size(v___y_1969_);
v___x_1973_ = lean_nat_dec_lt(v___y_1968_, v___x_1972_);
if (v___x_1973_ == 0)
{
v___y_1936_ = v___y_1966_;
v___y_1937_ = v___y_1967_;
v___y_1938_ = v___y_1970_;
v_a_1939_ = v_val_1971_;
goto v___jp_1935_;
}
else
{
lean_object* v___x_1974_; size_t v___x_1975_; size_t v___x_1976_; lean_object* v___y_1977_; uint8_t v___y_1978_; 
v___x_1974_ = lean_box(0);
v___x_1975_ = ((size_t)0ULL);
v___x_1976_ = lean_usize_of_nat(v___x_1972_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_1969_, v___x_1975_, v___x_1976_, v___x_1974_, v_a_1890_);
v___y_1977_ = _res.v0;
v___y_1978_ = _res.v1;
}
if (v___y_1978_ == 0)
{
lean_dec(v___y_1977_);
v___y_1936_ = v___y_1966_;
v___y_1937_ = v___y_1967_;
v___y_1938_ = v___y_1970_;
v_a_1939_ = v_val_1971_;
goto v___jp_1935_;
}
else
{
uint8_t v_tag_1979_; 
lean_dec(v_val_1971_);
lean_dec_ref(v___y_1970_);
lean_dec_ref(v___y_1967_);
lean_dec_ref(v___y_1966_);
lean_del_object(v___x_1906_);
lean_dec_ref(v_scope_1904_);
lean_dec(v_name_1903_);
lean_dec_ref(v_remoteUrl_1898_);
lean_dec_ref(v_name_1895_);
v_tag_1979_ = 1;
struct lean_results_1 _res = {v___y_1977_, v_tag_1979_};
return _res;
}
}
}
v___jp_1980_:
{
lean_object* v___x_1984_; lean_object* v_pkgDir_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; uint8_t v___x_1990_; 
v___x_1984_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1984_, 0, v___y_1981_);
lean_ctor_set(v___x_1984_, 1, v___y_1982_);
lean_ctor_set(v___x_1984_, 2, v_inputRev_x3f_1899_);
lean_ctor_set(v___x_1984_, 3, v_subDir_x3f_1900_);
lean_inc_ref(v___y_1983_);
v_pkgDir_1985_ = l_Lake_joinRelative(v_wsDir_1894_, v___y_1983_);
v___x_1986_ = lean_unsigned_to_nat(0u);
v___x_1987_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_pkgDir_1985_);
v___x_1988_ = l_Lake_resolvePath(v_pkgDir_1985_);
v___x_1989_ = lean_string_utf8_byte_size(v___x_1988_);
v___x_1990_ = lean_nat_dec_eq(v___x_1989_, v___x_1986_);
if (v___x_1990_ == 0)
{
lean_object* v___x_1991_; 
v___x_1991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1988_);
v___y_1966_ = v___x_1984_;
v___y_1967_ = v_pkgDir_1985_;
v___y_1968_ = v___x_1986_;
v___y_1969_ = v___x_1987_;
v___y_1970_ = v___y_1983_;
v_val_1971_ = v___x_1991_;
goto v___jp_1965_;
}
else
{
lean_object* v___x_1992_; 
lean_dec_ref(v___x_1988_);
v___x_1992_ = lean_box(0);
v___y_1966_ = v___x_1984_;
v___y_1967_ = v_pkgDir_1985_;
v___y_1968_ = v___x_1986_;
v___y_1969_ = v___x_1987_;
v___y_1970_ = v___y_1983_;
v_val_1971_ = v___x_1992_;
goto v___jp_1965_;
}
}
v___jp_1993_:
{
if (lean_obj_tag(v_subDir_x3f_1900_) == 1)
{
lean_object* v_val_1996_; lean_object* v___x_1997_; 
v_val_1996_ = lean_ctor_get(v_subDir_x3f_1900_, 0);
lean_inc(v_val_1996_);
v___x_1997_ = l_Lake_joinRelative(v_relPkgDir_1896_, v_val_1996_);
v___y_1981_ = v___y_1994_;
v___y_1982_ = v_a_1995_;
v___y_1983_ = v___x_1997_;
goto v___jp_1980_;
}
else
{
v___y_1981_ = v___y_1994_;
v___y_1982_ = v_a_1995_;
v___y_1983_ = v_relPkgDir_1896_;
goto v___jp_1980_;
}
}
v___jp_1999_:
{
lean_object* v___y_2001_; uint8_t v___y_2002_; 
lean_inc(v_inputRev_x3f_1899_);
lean_inc_ref(v___y_2000_);
lean_inc_ref(v_gitDir_1998_);
lean_inc_ref(v_name_1895_);
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___at___00__private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit_spec__0(v_a_1890_, v_name_1895_, v_gitDir_1998_, v___y_2000_, v_inputRev_x3f_1899_);
v___y_2001_ = _res.v0;
v___y_2002_ = _res.v1;
}
if (v___y_2002_ == 0)
{
lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; 
lean_dec(v___y_2001_);
v___x_2003_ = lean_unsigned_to_nat(0u);
v___x_2004_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_2005_ = l_Lake_GitRepo_getHeadRevision(v_gitDir_1998_, v___x_2004_);
if (lean_ptr_tag(v___x_2005_) == 0)
{
lean_object* v_a_2006_; lean_object* v_a_2007_; lean_object* v___x_2008_; uint8_t v___x_2009_; 
v_a_2006_ = lean_ctor_get(v___x_2005_, 0);
lean_inc(v_a_2006_);
v_a_2007_ = lean_ctor_get(v___x_2005_, 1);
lean_inc(v_a_2007_);
lean_dec_ref_known(v___x_2005_, 2);
v___x_2008_ = lean_array_get_size(v_a_2007_);
v___x_2009_ = lean_nat_dec_lt(v___x_2003_, v___x_2008_);
if (v___x_2009_ == 0)
{
lean_dec(v_a_2007_);
v___y_1994_ = v___y_2000_;
v_a_1995_ = v_a_2006_;
goto v___jp_1993_;
}
else
{
lean_object* v___x_2010_; size_t v___x_2011_; size_t v___x_2012_; lean_object* v___y_2013_; uint8_t v___y_2014_; 
v___x_2010_ = lean_box(0);
v___x_2011_ = ((size_t)0ULL);
v___x_2012_ = lean_usize_of_nat(v___x_2008_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_2007_, v___x_2011_, v___x_2012_, v___x_2010_, v_a_1890_);
v___y_2013_ = _res.v0;
v___y_2014_ = _res.v1;
}
lean_dec(v_a_2007_);
if (v___y_2014_ == 0)
{
lean_dec(v___y_2013_);
v___y_1994_ = v___y_2000_;
v_a_1995_ = v_a_2006_;
goto v___jp_1993_;
}
else
{
uint8_t v_tag_2015_; 
lean_dec(v_a_2006_);
lean_dec_ref(v___y_2000_);
lean_del_object(v___x_1906_);
lean_dec_ref(v_scope_1904_);
lean_dec(v_name_1903_);
lean_dec(v_subDir_x3f_1900_);
lean_dec(v_inputRev_x3f_1899_);
lean_dec_ref(v_remoteUrl_1898_);
lean_dec_ref(v_relPkgDir_1896_);
lean_dec_ref(v_name_1895_);
lean_dec_ref(v_wsDir_1894_);
v_tag_2015_ = 1;
struct lean_results_1 _res = {v___y_2013_, v_tag_2015_};
return _res;
}
}
}
else
{
lean_object* v_a_2016_; lean_object* v___x_2017_; uint8_t v___x_2018_; 
lean_dec_ref(v___y_2000_);
lean_del_object(v___x_1906_);
lean_dec_ref(v_scope_1904_);
lean_dec(v_name_1903_);
lean_dec(v_subDir_x3f_1900_);
lean_dec(v_inputRev_x3f_1899_);
lean_dec_ref(v_remoteUrl_1898_);
lean_dec_ref(v_relPkgDir_1896_);
lean_dec_ref(v_name_1895_);
lean_dec_ref(v_wsDir_1894_);
v_a_2016_ = lean_ctor_get(v___x_2005_, 1);
lean_inc(v_a_2016_);
lean_dec_ref_known(v___x_2005_, 2);
v___x_2017_ = lean_array_get_size(v_a_2016_);
v___x_2018_ = lean_nat_dec_lt(v___x_2003_, v___x_2017_);
if (v___x_2018_ == 0)
{
lean_object* v___x_2019_; uint8_t v_tag_2020_; 
lean_dec(v_a_2016_);
v___x_2019_ = lean_box(0);
v_tag_2020_ = 1;
struct lean_results_1 _res = {v___x_2019_, v_tag_2020_};
return _res;
}
else
{
lean_object* v___x_2021_; size_t v___x_2022_; size_t v___x_2023_; lean_object* v___y_2024_; uint8_t v___y_2025_; 
v___x_2021_ = lean_box(0);
v___x_2022_ = ((size_t)0ULL);
v___x_2023_ = lean_usize_of_nat(v___x_2017_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_a_2016_, v___x_2022_, v___x_2023_, v___x_2021_, v_a_1890_);
v___y_2024_ = _res.v0;
v___y_2025_ = _res.v1;
}
lean_dec(v_a_2016_);
if (v___y_2025_ == 0)
{
uint8_t v_tag_2026_; 
lean_dec(v___y_2024_);
v_tag_2026_ = 1;
struct lean_results_1 _res = {v___x_2021_, v_tag_2026_};
return _res;
}
else
{
uint8_t v_tag_2027_; 
v_tag_2027_ = 1;
struct lean_results_1 _res = {v___y_2024_, v_tag_2027_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2028_; 
lean_dec_ref(v___y_2000_);
lean_dec_ref(v_gitDir_1998_);
lean_del_object(v___x_1906_);
lean_dec_ref(v_scope_1904_);
lean_dec(v_name_1903_);
lean_dec(v_subDir_x3f_1900_);
lean_dec(v_inputRev_x3f_1899_);
lean_dec_ref(v_remoteUrl_1898_);
lean_dec_ref(v_relPkgDir_1896_);
lean_dec_ref(v_name_1895_);
lean_dec_ref(v_wsDir_1894_);
v_tag_2028_ = 1;
struct lean_results_1 _res = {v___y_2001_, v_tag_2028_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit___at___00Lake_Dependency_materialize_spec__0___boxed(lean_object* v_a_2035_, lean_object* v_dep_2036_, lean_object* v_inherited_2037_, lean_object* v_lakeEnv_2038_, lean_object* v_wsDir_2039_, lean_object* v_name_2040_, lean_object* v_relPkgDir_2041_, lean_object* v_gitUrl_2042_, lean_object* v_remoteUrl_2043_, lean_object* v_inputRev_x3f_2044_, lean_object* v_subDir_x3f_2045_, lean_object* v_a_2046_){
_start:
{
uint8_t v_inherited_boxed_2047_; lean_object* v_res_2048_; 
v_inherited_boxed_2047_ = lean_unbox(v_inherited_2037_);
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit___at___00Lake_Dependency_materialize_spec__0(v_a_2035_, v_dep_2036_, v_inherited_boxed_2047_, v_lakeEnv_2038_, v_wsDir_2039_, v_name_2040_, v_relPkgDir_2041_, v_gitUrl_2042_, v_remoteUrl_2043_, v_inputRev_x3f_2044_, v_subDir_x3f_2045_);
v_res_2048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2048_, 0, _res.v0);
}
lean_dec_ref(v_lakeEnv_2038_);
lean_dec_ref(v_a_2035_);
return v_res_2048_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Dependency_materialize_spec__1(lean_object* v_ver_2052_, lean_object* v_as_2053_, size_t v_sz_2054_, size_t v_i_2055_, lean_object* v_b_2056_){
_start:
{
uint8_t v___x_2057_; 
v___x_2057_ = lean_usize_dec_lt(v_i_2055_, v_sz_2054_);
if (v___x_2057_ == 0)
{
lean_inc_ref(v_b_2056_);
return v_b_2056_;
}
else
{
lean_object* v_a_2058_; lean_object* v_version_2059_; lean_object* v___x_2060_; uint8_t v___x_2061_; 
v_a_2058_ = lean_array_uget_borrowed(v_as_2053_, v_i_2055_);
v_version_2059_ = lean_ctor_get(v_a_2058_, 0);
v___x_2060_ = lean_box(0);
v___x_2061_ = l_Lake_VerRange_test(v_ver_2052_, v_version_2059_);
if (v___x_2061_ == 0)
{
lean_object* v___x_2062_; size_t v___x_2063_; size_t v___x_2064_; 
v___x_2062_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Dependency_materialize_spec__1___closed__0));
v___x_2063_ = ((size_t)1ULL);
v___x_2064_ = lean_usize_add(v_i_2055_, v___x_2063_);
v_i_2055_ = v___x_2064_;
v_b_2056_ = v___x_2062_;
goto _start;
}
else
{
lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; 
lean_inc(v_a_2058_);
v___x_2066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2066_, 0, v_a_2058_);
v___x_2067_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2067_, 0, v___x_2066_);
v___x_2068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2068_, 0, v___x_2067_);
lean_ctor_set(v___x_2068_, 1, v___x_2060_);
return v___x_2068_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Dependency_materialize_spec__1___boxed(lean_object* v_ver_2069_, lean_object* v_as_2070_, lean_object* v_sz_2071_, lean_object* v_i_2072_, lean_object* v_b_2073_){
_start:
{
size_t v_sz_boxed_2074_; size_t v_i_boxed_2075_; lean_object* v_res_2076_; 
v_sz_boxed_2074_ = lean_unbox_usize(v_sz_2071_);
lean_dec(v_sz_2071_);
v_i_boxed_2075_ = lean_unbox_usize(v_i_2072_);
lean_dec(v_i_2072_);
v_res_2076_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Dependency_materialize_spec__1(v_ver_2069_, v_as_2070_, v_sz_boxed_2074_, v_i_boxed_2075_, v_b_2073_);
lean_dec_ref(v_b_2073_);
lean_dec_ref(v_as_2070_);
lean_dec_ref(v_ver_2069_);
return v_res_2076_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Dependency_materialize(lean_object* v_dep_2086_, uint8_t v_inherited_2087_, lean_object* v_lakeEnv_2088_, lean_object* v_wsDir_2089_, lean_object* v_relPkgsDir_2090_, lean_object* v_relParentDir_2091_, lean_object* v_a_2092_){
_start:
{
lean_object* v___y_2095_; lean_object* v___y_2096_; lean_object* v___y_2106_; lean_object* v___y_2107_; lean_object* v___y_2108_; lean_object* v___y_2109_; lean_object* v___y_2110_; lean_object* v___y_2111_; lean_object* v___y_2116_; lean_object* v___y_2117_; lean_object* v___y_2118_; lean_object* v___y_2119_; lean_object* v___y_2120_; lean_object* v_a_2121_; lean_object* v_a_2125_; lean_object* v_name_2132_; lean_object* v_scope_2133_; lean_object* v_version_2134_; lean_object* v_src_x3f_2135_; lean_object* v___y_2137_; lean_object* v___y_2138_; lean_object* v___y_2139_; lean_object* v___y_2140_; lean_object* v_a_2141_; lean_object* v___y_2148_; lean_object* v___y_2149_; lean_object* v___y_2150_; lean_object* v___y_2151_; lean_object* v___y_2152_; lean_object* v___y_2153_; lean_object* v_val_2154_; lean_object* v___y_2164_; lean_object* v___y_2165_; lean_object* v___y_2166_; lean_object* v___y_2167_; lean_object* v___y_2168_; lean_object* v_a_2169_; lean_object* v___y_2196_; lean_object* v___y_2197_; lean_object* v___y_2198_; lean_object* v___y_2199_; lean_object* v___y_2200_; lean_object* v___y_2201_; lean_object* v___y_2202_; lean_object* v_val_2203_; 
v_name_2132_ = lean_ctor_get(v_dep_2086_, 0);
v_scope_2133_ = lean_ctor_get(v_dep_2086_, 1);
v_version_2134_ = lean_ctor_get(v_dep_2086_, 2);
v_src_x3f_2135_ = lean_ctor_get(v_dep_2086_, 3);
lean_inc(v_src_x3f_2135_);
if (lean_obj_tag(v_src_x3f_2135_) == 1)
{
lean_object* v_val_2212_; lean_object* v___x_2214_; uint8_t v_isShared_2215_; uint8_t v_isSharedCheck_2263_; 
v_val_2212_ = lean_ctor_get(v_src_x3f_2135_, 0);
v_isSharedCheck_2263_ = !lean_is_exclusive(v_src_x3f_2135_);
if (v_isSharedCheck_2263_ == 0)
{
v___x_2214_ = v_src_x3f_2135_;
v_isShared_2215_ = v_isSharedCheck_2263_;
goto v_resetjp_2213_;
}
else
{
lean_inc(v_val_2212_);
lean_dec(v_src_x3f_2135_);
v___x_2214_ = lean_box(0);
v_isShared_2215_ = v_isSharedCheck_2263_;
goto v_resetjp_2213_;
}
v_resetjp_2213_:
{
if (lean_obj_tag(v_val_2212_) == 0)
{
lean_object* v_dir_2216_; uint8_t v_copy_2217_; lean_object* v___x_2219_; uint8_t v_isShared_2220_; uint8_t v_isSharedCheck_2249_; 
lean_inc_ref(v_scope_2133_);
lean_inc(v_name_2132_);
lean_dec_ref(v_lakeEnv_2088_);
lean_dec_ref(v_dep_2086_);
v_dir_2216_ = lean_ctor_get(v_val_2212_, 0);
v_copy_2217_ = lean_ctor_get_uint8(v_val_2212_, sizeof(void*)*1);
v_isSharedCheck_2249_ = !lean_is_exclusive(v_val_2212_);
if (v_isSharedCheck_2249_ == 0)
{
v___x_2219_ = v_val_2212_;
v_isShared_2220_ = v_isSharedCheck_2249_;
goto v_resetjp_2218_;
}
else
{
lean_inc(v_dir_2216_);
lean_dec(v_val_2212_);
v___x_2219_ = lean_box(0);
v_isShared_2220_ = v_isSharedCheck_2249_;
goto v_resetjp_2218_;
}
v_resetjp_2218_:
{
lean_object* v_relSrc_2221_; lean_object* v_a_2223_; 
v_relSrc_2221_ = l_Lake_joinRelative(v_relParentDir_2091_, v_dir_2216_);
if (v_copy_2217_ == 0)
{
lean_dec_ref(v_relPkgsDir_2090_);
lean_inc_ref(v_relSrc_2221_);
v_a_2223_ = v_relSrc_2221_;
goto v___jp_2222_;
}
else
{
uint8_t v___x_2240_; lean_object* v___x_2241_; lean_object* v_relDst_2242_; lean_object* v_dst_2243_; lean_object* v___y_2244_; uint8_t v___y_2245_; 
v___x_2240_ = 0;
lean_inc(v_name_2132_);
v___x_2241_ = l_Lean_Name_toString(v_name_2132_, v___x_2240_);
v_relDst_2242_ = l_Lake_joinRelative(v_relPkgsDir_2090_, v___x_2241_);
lean_inc_ref(v_relDst_2242_);
lean_inc_ref(v_wsDir_2089_);
v_dst_2243_ = l_Lake_joinRelative(v_wsDir_2089_, v_relDst_2242_);
{
struct lean_results_1 _res = l_Lake_removeDirAllIfExists(v_dst_2243_);
v___y_2244_ = _res.v0;
v___y_2245_ = _res.v1;
}
if (v___y_2245_ == 0)
{
lean_object* v_src_2246_; lean_object* v___y_2247_; uint8_t v___y_2248_; 
lean_dec(v___y_2244_);
lean_inc_ref(v_relSrc_2221_);
lean_inc_ref(v_wsDir_2089_);
v_src_2246_ = l_Lake_joinRelative(v_wsDir_2089_, v_relSrc_2221_);
{
struct lean_results_1 _res = l_Lake_copyDirAll(v_src_2246_, v_dst_2243_);
v___y_2247_ = _res.v0;
v___y_2248_ = _res.v1;
}
if (v___y_2248_ == 0)
{
lean_dec(v___y_2247_);
v_a_2223_ = v_relDst_2242_;
goto v___jp_2222_;
}
else
{
lean_dec_ref(v_relDst_2242_);
lean_dec_ref(v_relSrc_2221_);
lean_del_object(v___x_2219_);
lean_del_object(v___x_2214_);
lean_dec_ref(v_scope_2133_);
lean_dec(v_name_2132_);
lean_dec_ref(v_wsDir_2089_);
v_a_2125_ = v___y_2247_;
goto v___jp_2124_;
}
}
else
{
lean_dec_ref(v_dst_2243_);
lean_dec_ref(v_relDst_2242_);
lean_dec_ref(v_relSrc_2221_);
lean_del_object(v___x_2219_);
lean_del_object(v___x_2214_);
lean_dec_ref(v_scope_2133_);
lean_dec(v_name_2132_);
lean_dec_ref(v_wsDir_2089_);
v_a_2125_ = v___y_2244_;
goto v___jp_2124_;
}
}
v___jp_2222_:
{
uint8_t v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2228_; 
v___x_2224_ = 0;
lean_inc(v_name_2132_);
v___x_2225_ = l_Lean_Name_toString(v_name_2132_, v___x_2224_);
v___x_2226_ = ((lean_object*)(l_Lake_instInhabitedMaterializedDep_default___closed__0));
if (v_isShared_2220_ == 0)
{
lean_ctor_set(v___x_2219_, 0, v_relSrc_2221_);
v___x_2228_ = v___x_2219_;
goto v_reusejp_2227_;
}
else
{
lean_object* v_reuseFailAlloc_2239_; 
v_reuseFailAlloc_2239_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2239_, 0, v_relSrc_2221_);
lean_ctor_set_uint8(v_reuseFailAlloc_2239_, sizeof(void*)*1, v_copy_2217_);
v___x_2228_ = v_reuseFailAlloc_2239_;
goto v_reusejp_2227_;
}
v_reusejp_2227_:
{
lean_object* v_pkgDir_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; uint8_t v___x_2234_; 
lean_inc_ref(v_a_2223_);
v_pkgDir_2229_ = l_Lake_joinRelative(v_wsDir_2089_, v_a_2223_);
v___x_2230_ = lean_unsigned_to_nat(0u);
v___x_2231_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_pkgDir_2229_);
v___x_2232_ = l_Lake_resolvePath(v_pkgDir_2229_);
v___x_2233_ = lean_string_utf8_byte_size(v___x_2232_);
v___x_2234_ = lean_nat_dec_eq(v___x_2233_, v___x_2230_);
if (v___x_2234_ == 0)
{
lean_object* v___x_2236_; 
if (v_isShared_2215_ == 0)
{
lean_ctor_set(v___x_2214_, 0, v___x_2232_);
v___x_2236_ = v___x_2214_;
goto v_reusejp_2235_;
}
else
{
lean_object* v_reuseFailAlloc_2237_; 
v_reuseFailAlloc_2237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2237_, 0, v___x_2232_);
v___x_2236_ = v_reuseFailAlloc_2237_;
goto v_reusejp_2235_;
}
v_reusejp_2235_:
{
v___y_2196_ = v___x_2225_;
v___y_2197_ = v___x_2230_;
v___y_2198_ = v___x_2226_;
v___y_2199_ = v___x_2228_;
v___y_2200_ = v_a_2223_;
v___y_2201_ = v_pkgDir_2229_;
v___y_2202_ = v___x_2231_;
v_val_2203_ = v___x_2236_;
goto v___jp_2195_;
}
}
else
{
lean_object* v___x_2238_; 
lean_dec_ref(v___x_2232_);
lean_del_object(v___x_2214_);
v___x_2238_ = lean_box(0);
v___y_2196_ = v___x_2225_;
v___y_2197_ = v___x_2230_;
v___y_2198_ = v___x_2226_;
v___y_2199_ = v___x_2228_;
v___y_2200_ = v_a_2223_;
v___y_2201_ = v_pkgDir_2229_;
v___y_2202_ = v___x_2231_;
v_val_2203_ = v___x_2238_;
goto v___jp_2195_;
}
}
}
}
}
else
{
lean_object* v_url_2250_; lean_object* v_rev_2251_; lean_object* v_subDir_2252_; lean_object* v___y_2254_; lean_object* v___x_2260_; 
lean_del_object(v___x_2214_);
lean_dec_ref(v_relParentDir_2091_);
v_url_2250_ = lean_ctor_get(v_val_2212_, 0);
lean_inc_ref_n(v_url_2250_, 2);
v_rev_2251_ = lean_ctor_get(v_val_2212_, 1);
lean_inc(v_rev_2251_);
v_subDir_2252_ = lean_ctor_get(v_val_2212_, 2);
lean_inc(v_subDir_2252_);
lean_dec_ref_known(v_val_2212_, 3);
v___x_2260_ = l_Lake_Git_filterUrl_x3f(v_url_2250_);
if (!lean_is_scalar(v___x_2260_))
{
lean_object* v_val_2262_; 
v_val_2262_ = lean_ctor_get(v___x_2260_, 0);
lean_inc(v_val_2262_);
lean_dec_ref_known(v___x_2260_, 1);
v___y_2254_ = v_val_2262_;
goto v___jp_2253_;
}
else
{
lean_object* v___x_2261_; 
v___x_2261_ = ((lean_object*)(l_Lake_instInhabitedMaterializedDep_default___closed__0));
v___y_2254_ = v___x_2261_;
goto v___jp_2253_;
}
v___jp_2253_:
{
uint8_t v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___y_2258_; uint8_t v___y_2259_; 
v___x_2255_ = 0;
lean_inc(v_name_2132_);
v___x_2256_ = l_Lean_Name_toString(v_name_2132_, v___x_2255_);
lean_inc_ref(v___x_2256_);
v___x_2257_ = l_Lake_joinRelative(v_relPkgsDir_2090_, v___x_2256_);
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit___at___00Lake_Dependency_materialize_spec__0(v_a_2092_, v_dep_2086_, v_inherited_2087_, v_lakeEnv_2088_, v_wsDir_2089_, v___x_2256_, v___x_2257_, v_url_2250_, v___y_2254_, v_rev_2251_, v_subDir_2252_);
v___y_2258_ = _res.v0;
v___y_2259_ = _res.v1;
}
lean_dec_ref(v_lakeEnv_2088_);
struct lean_results_1 _res = {v___y_2258_, v___y_2259_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2264_; lean_object* v___x_2265_; uint8_t v___x_2266_; 
lean_dec(v_src_x3f_2135_);
lean_dec_ref(v_relParentDir_2091_);
v___x_2264_ = lean_string_utf8_byte_size(v_scope_2133_);
v___x_2265_ = lean_unsigned_to_nat(0u);
v___x_2266_ = lean_nat_dec_eq(v___x_2264_, v___x_2265_);
if (v___x_2266_ == 0)
{
lean_object* v___x_2267_; lean_object* v___y_2269_; lean_object* v___y_2285_; lean_object* v___y_2286_; lean_object* v___y_2287_; lean_object* v___y_2288_; lean_object* v___y_2289_; lean_object* v___y_2290_; lean_object* v_a_2291_; lean_object* v___y_2328_; lean_object* v___y_2329_; lean_object* v___y_2330_; lean_object* v___y_2331_; lean_object* v___y_2332_; lean_object* v___y_2333_; lean_object* v_fst_2334_; lean_object* v_snd_2335_; lean_object* v_a_2345_; lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v_fst_2421_; lean_object* v_snd_2422_; 
lean_inc(v_name_2132_);
v___x_2267_ = l_Lean_Name_toString(v_name_2132_, v___x_2266_);
v___x_2418_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_scope_2133_);
lean_inc_ref(v_lakeEnv_2088_);
v___x_2419_ = l_Lake_Reservoir_fetchPkg_x3f(v_lakeEnv_2088_, v_scope_2133_, v___x_2267_, v___x_2418_);
if (lean_ptr_tag(v___x_2419_) == 0)
{
lean_object* v_a_2431_; lean_object* v_a_2432_; lean_object* v___x_2433_; 
v_a_2431_ = lean_ctor_get(v___x_2419_, 0);
lean_inc(v_a_2431_);
v_a_2432_ = lean_ctor_get(v___x_2419_, 1);
lean_inc(v_a_2432_);
lean_dec_ref_known(v___x_2419_, 2);
v___x_2433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2433_, 0, v_a_2431_);
v_fst_2421_ = v___x_2433_;
v_snd_2422_ = v_a_2432_;
goto v___jp_2420_;
}
else
{
lean_object* v_a_2434_; lean_object* v_a_2435_; lean_object* v___x_2436_; 
v_a_2434_ = lean_ctor_get(v___x_2419_, 0);
lean_inc(v_a_2434_);
v_a_2435_ = lean_ctor_get(v___x_2419_, 1);
lean_inc(v_a_2435_);
lean_dec_ref_known(v___x_2419_, 2);
v___x_2436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2436_, 0, v_a_2434_);
v_fst_2421_ = v___x_2436_;
v_snd_2422_ = v_a_2435_;
goto v___jp_2420_;
}
v___jp_2268_:
{
lean_object* v_toString_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; uint8_t v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; uint8_t v_tag_2283_; 
v_toString_2270_ = lean_ctor_get(v___y_2269_, 0);
lean_inc_ref(v_toString_2270_);
lean_dec_ref(v___y_2269_);
v___x_2271_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__0));
v___x_2272_ = lean_string_append(v_scope_2133_, v___x_2271_);
v___x_2273_ = lean_string_append(v___x_2272_, v___x_2267_);
lean_dec_ref(v___x_2267_);
v___x_2274_ = ((lean_object*)(l_Lake_Dependency_materialize___closed__1));
v___x_2275_ = lean_string_append(v___x_2273_, v___x_2274_);
v___x_2276_ = lean_string_append(v___x_2275_, v_toString_2270_);
lean_dec_ref(v_toString_2270_);
v___x_2277_ = ((lean_object*)(l_Lake_Dependency_materialize___closed__2));
v___x_2278_ = lean_string_append(v___x_2276_, v___x_2277_);
v___x_2279_ = 3;
v___x_2280_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2280_, 0, v___x_2278_);
lean_ctor_set_uint8(v___x_2280_, sizeof(void*)*1, v___x_2279_);
lean_inc_ref(v_a_2092_);
v___x_2281_ = lean_apply_2(v_a_2092_, v___x_2280_, lean_box(0));
v___x_2282_ = lean_box(0);
v_tag_2283_ = 1;
struct lean_results_1 _res = {v___x_2282_, v_tag_2283_};
return _res;
}
v___jp_2284_:
{
if (lean_ptr_tag(v_a_2291_) == 0)
{
lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; uint8_t v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; uint8_t v_tag_2301_; 
lean_inc_ref(v_scope_2133_);
lean_dec_ref_known(v_a_2291_, 1);
lean_dec_ref(v___y_2290_);
lean_dec_ref(v___y_2289_);
lean_dec_ref(v___y_2288_);
lean_dec_ref(v___y_2287_);
lean_dec(v___y_2286_);
lean_dec(v___y_2285_);
lean_dec_ref(v_wsDir_2089_);
lean_dec_ref(v_lakeEnv_2088_);
lean_dec_ref(v_dep_2086_);
v___x_2292_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__0));
v___x_2293_ = lean_string_append(v_scope_2133_, v___x_2292_);
v___x_2294_ = lean_string_append(v___x_2293_, v___x_2267_);
lean_dec_ref(v___x_2267_);
v___x_2295_ = ((lean_object*)(l_Lake_Dependency_materialize___closed__3));
v___x_2296_ = lean_string_append(v___x_2294_, v___x_2295_);
v___x_2297_ = 3;
v___x_2298_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2298_, 0, v___x_2296_);
lean_ctor_set_uint8(v___x_2298_, sizeof(void*)*1, v___x_2297_);
lean_inc_ref(v_a_2092_);
v___x_2299_ = lean_apply_2(v_a_2092_, v___x_2298_, lean_box(0));
v___x_2300_ = lean_box(0);
v_tag_2301_ = 1;
struct lean_results_1 _res = {v___x_2300_, v_tag_2301_};
return _res;
}
else
{
lean_object* v_a_2302_; lean_object* v___x_2303_; size_t v_sz_2304_; size_t v___x_2305_; lean_object* v___x_2306_; lean_object* v_fst_2307_; 
v_a_2302_ = lean_ctor_get(v_a_2291_, 0);
lean_inc(v_a_2302_);
lean_dec_ref_known(v_a_2291_, 1);
v___x_2303_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Dependency_materialize_spec__1___closed__0));
v_sz_2304_ = lean_array_size(v_a_2302_);
v___x_2305_ = ((size_t)0ULL);
v___x_2306_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Dependency_materialize_spec__1(v___y_2287_, v_a_2302_, v_sz_2304_, v___x_2305_, v___x_2303_);
lean_dec(v_a_2302_);
v_fst_2307_ = lean_ctor_get(v___x_2306_, 0);
lean_inc(v_fst_2307_);
lean_dec_ref(v___x_2306_);
if (!lean_is_scalar(v_fst_2307_))
{
lean_object* v_val_2308_; 
v_val_2308_ = lean_ctor_get(v_fst_2307_, 0);
lean_inc(v_val_2308_);
lean_dec_ref_known(v_fst_2307_, 1);
if (lean_obj_tag(v_val_2308_) == 1)
{
lean_object* v_val_2309_; lean_object* v_version_2310_; lean_object* v_revision_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; uint8_t v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; 
lean_dec_ref(v___y_2287_);
v_val_2309_ = lean_ctor_get(v_val_2308_, 0);
lean_inc(v_val_2309_);
lean_dec_ref_known(v_val_2308_, 1);
v_version_2310_ = lean_ctor_get(v_val_2309_, 0);
lean_inc_ref(v_version_2310_);
v_revision_2311_ = lean_ctor_get(v_val_2309_, 1);
lean_inc_ref(v_revision_2311_);
lean_dec(v_val_2309_);
v___x_2312_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__0));
lean_inc_ref(v_scope_2133_);
v___x_2313_ = lean_string_append(v_scope_2133_, v___x_2312_);
v___x_2314_ = lean_string_append(v___x_2313_, v___x_2267_);
lean_dec_ref(v___x_2267_);
v___x_2315_ = ((lean_object*)(l_Lake_Dependency_materialize___closed__4));
v___x_2316_ = lean_string_append(v___x_2314_, v___x_2315_);
v___x_2317_ = l_Lake_StdVer_toString(v_version_2310_);
lean_dec_ref(v_version_2310_);
v___x_2318_ = lean_string_append(v___x_2316_, v___x_2317_);
lean_dec_ref(v___x_2317_);
v___x_2319_ = ((lean_object*)(l_Lake_Dependency_materialize___closed__5));
v___x_2320_ = lean_string_append(v___x_2318_, v___x_2319_);
v___x_2321_ = lean_string_append(v___x_2320_, v_revision_2311_);
v___x_2322_ = ((lean_object*)(l_Lake_Dependency_materialize___closed__6));
v___x_2323_ = lean_string_append(v___x_2321_, v___x_2322_);
v___x_2324_ = 1;
v___x_2325_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2325_, 0, v___x_2323_);
lean_ctor_set_uint8(v___x_2325_, sizeof(void*)*1, v___x_2324_);
lean_inc_ref(v_a_2092_);
v___x_2326_ = lean_apply_2(v_a_2092_, v___x_2325_, lean_box(0));
v___y_2116_ = v___y_2285_;
v___y_2117_ = v___y_2286_;
v___y_2118_ = v___y_2288_;
v___y_2119_ = v___y_2289_;
v___y_2120_ = v___y_2290_;
v_a_2121_ = v_revision_2311_;
goto v___jp_2115_;
}
else
{
lean_inc_ref(v_scope_2133_);
lean_dec(v_val_2308_);
lean_dec_ref(v___y_2290_);
lean_dec_ref(v___y_2289_);
lean_dec_ref(v___y_2288_);
lean_dec(v___y_2286_);
lean_dec(v___y_2285_);
lean_dec_ref(v_wsDir_2089_);
lean_dec_ref(v_lakeEnv_2088_);
lean_dec_ref(v_dep_2086_);
v___y_2269_ = v___y_2287_;
goto v___jp_2268_;
}
}
else
{
lean_inc_ref(v_scope_2133_);
lean_dec_ref(v___y_2290_);
lean_dec_ref(v___y_2289_);
lean_dec_ref(v___y_2288_);
lean_dec(v___y_2286_);
lean_dec(v___y_2285_);
lean_dec_ref(v_wsDir_2089_);
lean_dec_ref(v_lakeEnv_2088_);
lean_dec_ref(v_dep_2086_);
v___y_2269_ = v___y_2287_;
goto v___jp_2268_;
}
}
}
v___jp_2327_:
{
lean_object* v___x_2336_; uint8_t v___x_2337_; 
v___x_2336_ = lean_array_get_size(v_snd_2335_);
v___x_2337_ = lean_nat_dec_lt(v___x_2265_, v___x_2336_);
if (v___x_2337_ == 0)
{
lean_dec_ref(v_snd_2335_);
v___y_2285_ = v___y_2328_;
v___y_2286_ = v___y_2329_;
v___y_2287_ = v___y_2330_;
v___y_2288_ = v___y_2331_;
v___y_2289_ = v___y_2332_;
v___y_2290_ = v___y_2333_;
v_a_2291_ = v_fst_2334_;
goto v___jp_2284_;
}
else
{
lean_object* v___x_2338_; size_t v___x_2339_; size_t v___x_2340_; lean_object* v___y_2341_; uint8_t v___y_2342_; 
v___x_2338_ = lean_box(0);
v___x_2339_ = ((size_t)0ULL);
v___x_2340_ = lean_usize_of_nat(v___x_2336_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_snd_2335_, v___x_2339_, v___x_2340_, v___x_2338_, v_a_2092_);
v___y_2341_ = _res.v0;
v___y_2342_ = _res.v1;
}
lean_dec_ref(v_snd_2335_);
if (v___y_2342_ == 0)
{
lean_dec(v___y_2341_);
v___y_2285_ = v___y_2328_;
v___y_2286_ = v___y_2329_;
v___y_2287_ = v___y_2330_;
v___y_2288_ = v___y_2331_;
v___y_2289_ = v___y_2332_;
v___y_2290_ = v___y_2333_;
v_a_2291_ = v_fst_2334_;
goto v___jp_2284_;
}
else
{
uint8_t v_tag_2343_; 
lean_dec_ref(v_fst_2334_);
lean_dec_ref(v___y_2333_);
lean_dec_ref(v___y_2332_);
lean_dec_ref(v___y_2331_);
lean_dec_ref(v___y_2330_);
lean_dec(v___y_2329_);
lean_dec(v___y_2328_);
lean_dec_ref(v___x_2267_);
lean_dec_ref(v_wsDir_2089_);
lean_dec_ref(v_lakeEnv_2088_);
lean_dec_ref(v_dep_2086_);
v_tag_2343_ = 1;
struct lean_results_1 _res = {v___y_2341_, v_tag_2343_};
return _res;
}
}
}
v___jp_2344_:
{
if (lean_ptr_tag(v_a_2345_) == 0)
{
lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; uint8_t v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; uint8_t v_tag_2355_; 
lean_inc_ref(v_scope_2133_);
lean_dec_ref_known(v_a_2345_, 1);
lean_dec_ref(v_relPkgsDir_2090_);
lean_dec_ref(v_wsDir_2089_);
lean_dec_ref(v_lakeEnv_2088_);
lean_dec_ref(v_dep_2086_);
v___x_2346_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed___closed__0));
v___x_2347_ = lean_string_append(v_scope_2133_, v___x_2346_);
v___x_2348_ = lean_string_append(v___x_2347_, v___x_2267_);
lean_dec_ref(v___x_2267_);
v___x_2349_ = ((lean_object*)(l_Lake_Dependency_materialize___closed__7));
v___x_2350_ = lean_string_append(v___x_2348_, v___x_2349_);
v___x_2351_ = 3;
v___x_2352_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2352_, 0, v___x_2350_);
lean_ctor_set_uint8(v___x_2352_, sizeof(void*)*1, v___x_2351_);
lean_inc_ref(v_a_2092_);
v___x_2353_ = lean_apply_2(v_a_2092_, v___x_2352_, lean_box(0));
v___x_2354_ = lean_box(0);
v_tag_2355_ = 1;
struct lean_results_1 _res = {v___x_2354_, v_tag_2355_};
return _res;
}
else
{
lean_object* v_a_2356_; lean_object* v___x_2358_; uint8_t v_isShared_2359_; uint8_t v_isSharedCheck_2417_; 
v_a_2356_ = lean_ctor_get(v_a_2345_, 0);
v_isSharedCheck_2417_ = !lean_is_exclusive(v_a_2345_);
if (v_isSharedCheck_2417_ == 0)
{
v___x_2358_ = v_a_2345_;
v_isShared_2359_ = v_isSharedCheck_2417_;
goto v_resetjp_2357_;
}
else
{
lean_inc(v_a_2356_);
lean_dec(v_a_2345_);
v___x_2358_ = lean_box(0);
v_isShared_2359_ = v_isSharedCheck_2417_;
goto v_resetjp_2357_;
}
v_resetjp_2357_:
{
if (!lean_is_scalar(v_a_2356_))
{
lean_object* v_val_2366_; lean_object* v___x_2367_; 
v_val_2366_ = lean_ctor_get(v_a_2356_, 0);
lean_inc(v_val_2366_);
lean_dec_ref_known(v_a_2356_, 1);
v___x_2367_ = l_Lake_RegistryPkg_gitSrc_x3f(v_val_2366_);
if (lean_obj_tag(v___x_2367_) == 1)
{
lean_object* v_val_2368_; 
v_val_2368_ = lean_ctor_get(v___x_2367_, 0);
lean_inc(v_val_2368_);
lean_dec_ref_known(v___x_2367_, 1);
if (lean_obj_tag(v_val_2368_) == 0)
{
lean_object* v_url_2369_; lean_object* v_githubUrl_x3f_2370_; lean_object* v_defaultBranch_x3f_2371_; lean_object* v_subDir_x3f_2372_; lean_object* v_name_2373_; lean_object* v_fullName_2374_; lean_object* v___x_2375_; 
v_url_2369_ = lean_ctor_get(v_val_2368_, 1);
lean_inc_ref(v_url_2369_);
v_githubUrl_x3f_2370_ = lean_ctor_get(v_val_2368_, 2);
lean_inc(v_githubUrl_x3f_2370_);
v_defaultBranch_x3f_2371_ = lean_ctor_get(v_val_2368_, 3);
lean_inc(v_defaultBranch_x3f_2371_);
v_subDir_x3f_2372_ = lean_ctor_get(v_val_2368_, 4);
lean_inc(v_subDir_x3f_2372_);
lean_dec_ref_known(v_val_2368_, 5);
v_name_2373_ = lean_ctor_get(v_val_2366_, 0);
lean_inc_ref(v_name_2373_);
v_fullName_2374_ = lean_ctor_get(v_val_2366_, 1);
lean_inc_ref(v_fullName_2374_);
lean_dec(v_val_2366_);
v___x_2375_ = l_Lake_joinRelative(v_relPkgsDir_2090_, v_name_2373_);
switch(lean_obj_tag(v_version_2134_))
{
case 0:
{
lean_object* v___x_2376_; 
lean_del_object(v___x_2358_);
lean_dec_ref(v___x_2267_);
v___x_2376_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
if (!lean_is_scalar(v_defaultBranch_x3f_2371_))
{
lean_object* v_val_2387_; uint8_t v___x_2388_; 
v_val_2387_ = lean_ctor_get(v_defaultBranch_x3f_2371_, 0);
lean_inc(v_val_2387_);
lean_dec_ref_known(v_defaultBranch_x3f_2371_, 1);
v___x_2388_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_2388_ == 0)
{
v___y_2116_ = v_githubUrl_x3f_2370_;
v___y_2117_ = v_subDir_x3f_2372_;
v___y_2118_ = v___x_2375_;
v___y_2119_ = v_fullName_2374_;
v___y_2120_ = v_url_2369_;
v_a_2121_ = v_val_2387_;
goto v___jp_2115_;
}
else
{
lean_object* v___x_2389_; size_t v___x_2390_; size_t v___x_2391_; lean_object* v___y_2392_; uint8_t v___y_2393_; 
v___x_2389_ = lean_box(0);
v___x_2390_ = ((size_t)0ULL);
v___x_2391_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_2376_, v___x_2390_, v___x_2391_, v___x_2389_, v_a_2092_);
v___y_2392_ = _res.v0;
v___y_2393_ = _res.v1;
}
if (v___y_2393_ == 0)
{
lean_dec(v___y_2392_);
v___y_2116_ = v_githubUrl_x3f_2370_;
v___y_2117_ = v_subDir_x3f_2372_;
v___y_2118_ = v___x_2375_;
v___y_2119_ = v_fullName_2374_;
v___y_2120_ = v_url_2369_;
v_a_2121_ = v_val_2387_;
goto v___jp_2115_;
}
else
{
uint8_t v_tag_2394_; 
lean_dec(v_val_2387_);
lean_dec_ref(v___x_2375_);
lean_dec_ref(v_fullName_2374_);
lean_dec(v_subDir_x3f_2372_);
lean_dec(v_githubUrl_x3f_2370_);
lean_dec_ref(v_url_2369_);
lean_dec_ref(v_wsDir_2089_);
lean_dec_ref(v_lakeEnv_2088_);
lean_dec_ref(v_dep_2086_);
v_tag_2394_ = 1;
struct lean_results_1 _res = {v___y_2392_, v_tag_2394_};
return _res;
}
}
}
else
{
uint8_t v___x_2377_; 
lean_dec_ref(v___x_2375_);
lean_dec_ref(v_fullName_2374_);
lean_dec(v_subDir_x3f_2372_);
lean_dec(v_githubUrl_x3f_2370_);
lean_dec_ref(v_url_2369_);
lean_dec_ref(v_wsDir_2089_);
lean_dec_ref(v_lakeEnv_2088_);
lean_dec_ref(v_dep_2086_);
v___x_2377_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_2377_ == 0)
{
lean_object* v___x_2378_; uint8_t v_tag_2379_; 
v___x_2378_ = lean_box(0);
v_tag_2379_ = 1;
struct lean_results_1 _res = {v___x_2378_, v_tag_2379_};
return _res;
}
else
{
lean_object* v___x_2380_; size_t v___x_2381_; size_t v___x_2382_; lean_object* v___y_2383_; uint8_t v___y_2384_; 
v___x_2380_ = lean_box(0);
v___x_2381_ = ((size_t)0ULL);
v___x_2382_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_2376_, v___x_2381_, v___x_2382_, v___x_2380_, v_a_2092_);
v___y_2383_ = _res.v0;
v___y_2384_ = _res.v1;
}
if (v___y_2384_ == 0)
{
uint8_t v_tag_2385_; 
lean_dec(v___y_2383_);
v_tag_2385_ = 1;
struct lean_results_1 _res = {v___x_2380_, v_tag_2385_};
return _res;
}
else
{
uint8_t v_tag_2386_; 
v_tag_2386_ = 1;
struct lean_results_1 _res = {v___y_2383_, v_tag_2386_};
return _res;
}
}
}
}
case 1:
{
lean_object* v_rev_2395_; lean_object* v___x_2396_; uint8_t v___x_2397_; 
lean_dec(v_defaultBranch_x3f_2371_);
lean_del_object(v___x_2358_);
lean_dec_ref(v___x_2267_);
v_rev_2395_ = lean_ctor_get(v_version_2134_, 0);
v___x_2396_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
v___x_2397_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_2397_ == 0)
{
lean_inc_ref(v_rev_2395_);
v___y_2116_ = v_githubUrl_x3f_2370_;
v___y_2117_ = v_subDir_x3f_2372_;
v___y_2118_ = v___x_2375_;
v___y_2119_ = v_fullName_2374_;
v___y_2120_ = v_url_2369_;
v_a_2121_ = v_rev_2395_;
goto v___jp_2115_;
}
else
{
lean_object* v___x_2398_; size_t v___x_2399_; size_t v___x_2400_; lean_object* v___y_2401_; uint8_t v___y_2402_; 
v___x_2398_ = lean_box(0);
v___x_2399_ = ((size_t)0ULL);
v___x_2400_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___x_2396_, v___x_2399_, v___x_2400_, v___x_2398_, v_a_2092_);
v___y_2401_ = _res.v0;
v___y_2402_ = _res.v1;
}
if (v___y_2402_ == 0)
{
lean_dec(v___y_2401_);
lean_inc_ref(v_rev_2395_);
v___y_2116_ = v_githubUrl_x3f_2370_;
v___y_2117_ = v_subDir_x3f_2372_;
v___y_2118_ = v___x_2375_;
v___y_2119_ = v_fullName_2374_;
v___y_2120_ = v_url_2369_;
v_a_2121_ = v_rev_2395_;
goto v___jp_2115_;
}
else
{
uint8_t v_tag_2403_; 
lean_dec_ref(v___x_2375_);
lean_dec_ref(v_fullName_2374_);
lean_dec(v_subDir_x3f_2372_);
lean_dec(v_githubUrl_x3f_2370_);
lean_dec_ref(v_url_2369_);
lean_dec_ref(v_wsDir_2089_);
lean_dec_ref(v_lakeEnv_2088_);
lean_dec_ref(v_dep_2086_);
v_tag_2403_ = 1;
struct lean_results_1 _res = {v___y_2401_, v_tag_2403_};
return _res;
}
}
}
case 2:
{
lean_object* v_ver_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; 
lean_dec(v_defaultBranch_x3f_2371_);
v_ver_2404_ = lean_ctor_get(v_version_2134_, 0);
v___x_2405_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_scope_2133_);
lean_inc_ref(v_lakeEnv_2088_);
v___x_2406_ = l_Lake_Reservoir_fetchPkgVersions(v_lakeEnv_2088_, v_scope_2133_, v___x_2267_, v___x_2405_);
if (lean_ptr_tag(v___x_2406_) == 0)
{
lean_object* v_a_2407_; lean_object* v_a_2408_; lean_object* v___x_2410_; 
v_a_2407_ = lean_ctor_get(v___x_2406_, 0);
lean_inc(v_a_2407_);
v_a_2408_ = lean_ctor_get(v___x_2406_, 1);
lean_inc(v_a_2408_);
lean_dec_ref_known(v___x_2406_, 2);
if (v_isShared_2359_ == 0)
{
lean_ctor_set(v___x_2358_, 0, v_a_2407_);
v___x_2410_ = v___x_2358_;
goto v_reusejp_2409_;
}
else
{
lean_object* v_reuseFailAlloc_2411_; 
v_reuseFailAlloc_2411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2411_, 0, v_a_2407_);
v___x_2410_ = v_reuseFailAlloc_2411_;
goto v_reusejp_2409_;
}
v_reusejp_2409_:
{
lean_inc_ref(v_ver_2404_);
v___y_2328_ = v_githubUrl_x3f_2370_;
v___y_2329_ = v_subDir_x3f_2372_;
v___y_2330_ = v_ver_2404_;
v___y_2331_ = v___x_2375_;
v___y_2332_ = v_fullName_2374_;
v___y_2333_ = v_url_2369_;
v_fst_2334_ = v___x_2410_;
v_snd_2335_ = v_a_2408_;
goto v___jp_2327_;
}
}
else
{
lean_object* v_a_2412_; lean_object* v_a_2413_; lean_object* v___x_2415_; 
v_a_2412_ = lean_ctor_get(v___x_2406_, 0);
lean_inc(v_a_2412_);
v_a_2413_ = lean_ctor_get(v___x_2406_, 1);
lean_inc(v_a_2413_);
lean_dec_ref_known(v___x_2406_, 2);
if (v_isShared_2359_ == 0)
{
lean_ctor_set_tag(v___x_2358_, 0);
lean_ctor_set(v___x_2358_, 0, v_a_2412_);
v___x_2415_ = v___x_2358_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2416_; 
v_reuseFailAlloc_2416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2416_, 0, v_a_2412_);
v___x_2415_ = v_reuseFailAlloc_2416_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
lean_inc_ref(v_ver_2404_);
v___y_2328_ = v_githubUrl_x3f_2370_;
v___y_2329_ = v_subDir_x3f_2372_;
v___y_2330_ = v_ver_2404_;
v___y_2331_ = v___x_2375_;
v___y_2332_ = v_fullName_2374_;
v___y_2333_ = v_url_2369_;
v_fst_2334_ = v___x_2415_;
v_snd_2335_ = v_a_2413_;
goto v___jp_2327_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_val_2368_);
lean_del_object(v___x_2358_);
lean_dec_ref(v___x_2267_);
lean_dec_ref(v_relPkgsDir_2090_);
lean_dec_ref(v_wsDir_2089_);
lean_dec_ref(v_lakeEnv_2088_);
lean_dec_ref(v_dep_2086_);
v___y_2095_ = v_val_2366_;
v___y_2096_ = v_a_2092_;
goto v___jp_2094_;
}
}
else
{
lean_dec(v___x_2367_);
lean_del_object(v___x_2358_);
lean_dec_ref(v___x_2267_);
lean_dec_ref(v_relPkgsDir_2090_);
lean_dec_ref(v_wsDir_2089_);
lean_dec_ref(v_lakeEnv_2088_);
lean_dec_ref(v_dep_2086_);
v___y_2095_ = v_val_2366_;
v___y_2096_ = v_a_2092_;
goto v___jp_2094_;
}
}
else
{
lean_object* v___x_2360_; uint8_t v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; uint8_t v_tag_2365_; 
lean_del_object(v___x_2358_);
lean_dec_ref(v___x_2267_);
lean_dec_ref(v_relPkgsDir_2090_);
lean_dec_ref(v_wsDir_2089_);
lean_dec_ref(v_lakeEnv_2088_);
v___x_2360_ = l___private_Lake_Load_Materialize_0__Lake_pkgNotIndexed(v_dep_2086_);
v___x_2361_ = 3;
v___x_2362_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2362_, 0, v___x_2360_);
lean_ctor_set_uint8(v___x_2362_, sizeof(void*)*1, v___x_2361_);
lean_inc_ref(v_a_2092_);
v___x_2363_ = lean_apply_2(v_a_2092_, v___x_2362_, lean_box(0));
v___x_2364_ = lean_box(0);
v_tag_2365_ = 1;
struct lean_results_1 _res = {v___x_2364_, v_tag_2365_};
return _res;
}
}
}
}
v___jp_2420_:
{
lean_object* v___x_2423_; uint8_t v___x_2424_; 
v___x_2423_ = lean_array_get_size(v_snd_2422_);
v___x_2424_ = lean_nat_dec_lt(v___x_2265_, v___x_2423_);
if (v___x_2424_ == 0)
{
lean_dec_ref(v_snd_2422_);
v_a_2345_ = v_fst_2421_;
goto v___jp_2344_;
}
else
{
lean_object* v___x_2425_; size_t v___x_2426_; size_t v___x_2427_; lean_object* v___y_2428_; uint8_t v___y_2429_; 
v___x_2425_ = lean_box(0);
v___x_2426_ = ((size_t)0ULL);
v___x_2427_ = lean_usize_of_nat(v___x_2423_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v_snd_2422_, v___x_2426_, v___x_2427_, v___x_2425_, v_a_2092_);
v___y_2428_ = _res.v0;
v___y_2429_ = _res.v1;
}
lean_dec_ref(v_snd_2422_);
if (v___y_2429_ == 0)
{
lean_dec(v___y_2428_);
v_a_2345_ = v_fst_2421_;
goto v___jp_2344_;
}
else
{
uint8_t v_tag_2430_; 
lean_dec_ref(v_fst_2421_);
lean_dec_ref(v___x_2267_);
lean_dec_ref(v_relPkgsDir_2090_);
lean_dec_ref(v_wsDir_2089_);
lean_dec_ref(v_lakeEnv_2088_);
lean_dec_ref(v_dep_2086_);
v_tag_2430_ = 1;
struct lean_results_1 _res = {v___y_2428_, v_tag_2430_};
return _res;
}
}
}
}
else
{
uint8_t v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; uint8_t v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; uint8_t v_tag_2445_; 
lean_inc(v_name_2132_);
lean_dec_ref(v_relPkgsDir_2090_);
lean_dec_ref(v_wsDir_2089_);
lean_dec_ref(v_lakeEnv_2088_);
lean_dec_ref(v_dep_2086_);
v___x_2437_ = 0;
v___x_2438_ = l_Lean_Name_toString(v_name_2132_, v___x_2437_);
v___x_2439_ = ((lean_object*)(l_Lake_Dependency_materialize___closed__8));
v___x_2440_ = lean_string_append(v___x_2438_, v___x_2439_);
v___x_2441_ = 3;
v___x_2442_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2442_, 0, v___x_2440_);
lean_ctor_set_uint8(v___x_2442_, sizeof(void*)*1, v___x_2441_);
lean_inc_ref(v_a_2092_);
v___x_2443_ = lean_apply_2(v_a_2092_, v___x_2442_, lean_box(0));
v___x_2444_ = lean_box(0);
v_tag_2445_ = 1;
struct lean_results_1 _res = {v___x_2444_, v_tag_2445_};
return _res;
}
}
v___jp_2094_:
{
lean_object* v_fullName_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; uint8_t v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; uint8_t v_tag_2104_; 
v_fullName_2097_ = lean_ctor_get(v___y_2095_, 1);
lean_inc_ref(v_fullName_2097_);
lean_dec_ref(v___y_2095_);
v___x_2098_ = ((lean_object*)(l_Lake_Dependency_materialize___closed__0));
v___x_2099_ = lean_string_append(v_fullName_2097_, v___x_2098_);
v___x_2100_ = 3;
v___x_2101_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2101_, 0, v___x_2099_);
lean_ctor_set_uint8(v___x_2101_, sizeof(void*)*1, v___x_2100_);
lean_inc_ref(v___y_2096_);
v___x_2102_ = lean_apply_2(v___y_2096_, v___x_2101_, lean_box(0));
v___x_2103_ = lean_box(0);
v_tag_2104_ = 1;
struct lean_results_1 _res = {v___x_2103_, v_tag_2104_};
return _res;
}
v___jp_2105_:
{
lean_object* v___x_2112_; lean_object* v___y_2113_; uint8_t v___y_2114_; 
v___x_2112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2112_, 0, v___y_2110_);
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit___at___00Lake_Dependency_materialize_spec__0(v_a_2092_, v_dep_2086_, v_inherited_2087_, v_lakeEnv_2088_, v_wsDir_2089_, v___y_2108_, v___y_2107_, v___y_2109_, v___y_2111_, v___x_2112_, v___y_2106_);
v___y_2113_ = _res.v0;
v___y_2114_ = _res.v1;
}
lean_dec_ref(v_lakeEnv_2088_);
struct lean_results_1 _res = {v___y_2113_, v___y_2114_};
return _res;
}
v___jp_2115_:
{
if (!lean_is_scalar(v___y_2116_))
{
lean_object* v_val_2123_; 
v_val_2123_ = lean_ctor_get(v___y_2116_, 0);
lean_inc(v_val_2123_);
lean_dec_ref_known(v___y_2116_, 1);
v___y_2106_ = v___y_2117_;
v___y_2107_ = v___y_2118_;
v___y_2108_ = v___y_2119_;
v___y_2109_ = v___y_2120_;
v___y_2110_ = v_a_2121_;
v___y_2111_ = v_val_2123_;
goto v___jp_2105_;
}
else
{
lean_object* v___x_2122_; 
v___x_2122_ = ((lean_object*)(l_Lake_instInhabitedMaterializedDep_default___closed__0));
v___y_2106_ = v___y_2117_;
v___y_2107_ = v___y_2118_;
v___y_2108_ = v___y_2119_;
v___y_2109_ = v___y_2120_;
v___y_2110_ = v_a_2121_;
v___y_2111_ = v___x_2122_;
goto v___jp_2105_;
}
}
v___jp_2124_:
{
lean_object* v___x_2126_; uint8_t v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; uint8_t v_tag_2131_; 
v___x_2126_ = lean_io_error_to_string(v_a_2125_);
v___x_2127_ = 3;
v___x_2128_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2128_, 0, v___x_2126_);
lean_ctor_set_uint8(v___x_2128_, sizeof(void*)*1, v___x_2127_);
lean_inc_ref(v_a_2092_);
v___x_2129_ = lean_apply_2(v_a_2092_, v___x_2128_, lean_box(0));
v___x_2130_ = lean_box(0);
v_tag_2131_ = 1;
struct lean_results_1 _res = {v___x_2130_, v_tag_2131_};
return _res;
}
v___jp_2136_:
{
lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; uint8_t v_tag_2146_; 
v___x_2142_ = l_Lake_defaultConfigFile;
v___x_2143_ = lean_box(0);
v___x_2144_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_2144_, 0, v_name_2132_);
lean_ctor_set(v___x_2144_, 1, v_scope_2133_);
lean_ctor_set(v___x_2144_, 2, v___x_2142_);
lean_ctor_set(v___x_2144_, 3, v___x_2143_);
lean_ctor_set(v___x_2144_, 4, v___y_2138_);
lean_ctor_set_uint8(v___x_2144_, sizeof(void*)*5, v_inherited_2087_);
lean_inc_ref(v___y_2137_);
v___x_2145_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2145_, 0, v___y_2139_);
lean_ctor_set(v___x_2145_, 1, v___y_2140_);
lean_ctor_set(v___x_2145_, 2, v___y_2137_);
lean_ctor_set(v___x_2145_, 3, v_a_2141_);
lean_ctor_set(v___x_2145_, 4, v___x_2144_);
v_tag_2146_ = 0;
struct lean_results_1 _res = {v___x_2145_, v_tag_2146_};
return _res;
}
v___jp_2147_:
{
lean_object* v___x_2155_; uint8_t v___x_2156_; 
v___x_2155_ = lean_array_get_size(v___y_2148_);
v___x_2156_ = lean_nat_dec_lt(v___y_2151_, v___x_2155_);
if (v___x_2156_ == 0)
{
v___y_2137_ = v___y_2149_;
v___y_2138_ = v___y_2150_;
v___y_2139_ = v___y_2152_;
v___y_2140_ = v___y_2153_;
v_a_2141_ = v_val_2154_;
goto v___jp_2136_;
}
else
{
lean_object* v___x_2157_; size_t v___x_2158_; size_t v___x_2159_; lean_object* v___y_2160_; uint8_t v___y_2161_; 
v___x_2157_ = lean_box(0);
v___x_2158_ = ((size_t)0ULL);
v___x_2159_ = lean_usize_of_nat(v___x_2155_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_2148_, v___x_2158_, v___x_2159_, v___x_2157_, v_a_2092_);
v___y_2160_ = _res.v0;
v___y_2161_ = _res.v1;
}
if (v___y_2161_ == 0)
{
lean_dec(v___y_2160_);
v___y_2137_ = v___y_2149_;
v___y_2138_ = v___y_2150_;
v___y_2139_ = v___y_2152_;
v___y_2140_ = v___y_2153_;
v_a_2141_ = v_val_2154_;
goto v___jp_2136_;
}
else
{
uint8_t v_tag_2162_; 
lean_dec_ref(v_val_2154_);
lean_dec_ref(v___y_2153_);
lean_dec_ref(v___y_2152_);
lean_dec_ref(v___y_2150_);
lean_dec_ref(v_scope_2133_);
lean_dec(v_name_2132_);
v_tag_2162_ = 1;
struct lean_results_1 _res = {v___y_2160_, v_tag_2162_};
return _res;
}
}
}
v___jp_2163_:
{
if (lean_obj_tag(v_a_2169_) == 1)
{
lean_object* v_val_2170_; lean_object* v___x_2172_; uint8_t v_isShared_2173_; uint8_t v_isSharedCheck_2186_; 
lean_dec_ref(v___y_2167_);
lean_dec_ref(v___y_2164_);
v_val_2170_ = lean_ctor_get(v_a_2169_, 0);
v_isSharedCheck_2186_ = !lean_is_exclusive(v_a_2169_);
if (v_isSharedCheck_2186_ == 0)
{
v___x_2172_ = v_a_2169_;
v_isShared_2173_ = v_isSharedCheck_2186_;
goto v_resetjp_2171_;
}
else
{
lean_inc(v_val_2170_);
lean_dec(v_a_2169_);
v___x_2172_ = lean_box(0);
v_isShared_2173_ = v_isSharedCheck_2186_;
goto v_resetjp_2171_;
}
v_resetjp_2171_:
{
lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___y_2178_; uint8_t v___y_2179_; 
v___x_2174_ = l_Lake_defaultManifestFile;
lean_inc(v_val_2170_);
v___x_2175_ = l_Lake_joinRelative(v_val_2170_, v___x_2174_);
v___x_2176_ = lean_unsigned_to_nat(0u);
v___x_2177_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
{
struct lean_results_1 _res = l_Lake_Manifest_load(v___x_2175_);
v___y_2178_ = _res.v0;
v___y_2179_ = _res.v1;
}
if (v___y_2179_ == 0)
{
lean_object* v___x_2181_; 
if (v_isShared_2173_ == 0)
{
lean_ctor_set(v___x_2172_, 0, v___y_2178_);
v___x_2181_ = v___x_2172_;
goto v_reusejp_2180_;
}
else
{
lean_object* v_reuseFailAlloc_2182_; 
v_reuseFailAlloc_2182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2182_, 0, v___y_2178_);
v___x_2181_ = v_reuseFailAlloc_2182_;
goto v_reusejp_2180_;
}
v_reusejp_2180_:
{
v___y_2148_ = v___x_2177_;
v___y_2149_ = v___y_2165_;
v___y_2150_ = v___y_2166_;
v___y_2151_ = v___x_2176_;
v___y_2152_ = v_val_2170_;
v___y_2153_ = v___y_2168_;
v_val_2154_ = v___x_2181_;
goto v___jp_2147_;
}
}
else
{
lean_object* v___x_2184_; 
if (v_isShared_2173_ == 0)
{
lean_ctor_set_tag(v___x_2172_, 0);
lean_ctor_set(v___x_2172_, 0, v___y_2178_);
v___x_2184_ = v___x_2172_;
goto v_reusejp_2183_;
}
else
{
lean_object* v_reuseFailAlloc_2185_; 
v_reuseFailAlloc_2185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2185_, 0, v___y_2178_);
v___x_2184_ = v_reuseFailAlloc_2185_;
goto v_reusejp_2183_;
}
v_reusejp_2183_:
{
v___y_2148_ = v___x_2177_;
v___y_2149_ = v___y_2165_;
v___y_2150_ = v___y_2166_;
v___y_2151_ = v___x_2176_;
v___y_2152_ = v_val_2170_;
v___y_2153_ = v___y_2168_;
v_val_2154_ = v___x_2184_;
goto v___jp_2147_;
}
}
}
}
else
{
lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; uint8_t v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; uint8_t v_tag_2194_; 
lean_dec(v_a_2169_);
lean_dec_ref(v___y_2168_);
lean_dec_ref(v___y_2166_);
lean_dec_ref(v_scope_2133_);
lean_dec(v_name_2132_);
v___x_2187_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep___closed__0));
v___x_2188_ = lean_string_append(v___y_2164_, v___x_2187_);
v___x_2189_ = lean_string_append(v___x_2188_, v___y_2167_);
lean_dec_ref(v___y_2167_);
v___x_2190_ = 3;
v___x_2191_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2191_, 0, v___x_2189_);
lean_ctor_set_uint8(v___x_2191_, sizeof(void*)*1, v___x_2190_);
lean_inc_ref(v_a_2092_);
v___x_2192_ = lean_apply_2(v_a_2092_, v___x_2191_, lean_box(0));
v___x_2193_ = lean_box(0);
v_tag_2194_ = 1;
struct lean_results_1 _res = {v___x_2193_, v_tag_2194_};
return _res;
}
}
v___jp_2195_:
{
lean_object* v___x_2204_; uint8_t v___x_2205_; 
v___x_2204_ = lean_array_get_size(v___y_2202_);
v___x_2205_ = lean_nat_dec_lt(v___y_2197_, v___x_2204_);
if (v___x_2205_ == 0)
{
v___y_2164_ = v___y_2196_;
v___y_2165_ = v___y_2198_;
v___y_2166_ = v___y_2199_;
v___y_2167_ = v___y_2201_;
v___y_2168_ = v___y_2200_;
v_a_2169_ = v_val_2203_;
goto v___jp_2163_;
}
else
{
lean_object* v___x_2206_; size_t v___x_2207_; size_t v___x_2208_; lean_object* v___y_2209_; uint8_t v___y_2210_; 
v___x_2206_ = lean_box(0);
v___x_2207_ = ((size_t)0ULL);
v___x_2208_ = lean_usize_of_nat(v___x_2204_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_2202_, v___x_2207_, v___x_2208_, v___x_2206_, v_a_2092_);
v___y_2209_ = _res.v0;
v___y_2210_ = _res.v1;
}
if (v___y_2210_ == 0)
{
lean_dec(v___y_2209_);
v___y_2164_ = v___y_2196_;
v___y_2165_ = v___y_2198_;
v___y_2166_ = v___y_2199_;
v___y_2167_ = v___y_2201_;
v___y_2168_ = v___y_2200_;
v_a_2169_ = v_val_2203_;
goto v___jp_2163_;
}
else
{
uint8_t v_tag_2211_; 
lean_dec(v_val_2203_);
lean_dec_ref(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec_ref(v___y_2199_);
lean_dec_ref(v___y_2196_);
lean_dec_ref(v_scope_2133_);
lean_dec(v_name_2132_);
v_tag_2211_ = 1;
struct lean_results_1 _res = {v___y_2209_, v_tag_2211_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Dependency_materialize___boxed(lean_object* v_dep_2446_, lean_object* v_inherited_2447_, lean_object* v_lakeEnv_2448_, lean_object* v_wsDir_2449_, lean_object* v_relPkgsDir_2450_, lean_object* v_relParentDir_2451_, lean_object* v_a_2452_, lean_object* v_a_2453_){
_start:
{
uint8_t v_inherited_boxed_2454_; lean_object* v_res_2455_; 
v_inherited_boxed_2454_ = lean_unbox(v_inherited_2447_);
{
struct lean_results_1 _res = l_Lake_Dependency_materialize(v_dep_2446_, v_inherited_boxed_2454_, v_lakeEnv_2448_, v_wsDir_2449_, v_relPkgsDir_2450_, v_relParentDir_2451_, v_a_2452_);
v_res_2455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2455_, 0, _res.v0);
}
lean_dec_ref(v_a_2452_);
return v_res_2455_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Materialize_0__Lake_PackageEntry_materialize_mkDep(lean_object* v_manifestEntry_2461_, lean_object* v_wsDir_2462_, lean_object* v_relPkgDir_2463_, lean_object* v_remoteUrl_2464_, lean_object* v_a_2465_){
_start:
{
lean_object* v___y_2468_; lean_object* v_a_2469_; lean_object* v___f_2472_; lean_object* v___y_2474_; lean_object* v___y_2475_; lean_object* v___y_2476_; lean_object* v___y_2477_; lean_object* v_val_2478_; lean_object* v_pkgDir_2488_; lean_object* v_a_2490_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v_val_2527_; lean_object* v___x_2536_; lean_object* v___x_2537_; uint8_t v___x_2538_; 
v___f_2472_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__1));
lean_inc_ref(v_relPkgDir_2463_);
v_pkgDir_2488_ = l_Lake_joinRelative(v_wsDir_2462_, v_relPkgDir_2463_);
v___x_2523_ = lean_obj_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3);
v___x_2524_ = lean_unsigned_to_nat(0u);
v___x_2525_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_pkgDir_2488_);
v___x_2536_ = l_Lake_resolvePath(v_pkgDir_2488_);
v___x_2537_ = lean_string_utf8_byte_size(v___x_2536_);
v___x_2538_ = lean_nat_dec_eq(v___x_2537_, v___x_2524_);
if (v___x_2538_ == 0)
{
lean_object* v___x_2539_; 
v___x_2539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2539_, 0, v___x_2536_);
v_val_2527_ = v___x_2539_;
goto v___jp_2526_;
}
else
{
lean_object* v___x_2540_; 
lean_dec_ref(v___x_2536_);
v___x_2540_ = lean_box(0);
v_val_2527_ = v___x_2540_;
goto v___jp_2526_;
}
v___jp_2467_:
{
lean_object* v___x_2470_; uint8_t v_tag_2471_; 
v___x_2470_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2470_, 0, v___y_2468_);
lean_ctor_set(v___x_2470_, 1, v_relPkgDir_2463_);
lean_ctor_set(v___x_2470_, 2, v_remoteUrl_2464_);
lean_ctor_set(v___x_2470_, 3, v_a_2469_);
lean_ctor_set(v___x_2470_, 4, v_manifestEntry_2461_);
v_tag_2471_ = 0;
struct lean_results_1 _res = {v___x_2470_, v_tag_2471_};
return _res;
}
v___jp_2473_:
{
lean_object* v___x_2479_; uint8_t v___x_2480_; 
v___x_2479_ = lean_array_get_size(v___y_2477_);
v___x_2480_ = lean_nat_dec_lt(v___y_2476_, v___x_2479_);
if (v___x_2480_ == 0)
{
v___y_2468_ = v___y_2474_;
v_a_2469_ = v_val_2478_;
goto v___jp_2467_;
}
else
{
lean_object* v___x_2481_; size_t v___x_2482_; size_t v___x_2483_; lean_object* v___x_1708__overap_2484_; lean_object* v___x_2485_; 
v___x_2481_ = lean_box(0);
v___x_2482_ = ((size_t)0ULL);
v___x_2483_ = lean_usize_of_nat(v___x_2479_);
lean_inc_ref(v___y_2477_);
lean_inc_ref(v___y_2475_);
v___x_1708__overap_2484_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___y_2475_, v___f_2472_, v___y_2477_, v___x_2482_, v___x_2483_, v___x_2481_);
lean_inc_ref(v_a_2465_);
v___x_2485_ = lean_apply_2(v___x_1708__overap_2484_, v_a_2465_, lean_box(0));
if (lean_ptr_tag(v___x_2485_) == 0)
{
lean_dec_ref_known(v___x_2485_, 1);
v___y_2468_ = v___y_2474_;
v_a_2469_ = v_val_2478_;
goto v___jp_2467_;
}
else
{
lean_object* v_a_2486_; uint8_t v_tag_2487_; 
lean_dec_ref(v_val_2478_);
lean_dec_ref(v___y_2474_);
lean_dec_ref(v_remoteUrl_2464_);
lean_dec_ref(v_relPkgDir_2463_);
lean_dec_ref(v_manifestEntry_2461_);
v_a_2486_ = lean_ctor_get(v___x_2485_, 0);
lean_inc(v_a_2486_);
lean_dec_ref_known(v___x_2485_, 1);
v_tag_2487_ = 1;
struct lean_results_1 _res = {v_a_2486_, v_tag_2487_};
return _res;
}
}
}
v___jp_2489_:
{
if (lean_obj_tag(v_a_2490_) == 1)
{
lean_object* v_manifestFile_x3f_2491_; 
lean_dec_ref(v_pkgDir_2488_);
v_manifestFile_x3f_2491_ = lean_ctor_get(v_manifestEntry_2461_, 3);
lean_inc(v_manifestFile_x3f_2491_);
if (lean_obj_tag(v_manifestFile_x3f_2491_) == 1)
{
lean_object* v_val_2492_; lean_object* v_val_2493_; lean_object* v___x_2495_; uint8_t v_isShared_2496_; uint8_t v_isSharedCheck_2509_; 
v_val_2492_ = lean_ctor_get(v_a_2490_, 0);
lean_inc(v_val_2492_);
lean_dec_ref_known(v_a_2490_, 1);
v_val_2493_ = lean_ctor_get(v_manifestFile_x3f_2491_, 0);
v_isSharedCheck_2509_ = !lean_is_exclusive(v_manifestFile_x3f_2491_);
if (v_isSharedCheck_2509_ == 0)
{
v___x_2495_ = v_manifestFile_x3f_2491_;
v_isShared_2496_ = v_isSharedCheck_2509_;
goto v_resetjp_2494_;
}
else
{
lean_inc(v_val_2493_);
lean_dec(v_manifestFile_x3f_2491_);
v___x_2495_ = lean_box(0);
v_isShared_2496_ = v_isSharedCheck_2509_;
goto v_resetjp_2494_;
}
v_resetjp_2494_:
{
lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___y_2501_; uint8_t v___y_2502_; 
lean_inc(v_val_2492_);
v___x_2497_ = l_Lake_joinRelative(v_val_2492_, v_val_2493_);
v___x_2498_ = lean_obj_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__3);
v___x_2499_ = lean_unsigned_to_nat(0u);
v___x_2500_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
{
struct lean_results_1 _res = l_Lake_Manifest_load(v___x_2497_);
v___y_2501_ = _res.v0;
v___y_2502_ = _res.v1;
}
if (v___y_2502_ == 0)
{
lean_object* v___x_2504_; 
if (v_isShared_2496_ == 0)
{
lean_ctor_set(v___x_2495_, 0, v___y_2501_);
v___x_2504_ = v___x_2495_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v___y_2501_);
v___x_2504_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
v___y_2474_ = v_val_2492_;
v___y_2475_ = v___x_2498_;
v___y_2476_ = v___x_2499_;
v___y_2477_ = v___x_2500_;
v_val_2478_ = v___x_2504_;
goto v___jp_2473_;
}
}
else
{
lean_object* v___x_2507_; 
if (v_isShared_2496_ == 0)
{
lean_ctor_set_tag(v___x_2495_, 0);
lean_ctor_set(v___x_2495_, 0, v___y_2501_);
v___x_2507_ = v___x_2495_;
goto v_reusejp_2506_;
}
else
{
lean_object* v_reuseFailAlloc_2508_; 
v_reuseFailAlloc_2508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2508_, 0, v___y_2501_);
v___x_2507_ = v_reuseFailAlloc_2508_;
goto v_reusejp_2506_;
}
v_reusejp_2506_:
{
v___y_2474_ = v_val_2492_;
v___y_2475_ = v___x_2498_;
v___y_2476_ = v___x_2499_;
v___y_2477_ = v___x_2500_;
v_val_2478_ = v___x_2507_;
goto v___jp_2473_;
}
}
}
}
else
{
lean_object* v_val_2510_; lean_object* v___x_2511_; 
lean_dec(v_manifestFile_x3f_2491_);
v_val_2510_ = lean_ctor_get(v_a_2490_, 0);
lean_inc(v_val_2510_);
lean_dec_ref_known(v_a_2490_, 1);
v___x_2511_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_PackageEntry_materialize_mkDep___closed__1));
v___y_2468_ = v_val_2510_;
v_a_2469_ = v___x_2511_;
goto v___jp_2467_;
}
}
else
{
lean_object* v_name_2512_; uint8_t v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; uint8_t v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; uint8_t v_tag_2522_; 
lean_dec(v_a_2490_);
lean_dec_ref(v_remoteUrl_2464_);
lean_dec_ref(v_relPkgDir_2463_);
v_name_2512_ = lean_ctor_get(v_manifestEntry_2461_, 0);
lean_inc(v_name_2512_);
lean_dec_ref(v_manifestEntry_2461_);
v___x_2513_ = 0;
v___x_2514_ = l_Lean_Name_toString(v_name_2512_, v___x_2513_);
v___x_2515_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep___closed__0));
v___x_2516_ = lean_string_append(v___x_2514_, v___x_2515_);
v___x_2517_ = lean_string_append(v___x_2516_, v_pkgDir_2488_);
lean_dec_ref(v_pkgDir_2488_);
v___x_2518_ = 3;
v___x_2519_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2519_, 0, v___x_2517_);
lean_ctor_set_uint8(v___x_2519_, sizeof(void*)*1, v___x_2518_);
lean_inc_ref(v_a_2465_);
v___x_2520_ = lean_apply_2(v_a_2465_, v___x_2519_, lean_box(0));
v___x_2521_ = lean_box(0);
v_tag_2522_ = 1;
struct lean_results_1 _res = {v___x_2521_, v_tag_2522_};
return _res;
}
}
v___jp_2526_:
{
uint8_t v___x_2528_; 
v___x_2528_ = lean_uint8_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__6);
if (v___x_2528_ == 0)
{
v_a_2490_ = v_val_2527_;
goto v___jp_2489_;
}
else
{
lean_object* v___x_2529_; size_t v___x_2530_; size_t v___x_2531_; lean_object* v___x_1762__overap_2532_; lean_object* v___x_2533_; 
v___x_2529_ = lean_box(0);
v___x_2530_ = ((size_t)0ULL);
v___x_2531_ = lean_usize_once(&l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7, &l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7_once, _init_l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__7);
v___x_1762__overap_2532_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2523_, v___f_2472_, v___x_2525_, v___x_2530_, v___x_2531_, v___x_2529_);
lean_inc_ref(v_a_2465_);
v___x_2533_ = lean_apply_2(v___x_1762__overap_2532_, v_a_2465_, lean_box(0));
if (lean_ptr_tag(v___x_2533_) == 0)
{
lean_dec_ref_known(v___x_2533_, 1);
v_a_2490_ = v_val_2527_;
goto v___jp_2489_;
}
else
{
lean_object* v_a_2534_; uint8_t v_tag_2535_; 
lean_dec(v_val_2527_);
lean_dec_ref(v_pkgDir_2488_);
lean_dec_ref(v_remoteUrl_2464_);
lean_dec_ref(v_relPkgDir_2463_);
lean_dec_ref(v_manifestEntry_2461_);
v_a_2534_ = lean_ctor_get(v___x_2533_, 0);
lean_inc(v_a_2534_);
lean_dec_ref_known(v___x_2533_, 1);
v_tag_2535_ = 1;
struct lean_results_1 _res = {v_a_2534_, v_tag_2535_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Materialize_0__Lake_PackageEntry_materialize_mkDep___boxed(lean_object* v_manifestEntry_2541_, lean_object* v_wsDir_2542_, lean_object* v_relPkgDir_2543_, lean_object* v_remoteUrl_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_){
_start:
{
lean_object* v_res_2547_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_PackageEntry_materialize_mkDep(v_manifestEntry_2541_, v_wsDir_2542_, v_relPkgDir_2543_, v_remoteUrl_2544_, v_a_2545_);
v_res_2547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2547_, 0, _res.v0);
}
lean_dec_ref(v_a_2545_);
return v_res_2547_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lake_PackageEntry_materialize_spec__0___redArg(lean_object* v_t_2548_, lean_object* v_k_2549_, lean_object* v_fallback_2550_){
_start:
{
if (!lean_is_scalar(v_t_2548_))
{
lean_object* v_k_2551_; lean_object* v_v_2552_; lean_object* v_l_2553_; lean_object* v_r_2554_; uint8_t v___x_2555_; 
v_k_2551_ = lean_ctor_get(v_t_2548_, 1);
v_v_2552_ = lean_ctor_get(v_t_2548_, 2);
v_l_2553_ = lean_ctor_get(v_t_2548_, 3);
v_r_2554_ = lean_ctor_get(v_t_2548_, 4);
v___x_2555_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2549_, v_k_2551_);
switch(v___x_2555_)
{
case 0:
{
v_t_2548_ = v_l_2553_;
goto _start;
}
case 1:
{
lean_inc(v_v_2552_);
return v_v_2552_;
}
case 2:
{
v_t_2548_ = v_r_2554_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_inc(v_fallback_2550_);
return v_fallback_2550_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lake_PackageEntry_materialize_spec__0___redArg___boxed(lean_object* v_t_2558_, lean_object* v_k_2559_, lean_object* v_fallback_2560_){
_start:
{
lean_object* v_res_2561_; 
v_res_2561_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lake_PackageEntry_materialize_spec__0___redArg(v_t_2558_, v_k_2559_, v_fallback_2560_);
lean_dec(v_fallback_2560_);
lean_dec(v_k_2559_);
lean_dec(v_t_2558_);
return v_res_2561_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_PackageEntry_materialize(lean_object* v_manifestEntry_2562_, lean_object* v_lakeEnv_2563_, lean_object* v_wsDir_2564_, lean_object* v_relPkgsDir_2565_, lean_object* v_a_2566_){
_start:
{
lean_object* v___y_2569_; lean_object* v___y_2570_; lean_object* v___y_2571_; lean_object* v_a_2572_; lean_object* v___y_2576_; lean_object* v___y_2577_; lean_object* v___y_2578_; lean_object* v___y_2579_; lean_object* v___y_2580_; lean_object* v_val_2581_; lean_object* v___y_2591_; lean_object* v___y_2592_; lean_object* v___y_2593_; lean_object* v_a_2594_; lean_object* v___y_2598_; lean_object* v___y_2599_; lean_object* v___y_2600_; lean_object* v___y_2601_; lean_object* v___y_2602_; lean_object* v_val_2603_; lean_object* v_name_2612_; lean_object* v_manifestFile_x3f_2613_; lean_object* v_src_2614_; lean_object* v___y_2616_; lean_object* v___y_2617_; lean_object* v___y_2618_; lean_object* v_a_2619_; lean_object* v___y_2658_; lean_object* v___y_2659_; lean_object* v___y_2660_; lean_object* v___y_2661_; lean_object* v___y_2662_; lean_object* v_val_2663_; lean_object* v_a_2673_; 
v_name_2612_ = lean_ctor_get(v_manifestEntry_2562_, 0);
v_manifestFile_x3f_2613_ = lean_ctor_get(v_manifestEntry_2562_, 3);
lean_inc(v_manifestFile_x3f_2613_);
v_src_2614_ = lean_ctor_get(v_manifestEntry_2562_, 4);
lean_inc_ref(v_src_2614_);
if (lean_ptr_tag(v_src_2614_) == 0)
{
uint8_t v_copy_2683_; 
v_copy_2683_ = lean_ctor_get_uint8(v_src_2614_, sizeof(void*)*1);
if (v_copy_2683_ == 0)
{
lean_object* v_dir_2684_; 
lean_dec_ref(v_relPkgsDir_2565_);
v_dir_2684_ = lean_ctor_get(v_src_2614_, 0);
lean_inc_ref(v_dir_2684_);
lean_dec_ref_known(v_src_2614_, 1);
v_a_2673_ = v_dir_2684_;
goto v___jp_2672_;
}
else
{
lean_object* v_dir_2685_; lean_object* v___x_2687_; uint8_t v_isShared_2688_; uint8_t v_isSharedCheck_2705_; 
v_dir_2685_ = lean_ctor_get(v_src_2614_, 0);
v_isSharedCheck_2705_ = !lean_is_exclusive(v_src_2614_);
if (v_isSharedCheck_2705_ == 0)
{
v___x_2687_ = v_src_2614_;
v_isShared_2688_ = v_isSharedCheck_2705_;
goto v_resetjp_2686_;
}
else
{
lean_inc(v_dir_2685_);
lean_dec(v_src_2614_);
v___x_2687_ = lean_box(0);
v_isShared_2688_ = v_isSharedCheck_2705_;
goto v_resetjp_2686_;
}
v_resetjp_2686_:
{
uint8_t v___x_2689_; lean_object* v___x_2690_; lean_object* v_relDst_2691_; lean_object* v_dst_2692_; uint8_t v___x_2693_; 
v___x_2689_ = 0;
lean_inc(v_name_2612_);
v___x_2690_ = l_Lean_Name_toString(v_name_2612_, v___x_2689_);
v_relDst_2691_ = l_Lake_joinRelative(v_relPkgsDir_2565_, v___x_2690_);
lean_inc_ref(v_relDst_2691_);
lean_inc_ref(v_wsDir_2564_);
v_dst_2692_ = l_Lake_joinRelative(v_wsDir_2564_, v_relDst_2691_);
v___x_2693_ = l_System_FilePath_pathExists(v_dst_2692_);
if (v___x_2693_ == 0)
{
lean_object* v_src_2694_; lean_object* v___y_2695_; uint8_t v___y_2696_; 
lean_inc_ref(v_wsDir_2564_);
v_src_2694_ = l_Lake_joinRelative(v_wsDir_2564_, v_dir_2685_);
{
struct lean_results_1 _res = l_Lake_copyDirAll(v_src_2694_, v_dst_2692_);
v___y_2695_ = _res.v0;
v___y_2696_ = _res.v1;
}
if (v___y_2696_ == 0)
{
lean_dec(v___y_2695_);
lean_del_object(v___x_2687_);
v_a_2673_ = v_relDst_2691_;
goto v___jp_2672_;
}
else
{
lean_object* v___x_2697_; uint8_t v___x_2698_; lean_object* v___x_2700_; 
lean_dec_ref(v_relDst_2691_);
lean_dec(v_manifestFile_x3f_2613_);
lean_dec_ref(v_wsDir_2564_);
lean_dec_ref(v_manifestEntry_2562_);
v___x_2697_ = lean_io_error_to_string(v___y_2695_);
v___x_2698_ = 3;
if (v_isShared_2688_ == 0)
{
lean_ctor_set(v___x_2687_, 0, v___x_2697_);
v___x_2700_ = v___x_2687_;
goto v_reusejp_2699_;
}
else
{
lean_object* v_reuseFailAlloc_2704_; 
v_reuseFailAlloc_2704_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2704_, 0, v___x_2697_);
v___x_2700_ = v_reuseFailAlloc_2704_;
goto v_reusejp_2699_;
}
v_reusejp_2699_:
{
lean_object* v___x_2701_; lean_object* v___x_2702_; uint8_t v_tag_2703_; 
lean_ctor_set_uint8(v___x_2700_, sizeof(void*)*1, v___x_2698_);
lean_inc_ref(v_a_2566_);
v___x_2701_ = lean_apply_2(v_a_2566_, v___x_2700_, lean_box(0));
v___x_2702_ = lean_box(0);
v_tag_2703_ = 1;
struct lean_results_1 _res = {v___x_2702_, v_tag_2703_};
return _res;
}
}
}
else
{
lean_dec_ref(v_dst_2692_);
lean_del_object(v___x_2687_);
lean_dec_ref(v_dir_2685_);
v_a_2673_ = v_relDst_2691_;
goto v___jp_2672_;
}
}
}
}
else
{
lean_object* v_url_2706_; lean_object* v_rev_2707_; lean_object* v_subDir_x3f_2708_; lean_object* v_pkgUrlMap_2709_; uint8_t v___x_2710_; lean_object* v___x_2711_; lean_object* v___y_2713_; lean_object* v___y_2714_; lean_object* v___y_2715_; lean_object* v_a_2716_; lean_object* v___y_2745_; lean_object* v___y_2746_; lean_object* v___y_2747_; lean_object* v___y_2748_; lean_object* v___y_2749_; lean_object* v_val_2750_; lean_object* v_relGitDir_2759_; lean_object* v_repo_2760_; lean_object* v_url_2761_; lean_object* v___x_2762_; lean_object* v___y_2763_; uint8_t v___y_2764_; 
v_url_2706_ = lean_ctor_get(v_src_2614_, 0);
lean_inc_ref(v_url_2706_);
v_rev_2707_ = lean_ctor_get(v_src_2614_, 1);
lean_inc_ref(v_rev_2707_);
v_subDir_x3f_2708_ = lean_ctor_get(v_src_2614_, 3);
lean_inc(v_subDir_x3f_2708_);
lean_dec_ref_known(v_src_2614_, 4);
v_pkgUrlMap_2709_ = lean_ctor_get(v_lakeEnv_2563_, 5);
v___x_2710_ = 0;
lean_inc(v_name_2612_);
v___x_2711_ = l_Lean_Name_toString(v_name_2612_, v___x_2710_);
lean_inc_ref_n(v___x_2711_, 2);
v_relGitDir_2759_ = l_Lake_joinRelative(v_relPkgsDir_2565_, v___x_2711_);
lean_inc_ref(v_relGitDir_2759_);
lean_inc_ref(v_wsDir_2564_);
v_repo_2760_ = l_Lake_joinRelative(v_wsDir_2564_, v_relGitDir_2759_);
v_url_2761_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lake_PackageEntry_materialize_spec__0___redArg(v_pkgUrlMap_2709_, v_name_2612_, v_url_2706_);
lean_dec_ref(v_url_2706_);
v___x_2762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2762_, 0, v_rev_2707_);
lean_inc(v_url_2761_);
{
struct lean_results_1 _res = l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo___at___00__private_Lake_Load_Materialize_0__Lake_Dependency_materialize_materializeGit_spec__0(v_a_2566_, v___x_2711_, v_repo_2760_, v_url_2761_, v___x_2762_);
v___y_2763_ = _res.v0;
v___y_2764_ = _res.v1;
}
if (v___y_2764_ == 0)
{
lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v___y_2777_; 
lean_dec(v___y_2763_);
if (!lean_is_scalar(v_subDir_x3f_2708_))
{
lean_object* v_val_2781_; lean_object* v___x_2782_; 
v_val_2781_ = lean_ctor_get(v_subDir_x3f_2708_, 0);
lean_inc(v_val_2781_);
lean_dec_ref_known(v_subDir_x3f_2708_, 1);
v___x_2782_ = l_Lake_joinRelative(v_relGitDir_2759_, v_val_2781_);
v___y_2777_ = v___x_2782_;
goto v___jp_2776_;
}
else
{
v___y_2777_ = v_relGitDir_2759_;
goto v___jp_2776_;
}
v___jp_2765_:
{
lean_object* v_pkgDir_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; uint8_t v___x_2773_; 
lean_inc_ref(v___y_2766_);
v_pkgDir_2768_ = l_Lake_joinRelative(v_wsDir_2564_, v___y_2766_);
v___x_2769_ = lean_unsigned_to_nat(0u);
v___x_2770_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_pkgDir_2768_);
v___x_2771_ = l_Lake_resolvePath(v_pkgDir_2768_);
v___x_2772_ = lean_string_utf8_byte_size(v___x_2771_);
v___x_2773_ = lean_nat_dec_eq(v___x_2772_, v___x_2769_);
if (v___x_2773_ == 0)
{
lean_object* v___x_2774_; 
v___x_2774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2774_, 0, v___x_2771_);
v___y_2745_ = v___y_2767_;
v___y_2746_ = v_pkgDir_2768_;
v___y_2747_ = v___y_2766_;
v___y_2748_ = v___x_2769_;
v___y_2749_ = v___x_2770_;
v_val_2750_ = v___x_2774_;
goto v___jp_2744_;
}
else
{
lean_object* v___x_2775_; 
lean_dec_ref(v___x_2771_);
v___x_2775_ = lean_box(0);
v___y_2745_ = v___y_2767_;
v___y_2746_ = v_pkgDir_2768_;
v___y_2747_ = v___y_2766_;
v___y_2748_ = v___x_2769_;
v___y_2749_ = v___x_2770_;
v_val_2750_ = v___x_2775_;
goto v___jp_2744_;
}
}
v___jp_2776_:
{
lean_object* v___x_2778_; 
v___x_2778_ = l_Lake_Git_filterUrl_x3f(v_url_2761_);
if (!lean_is_scalar(v___x_2778_))
{
lean_object* v_val_2780_; 
v_val_2780_ = lean_ctor_get(v___x_2778_, 0);
lean_inc(v_val_2780_);
lean_dec_ref_known(v___x_2778_, 1);
v___y_2766_ = v___y_2777_;
v___y_2767_ = v_val_2780_;
goto v___jp_2765_;
}
else
{
lean_object* v___x_2779_; 
v___x_2779_ = ((lean_object*)(l_Lake_instInhabitedMaterializedDep_default___closed__0));
v___y_2766_ = v___y_2777_;
v___y_2767_ = v___x_2779_;
goto v___jp_2765_;
}
}
}
else
{
uint8_t v_tag_2783_; 
lean_dec(v_url_2761_);
lean_dec_ref(v_relGitDir_2759_);
lean_dec_ref(v___x_2711_);
lean_dec(v_subDir_x3f_2708_);
lean_dec(v_manifestFile_x3f_2613_);
lean_dec_ref(v_wsDir_2564_);
lean_dec_ref(v_manifestEntry_2562_);
v_tag_2783_ = 1;
struct lean_results_1 _res = {v___y_2763_, v_tag_2783_};
return _res;
}
v___jp_2712_:
{
if (lean_obj_tag(v_a_2716_) == 1)
{
lean_dec_ref(v___y_2714_);
lean_dec_ref(v___x_2711_);
if (lean_obj_tag(v_manifestFile_x3f_2613_) == 1)
{
lean_object* v_val_2717_; lean_object* v_val_2718_; lean_object* v___x_2720_; uint8_t v_isShared_2721_; uint8_t v_isSharedCheck_2733_; 
v_val_2717_ = lean_ctor_get(v_a_2716_, 0);
lean_inc(v_val_2717_);
lean_dec_ref_known(v_a_2716_, 1);
v_val_2718_ = lean_ctor_get(v_manifestFile_x3f_2613_, 0);
v_isSharedCheck_2733_ = !lean_is_exclusive(v_manifestFile_x3f_2613_);
if (v_isSharedCheck_2733_ == 0)
{
v___x_2720_ = v_manifestFile_x3f_2613_;
v_isShared_2721_ = v_isSharedCheck_2733_;
goto v_resetjp_2719_;
}
else
{
lean_inc(v_val_2718_);
lean_dec(v_manifestFile_x3f_2613_);
v___x_2720_ = lean_box(0);
v_isShared_2721_ = v_isSharedCheck_2733_;
goto v_resetjp_2719_;
}
v_resetjp_2719_:
{
lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___y_2725_; uint8_t v___y_2726_; 
lean_inc(v_val_2717_);
v___x_2722_ = l_Lake_joinRelative(v_val_2717_, v_val_2718_);
v___x_2723_ = lean_unsigned_to_nat(0u);
v___x_2724_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
{
struct lean_results_1 _res = l_Lake_Manifest_load(v___x_2722_);
v___y_2725_ = _res.v0;
v___y_2726_ = _res.v1;
}
if (v___y_2726_ == 0)
{
lean_object* v___x_2728_; 
if (v_isShared_2721_ == 0)
{
lean_ctor_set(v___x_2720_, 0, v___y_2725_);
v___x_2728_ = v___x_2720_;
goto v_reusejp_2727_;
}
else
{
lean_object* v_reuseFailAlloc_2729_; 
v_reuseFailAlloc_2729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2729_, 0, v___y_2725_);
v___x_2728_ = v_reuseFailAlloc_2729_;
goto v_reusejp_2727_;
}
v_reusejp_2727_:
{
v___y_2576_ = v___y_2713_;
v___y_2577_ = v___x_2723_;
v___y_2578_ = v_val_2717_;
v___y_2579_ = v___y_2715_;
v___y_2580_ = v___x_2724_;
v_val_2581_ = v___x_2728_;
goto v___jp_2575_;
}
}
else
{
lean_object* v___x_2731_; 
if (v_isShared_2721_ == 0)
{
lean_ctor_set_tag(v___x_2720_, 0);
lean_ctor_set(v___x_2720_, 0, v___y_2725_);
v___x_2731_ = v___x_2720_;
goto v_reusejp_2730_;
}
else
{
lean_object* v_reuseFailAlloc_2732_; 
v_reuseFailAlloc_2732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2732_, 0, v___y_2725_);
v___x_2731_ = v_reuseFailAlloc_2732_;
goto v_reusejp_2730_;
}
v_reusejp_2730_:
{
v___y_2576_ = v___y_2713_;
v___y_2577_ = v___x_2723_;
v___y_2578_ = v_val_2717_;
v___y_2579_ = v___y_2715_;
v___y_2580_ = v___x_2724_;
v_val_2581_ = v___x_2731_;
goto v___jp_2575_;
}
}
}
}
else
{
lean_object* v_val_2734_; lean_object* v___x_2735_; 
lean_dec(v_manifestFile_x3f_2613_);
v_val_2734_ = lean_ctor_get(v_a_2716_, 0);
lean_inc(v_val_2734_);
lean_dec_ref_known(v_a_2716_, 1);
v___x_2735_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_PackageEntry_materialize_mkDep___closed__1));
v___y_2569_ = v___y_2713_;
v___y_2570_ = v_val_2734_;
v___y_2571_ = v___y_2715_;
v_a_2572_ = v___x_2735_;
goto v___jp_2568_;
}
}
else
{
lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; uint8_t v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; uint8_t v_tag_2743_; 
lean_dec(v_a_2716_);
lean_dec_ref(v___y_2715_);
lean_dec_ref(v___y_2713_);
lean_dec(v_manifestFile_x3f_2613_);
lean_dec_ref(v_manifestEntry_2562_);
v___x_2736_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep___closed__0));
v___x_2737_ = lean_string_append(v___x_2711_, v___x_2736_);
v___x_2738_ = lean_string_append(v___x_2737_, v___y_2714_);
lean_dec_ref(v___y_2714_);
v___x_2739_ = 3;
v___x_2740_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2740_, 0, v___x_2738_);
lean_ctor_set_uint8(v___x_2740_, sizeof(void*)*1, v___x_2739_);
lean_inc_ref(v_a_2566_);
v___x_2741_ = lean_apply_2(v_a_2566_, v___x_2740_, lean_box(0));
v___x_2742_ = lean_box(0);
v_tag_2743_ = 1;
struct lean_results_1 _res = {v___x_2742_, v_tag_2743_};
return _res;
}
}
v___jp_2744_:
{
lean_object* v___x_2751_; uint8_t v___x_2752_; 
v___x_2751_ = lean_array_get_size(v___y_2749_);
v___x_2752_ = lean_nat_dec_lt(v___y_2748_, v___x_2751_);
if (v___x_2752_ == 0)
{
v___y_2713_ = v___y_2745_;
v___y_2714_ = v___y_2746_;
v___y_2715_ = v___y_2747_;
v_a_2716_ = v_val_2750_;
goto v___jp_2712_;
}
else
{
lean_object* v___x_2753_; size_t v___x_2754_; size_t v___x_2755_; lean_object* v___y_2756_; uint8_t v___y_2757_; 
v___x_2753_ = lean_box(0);
v___x_2754_ = ((size_t)0ULL);
v___x_2755_ = lean_usize_of_nat(v___x_2751_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_2749_, v___x_2754_, v___x_2755_, v___x_2753_, v_a_2566_);
v___y_2756_ = _res.v0;
v___y_2757_ = _res.v1;
}
if (v___y_2757_ == 0)
{
lean_dec(v___y_2756_);
v___y_2713_ = v___y_2745_;
v___y_2714_ = v___y_2746_;
v___y_2715_ = v___y_2747_;
v_a_2716_ = v_val_2750_;
goto v___jp_2712_;
}
else
{
uint8_t v_tag_2758_; 
lean_dec(v_val_2750_);
lean_dec_ref(v___y_2747_);
lean_dec_ref(v___y_2746_);
lean_dec_ref(v___y_2745_);
lean_dec_ref(v___x_2711_);
lean_dec(v_manifestFile_x3f_2613_);
lean_dec_ref(v_manifestEntry_2562_);
v_tag_2758_ = 1;
struct lean_results_1 _res = {v___y_2756_, v_tag_2758_};
return _res;
}
}
}
}
v___jp_2568_:
{
lean_object* v___x_2573_; uint8_t v_tag_2574_; 
v___x_2573_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2573_, 0, v___y_2570_);
lean_ctor_set(v___x_2573_, 1, v___y_2571_);
lean_ctor_set(v___x_2573_, 2, v___y_2569_);
lean_ctor_set(v___x_2573_, 3, v_a_2572_);
lean_ctor_set(v___x_2573_, 4, v_manifestEntry_2562_);
v_tag_2574_ = 0;
struct lean_results_1 _res = {v___x_2573_, v_tag_2574_};
return _res;
}
v___jp_2575_:
{
lean_object* v___x_2582_; uint8_t v___x_2583_; 
v___x_2582_ = lean_array_get_size(v___y_2580_);
v___x_2583_ = lean_nat_dec_lt(v___y_2577_, v___x_2582_);
if (v___x_2583_ == 0)
{
v___y_2569_ = v___y_2576_;
v___y_2570_ = v___y_2578_;
v___y_2571_ = v___y_2579_;
v_a_2572_ = v_val_2581_;
goto v___jp_2568_;
}
else
{
lean_object* v___x_2584_; size_t v___x_2585_; size_t v___x_2586_; lean_object* v___y_2587_; uint8_t v___y_2588_; 
v___x_2584_ = lean_box(0);
v___x_2585_ = ((size_t)0ULL);
v___x_2586_ = lean_usize_of_nat(v___x_2582_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_2580_, v___x_2585_, v___x_2586_, v___x_2584_, v_a_2566_);
v___y_2587_ = _res.v0;
v___y_2588_ = _res.v1;
}
if (v___y_2588_ == 0)
{
lean_dec(v___y_2587_);
v___y_2569_ = v___y_2576_;
v___y_2570_ = v___y_2578_;
v___y_2571_ = v___y_2579_;
v_a_2572_ = v_val_2581_;
goto v___jp_2568_;
}
else
{
uint8_t v_tag_2589_; 
lean_dec_ref(v_val_2581_);
lean_dec_ref(v___y_2579_);
lean_dec_ref(v___y_2578_);
lean_dec_ref(v___y_2576_);
lean_dec_ref(v_manifestEntry_2562_);
v_tag_2589_ = 1;
struct lean_results_1 _res = {v___y_2587_, v_tag_2589_};
return _res;
}
}
}
v___jp_2590_:
{
lean_object* v___x_2595_; uint8_t v_tag_2596_; 
lean_inc_ref(v___y_2592_);
v___x_2595_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2595_, 0, v___y_2593_);
lean_ctor_set(v___x_2595_, 1, v___y_2591_);
lean_ctor_set(v___x_2595_, 2, v___y_2592_);
lean_ctor_set(v___x_2595_, 3, v_a_2594_);
lean_ctor_set(v___x_2595_, 4, v_manifestEntry_2562_);
v_tag_2596_ = 0;
struct lean_results_1 _res = {v___x_2595_, v_tag_2596_};
return _res;
}
v___jp_2597_:
{
lean_object* v___x_2604_; uint8_t v___x_2605_; 
v___x_2604_ = lean_array_get_size(v___y_2598_);
v___x_2605_ = lean_nat_dec_lt(v___y_2600_, v___x_2604_);
if (v___x_2605_ == 0)
{
v___y_2591_ = v___y_2599_;
v___y_2592_ = v___y_2601_;
v___y_2593_ = v___y_2602_;
v_a_2594_ = v_val_2603_;
goto v___jp_2590_;
}
else
{
lean_object* v___x_2606_; size_t v___x_2607_; size_t v___x_2608_; lean_object* v___y_2609_; uint8_t v___y_2610_; 
v___x_2606_ = lean_box(0);
v___x_2607_ = ((size_t)0ULL);
v___x_2608_ = lean_usize_of_nat(v___x_2604_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_2598_, v___x_2607_, v___x_2608_, v___x_2606_, v_a_2566_);
v___y_2609_ = _res.v0;
v___y_2610_ = _res.v1;
}
if (v___y_2610_ == 0)
{
lean_dec(v___y_2609_);
v___y_2591_ = v___y_2599_;
v___y_2592_ = v___y_2601_;
v___y_2593_ = v___y_2602_;
v_a_2594_ = v_val_2603_;
goto v___jp_2590_;
}
else
{
uint8_t v_tag_2611_; 
lean_dec_ref(v_val_2603_);
lean_dec_ref(v___y_2602_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v_manifestEntry_2562_);
v_tag_2611_ = 1;
struct lean_results_1 _res = {v___y_2609_, v_tag_2611_};
return _res;
}
}
}
v___jp_2615_:
{
if (lean_obj_tag(v_a_2619_) == 1)
{
lean_dec_ref(v___y_2618_);
if (lean_obj_tag(v_manifestFile_x3f_2613_) == 1)
{
lean_object* v_val_2620_; lean_object* v_val_2621_; lean_object* v___x_2623_; uint8_t v_isShared_2624_; uint8_t v_isSharedCheck_2636_; 
v_val_2620_ = lean_ctor_get(v_a_2619_, 0);
lean_inc(v_val_2620_);
lean_dec_ref_known(v_a_2619_, 1);
v_val_2621_ = lean_ctor_get(v_manifestFile_x3f_2613_, 0);
v_isSharedCheck_2636_ = !lean_is_exclusive(v_manifestFile_x3f_2613_);
if (v_isSharedCheck_2636_ == 0)
{
v___x_2623_ = v_manifestFile_x3f_2613_;
v_isShared_2624_ = v_isSharedCheck_2636_;
goto v_resetjp_2622_;
}
else
{
lean_inc(v_val_2621_);
lean_dec(v_manifestFile_x3f_2613_);
v___x_2623_ = lean_box(0);
v_isShared_2624_ = v_isSharedCheck_2636_;
goto v_resetjp_2622_;
}
v_resetjp_2622_:
{
lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___y_2628_; uint8_t v___y_2629_; 
lean_inc(v_val_2620_);
v___x_2625_ = l_Lake_joinRelative(v_val_2620_, v_val_2621_);
v___x_2626_ = lean_unsigned_to_nat(0u);
v___x_2627_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
{
struct lean_results_1 _res = l_Lake_Manifest_load(v___x_2625_);
v___y_2628_ = _res.v0;
v___y_2629_ = _res.v1;
}
if (v___y_2629_ == 0)
{
lean_object* v___x_2631_; 
if (v_isShared_2624_ == 0)
{
lean_ctor_set(v___x_2623_, 0, v___y_2628_);
v___x_2631_ = v___x_2623_;
goto v_reusejp_2630_;
}
else
{
lean_object* v_reuseFailAlloc_2632_; 
v_reuseFailAlloc_2632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2632_, 0, v___y_2628_);
v___x_2631_ = v_reuseFailAlloc_2632_;
goto v_reusejp_2630_;
}
v_reusejp_2630_:
{
v___y_2598_ = v___x_2627_;
v___y_2599_ = v___y_2616_;
v___y_2600_ = v___x_2626_;
v___y_2601_ = v___y_2617_;
v___y_2602_ = v_val_2620_;
v_val_2603_ = v___x_2631_;
goto v___jp_2597_;
}
}
else
{
lean_object* v___x_2634_; 
if (v_isShared_2624_ == 0)
{
lean_ctor_set_tag(v___x_2623_, 0);
lean_ctor_set(v___x_2623_, 0, v___y_2628_);
v___x_2634_ = v___x_2623_;
goto v_reusejp_2633_;
}
else
{
lean_object* v_reuseFailAlloc_2635_; 
v_reuseFailAlloc_2635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2635_, 0, v___y_2628_);
v___x_2634_ = v_reuseFailAlloc_2635_;
goto v_reusejp_2633_;
}
v_reusejp_2633_:
{
v___y_2598_ = v___x_2627_;
v___y_2599_ = v___y_2616_;
v___y_2600_ = v___x_2626_;
v___y_2601_ = v___y_2617_;
v___y_2602_ = v_val_2620_;
v_val_2603_ = v___x_2634_;
goto v___jp_2597_;
}
}
}
}
else
{
lean_object* v_val_2637_; lean_object* v___x_2639_; uint8_t v_isShared_2640_; uint8_t v_isSharedCheck_2646_; 
lean_dec(v_manifestFile_x3f_2613_);
v_val_2637_ = lean_ctor_get(v_a_2619_, 0);
v_isSharedCheck_2646_ = !lean_is_exclusive(v_a_2619_);
if (v_isSharedCheck_2646_ == 0)
{
v___x_2639_ = v_a_2619_;
v_isShared_2640_ = v_isSharedCheck_2646_;
goto v_resetjp_2638_;
}
else
{
lean_inc(v_val_2637_);
lean_dec(v_a_2619_);
v___x_2639_ = lean_box(0);
v_isShared_2640_ = v_isSharedCheck_2646_;
goto v_resetjp_2638_;
}
v_resetjp_2638_:
{
uint32_t v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2644_; 
v___x_2641_ = 0;
lean_inc_ref_n(v___y_2617_, 2);
v___x_2642_ = lean_alloc_ctor(11, 2, 4);
lean_ctor_set(v___x_2642_, 0, v___y_2617_);
lean_ctor_set(v___x_2642_, 1, v___y_2617_);
lean_ctor_set_uint32(v___x_2642_, sizeof(void*)*2, v___x_2641_);
if (v_isShared_2640_ == 0)
{
lean_ctor_set_tag(v___x_2639_, 0);
lean_ctor_set(v___x_2639_, 0, v___x_2642_);
v___x_2644_ = v___x_2639_;
goto v_reusejp_2643_;
}
else
{
lean_object* v_reuseFailAlloc_2645_; 
v_reuseFailAlloc_2645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2645_, 0, v___x_2642_);
v___x_2644_ = v_reuseFailAlloc_2645_;
goto v_reusejp_2643_;
}
v_reusejp_2643_:
{
v___y_2591_ = v___y_2616_;
v___y_2592_ = v___y_2617_;
v___y_2593_ = v_val_2637_;
v_a_2594_ = v___x_2644_;
goto v___jp_2590_;
}
}
}
}
else
{
uint8_t v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; uint8_t v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; uint8_t v_tag_2656_; 
lean_inc(v_name_2612_);
lean_dec(v_a_2619_);
lean_dec_ref(v___y_2616_);
lean_dec(v_manifestFile_x3f_2613_);
lean_dec_ref(v_manifestEntry_2562_);
v___x_2647_ = 0;
v___x_2648_ = l_Lean_Name_toString(v_name_2612_, v___x_2647_);
v___x_2649_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_Dependency_materialize_mkDep___closed__0));
v___x_2650_ = lean_string_append(v___x_2648_, v___x_2649_);
v___x_2651_ = lean_string_append(v___x_2650_, v___y_2618_);
lean_dec_ref(v___y_2618_);
v___x_2652_ = 3;
v___x_2653_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2653_, 0, v___x_2651_);
lean_ctor_set_uint8(v___x_2653_, sizeof(void*)*1, v___x_2652_);
lean_inc_ref(v_a_2566_);
v___x_2654_ = lean_apply_2(v_a_2566_, v___x_2653_, lean_box(0));
v___x_2655_ = lean_box(0);
v_tag_2656_ = 1;
struct lean_results_1 _res = {v___x_2655_, v_tag_2656_};
return _res;
}
}
v___jp_2657_:
{
lean_object* v___x_2664_; uint8_t v___x_2665_; 
v___x_2664_ = lean_array_get_size(v___y_2659_);
v___x_2665_ = lean_nat_dec_lt(v___y_2660_, v___x_2664_);
if (v___x_2665_ == 0)
{
v___y_2616_ = v___y_2658_;
v___y_2617_ = v___y_2661_;
v___y_2618_ = v___y_2662_;
v_a_2619_ = v_val_2663_;
goto v___jp_2615_;
}
else
{
lean_object* v___x_2666_; size_t v___x_2667_; size_t v___x_2668_; lean_object* v___y_2669_; uint8_t v___y_2670_; 
v___x_2666_ = lean_box(0);
v___x_2667_ = ((size_t)0ULL);
v___x_2668_ = lean_usize_of_nat(v___x_2664_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Materialize_0__Lake_materializeGitRepo_spec__0(v___y_2659_, v___x_2667_, v___x_2668_, v___x_2666_, v_a_2566_);
v___y_2669_ = _res.v0;
v___y_2670_ = _res.v1;
}
if (v___y_2670_ == 0)
{
lean_dec(v___y_2669_);
v___y_2616_ = v___y_2658_;
v___y_2617_ = v___y_2661_;
v___y_2618_ = v___y_2662_;
v_a_2619_ = v_val_2663_;
goto v___jp_2615_;
}
else
{
uint8_t v_tag_2671_; 
lean_dec(v_val_2663_);
lean_dec_ref(v___y_2662_);
lean_dec_ref(v___y_2658_);
lean_dec(v_manifestFile_x3f_2613_);
lean_dec_ref(v_manifestEntry_2562_);
v_tag_2671_ = 1;
struct lean_results_1 _res = {v___y_2669_, v_tag_2671_};
return _res;
}
}
}
v___jp_2672_:
{
lean_object* v___x_2674_; lean_object* v_pkgDir_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; uint8_t v___x_2680_; 
v___x_2674_ = ((lean_object*)(l_Lake_instInhabitedMaterializedDep_default___closed__0));
lean_inc_ref(v_a_2673_);
v_pkgDir_2675_ = l_Lake_joinRelative(v_wsDir_2564_, v_a_2673_);
v___x_2676_ = lean_unsigned_to_nat(0u);
v___x_2677_ = ((lean_object*)(l___private_Lake_Load_Materialize_0__Lake_materializeGitRepo_resolveUrl___closed__4));
lean_inc_ref(v_pkgDir_2675_);
v___x_2678_ = l_Lake_resolvePath(v_pkgDir_2675_);
v___x_2679_ = lean_string_utf8_byte_size(v___x_2678_);
v___x_2680_ = lean_nat_dec_eq(v___x_2679_, v___x_2676_);
if (v___x_2680_ == 0)
{
lean_object* v___x_2681_; 
v___x_2681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2681_, 0, v___x_2678_);
v___y_2658_ = v_a_2673_;
v___y_2659_ = v___x_2677_;
v___y_2660_ = v___x_2676_;
v___y_2661_ = v___x_2674_;
v___y_2662_ = v_pkgDir_2675_;
v_val_2663_ = v___x_2681_;
goto v___jp_2657_;
}
else
{
lean_object* v___x_2682_; 
lean_dec_ref(v___x_2678_);
v___x_2682_ = lean_box(0);
v___y_2658_ = v_a_2673_;
v___y_2659_ = v___x_2677_;
v___y_2660_ = v___x_2676_;
v___y_2661_ = v___x_2674_;
v___y_2662_ = v_pkgDir_2675_;
v_val_2663_ = v___x_2682_;
goto v___jp_2657_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntry_materialize___boxed(lean_object* v_manifestEntry_2784_, lean_object* v_lakeEnv_2785_, lean_object* v_wsDir_2786_, lean_object* v_relPkgsDir_2787_, lean_object* v_a_2788_, lean_object* v_a_2789_){
_start:
{
lean_object* v_res_2790_; 
{
struct lean_results_1 _res = l_Lake_PackageEntry_materialize(v_manifestEntry_2784_, v_lakeEnv_2785_, v_wsDir_2786_, v_relPkgsDir_2787_, v_a_2788_);
v_res_2790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2790_, 0, _res.v0);
}
lean_dec_ref(v_a_2788_);
lean_dec_ref(v_lakeEnv_2785_);
return v_res_2790_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lake_PackageEntry_materialize_spec__0(lean_object* v_00_u03b4_2791_, lean_object* v_t_2792_, lean_object* v_k_2793_, lean_object* v_fallback_2794_){
_start:
{
lean_object* v___x_2795_; 
v___x_2795_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lake_PackageEntry_materialize_spec__0___redArg(v_t_2792_, v_k_2793_, v_fallback_2794_);
return v___x_2795_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lake_PackageEntry_materialize_spec__0___boxed(lean_object* v_00_u03b4_2796_, lean_object* v_t_2797_, lean_object* v_k_2798_, lean_object* v_fallback_2799_){
_start:
{
lean_object* v_res_2800_; 
v_res_2800_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00Lake_PackageEntry_materialize_spec__0(v_00_u03b4_2796_, v_t_2797_, v_k_2798_, v_fallback_2799_);
lean_dec(v_fallback_2799_);
lean_dec(v_k_2798_);
lean_dec(v_t_2797_);
return v_res_2800_;
}
}
lean_object* runtime_initialize_Lake_Config_Env(uint8_t builtin);
lean_object* runtime_initialize_Lake_Load_Manifest(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Package(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Git(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_IO(uint8_t builtin);
lean_object* runtime_initialize_Lake_Reservoir(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Load_Materialize(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_Env(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Manifest(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Git(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Reservoir(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_instInhabitedMaterializedDep_default = _init_l_Lake_instInhabitedMaterializedDep_default();
lean_mark_persistent(l_Lake_instInhabitedMaterializedDep_default);
l_Lake_instInhabitedMaterializedDep = _init_l_Lake_instInhabitedMaterializedDep();
lean_mark_persistent(l_Lake_instInhabitedMaterializedDep);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Load_Materialize(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_Env(uint8_t builtin);
lean_object* initialize_Lake_Load_Manifest(uint8_t builtin);
lean_object* initialize_Lake_Config_Package(uint8_t builtin);
lean_object* initialize_Lake_Util_Git(uint8_t builtin);
lean_object* initialize_Lake_Util_IO(uint8_t builtin);
lean_object* initialize_Lake_Reservoir(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Load_Materialize(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_Env(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Load_Manifest(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Git(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Reservoir(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Materialize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Load_Materialize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Load_Materialize(builtin);
}
#ifdef __cplusplus
}
#endif
