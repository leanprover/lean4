// Lean compiler output
// Module: Lake.Config.Env
// Imports: public import Lake.Config.Cache public import Lake.Config.InstallPath import Init.System.Platform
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
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_LeanInstall_leanCc_x3f(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Lake_Config_InstallPath_0__Lake_toolchain2Dir_go(lean_object*, lean_object*, lean_object*);
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
lean_object* lean_io_getenv(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_String_toName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_String_Slice_Pos_prevn(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* l_Lake_envToBool_x3f(lean_object*);
lean_object* l_Lake_getSearchPath(lean_object*);
extern lean_object* l_Lake_sharedLibPathEnvVar;
extern lean_object* l_Lean_toolchain;
extern uint8_t l_System_Platform_isWindows;
struct lean_results_1 l_Lean_Json_parse(lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
extern lean_object* l_Lake_instInhabitedLeanInstall_default;
extern lean_object* l_Lake_instInhabitedLakeInstall_default;
lean_object* l_Lake_LeanInstall_sharedLibPath(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_System_SearchPath_toString(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
static const lean_string_object l_Lake_instInhabitedEnv_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_instInhabitedEnv_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedEnv_default___closed__0_value;
static lean_once_cell_t l_Lake_instInhabitedEnv_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instInhabitedEnv_default___closed__1;
LEAN_EXPORT lean_object* l_Lake_instInhabitedEnv_default;
LEAN_EXPORT lean_object* l_Lake_instInhabitedEnv;
static const lean_string_object l_Lake_getUserHome_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HOME"};
static const lean_object* l_Lake_getUserHome_x3f___closed__0 = (const lean_object*)&l_Lake_getUserHome_x3f___closed__0_value;
static const lean_string_object l_Lake_getUserHome_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "HOMEDRIVE"};
static const lean_object* l_Lake_getUserHome_x3f___closed__1 = (const lean_object*)&l_Lake_getUserHome_x3f___closed__1_value;
static const lean_string_object l_Lake_getUserHome_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "HOMEPATH"};
static const lean_object* l_Lake_getUserHome_x3f___closed__2 = (const lean_object*)&l_Lake_getUserHome_x3f___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_getUserHome_x3f();
LEAN_EXPORT lean_object* l_Lake_getUserHome_x3f___boxed(lean_object*);
static const lean_string_object l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "XDG_CACHE_HOME"};
static const lean_object* l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___closed__0 = (const lean_object*)&l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___closed__0_value;
static const lean_string_object l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = ".cache"};
static const lean_object* l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___closed__1 = (const lean_object*)&l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_getSystemCacheHome_x3f();
LEAN_EXPORT lean_object* l_Lake_getSystemCacheHome_x3f___boxed(lean_object*);
static const lean_string_object l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lake"};
static const lean_object* l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__0 = (const lean_object*)&l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__0_value;
static const lean_string_object l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "cache"};
static const lean_object* l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__1 = (const lean_object*)&l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_Env_computeToolchain___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "ELAN_TOOLCHAIN"};
static const lean_object* l_Lake_Env_computeToolchain___closed__0 = (const lean_object*)&l_Lake_Env_computeToolchain___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Env_computeToolchain();
LEAN_EXPORT lean_object* l_Lake_Env_computeToolchain___boxed(lean_object*);
static const lean_string_object l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "LAKE_CACHE_DIR"};
static const lean_object* l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0 = (const lean_object*)&l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f();
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_cacheOfSystem_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_cacheOfToolchain_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_cacheOfToolchain_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_computeCache_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_computeCache_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "[anonymous]"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "expected a `Name`, got '"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "expected a `NameMap`, got '"};
static const lean_object* l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0___closed__0 = (const lean_object*)&l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0___boxed(lean_object*);
static const lean_string_object l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "LAKE_PKG_URL_MAP"};
static const lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__0 = (const lean_object*)&l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__0_value;
static const lean_string_object l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "'LAKE_PKG_URL_MAP' has invalid JSON: "};
static const lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__1 = (const lean_object*)&l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap();
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lake_Env_compute_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lake_Env_compute_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_Env_compute___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ".lake"};
static const lean_object* l_Lake_Env_compute___closed__0 = (const lean_object*)&l_Lake_Env_compute___closed__0_value;
static const lean_string_object l_Lake_Env_compute___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "config.toml"};
static const lean_object* l_Lake_Env_compute___closed__1 = (const lean_object*)&l_Lake_Env_compute___closed__1_value;
static const lean_string_object l_Lake_Env_compute___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "1"};
static const lean_object* l_Lake_Env_compute___closed__2 = (const lean_object*)&l_Lake_Env_compute___closed__2_value;
static const lean_ctor_object l_Lake_Env_compute___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Env_compute___closed__2_value)}};
static const lean_object* l_Lake_Env_compute___closed__3 = (const lean_object*)&l_Lake_Env_compute___closed__3_value;
static const lean_string_object l_Lake_Env_compute___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "LAKE_NO_CACHE"};
static const lean_object* l_Lake_Env_compute___closed__4 = (const lean_object*)&l_Lake_Env_compute___closed__4_value;
static const lean_string_object l_Lake_Env_compute___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "LAKE_SANDBOX"};
static const lean_object* l_Lake_Env_compute___closed__5 = (const lean_object*)&l_Lake_Env_compute___closed__5_value;
static const lean_string_object l_Lake_Env_compute___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "LAKE_INADVISABLY_NO_SANDBOX"};
static const lean_object* l_Lake_Env_compute___closed__6 = (const lean_object*)&l_Lake_Env_compute___closed__6_value;
static const lean_string_object l_Lake_Env_compute___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "LAKE_ARTIFACT_CACHE"};
static const lean_object* l_Lake_Env_compute___closed__7 = (const lean_object*)&l_Lake_Env_compute___closed__7_value;
static const lean_string_object l_Lake_Env_compute___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "LAKE_RESTORE_ARTIFACTS"};
static const lean_object* l_Lake_Env_compute___closed__8 = (const lean_object*)&l_Lake_Env_compute___closed__8_value;
static const lean_string_object l_Lake_Env_compute___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "LAKE_CONFIG"};
static const lean_object* l_Lake_Env_compute___closed__9 = (const lean_object*)&l_Lake_Env_compute___closed__9_value;
static const lean_string_object l_Lake_Env_compute___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "LAKE_CACHE_KEY"};
static const lean_object* l_Lake_Env_compute___closed__10 = (const lean_object*)&l_Lake_Env_compute___closed__10_value;
static const lean_string_object l_Lake_Env_compute___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "LAKE_CACHE_SESSION_TOKEN"};
static const lean_object* l_Lake_Env_compute___closed__11 = (const lean_object*)&l_Lake_Env_compute___closed__11_value;
static const lean_string_object l_Lake_Env_compute___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "LAKE_CACHE_ARTIFACT_ENDPOINT"};
static const lean_object* l_Lake_Env_compute___closed__12 = (const lean_object*)&l_Lake_Env_compute___closed__12_value;
static const lean_string_object l_Lake_Env_compute___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "LAKE_CACHE_REVISION_ENDPOINT"};
static const lean_object* l_Lake_Env_compute___closed__13 = (const lean_object*)&l_Lake_Env_compute___closed__13_value;
static const lean_string_object l_Lake_Env_compute___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "LAKE_CACHE_SERVICE"};
static const lean_object* l_Lake_Env_compute___closed__14 = (const lean_object*)&l_Lake_Env_compute___closed__14_value;
static const lean_string_object l_Lake_Env_compute___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "LEAN_GITHASH"};
static const lean_object* l_Lake_Env_compute___closed__15 = (const lean_object*)&l_Lake_Env_compute___closed__15_value;
static const lean_string_object l_Lake_Env_compute___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "LEAN_PATH"};
static const lean_object* l_Lake_Env_compute___closed__16 = (const lean_object*)&l_Lake_Env_compute___closed__16_value;
static const lean_string_object l_Lake_Env_compute___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "LEAN_SRC_PATH"};
static const lean_object* l_Lake_Env_compute___closed__17 = (const lean_object*)&l_Lake_Env_compute___closed__17_value;
static const lean_string_object l_Lake_Env_compute___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "PATH"};
static const lean_object* l_Lake_Env_compute___closed__18 = (const lean_object*)&l_Lake_Env_compute___closed__18_value;
static const lean_string_object l_Lake_Env_compute___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "RESERVOIR_API_URL"};
static const lean_object* l_Lake_Env_compute___closed__19 = (const lean_object*)&l_Lake_Env_compute___closed__19_value;
static const lean_string_object l_Lake_Env_compute___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "/v1"};
static const lean_object* l_Lake_Env_compute___closed__20 = (const lean_object*)&l_Lake_Env_compute___closed__20_value;
static const lean_string_object l_Lake_Env_compute___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "RESERVOIR_API_BASE_URL"};
static const lean_object* l_Lake_Env_compute___closed__21 = (const lean_object*)&l_Lake_Env_compute___closed__21_value;
static const lean_string_object l_Lake_Env_compute___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "https://reservoir.lean-lang.org/api"};
static const lean_object* l_Lake_Env_compute___closed__22 = (const lean_object*)&l_Lake_Env_compute___closed__22_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Env_compute(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_compute___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_cacheToolchain(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_cacheToolchain___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_leanGithash(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_leanGithash___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_path(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_path___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_leanPath(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_leanPath___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_leanSrcPath(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_leanSrcPath___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_sharedLibPath(lean_object*);
static const lean_ctor_object l_Lake_Env_noToolchainVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Env_computeToolchain___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_Env_noToolchainVars___closed__0 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__0_value;
static const lean_string_object l_Lake_Env_noToolchainVars___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LAKE"};
static const lean_object* l_Lake_Env_noToolchainVars___closed__1 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__1_value;
static const lean_ctor_object l_Lake_Env_noToolchainVars___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Env_noToolchainVars___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_Env_noToolchainVars___closed__2 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__2_value;
static const lean_string_object l_Lake_Env_noToolchainVars___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "LAKE_OVERRIDE_LEAN"};
static const lean_object* l_Lake_Env_noToolchainVars___closed__3 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__3_value;
static const lean_ctor_object l_Lake_Env_noToolchainVars___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Env_noToolchainVars___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_Env_noToolchainVars___closed__4 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__4_value;
static const lean_string_object l_Lake_Env_noToolchainVars___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "LAKE_HOME"};
static const lean_object* l_Lake_Env_noToolchainVars___closed__5 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__5_value;
static const lean_ctor_object l_Lake_Env_noToolchainVars___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Env_noToolchainVars___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_Env_noToolchainVars___closed__6 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__6_value;
static const lean_string_object l_Lake_Env_noToolchainVars___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LEAN"};
static const lean_object* l_Lake_Env_noToolchainVars___closed__7 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__7_value;
static const lean_ctor_object l_Lake_Env_noToolchainVars___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Env_noToolchainVars___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_Env_noToolchainVars___closed__8 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__8_value;
static const lean_ctor_object l_Lake_Env_noToolchainVars___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Env_compute___closed__15_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_Env_noToolchainVars___closed__9 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__9_value;
static const lean_string_object l_Lake_Env_noToolchainVars___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "LEAN_SYSROOT"};
static const lean_object* l_Lake_Env_noToolchainVars___closed__10 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__10_value;
static const lean_ctor_object l_Lake_Env_noToolchainVars___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Env_noToolchainVars___closed__10_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_Env_noToolchainVars___closed__11 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__11_value;
static const lean_string_object l_Lake_Env_noToolchainVars___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "LEAN_AR"};
static const lean_object* l_Lake_Env_noToolchainVars___closed__12 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__12_value;
static const lean_ctor_object l_Lake_Env_noToolchainVars___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Env_noToolchainVars___closed__12_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_Env_noToolchainVars___closed__13 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__13_value;
static lean_once_cell_t l_Lake_Env_noToolchainVars___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Env_noToolchainVars___closed__14;
static lean_once_cell_t l_Lake_Env_noToolchainVars___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Env_noToolchainVars___closed__15;
static const lean_ctor_object l_Lake_Env_noToolchainVars___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_instInhabitedEnv_default___closed__0_value)}};
static const lean_object* l_Lake_Env_noToolchainVars___closed__16 = (const lean_object*)&l_Lake_Env_noToolchainVars___closed__16_value;
LEAN_EXPORT lean_object* l_Lake_Env_noToolchainVars(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.Data.DTreeMap.Internal.Balancing"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceL!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceL! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__3;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__4;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceR!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceR! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__6_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__7;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__8;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0(lean_object*);
static const lean_string_object l_Lake_Env_baseVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "LEAN_CC"};
static const lean_object* l_Lake_Env_baseVars___closed__0 = (const lean_object*)&l_Lake_Env_baseVars___closed__0_value;
static const lean_string_object l_Lake_Env_baseVars___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lake_Env_baseVars___closed__1 = (const lean_object*)&l_Lake_Env_baseVars___closed__1_value;
static const lean_string_object l_Lake_Env_baseVars___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lake_Env_baseVars___closed__2 = (const lean_object*)&l_Lake_Env_baseVars___closed__2_value;
static const lean_string_object l_Lake_Env_baseVars___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "ELAN"};
static const lean_object* l_Lake_Env_baseVars___closed__3 = (const lean_object*)&l_Lake_Env_baseVars___closed__3_value;
static const lean_string_object l_Lake_Env_baseVars___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ELAN_HOME"};
static const lean_object* l_Lake_Env_baseVars___closed__4 = (const lean_object*)&l_Lake_Env_baseVars___closed__4_value;
LEAN_EXPORT lean_object* l_Lake_Env_baseVars(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__0___boxed(lean_object*);
static const lean_ctor_object l_Lake_Env_vars___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Env_baseVars___closed__1_value)}};
static const lean_object* l_Lake_Env_vars___lam__1___closed__0 = (const lean_object*)&l_Lake_Env_vars___lam__1___closed__0_value;
static const lean_ctor_object l_Lake_Env_vars___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Env_baseVars___closed__2_value)}};
static const lean_object* l_Lake_Env_vars___lam__1___closed__1 = (const lean_object*)&l_Lake_Env_vars___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__1(uint8_t);
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_vars(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_leanSearchPath(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Env_leanSearchPath___boxed(lean_object*);
static lean_object* _init_l_Lake_instInhabitedEnv_default___closed__1(void){
_start:
{
lean_object* v___x_2_; uint8_t v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_2_ = lean_box(0);
v___x_3_ = 0;
v___x_4_ = lean_box(1);
v___x_5_ = ((lean_object*)(l_Lake_instInhabitedEnv_default___closed__0));
v___x_6_ = lean_box(0);
v___x_7_ = l_Lake_instInhabitedLeanInstall_default;
v___x_8_ = l_Lake_instInhabitedLakeInstall_default;
v___x_9_ = lean_alloc_ctor(0, 21, 4);
lean_ctor_set(v___x_9_, 0, v___x_8_);
lean_ctor_set(v___x_9_, 1, v___x_7_);
lean_ctor_set(v___x_9_, 2, v___x_6_);
lean_ctor_set(v___x_9_, 3, v___x_5_);
lean_ctor_set(v___x_9_, 4, v___x_5_);
lean_ctor_set(v___x_9_, 5, v___x_4_);
lean_ctor_set(v___x_9_, 6, v___x_6_);
lean_ctor_set(v___x_9_, 7, v___x_6_);
lean_ctor_set(v___x_9_, 8, v___x_6_);
lean_ctor_set(v___x_9_, 9, v___x_6_);
lean_ctor_set(v___x_9_, 10, v___x_6_);
lean_ctor_set(v___x_9_, 11, v___x_6_);
lean_ctor_set(v___x_9_, 12, v___x_6_);
lean_ctor_set(v___x_9_, 13, v___x_6_);
lean_ctor_set(v___x_9_, 14, v___x_6_);
lean_ctor_set(v___x_9_, 15, v___x_6_);
lean_ctor_set(v___x_9_, 16, v___x_2_);
lean_ctor_set(v___x_9_, 17, v___x_2_);
lean_ctor_set(v___x_9_, 18, v___x_2_);
lean_ctor_set(v___x_9_, 19, v___x_2_);
lean_ctor_set(v___x_9_, 20, v___x_5_);
lean_ctor_set_uint8(v___x_9_, sizeof(void*)*21, v___x_3_);
lean_ctor_set_uint8(v___x_9_, sizeof(void*)*21 + 1, v___x_3_);
lean_ctor_set_uint8(v___x_9_, sizeof(void*)*21 + 2, v___x_3_);
lean_ctor_set_uint8(v___x_9_, sizeof(void*)*21 + 3, v___x_3_);
return v___x_9_;
}
}
static lean_object* _init_l_Lake_instInhabitedEnv_default(void){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = lean_obj_once(&l_Lake_instInhabitedEnv_default___closed__1, &l_Lake_instInhabitedEnv_default___closed__1_once, _init_l_Lake_instInhabitedEnv_default___closed__1);
return v___x_10_;
}
}
static lean_object* _init_l_Lake_instInhabitedEnv(void){
_start:
{
lean_object* v___x_11_; 
v___x_11_ = l_Lake_instInhabitedEnv_default;
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l_Lake_getUserHome_x3f(){
_start:
{
uint8_t v___x_16_; 
v___x_16_ = l_System_Platform_isWindows;
if (v___x_16_ == 0)
{
lean_object* v___x_17_; lean_object* v___x_18_; 
v___x_17_ = ((lean_object*)(l_Lake_getUserHome_x3f___closed__0));
v___x_18_ = lean_io_getenv(v___x_17_);
if (lean_obj_tag(v___x_18_) == 1)
{
lean_object* v_val_19_; lean_object* v___x_21_; uint8_t v_isShared_22_; uint8_t v_isSharedCheck_26_; 
v_val_19_ = lean_ctor_get(v___x_18_, 0);
v_isSharedCheck_26_ = !lean_is_exclusive(v___x_18_);
if (v_isSharedCheck_26_ == 0)
{
v___x_21_ = v___x_18_;
v_isShared_22_ = v_isSharedCheck_26_;
goto v_resetjp_20_;
}
else
{
lean_inc(v_val_19_);
lean_dec(v___x_18_);
v___x_21_ = lean_box(0);
v_isShared_22_ = v_isSharedCheck_26_;
goto v_resetjp_20_;
}
v_resetjp_20_:
{
lean_object* v___x_24_; 
if (v_isShared_22_ == 0)
{
v___x_24_ = v___x_21_;
goto v_reusejp_23_;
}
else
{
lean_object* v_reuseFailAlloc_25_; 
v_reuseFailAlloc_25_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_25_, 0, v_val_19_);
v___x_24_ = v_reuseFailAlloc_25_;
goto v_reusejp_23_;
}
v_reusejp_23_:
{
return v___x_24_;
}
}
}
else
{
lean_object* v___x_27_; 
lean_dec(v___x_18_);
v___x_27_ = lean_box(0);
return v___x_27_;
}
}
else
{
lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_28_ = ((lean_object*)(l_Lake_getUserHome_x3f___closed__1));
v___x_29_ = lean_io_getenv(v___x_28_);
if (lean_obj_tag(v___x_29_) == 1)
{
lean_object* v_val_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
v_val_30_ = lean_ctor_get(v___x_29_, 0);
lean_inc(v_val_30_);
lean_dec_ref_known(v___x_29_, 1);
v___x_31_ = ((lean_object*)(l_Lake_getUserHome_x3f___closed__2));
v___x_32_ = lean_io_getenv(v___x_31_);
if (lean_obj_tag(v___x_32_) == 1)
{
lean_object* v_val_33_; lean_object* v___x_35_; uint8_t v_isShared_36_; uint8_t v_isSharedCheck_41_; 
v_val_33_ = lean_ctor_get(v___x_32_, 0);
v_isSharedCheck_41_ = !lean_is_exclusive(v___x_32_);
if (v_isSharedCheck_41_ == 0)
{
v___x_35_ = v___x_32_;
v_isShared_36_ = v_isSharedCheck_41_;
goto v_resetjp_34_;
}
else
{
lean_inc(v_val_33_);
lean_dec(v___x_32_);
v___x_35_ = lean_box(0);
v_isShared_36_ = v_isSharedCheck_41_;
goto v_resetjp_34_;
}
v_resetjp_34_:
{
lean_object* v___x_37_; lean_object* v___x_39_; 
v___x_37_ = lean_string_append(v_val_30_, v_val_33_);
lean_dec(v_val_33_);
if (v_isShared_36_ == 0)
{
lean_ctor_set(v___x_35_, 0, v___x_37_);
v___x_39_ = v___x_35_;
goto v_reusejp_38_;
}
else
{
lean_object* v_reuseFailAlloc_40_; 
v_reuseFailAlloc_40_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_40_, 0, v___x_37_);
v___x_39_ = v_reuseFailAlloc_40_;
goto v_reusejp_38_;
}
v_reusejp_38_:
{
return v___x_39_;
}
}
}
else
{
lean_object* v___x_42_; 
lean_dec(v___x_32_);
lean_dec(v_val_30_);
v___x_42_ = lean_box(0);
return v___x_42_;
}
}
else
{
lean_object* v___x_43_; 
lean_dec(v___x_29_);
v___x_43_ = lean_box(0);
return v___x_43_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_getUserHome_x3f___boxed(lean_object* v_a_44_){
_start:
{
lean_object* v_res_45_; 
v_res_45_ = l_Lake_getUserHome_x3f();
return v_res_45_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f(lean_object* v_userHome_x3f_48_){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_50_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___closed__0));
v___x_51_ = lean_io_getenv(v___x_50_);
if (lean_obj_tag(v___x_51_) == 1)
{
lean_object* v_val_52_; lean_object* v___x_54_; uint8_t v_isShared_55_; uint8_t v_isSharedCheck_59_; 
lean_dec(v_userHome_x3f_48_);
v_val_52_ = lean_ctor_get(v___x_51_, 0);
v_isSharedCheck_59_ = !lean_is_exclusive(v___x_51_);
if (v_isSharedCheck_59_ == 0)
{
v___x_54_ = v___x_51_;
v_isShared_55_ = v_isSharedCheck_59_;
goto v_resetjp_53_;
}
else
{
lean_inc(v_val_52_);
lean_dec(v___x_51_);
v___x_54_ = lean_box(0);
v_isShared_55_ = v_isSharedCheck_59_;
goto v_resetjp_53_;
}
v_resetjp_53_:
{
lean_object* v___x_57_; 
if (v_isShared_55_ == 0)
{
v___x_57_ = v___x_54_;
goto v_reusejp_56_;
}
else
{
lean_object* v_reuseFailAlloc_58_; 
v_reuseFailAlloc_58_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_58_, 0, v_val_52_);
v___x_57_ = v_reuseFailAlloc_58_;
goto v_reusejp_56_;
}
v_reusejp_56_:
{
return v___x_57_;
}
}
}
else
{
lean_dec(v___x_51_);
if (lean_obj_tag(v_userHome_x3f_48_) == 1)
{
lean_object* v_val_60_; lean_object* v___x_62_; uint8_t v_isShared_63_; uint8_t v_isSharedCheck_69_; 
v_val_60_ = lean_ctor_get(v_userHome_x3f_48_, 0);
v_isSharedCheck_69_ = !lean_is_exclusive(v_userHome_x3f_48_);
if (v_isSharedCheck_69_ == 0)
{
v___x_62_ = v_userHome_x3f_48_;
v_isShared_63_ = v_isSharedCheck_69_;
goto v_resetjp_61_;
}
else
{
lean_inc(v_val_60_);
lean_dec(v_userHome_x3f_48_);
v___x_62_ = lean_box(0);
v_isShared_63_ = v_isSharedCheck_69_;
goto v_resetjp_61_;
}
v_resetjp_61_:
{
lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_67_; 
v___x_64_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___closed__1));
v___x_65_ = l_System_FilePath_join(v_val_60_, v___x_64_);
if (v_isShared_63_ == 0)
{
lean_ctor_set(v___x_62_, 0, v___x_65_);
v___x_67_ = v___x_62_;
goto v_reusejp_66_;
}
else
{
lean_object* v_reuseFailAlloc_68_; 
v_reuseFailAlloc_68_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_68_, 0, v___x_65_);
v___x_67_ = v_reuseFailAlloc_68_;
goto v_reusejp_66_;
}
v_reusejp_66_:
{
return v___x_67_;
}
}
}
else
{
lean_object* v___x_70_; 
lean_dec(v_userHome_x3f_48_);
v___x_70_ = lean_box(0);
return v___x_70_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___boxed(lean_object* v_userHome_x3f_71_, lean_object* v_a_72_){
_start:
{
lean_object* v_res_73_; 
v_res_73_ = l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f(v_userHome_x3f_71_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l_Lake_getSystemCacheHome_x3f(){
_start:
{
lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_75_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___closed__0));
v___x_76_ = lean_io_getenv(v___x_75_);
if (lean_obj_tag(v___x_76_) == 1)
{
lean_object* v_val_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_84_; 
v_val_77_ = lean_ctor_get(v___x_76_, 0);
v_isSharedCheck_84_ = !lean_is_exclusive(v___x_76_);
if (v_isSharedCheck_84_ == 0)
{
v___x_79_ = v___x_76_;
v_isShared_80_ = v_isSharedCheck_84_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_val_77_);
lean_dec(v___x_76_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_84_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
lean_object* v___x_82_; 
if (v_isShared_80_ == 0)
{
v___x_82_ = v___x_79_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v_val_77_);
v___x_82_ = v_reuseFailAlloc_83_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
return v___x_82_;
}
}
}
else
{
lean_object* v___x_85_; 
lean_dec(v___x_76_);
v___x_85_ = l_Lake_getUserHome_x3f();
if (lean_obj_tag(v___x_85_) == 1)
{
lean_object* v_val_86_; lean_object* v___x_88_; uint8_t v_isShared_89_; uint8_t v_isSharedCheck_95_; 
v_val_86_ = lean_ctor_get(v___x_85_, 0);
v_isSharedCheck_95_ = !lean_is_exclusive(v___x_85_);
if (v_isSharedCheck_95_ == 0)
{
v___x_88_ = v___x_85_;
v_isShared_89_ = v_isSharedCheck_95_;
goto v_resetjp_87_;
}
else
{
lean_inc(v_val_86_);
lean_dec(v___x_85_);
v___x_88_ = lean_box(0);
v_isShared_89_ = v_isSharedCheck_95_;
goto v_resetjp_87_;
}
v_resetjp_87_:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_93_; 
v___x_90_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___closed__1));
v___x_91_ = l_System_FilePath_join(v_val_86_, v___x_90_);
if (v_isShared_89_ == 0)
{
lean_ctor_set(v___x_88_, 0, v___x_91_);
v___x_93_ = v___x_88_;
goto v_reusejp_92_;
}
else
{
lean_object* v_reuseFailAlloc_94_; 
v_reuseFailAlloc_94_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_94_, 0, v___x_91_);
v___x_93_ = v_reuseFailAlloc_94_;
goto v_reusejp_92_;
}
v_reusejp_92_:
{
return v___x_93_;
}
}
}
else
{
lean_object* v___x_96_; 
lean_dec(v___x_85_);
v___x_96_ = lean_box(0);
return v___x_96_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_getSystemCacheHome_x3f___boxed(lean_object* v_a_97_){
_start:
{
lean_object* v_res_98_; 
v_res_98_ = l_Lake_getSystemCacheHome_x3f();
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache(lean_object* v_elan_101_, lean_object* v_toolchain_102_){
_start:
{
lean_object* v_toolchainsDir_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v_toolchainsDir_103_ = lean_ctor_get(v_elan_101_, 3);
lean_inc_ref(v_toolchainsDir_103_);
lean_dec_ref(v_elan_101_);
v___x_104_ = ((lean_object*)(l_Lake_instInhabitedEnv_default___closed__0));
v___x_105_ = lean_unsigned_to_nat(0u);
v___x_106_ = l___private_Lake_Config_InstallPath_0__Lake_toolchain2Dir_go(v_toolchain_102_, v___x_104_, v___x_105_);
v___x_107_ = l_System_FilePath_join(v_toolchainsDir_103_, v___x_106_);
v___x_108_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__0));
v___x_109_ = l_System_FilePath_join(v___x_107_, v___x_108_);
v___x_110_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__1));
v___x_111_ = l_System_FilePath_join(v___x_109_, v___x_110_);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___boxed(lean_object* v_elan_112_, lean_object* v_toolchain_113_){
_start:
{
lean_object* v_res_114_; 
v_res_114_ = l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache(v_elan_112_, v_toolchain_113_);
lean_dec_ref(v_toolchain_113_);
return v_res_114_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache_x3f(lean_object* v_elan_115_, lean_object* v_toolchain_116_){
_start:
{
lean_object* v___x_117_; lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_117_ = lean_string_utf8_byte_size(v_toolchain_116_);
v___x_118_ = lean_unsigned_to_nat(0u);
v___x_119_ = lean_nat_dec_eq(v___x_117_, v___x_118_);
if (v___x_119_ == 0)
{
lean_object* v___x_120_; lean_object* v___x_121_; 
v___x_120_ = l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache(v_elan_115_, v_toolchain_116_);
v___x_121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_121_, 0, v___x_120_);
return v___x_121_;
}
else
{
lean_object* v___x_122_; 
lean_dec_ref(v_elan_115_);
v___x_122_ = lean_box(0);
return v___x_122_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache_x3f___boxed(lean_object* v_elan_123_, lean_object* v_toolchain_124_){
_start:
{
lean_object* v_res_125_; 
v_res_125_ = l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache_x3f(v_elan_123_, v_toolchain_124_);
lean_dec_ref(v_toolchain_124_);
return v_res_125_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_computeToolchain(){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_128_ = ((lean_object*)(l_Lake_Env_computeToolchain___closed__0));
v___x_129_ = lean_io_getenv(v___x_128_);
if (!lean_is_scalar(v___x_129_))
{
lean_object* v_val_131_; 
v_val_131_ = lean_ctor_get(v___x_129_, 0);
lean_inc(v_val_131_);
lean_dec_ref_known(v___x_129_, 1);
return v_val_131_;
}
else
{
lean_object* v___x_130_; 
v___x_130_ = l_Lean_toolchain;
return v___x_130_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_computeToolchain___boxed(lean_object* v_a_132_){
_start:
{
lean_object* v_res_133_; 
v_res_133_ = l_Lake_Env_computeToolchain();
return v_res_133_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f(){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_136_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0));
v___x_137_ = lean_io_getenv(v___x_136_);
if (!lean_is_scalar(v___x_137_))
{
lean_object* v_val_139_; lean_object* v___x_141_; uint8_t v_isShared_142_; uint8_t v_isSharedCheck_150_; 
v_val_139_ = lean_ctor_get(v___x_137_, 0);
v_isSharedCheck_150_ = !lean_is_exclusive(v___x_137_);
if (v_isSharedCheck_150_ == 0)
{
v___x_141_ = v___x_137_;
v_isShared_142_ = v_isSharedCheck_150_;
goto v_resetjp_140_;
}
else
{
lean_inc(v_val_139_);
lean_dec(v___x_137_);
v___x_141_ = lean_box(0);
v_isShared_142_ = v_isSharedCheck_150_;
goto v_resetjp_140_;
}
v_resetjp_140_:
{
lean_object* v___x_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_143_ = lean_string_utf8_byte_size(v_val_139_);
v___x_144_ = lean_unsigned_to_nat(0u);
v___x_145_ = lean_nat_dec_eq(v___x_143_, v___x_144_);
if (v___x_145_ == 0)
{
lean_object* v___x_146_; 
lean_del_object(v___x_141_);
lean_dec(v_val_139_);
v___x_146_ = lean_box(0);
return v___x_146_;
}
else
{
lean_object* v___x_148_; 
if (v_isShared_142_ == 0)
{
v___x_148_ = v___x_141_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v_val_139_);
v___x_148_ = v_reuseFailAlloc_149_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
return v___x_148_;
}
}
}
}
else
{
lean_object* v___x_138_; 
v___x_138_ = lean_box(0);
return v___x_138_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___boxed(lean_object* v_a_151_){
_start:
{
lean_object* v_res_152_; 
v_res_152_ = l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f();
return v_res_152_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_cacheOfSystem_x3f(lean_object* v_cacheHome_x3f_153_){
_start:
{
if (!lean_is_scalar(v_cacheHome_x3f_153_))
{
lean_object* v_val_155_; lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_164_; 
v_val_155_ = lean_ctor_get(v_cacheHome_x3f_153_, 0);
v_isSharedCheck_164_ = !lean_is_exclusive(v_cacheHome_x3f_153_);
if (v_isSharedCheck_164_ == 0)
{
v___x_157_ = v_cacheHome_x3f_153_;
v_isShared_158_ = v_isSharedCheck_164_;
goto v_resetjp_156_;
}
else
{
lean_inc(v_val_155_);
lean_dec(v_cacheHome_x3f_153_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_164_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_162_; 
v___x_159_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__0));
v___x_160_ = l_System_FilePath_join(v_val_155_, v___x_159_);
if (v_isShared_158_ == 0)
{
lean_ctor_set(v___x_157_, 0, v___x_160_);
v___x_162_ = v___x_157_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v___x_160_);
v___x_162_ = v_reuseFailAlloc_163_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
return v___x_162_;
}
}
}
else
{
lean_object* v___x_154_; 
v___x_154_ = lean_box(0);
return v___x_154_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_cacheOfToolchain_x3f(lean_object* v_elan_x3f_165_, lean_object* v_toolchain_166_){
_start:
{
if (!lean_is_scalar(v_elan_x3f_165_))
{
lean_object* v_val_168_; lean_object* v___x_170_; uint8_t v_isShared_171_; uint8_t v_isSharedCheck_180_; 
v_val_168_ = lean_ctor_get(v_elan_x3f_165_, 0);
v_isSharedCheck_180_ = !lean_is_exclusive(v_elan_x3f_165_);
if (v_isSharedCheck_180_ == 0)
{
v___x_170_ = v_elan_x3f_165_;
v_isShared_171_ = v_isSharedCheck_180_;
goto v_resetjp_169_;
}
else
{
lean_inc(v_val_168_);
lean_dec(v_elan_x3f_165_);
v___x_170_ = lean_box(0);
v_isShared_171_ = v_isSharedCheck_180_;
goto v_resetjp_169_;
}
v_resetjp_169_:
{
lean_object* v___x_172_; lean_object* v___x_173_; uint8_t v___x_174_; 
v___x_172_ = lean_string_utf8_byte_size(v_toolchain_166_);
v___x_173_ = lean_unsigned_to_nat(0u);
v___x_174_ = lean_nat_dec_eq(v___x_172_, v___x_173_);
if (v___x_174_ == 0)
{
lean_object* v___x_175_; lean_object* v___x_177_; 
v___x_175_ = l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache(v_val_168_, v_toolchain_166_);
if (v_isShared_171_ == 0)
{
lean_ctor_set(v___x_170_, 0, v___x_175_);
v___x_177_ = v___x_170_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v___x_175_);
v___x_177_ = v_reuseFailAlloc_178_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
return v___x_177_;
}
}
else
{
lean_object* v___x_179_; 
lean_del_object(v___x_170_);
lean_dec(v_val_168_);
v___x_179_ = lean_box(0);
return v___x_179_;
}
}
}
else
{
lean_object* v___x_167_; 
v___x_167_ = lean_box(0);
return v___x_167_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_cacheOfToolchain_x3f___boxed(lean_object* v_elan_x3f_181_, lean_object* v_toolchain_182_){
_start:
{
lean_object* v_res_183_; 
v_res_183_ = l___private_Lake_Config_Env_0__Lake_Env_cacheOfToolchain_x3f(v_elan_x3f_181_, v_toolchain_182_);
lean_dec_ref(v_toolchain_182_);
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_computeCache_x3f(lean_object* v_elan_x3f_184_, lean_object* v_toolchain_185_){
_start:
{
lean_object* v_cache_188_; lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_202_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0));
v___x_203_ = lean_io_getenv(v___x_202_);
if (!lean_is_scalar(v___x_203_))
{
lean_object* v_val_204_; lean_object* v___x_205_; lean_object* v___x_206_; uint8_t v___x_207_; 
v_val_204_ = lean_ctor_get(v___x_203_, 0);
lean_inc(v_val_204_);
lean_dec_ref_known(v___x_203_, 1);
v___x_205_ = lean_string_utf8_byte_size(v_val_204_);
v___x_206_ = lean_unsigned_to_nat(0u);
v___x_207_ = lean_nat_dec_eq(v___x_205_, v___x_206_);
if (v___x_207_ == 0)
{
lean_dec(v_val_204_);
goto v___jp_196_;
}
else
{
lean_dec(v_elan_x3f_184_);
v_cache_188_ = v_val_204_;
goto v___jp_187_;
}
}
else
{
goto v___jp_196_;
}
v___jp_187_:
{
lean_object* v___x_189_; 
v___x_189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_189_, 0, v_cache_188_);
return v___x_189_;
}
v___jp_190_:
{
lean_object* v___x_191_; 
v___x_191_ = l_Lake_getSystemCacheHome_x3f();
if (!lean_is_scalar(v___x_191_))
{
lean_object* v_val_193_; lean_object* v___x_194_; lean_object* v___x_195_; 
v_val_193_ = lean_ctor_get(v___x_191_, 0);
lean_inc(v_val_193_);
lean_dec_ref_known(v___x_191_, 1);
v___x_194_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__0));
v___x_195_ = l_System_FilePath_join(v_val_193_, v___x_194_);
v_cache_188_ = v___x_195_;
goto v___jp_187_;
}
else
{
lean_object* v___x_192_; 
v___x_192_ = lean_box(0);
return v___x_192_;
}
}
v___jp_196_:
{
if (!lean_is_scalar(v_elan_x3f_184_))
{
lean_object* v_val_197_; lean_object* v___x_198_; lean_object* v___x_199_; uint8_t v___x_200_; 
v_val_197_ = lean_ctor_get(v_elan_x3f_184_, 0);
lean_inc(v_val_197_);
lean_dec_ref_known(v_elan_x3f_184_, 1);
v___x_198_ = lean_string_utf8_byte_size(v_toolchain_185_);
v___x_199_ = lean_unsigned_to_nat(0u);
v___x_200_ = lean_nat_dec_eq(v___x_198_, v___x_199_);
if (v___x_200_ == 0)
{
lean_object* v___x_201_; 
v___x_201_ = l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache(v_val_197_, v_toolchain_185_);
v_cache_188_ = v___x_201_;
goto v___jp_187_;
}
else
{
lean_dec(v_val_197_);
goto v___jp_190_;
}
}
else
{
goto v___jp_190_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_computeCache_x3f___boxed(lean_object* v_elan_x3f_208_, lean_object* v_toolchain_209_, lean_object* v_a_210_){
_start:
{
lean_object* v_res_211_; 
v_res_211_ = l_Lake_Env_computeCache_x3f(v_elan_x3f_208_, v_toolchain_209_);
lean_dec_ref(v_toolchain_209_);
return v_res_211_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs(lean_object* v_elan_x3f_212_, lean_object* v_userHome_x3f_213_, lean_object* v_toolchain_214_, lean_object* v_env_215_){
_start:
{
lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_217_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0));
v___x_218_ = lean_io_getenv(v___x_217_);
if (lean_obj_tag(v___x_218_) == 1)
{
lean_object* v_val_265_; lean_object* v___x_267_; uint8_t v_isShared_268_; uint8_t v_isSharedCheck_340_; 
lean_dec(v_userHome_x3f_213_);
lean_dec(v_elan_x3f_212_);
v_val_265_ = lean_ctor_get(v___x_218_, 0);
v_isSharedCheck_340_ = !lean_is_exclusive(v___x_218_);
if (v_isSharedCheck_340_ == 0)
{
v___x_267_ = v___x_218_;
v_isShared_268_ = v_isSharedCheck_340_;
goto v_resetjp_266_;
}
else
{
lean_inc(v_val_265_);
lean_dec(v___x_218_);
v___x_267_ = lean_box(0);
v_isShared_268_ = v_isSharedCheck_340_;
goto v_resetjp_266_;
}
v_resetjp_266_:
{
lean_object* v___x_269_; lean_object* v___x_270_; uint8_t v___x_271_; 
v___x_269_ = lean_string_utf8_byte_size(v_val_265_);
v___x_270_ = lean_unsigned_to_nat(0u);
v___x_271_ = lean_nat_dec_eq(v___x_269_, v___x_270_);
if (v___x_271_ == 0)
{
lean_object* v_lake_272_; lean_object* v_lean_273_; lean_object* v_elan_x3f_274_; lean_object* v_reservoirApiUrl_275_; lean_object* v_githashOverride_276_; lean_object* v_pkgUrlMap_277_; uint8_t v_noCache_278_; uint8_t v_sandbox_279_; uint8_t v_noSandbox_280_; lean_object* v_enableArtifactCache_x3f_281_; lean_object* v_restoreAllArtifacts_x3f_282_; uint8_t v_noSystemCache_283_; lean_object* v_lakeConfig_x3f_284_; lean_object* v_cacheKey_x3f_285_; lean_object* v_cacheSessionToken_x3f_286_; lean_object* v_cacheArtifactEndpoint_x3f_287_; lean_object* v_cacheRevisionEndpoint_x3f_288_; lean_object* v_cacheService_x3f_289_; lean_object* v_initLeanPath_290_; lean_object* v_initLeanSrcPath_291_; lean_object* v_initSharedLibPath_292_; lean_object* v_initPath_293_; lean_object* v_toolchain_294_; lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_305_; 
v_lake_272_ = lean_ctor_get(v_env_215_, 0);
v_lean_273_ = lean_ctor_get(v_env_215_, 1);
v_elan_x3f_274_ = lean_ctor_get(v_env_215_, 2);
v_reservoirApiUrl_275_ = lean_ctor_get(v_env_215_, 3);
v_githashOverride_276_ = lean_ctor_get(v_env_215_, 4);
v_pkgUrlMap_277_ = lean_ctor_get(v_env_215_, 5);
v_noCache_278_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21);
v_sandbox_279_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21 + 1);
v_noSandbox_280_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21 + 2);
v_enableArtifactCache_x3f_281_ = lean_ctor_get(v_env_215_, 6);
v_restoreAllArtifacts_x3f_282_ = lean_ctor_get(v_env_215_, 7);
v_noSystemCache_283_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21 + 3);
v_lakeConfig_x3f_284_ = lean_ctor_get(v_env_215_, 10);
v_cacheKey_x3f_285_ = lean_ctor_get(v_env_215_, 11);
v_cacheSessionToken_x3f_286_ = lean_ctor_get(v_env_215_, 12);
v_cacheArtifactEndpoint_x3f_287_ = lean_ctor_get(v_env_215_, 13);
v_cacheRevisionEndpoint_x3f_288_ = lean_ctor_get(v_env_215_, 14);
v_cacheService_x3f_289_ = lean_ctor_get(v_env_215_, 15);
v_initLeanPath_290_ = lean_ctor_get(v_env_215_, 16);
v_initLeanSrcPath_291_ = lean_ctor_get(v_env_215_, 17);
v_initSharedLibPath_292_ = lean_ctor_get(v_env_215_, 18);
v_initPath_293_ = lean_ctor_get(v_env_215_, 19);
v_toolchain_294_ = lean_ctor_get(v_env_215_, 20);
v_isSharedCheck_305_ = !lean_is_exclusive(v_env_215_);
if (v_isSharedCheck_305_ == 0)
{
lean_object* v_unused_306_; lean_object* v_unused_307_; 
v_unused_306_ = lean_ctor_get(v_env_215_, 9);
lean_dec(v_unused_306_);
v_unused_307_ = lean_ctor_get(v_env_215_, 8);
lean_dec(v_unused_307_);
v___x_296_ = v_env_215_;
v_isShared_297_ = v_isSharedCheck_305_;
goto v_resetjp_295_;
}
else
{
lean_inc(v_toolchain_294_);
lean_inc(v_initPath_293_);
lean_inc(v_initSharedLibPath_292_);
lean_inc(v_initLeanSrcPath_291_);
lean_inc(v_initLeanPath_290_);
lean_inc(v_cacheService_x3f_289_);
lean_inc(v_cacheRevisionEndpoint_x3f_288_);
lean_inc(v_cacheArtifactEndpoint_x3f_287_);
lean_inc(v_cacheSessionToken_x3f_286_);
lean_inc(v_cacheKey_x3f_285_);
lean_inc(v_lakeConfig_x3f_284_);
lean_inc(v_restoreAllArtifacts_x3f_282_);
lean_inc(v_enableArtifactCache_x3f_281_);
lean_inc(v_pkgUrlMap_277_);
lean_inc(v_githashOverride_276_);
lean_inc(v_reservoirApiUrl_275_);
lean_inc(v_elan_x3f_274_);
lean_inc(v_lean_273_);
lean_inc(v_lake_272_);
lean_dec(v_env_215_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_305_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
lean_object* v___x_299_; 
if (v_isShared_268_ == 0)
{
v___x_299_ = v___x_267_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_val_265_);
v___x_299_ = v_reuseFailAlloc_304_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
lean_object* v___x_301_; 
lean_inc_ref(v___x_299_);
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 9, v___x_299_);
lean_ctor_set(v___x_296_, 8, v___x_299_);
v___x_301_ = v___x_296_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(0, 21, 4);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v_lake_272_);
lean_ctor_set(v_reuseFailAlloc_303_, 1, v_lean_273_);
lean_ctor_set(v_reuseFailAlloc_303_, 2, v_elan_x3f_274_);
lean_ctor_set(v_reuseFailAlloc_303_, 3, v_reservoirApiUrl_275_);
lean_ctor_set(v_reuseFailAlloc_303_, 4, v_githashOverride_276_);
lean_ctor_set(v_reuseFailAlloc_303_, 5, v_pkgUrlMap_277_);
lean_ctor_set(v_reuseFailAlloc_303_, 6, v_enableArtifactCache_x3f_281_);
lean_ctor_set(v_reuseFailAlloc_303_, 7, v_restoreAllArtifacts_x3f_282_);
lean_ctor_set(v_reuseFailAlloc_303_, 8, v___x_299_);
lean_ctor_set(v_reuseFailAlloc_303_, 9, v___x_299_);
lean_ctor_set(v_reuseFailAlloc_303_, 10, v_lakeConfig_x3f_284_);
lean_ctor_set(v_reuseFailAlloc_303_, 11, v_cacheKey_x3f_285_);
lean_ctor_set(v_reuseFailAlloc_303_, 12, v_cacheSessionToken_x3f_286_);
lean_ctor_set(v_reuseFailAlloc_303_, 13, v_cacheArtifactEndpoint_x3f_287_);
lean_ctor_set(v_reuseFailAlloc_303_, 14, v_cacheRevisionEndpoint_x3f_288_);
lean_ctor_set(v_reuseFailAlloc_303_, 15, v_cacheService_x3f_289_);
lean_ctor_set(v_reuseFailAlloc_303_, 16, v_initLeanPath_290_);
lean_ctor_set(v_reuseFailAlloc_303_, 17, v_initLeanSrcPath_291_);
lean_ctor_set(v_reuseFailAlloc_303_, 18, v_initSharedLibPath_292_);
lean_ctor_set(v_reuseFailAlloc_303_, 19, v_initPath_293_);
lean_ctor_set(v_reuseFailAlloc_303_, 20, v_toolchain_294_);
lean_ctor_set_uint8(v_reuseFailAlloc_303_, sizeof(void*)*21, v_noCache_278_);
lean_ctor_set_uint8(v_reuseFailAlloc_303_, sizeof(void*)*21 + 1, v_sandbox_279_);
lean_ctor_set_uint8(v_reuseFailAlloc_303_, sizeof(void*)*21 + 2, v_noSandbox_280_);
lean_ctor_set_uint8(v_reuseFailAlloc_303_, sizeof(void*)*21 + 3, v_noSystemCache_283_);
v___x_301_ = v_reuseFailAlloc_303_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
uint8_t v_tag_302_; 
v_tag_302_ = 0;
struct lean_results_1 _res = {v___x_301_, v_tag_302_};
return _res;
}
}
}
}
else
{
lean_object* v_lake_308_; lean_object* v_lean_309_; lean_object* v_elan_x3f_310_; lean_object* v_reservoirApiUrl_311_; lean_object* v_githashOverride_312_; lean_object* v_pkgUrlMap_313_; uint8_t v_noCache_314_; uint8_t v_sandbox_315_; uint8_t v_noSandbox_316_; lean_object* v_enableArtifactCache_x3f_317_; lean_object* v_restoreAllArtifacts_x3f_318_; lean_object* v_lakeCache_x3f_319_; lean_object* v_lakeSystemCache_x3f_320_; lean_object* v_lakeConfig_x3f_321_; lean_object* v_cacheKey_x3f_322_; lean_object* v_cacheSessionToken_x3f_323_; lean_object* v_cacheArtifactEndpoint_x3f_324_; lean_object* v_cacheRevisionEndpoint_x3f_325_; lean_object* v_cacheService_x3f_326_; lean_object* v_initLeanPath_327_; lean_object* v_initLeanSrcPath_328_; lean_object* v_initSharedLibPath_329_; lean_object* v_initPath_330_; lean_object* v_toolchain_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_339_; 
lean_del_object(v___x_267_);
lean_dec(v_val_265_);
v_lake_308_ = lean_ctor_get(v_env_215_, 0);
v_lean_309_ = lean_ctor_get(v_env_215_, 1);
v_elan_x3f_310_ = lean_ctor_get(v_env_215_, 2);
v_reservoirApiUrl_311_ = lean_ctor_get(v_env_215_, 3);
v_githashOverride_312_ = lean_ctor_get(v_env_215_, 4);
v_pkgUrlMap_313_ = lean_ctor_get(v_env_215_, 5);
v_noCache_314_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21);
v_sandbox_315_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21 + 1);
v_noSandbox_316_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21 + 2);
v_enableArtifactCache_x3f_317_ = lean_ctor_get(v_env_215_, 6);
v_restoreAllArtifacts_x3f_318_ = lean_ctor_get(v_env_215_, 7);
v_lakeCache_x3f_319_ = lean_ctor_get(v_env_215_, 8);
v_lakeSystemCache_x3f_320_ = lean_ctor_get(v_env_215_, 9);
v_lakeConfig_x3f_321_ = lean_ctor_get(v_env_215_, 10);
v_cacheKey_x3f_322_ = lean_ctor_get(v_env_215_, 11);
v_cacheSessionToken_x3f_323_ = lean_ctor_get(v_env_215_, 12);
v_cacheArtifactEndpoint_x3f_324_ = lean_ctor_get(v_env_215_, 13);
v_cacheRevisionEndpoint_x3f_325_ = lean_ctor_get(v_env_215_, 14);
v_cacheService_x3f_326_ = lean_ctor_get(v_env_215_, 15);
v_initLeanPath_327_ = lean_ctor_get(v_env_215_, 16);
v_initLeanSrcPath_328_ = lean_ctor_get(v_env_215_, 17);
v_initSharedLibPath_329_ = lean_ctor_get(v_env_215_, 18);
v_initPath_330_ = lean_ctor_get(v_env_215_, 19);
v_toolchain_331_ = lean_ctor_get(v_env_215_, 20);
v_isSharedCheck_339_ = !lean_is_exclusive(v_env_215_);
if (v_isSharedCheck_339_ == 0)
{
v___x_333_ = v_env_215_;
v_isShared_334_ = v_isSharedCheck_339_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_toolchain_331_);
lean_inc(v_initPath_330_);
lean_inc(v_initSharedLibPath_329_);
lean_inc(v_initLeanSrcPath_328_);
lean_inc(v_initLeanPath_327_);
lean_inc(v_cacheService_x3f_326_);
lean_inc(v_cacheRevisionEndpoint_x3f_325_);
lean_inc(v_cacheArtifactEndpoint_x3f_324_);
lean_inc(v_cacheSessionToken_x3f_323_);
lean_inc(v_cacheKey_x3f_322_);
lean_inc(v_lakeConfig_x3f_321_);
lean_inc(v_lakeSystemCache_x3f_320_);
lean_inc(v_lakeCache_x3f_319_);
lean_inc(v_restoreAllArtifacts_x3f_318_);
lean_inc(v_enableArtifactCache_x3f_317_);
lean_inc(v_pkgUrlMap_313_);
lean_inc(v_githashOverride_312_);
lean_inc(v_reservoirApiUrl_311_);
lean_inc(v_elan_x3f_310_);
lean_inc(v_lean_309_);
lean_inc(v_lake_308_);
lean_dec(v_env_215_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_339_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v___x_336_; 
if (v_isShared_334_ == 0)
{
v___x_336_ = v___x_333_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(0, 21, 4);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v_lake_308_);
lean_ctor_set(v_reuseFailAlloc_338_, 1, v_lean_309_);
lean_ctor_set(v_reuseFailAlloc_338_, 2, v_elan_x3f_310_);
lean_ctor_set(v_reuseFailAlloc_338_, 3, v_reservoirApiUrl_311_);
lean_ctor_set(v_reuseFailAlloc_338_, 4, v_githashOverride_312_);
lean_ctor_set(v_reuseFailAlloc_338_, 5, v_pkgUrlMap_313_);
lean_ctor_set(v_reuseFailAlloc_338_, 6, v_enableArtifactCache_x3f_317_);
lean_ctor_set(v_reuseFailAlloc_338_, 7, v_restoreAllArtifacts_x3f_318_);
lean_ctor_set(v_reuseFailAlloc_338_, 8, v_lakeCache_x3f_319_);
lean_ctor_set(v_reuseFailAlloc_338_, 9, v_lakeSystemCache_x3f_320_);
lean_ctor_set(v_reuseFailAlloc_338_, 10, v_lakeConfig_x3f_321_);
lean_ctor_set(v_reuseFailAlloc_338_, 11, v_cacheKey_x3f_322_);
lean_ctor_set(v_reuseFailAlloc_338_, 12, v_cacheSessionToken_x3f_323_);
lean_ctor_set(v_reuseFailAlloc_338_, 13, v_cacheArtifactEndpoint_x3f_324_);
lean_ctor_set(v_reuseFailAlloc_338_, 14, v_cacheRevisionEndpoint_x3f_325_);
lean_ctor_set(v_reuseFailAlloc_338_, 15, v_cacheService_x3f_326_);
lean_ctor_set(v_reuseFailAlloc_338_, 16, v_initLeanPath_327_);
lean_ctor_set(v_reuseFailAlloc_338_, 17, v_initLeanSrcPath_328_);
lean_ctor_set(v_reuseFailAlloc_338_, 18, v_initSharedLibPath_329_);
lean_ctor_set(v_reuseFailAlloc_338_, 19, v_initPath_330_);
lean_ctor_set(v_reuseFailAlloc_338_, 20, v_toolchain_331_);
lean_ctor_set_uint8(v_reuseFailAlloc_338_, sizeof(void*)*21, v_noCache_314_);
lean_ctor_set_uint8(v_reuseFailAlloc_338_, sizeof(void*)*21 + 1, v_sandbox_315_);
lean_ctor_set_uint8(v_reuseFailAlloc_338_, sizeof(void*)*21 + 2, v_noSandbox_316_);
v___x_336_ = v_reuseFailAlloc_338_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
uint8_t v_tag_337_; 
lean_ctor_set_uint8(v___x_336_, sizeof(void*)*21 + 3, v___x_271_);
v_tag_337_ = 0;
struct lean_results_1 _res = {v___x_336_, v_tag_337_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___x_218_);
if (!lean_is_scalar(v_elan_x3f_212_))
{
lean_object* v_val_341_; lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_399_; 
v_val_341_ = lean_ctor_get(v_elan_x3f_212_, 0);
v_isSharedCheck_399_ = !lean_is_exclusive(v_elan_x3f_212_);
if (v_isSharedCheck_399_ == 0)
{
v___x_343_ = v_elan_x3f_212_;
v_isShared_344_ = v_isSharedCheck_399_;
goto v_resetjp_342_;
}
else
{
lean_inc(v_val_341_);
lean_dec(v_elan_x3f_212_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_399_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
lean_object* v___x_345_; lean_object* v___x_346_; uint8_t v___x_347_; 
v___x_345_ = lean_string_utf8_byte_size(v_toolchain_214_);
v___x_346_ = lean_unsigned_to_nat(0u);
v___x_347_ = lean_nat_dec_eq(v___x_345_, v___x_346_);
if (v___x_347_ == 0)
{
lean_object* v___x_348_; lean_object* v___x_350_; 
v___x_348_ = l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache(v_val_341_, v_toolchain_214_);
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 0, v___x_348_);
v___x_350_ = v___x_343_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v___x_348_);
v___x_350_ = v_reuseFailAlloc_398_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
lean_object* v___x_351_; lean_object* v___y_353_; 
v___x_351_ = l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f(v_userHome_x3f_213_);
if (!lean_is_scalar(v___x_351_))
{
lean_object* v_val_388_; lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_397_; 
v_val_388_ = lean_ctor_get(v___x_351_, 0);
v_isSharedCheck_397_ = !lean_is_exclusive(v___x_351_);
if (v_isSharedCheck_397_ == 0)
{
v___x_390_ = v___x_351_;
v_isShared_391_ = v_isSharedCheck_397_;
goto v_resetjp_389_;
}
else
{
lean_inc(v_val_388_);
lean_dec(v___x_351_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_397_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_395_; 
v___x_392_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__0));
v___x_393_ = l_System_FilePath_join(v_val_388_, v___x_392_);
if (v_isShared_391_ == 0)
{
lean_ctor_set(v___x_390_, 0, v___x_393_);
v___x_395_ = v___x_390_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v___x_393_);
v___x_395_ = v_reuseFailAlloc_396_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
v___y_353_ = v___x_395_;
goto v___jp_352_;
}
}
}
else
{
lean_object* v___x_387_; 
v___x_387_ = lean_box(0);
v___y_353_ = v___x_387_;
goto v___jp_352_;
}
v___jp_352_:
{
lean_object* v_lake_354_; lean_object* v_lean_355_; lean_object* v_elan_x3f_356_; lean_object* v_reservoirApiUrl_357_; lean_object* v_githashOverride_358_; lean_object* v_pkgUrlMap_359_; uint8_t v_noCache_360_; uint8_t v_sandbox_361_; uint8_t v_noSandbox_362_; lean_object* v_enableArtifactCache_x3f_363_; lean_object* v_restoreAllArtifacts_x3f_364_; uint8_t v_noSystemCache_365_; lean_object* v_lakeConfig_x3f_366_; lean_object* v_cacheKey_x3f_367_; lean_object* v_cacheSessionToken_x3f_368_; lean_object* v_cacheArtifactEndpoint_x3f_369_; lean_object* v_cacheRevisionEndpoint_x3f_370_; lean_object* v_cacheService_x3f_371_; lean_object* v_initLeanPath_372_; lean_object* v_initLeanSrcPath_373_; lean_object* v_initSharedLibPath_374_; lean_object* v_initPath_375_; lean_object* v_toolchain_376_; lean_object* v___x_378_; uint8_t v_isShared_379_; uint8_t v_isSharedCheck_384_; 
v_lake_354_ = lean_ctor_get(v_env_215_, 0);
v_lean_355_ = lean_ctor_get(v_env_215_, 1);
v_elan_x3f_356_ = lean_ctor_get(v_env_215_, 2);
v_reservoirApiUrl_357_ = lean_ctor_get(v_env_215_, 3);
v_githashOverride_358_ = lean_ctor_get(v_env_215_, 4);
v_pkgUrlMap_359_ = lean_ctor_get(v_env_215_, 5);
v_noCache_360_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21);
v_sandbox_361_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21 + 1);
v_noSandbox_362_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21 + 2);
v_enableArtifactCache_x3f_363_ = lean_ctor_get(v_env_215_, 6);
v_restoreAllArtifacts_x3f_364_ = lean_ctor_get(v_env_215_, 7);
v_noSystemCache_365_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21 + 3);
v_lakeConfig_x3f_366_ = lean_ctor_get(v_env_215_, 10);
v_cacheKey_x3f_367_ = lean_ctor_get(v_env_215_, 11);
v_cacheSessionToken_x3f_368_ = lean_ctor_get(v_env_215_, 12);
v_cacheArtifactEndpoint_x3f_369_ = lean_ctor_get(v_env_215_, 13);
v_cacheRevisionEndpoint_x3f_370_ = lean_ctor_get(v_env_215_, 14);
v_cacheService_x3f_371_ = lean_ctor_get(v_env_215_, 15);
v_initLeanPath_372_ = lean_ctor_get(v_env_215_, 16);
v_initLeanSrcPath_373_ = lean_ctor_get(v_env_215_, 17);
v_initSharedLibPath_374_ = lean_ctor_get(v_env_215_, 18);
v_initPath_375_ = lean_ctor_get(v_env_215_, 19);
v_toolchain_376_ = lean_ctor_get(v_env_215_, 20);
v_isSharedCheck_384_ = !lean_is_exclusive(v_env_215_);
if (v_isSharedCheck_384_ == 0)
{
lean_object* v_unused_385_; lean_object* v_unused_386_; 
v_unused_385_ = lean_ctor_get(v_env_215_, 9);
lean_dec(v_unused_385_);
v_unused_386_ = lean_ctor_get(v_env_215_, 8);
lean_dec(v_unused_386_);
v___x_378_ = v_env_215_;
v_isShared_379_ = v_isSharedCheck_384_;
goto v_resetjp_377_;
}
else
{
lean_inc(v_toolchain_376_);
lean_inc(v_initPath_375_);
lean_inc(v_initSharedLibPath_374_);
lean_inc(v_initLeanSrcPath_373_);
lean_inc(v_initLeanPath_372_);
lean_inc(v_cacheService_x3f_371_);
lean_inc(v_cacheRevisionEndpoint_x3f_370_);
lean_inc(v_cacheArtifactEndpoint_x3f_369_);
lean_inc(v_cacheSessionToken_x3f_368_);
lean_inc(v_cacheKey_x3f_367_);
lean_inc(v_lakeConfig_x3f_366_);
lean_inc(v_restoreAllArtifacts_x3f_364_);
lean_inc(v_enableArtifactCache_x3f_363_);
lean_inc(v_pkgUrlMap_359_);
lean_inc(v_githashOverride_358_);
lean_inc(v_reservoirApiUrl_357_);
lean_inc(v_elan_x3f_356_);
lean_inc(v_lean_355_);
lean_inc(v_lake_354_);
lean_dec(v_env_215_);
v___x_378_ = lean_box(0);
v_isShared_379_ = v_isSharedCheck_384_;
goto v_resetjp_377_;
}
v_resetjp_377_:
{
lean_object* v___x_381_; 
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 9, v___y_353_);
lean_ctor_set(v___x_378_, 8, v___x_350_);
v___x_381_ = v___x_378_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(0, 21, 4);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v_lake_354_);
lean_ctor_set(v_reuseFailAlloc_383_, 1, v_lean_355_);
lean_ctor_set(v_reuseFailAlloc_383_, 2, v_elan_x3f_356_);
lean_ctor_set(v_reuseFailAlloc_383_, 3, v_reservoirApiUrl_357_);
lean_ctor_set(v_reuseFailAlloc_383_, 4, v_githashOverride_358_);
lean_ctor_set(v_reuseFailAlloc_383_, 5, v_pkgUrlMap_359_);
lean_ctor_set(v_reuseFailAlloc_383_, 6, v_enableArtifactCache_x3f_363_);
lean_ctor_set(v_reuseFailAlloc_383_, 7, v_restoreAllArtifacts_x3f_364_);
lean_ctor_set(v_reuseFailAlloc_383_, 8, v___x_350_);
lean_ctor_set(v_reuseFailAlloc_383_, 9, v___y_353_);
lean_ctor_set(v_reuseFailAlloc_383_, 10, v_lakeConfig_x3f_366_);
lean_ctor_set(v_reuseFailAlloc_383_, 11, v_cacheKey_x3f_367_);
lean_ctor_set(v_reuseFailAlloc_383_, 12, v_cacheSessionToken_x3f_368_);
lean_ctor_set(v_reuseFailAlloc_383_, 13, v_cacheArtifactEndpoint_x3f_369_);
lean_ctor_set(v_reuseFailAlloc_383_, 14, v_cacheRevisionEndpoint_x3f_370_);
lean_ctor_set(v_reuseFailAlloc_383_, 15, v_cacheService_x3f_371_);
lean_ctor_set(v_reuseFailAlloc_383_, 16, v_initLeanPath_372_);
lean_ctor_set(v_reuseFailAlloc_383_, 17, v_initLeanSrcPath_373_);
lean_ctor_set(v_reuseFailAlloc_383_, 18, v_initSharedLibPath_374_);
lean_ctor_set(v_reuseFailAlloc_383_, 19, v_initPath_375_);
lean_ctor_set(v_reuseFailAlloc_383_, 20, v_toolchain_376_);
lean_ctor_set_uint8(v_reuseFailAlloc_383_, sizeof(void*)*21, v_noCache_360_);
lean_ctor_set_uint8(v_reuseFailAlloc_383_, sizeof(void*)*21 + 1, v_sandbox_361_);
lean_ctor_set_uint8(v_reuseFailAlloc_383_, sizeof(void*)*21 + 2, v_noSandbox_362_);
lean_ctor_set_uint8(v_reuseFailAlloc_383_, sizeof(void*)*21 + 3, v_noSystemCache_365_);
v___x_381_ = v_reuseFailAlloc_383_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
uint8_t v_tag_382_; 
v_tag_382_ = 0;
struct lean_results_1 _res = {v___x_381_, v_tag_382_};
return _res;
}
}
}
}
}
else
{
lean_del_object(v___x_343_);
lean_dec(v_val_341_);
goto v___jp_219_;
}
}
}
else
{
goto v___jp_219_;
}
}
v___jp_219_:
{
lean_object* v___x_220_; 
v___x_220_ = l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f(v_userHome_x3f_213_);
if (!lean_is_scalar(v___x_220_))
{
lean_object* v_val_222_; lean_object* v___x_224_; uint8_t v_isShared_225_; uint8_t v_isSharedCheck_264_; 
v_val_222_ = lean_ctor_get(v___x_220_, 0);
v_isSharedCheck_264_ = !lean_is_exclusive(v___x_220_);
if (v_isSharedCheck_264_ == 0)
{
v___x_224_ = v___x_220_;
v_isShared_225_ = v_isSharedCheck_264_;
goto v_resetjp_223_;
}
else
{
lean_inc(v_val_222_);
lean_dec(v___x_220_);
v___x_224_ = lean_box(0);
v_isShared_225_ = v_isSharedCheck_264_;
goto v_resetjp_223_;
}
v_resetjp_223_:
{
lean_object* v_lake_226_; lean_object* v_lean_227_; lean_object* v_elan_x3f_228_; lean_object* v_reservoirApiUrl_229_; lean_object* v_githashOverride_230_; lean_object* v_pkgUrlMap_231_; uint8_t v_noCache_232_; uint8_t v_sandbox_233_; uint8_t v_noSandbox_234_; lean_object* v_enableArtifactCache_x3f_235_; lean_object* v_restoreAllArtifacts_x3f_236_; uint8_t v_noSystemCache_237_; lean_object* v_lakeConfig_x3f_238_; lean_object* v_cacheKey_x3f_239_; lean_object* v_cacheSessionToken_x3f_240_; lean_object* v_cacheArtifactEndpoint_x3f_241_; lean_object* v_cacheRevisionEndpoint_x3f_242_; lean_object* v_cacheService_x3f_243_; lean_object* v_initLeanPath_244_; lean_object* v_initLeanSrcPath_245_; lean_object* v_initSharedLibPath_246_; lean_object* v_initPath_247_; lean_object* v_toolchain_248_; lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_261_; 
v_lake_226_ = lean_ctor_get(v_env_215_, 0);
v_lean_227_ = lean_ctor_get(v_env_215_, 1);
v_elan_x3f_228_ = lean_ctor_get(v_env_215_, 2);
v_reservoirApiUrl_229_ = lean_ctor_get(v_env_215_, 3);
v_githashOverride_230_ = lean_ctor_get(v_env_215_, 4);
v_pkgUrlMap_231_ = lean_ctor_get(v_env_215_, 5);
v_noCache_232_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21);
v_sandbox_233_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21 + 1);
v_noSandbox_234_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21 + 2);
v_enableArtifactCache_x3f_235_ = lean_ctor_get(v_env_215_, 6);
v_restoreAllArtifacts_x3f_236_ = lean_ctor_get(v_env_215_, 7);
v_noSystemCache_237_ = lean_ctor_get_uint8(v_env_215_, sizeof(void*)*21 + 3);
v_lakeConfig_x3f_238_ = lean_ctor_get(v_env_215_, 10);
v_cacheKey_x3f_239_ = lean_ctor_get(v_env_215_, 11);
v_cacheSessionToken_x3f_240_ = lean_ctor_get(v_env_215_, 12);
v_cacheArtifactEndpoint_x3f_241_ = lean_ctor_get(v_env_215_, 13);
v_cacheRevisionEndpoint_x3f_242_ = lean_ctor_get(v_env_215_, 14);
v_cacheService_x3f_243_ = lean_ctor_get(v_env_215_, 15);
v_initLeanPath_244_ = lean_ctor_get(v_env_215_, 16);
v_initLeanSrcPath_245_ = lean_ctor_get(v_env_215_, 17);
v_initSharedLibPath_246_ = lean_ctor_get(v_env_215_, 18);
v_initPath_247_ = lean_ctor_get(v_env_215_, 19);
v_toolchain_248_ = lean_ctor_get(v_env_215_, 20);
v_isSharedCheck_261_ = !lean_is_exclusive(v_env_215_);
if (v_isSharedCheck_261_ == 0)
{
lean_object* v_unused_262_; lean_object* v_unused_263_; 
v_unused_262_ = lean_ctor_get(v_env_215_, 9);
lean_dec(v_unused_262_);
v_unused_263_ = lean_ctor_get(v_env_215_, 8);
lean_dec(v_unused_263_);
v___x_250_ = v_env_215_;
v_isShared_251_ = v_isSharedCheck_261_;
goto v_resetjp_249_;
}
else
{
lean_inc(v_toolchain_248_);
lean_inc(v_initPath_247_);
lean_inc(v_initSharedLibPath_246_);
lean_inc(v_initLeanSrcPath_245_);
lean_inc(v_initLeanPath_244_);
lean_inc(v_cacheService_x3f_243_);
lean_inc(v_cacheRevisionEndpoint_x3f_242_);
lean_inc(v_cacheArtifactEndpoint_x3f_241_);
lean_inc(v_cacheSessionToken_x3f_240_);
lean_inc(v_cacheKey_x3f_239_);
lean_inc(v_lakeConfig_x3f_238_);
lean_inc(v_restoreAllArtifacts_x3f_236_);
lean_inc(v_enableArtifactCache_x3f_235_);
lean_inc(v_pkgUrlMap_231_);
lean_inc(v_githashOverride_230_);
lean_inc(v_reservoirApiUrl_229_);
lean_inc(v_elan_x3f_228_);
lean_inc(v_lean_227_);
lean_inc(v_lake_226_);
lean_dec(v_env_215_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_261_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_255_; 
v___x_252_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__0));
v___x_253_ = l_System_FilePath_join(v_val_222_, v___x_252_);
if (v_isShared_225_ == 0)
{
lean_ctor_set(v___x_224_, 0, v___x_253_);
v___x_255_ = v___x_224_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v___x_253_);
v___x_255_ = v_reuseFailAlloc_260_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
lean_object* v___x_257_; 
lean_inc_ref(v___x_255_);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 9, v___x_255_);
lean_ctor_set(v___x_250_, 8, v___x_255_);
v___x_257_ = v___x_250_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 21, 4);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v_lake_226_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v_lean_227_);
lean_ctor_set(v_reuseFailAlloc_259_, 2, v_elan_x3f_228_);
lean_ctor_set(v_reuseFailAlloc_259_, 3, v_reservoirApiUrl_229_);
lean_ctor_set(v_reuseFailAlloc_259_, 4, v_githashOverride_230_);
lean_ctor_set(v_reuseFailAlloc_259_, 5, v_pkgUrlMap_231_);
lean_ctor_set(v_reuseFailAlloc_259_, 6, v_enableArtifactCache_x3f_235_);
lean_ctor_set(v_reuseFailAlloc_259_, 7, v_restoreAllArtifacts_x3f_236_);
lean_ctor_set(v_reuseFailAlloc_259_, 8, v___x_255_);
lean_ctor_set(v_reuseFailAlloc_259_, 9, v___x_255_);
lean_ctor_set(v_reuseFailAlloc_259_, 10, v_lakeConfig_x3f_238_);
lean_ctor_set(v_reuseFailAlloc_259_, 11, v_cacheKey_x3f_239_);
lean_ctor_set(v_reuseFailAlloc_259_, 12, v_cacheSessionToken_x3f_240_);
lean_ctor_set(v_reuseFailAlloc_259_, 13, v_cacheArtifactEndpoint_x3f_241_);
lean_ctor_set(v_reuseFailAlloc_259_, 14, v_cacheRevisionEndpoint_x3f_242_);
lean_ctor_set(v_reuseFailAlloc_259_, 15, v_cacheService_x3f_243_);
lean_ctor_set(v_reuseFailAlloc_259_, 16, v_initLeanPath_244_);
lean_ctor_set(v_reuseFailAlloc_259_, 17, v_initLeanSrcPath_245_);
lean_ctor_set(v_reuseFailAlloc_259_, 18, v_initSharedLibPath_246_);
lean_ctor_set(v_reuseFailAlloc_259_, 19, v_initPath_247_);
lean_ctor_set(v_reuseFailAlloc_259_, 20, v_toolchain_248_);
lean_ctor_set_uint8(v_reuseFailAlloc_259_, sizeof(void*)*21, v_noCache_232_);
lean_ctor_set_uint8(v_reuseFailAlloc_259_, sizeof(void*)*21 + 1, v_sandbox_233_);
lean_ctor_set_uint8(v_reuseFailAlloc_259_, sizeof(void*)*21 + 2, v_noSandbox_234_);
lean_ctor_set_uint8(v_reuseFailAlloc_259_, sizeof(void*)*21 + 3, v_noSystemCache_237_);
v___x_257_ = v_reuseFailAlloc_259_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
uint8_t v_tag_258_; 
v_tag_258_ = 0;
struct lean_results_1 _res = {v___x_257_, v_tag_258_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_221_; 
v_tag_221_ = 0;
struct lean_results_1 _res = {v_env_215_, v_tag_221_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs___boxed(lean_object* v_elan_x3f_400_, lean_object* v_userHome_x3f_401_, lean_object* v_toolchain_402_, lean_object* v_env_403_, lean_object* v_a_404_){
_start:
{
lean_object* v_res_405_; 
{
struct lean_results_1 _res = l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs(v_elan_x3f_400_, v_userHome_x3f_401_, v_toolchain_402_, v_env_403_);
v_res_405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_405_, 0, _res.v0);
}
lean_dec_ref(v_toolchain_402_);
return v_res_405_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0(lean_object* v_init_409_, lean_object* v_x_410_){
_start:
{
if (!lean_is_scalar(v_x_410_))
{
lean_object* v_k_411_; lean_object* v_v_412_; lean_object* v_l_413_; lean_object* v_r_414_; lean_object* v___y_415_; uint8_t v___y_416_; 
v_k_411_ = lean_ctor_get(v_x_410_, 1);
lean_inc(v_k_411_);
v_v_412_ = lean_ctor_get(v_x_410_, 2);
lean_inc(v_v_412_);
v_l_413_ = lean_ctor_get(v_x_410_, 3);
lean_inc(v_l_413_);
v_r_414_ = lean_ctor_get(v_x_410_, 4);
lean_inc(v_r_414_);
lean_dec_ref_known(v_x_410_, 5);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0(v_init_409_, v_l_413_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
if (v___y_416_ == 0)
{
lean_dec(v_r_414_);
lean_dec(v_v_412_);
lean_dec(v_k_411_);
struct lean_results_1 _res = {v___y_415_, v___y_416_};
return _res;
}
else
{
lean_object* v___x_417_; uint8_t v___x_418_; 
v___x_417_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__0));
v___x_418_ = lean_string_dec_eq(v_k_411_, v___x_417_);
if (v___x_418_ == 0)
{
lean_object* v_n_419_; uint8_t v___x_420_; 
lean_inc(v_k_411_);
v_n_419_ = l_String_toName(v_k_411_);
v___x_420_ = l_Lean_Name_isAnonymous(v_n_419_);
if (v___x_420_ == 0)
{
lean_object* v___y_421_; uint8_t v___y_422_; 
lean_dec(v_k_411_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_v_412_);
v___y_421_ = _res.v0;
v___y_422_ = _res.v1;
}
lean_dec(v_v_412_);
if (v___y_422_ == 0)
{
uint8_t v_tag_423_; 
lean_dec(v_n_419_);
lean_dec(v___y_415_);
lean_dec(v_r_414_);
v_tag_423_ = 0;
struct lean_results_1 _res = {v___y_421_, v_tag_423_};
return _res;
}
else
{
lean_object* v___x_424_; 
v___x_424_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_n_419_, v___y_421_, v___y_415_);
v_init_409_ = v___x_424_;
v_x_410_ = v_r_414_;
goto _start;
}
}
else
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; uint8_t v_tag_431_; 
lean_dec(v_n_419_);
lean_dec(v___y_415_);
lean_dec(v_r_414_);
lean_dec(v_v_412_);
v___x_427_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__1));
v___x_428_ = lean_string_append(v___x_427_, v_k_411_);
lean_dec(v_k_411_);
v___x_429_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__2));
v___x_430_ = lean_string_append(v___x_428_, v___x_429_);
v_tag_431_ = 0;
struct lean_results_1 _res = {v___x_430_, v_tag_431_};
return _res;
}
}
else
{
lean_object* v___y_432_; uint8_t v___y_433_; 
lean_dec(v_k_411_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_v_412_);
v___y_432_ = _res.v0;
v___y_433_ = _res.v1;
}
lean_dec(v_v_412_);
if (v___y_433_ == 0)
{
uint8_t v_tag_434_; 
lean_dec(v___y_415_);
lean_dec(v_r_414_);
v_tag_434_ = 0;
struct lean_results_1 _res = {v___y_432_, v_tag_434_};
return _res;
}
else
{
lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_435_ = lean_box(0);
v___x_436_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_435_, v___y_432_, v___y_415_);
v_init_409_ = v___x_436_;
v_x_410_ = v_r_414_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_439_; 
v_tag_439_ = 1;
struct lean_results_1 _res = {v_init_409_, v_tag_439_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___boxed(lean_object* v_init_440_, lean_object* v_x_441_){
_start:
{
lean_object* v_res_442_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0(v_init_440_, v_x_441_);
v_res_442_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_442_, 0, _res.v0);
}
return v_res_442_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0(lean_object* v_x_444_){
_start:
{
if (lean_obj_tag(v_x_444_) == 5)
{
lean_object* v_kvPairs_445_; lean_object* v___x_446_; 
v_kvPairs_445_ = lean_ctor_get(v_x_444_, 0);
lean_inc(v_kvPairs_445_);
lean_dec_ref_known(v_x_444_, 1);
v___x_446_ = lean_box(1);
return l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0(v___x_446_, v_kvPairs_445_);
}
else
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; uint8_t v_tag_455_; 
v___x_449_ = ((lean_object*)(l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0___closed__0));
v___x_450_ = lean_unsigned_to_nat(80u);
v___x_451_ = l_Lean_Json_pretty(v_x_444_, v___x_450_);
v___x_452_ = lean_string_append(v___x_449_, v___x_451_);
lean_dec_ref(v___x_451_);
v___x_453_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__2));
v___x_454_ = lean_string_append(v___x_452_, v___x_453_);
v_tag_455_ = 0;
struct lean_results_1 _res = {v___x_454_, v_tag_455_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0___boxed(lean_object* v_x_456_){
_start:
{
lean_object* v_res_457_; 
{
struct lean_results_1 _res = l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0(v_x_456_);
v_res_457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_457_, 0, _res.v0);
}
return v_res_457_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap(){
_start:
{
lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v_a_464_; 
v___x_461_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__0));
v___x_462_ = lean_io_getenv(v___x_461_);
if (lean_obj_tag(v___x_462_) == 1)
{
lean_object* v_val_468_; lean_object* v___y_469_; uint8_t v___y_470_; 
v_val_468_ = lean_ctor_get(v___x_462_, 0);
lean_inc(v_val_468_);
lean_dec_ref_known(v___x_462_, 1);
{
struct lean_results_1 _res = l_Lean_Json_parse(v_val_468_);
v___y_469_ = _res.v0;
v___y_470_ = _res.v1;
}
if (v___y_470_ == 0)
{
v_a_464_ = v___y_469_;
goto v___jp_463_;
}
else
{
lean_object* v___y_471_; uint8_t v___y_472_; 
{
struct lean_results_1 _res = l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0(v___y_469_);
v___y_471_ = _res.v0;
v___y_472_ = _res.v1;
}
if (v___y_472_ == 0)
{
v_a_464_ = v___y_471_;
goto v___jp_463_;
}
else
{
uint8_t v_tag_473_; 
v_tag_473_ = 0;
struct lean_results_1 _res = {v___y_471_, v_tag_473_};
return _res;
}
}
}
else
{
lean_object* v___x_474_; uint8_t v_tag_475_; 
lean_dec(v___x_462_);
v___x_474_ = lean_box(1);
v_tag_475_ = 0;
struct lean_results_1 _res = {v___x_474_, v_tag_475_};
return _res;
}
v___jp_463_:
{
lean_object* v___x_465_; lean_object* v___x_466_; uint8_t v_tag_467_; 
v___x_465_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__1));
v___x_466_ = lean_string_append(v___x_465_, v_a_464_);
lean_dec_ref(v_a_464_);
v_tag_467_ = 1;
struct lean_results_1 _res = {v___x_466_, v_tag_467_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___boxed(lean_object* v_a_476_){
_start:
{
lean_object* v_res_477_; 
{
struct lean_results_1 _res = l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap();
v_res_477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_477_, 0, _res.v0);
}
return v_res_477_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(lean_object* v_url_478_){
_start:
{
uint32_t v___y_480_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_491_ = lean_unsigned_to_nat(0u);
v___x_492_ = lean_string_utf8_byte_size(v_url_478_);
lean_inc_ref(v_url_478_);
v___x_493_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_493_, 0, v_url_478_);
lean_ctor_set(v___x_493_, 1, v___x_491_);
lean_ctor_set(v___x_493_, 2, v___x_492_);
v___x_494_ = l_String_Slice_Pos_prev_x3f(v___x_493_, v___x_492_);
lean_dec_ref_known(v___x_493_, 3);
if (!lean_is_scalar(v___x_494_))
{
lean_object* v_val_495_; uint8_t v_decide_496_; 
v_val_495_ = lean_ctor_get(v___x_494_, 0);
lean_inc(v_val_495_);
lean_dec_ref_known(v___x_494_, 1);
v_decide_496_ = lean_nat_dec_eq(v_val_495_, v___x_492_);
if (v_decide_496_ == 0)
{
uint32_t v___x_497_; 
v___x_497_ = lean_string_utf8_get_fast(v_url_478_, v_val_495_);
lean_dec(v_val_495_);
v___y_480_ = v___x_497_;
goto v___jp_479_;
}
else
{
lean_dec(v_val_495_);
goto v___jp_489_;
}
}
else
{
goto v___jp_489_;
}
v___jp_479_:
{
uint32_t v___x_481_; uint8_t v___x_482_; 
v___x_481_ = 47;
v___x_482_ = lean_uint32_dec_eq(v___y_480_, v___x_481_);
if (v___x_482_ == 0)
{
return v_url_478_;
}
else
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_483_ = lean_unsigned_to_nat(1u);
v___x_484_ = lean_unsigned_to_nat(0u);
v___x_485_ = lean_string_utf8_byte_size(v_url_478_);
lean_inc_ref(v_url_478_);
v___x_486_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_486_, 0, v_url_478_);
lean_ctor_set(v___x_486_, 1, v___x_484_);
lean_ctor_set(v___x_486_, 2, v___x_485_);
v___x_487_ = l_String_Slice_Pos_prevn(v___x_486_, v___x_485_, v___x_483_);
lean_dec_ref_known(v___x_486_, 3);
v___x_488_ = lean_string_utf8_extract_fast(v_url_478_, v___x_484_, v___x_487_);
lean_dec(v___x_487_);
lean_dec_ref(v_url_478_);
return v___x_488_;
}
}
v___jp_489_:
{
uint32_t v___x_490_; 
v___x_490_ = 65;
v___y_480_ = v___x_490_;
goto v___jp_479_;
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lake_Env_compute_spec__0(lean_object* v_x_498_, lean_object* v_x_499_){
_start:
{
if (!lean_is_scalar(v_x_498_))
{
if (!lean_is_scalar(v_x_499_))
{
lean_object* v_val_503_; lean_object* v_val_504_; uint8_t v___x_505_; 
v_val_503_ = lean_ctor_get(v_x_498_, 0);
v_val_504_ = lean_ctor_get(v_x_499_, 0);
v___x_505_ = lean_string_dec_eq(v_val_503_, v_val_504_);
return v___x_505_;
}
else
{
uint8_t v___x_502_; 
v___x_502_ = 0;
return v___x_502_;
}
}
else
{
if (!lean_is_scalar(v_x_499_))
{
uint8_t v___x_501_; 
v___x_501_ = 0;
return v___x_501_;
}
else
{
uint8_t v___x_500_; 
v___x_500_ = 1;
return v___x_500_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lake_Env_compute_spec__0___boxed(lean_object* v_x_506_, lean_object* v_x_507_){
_start:
{
uint8_t v_res_508_; lean_object* v_r_509_; 
v_res_508_ = l_instBEqOption_beq___at___00Lake_Env_compute_spec__0(v_x_506_, v_x_507_);
lean_dec(v_x_507_);
lean_dec(v_x_506_);
v_r_509_ = lean_box(v_res_508_);
return v_r_509_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Env_compute(lean_object* v_lake_534_, lean_object* v_lean_535_, lean_object* v_elan_x3f_536_, lean_object* v_noCache_537_){
_start:
{
lean_object* v___y_540_; lean_object* v___y_541_; uint8_t v___y_542_; lean_object* v___y_543_; lean_object* v___y_544_; uint8_t v___y_545_; lean_object* v___y_546_; lean_object* v___y_547_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; uint8_t v___y_551_; lean_object* v___y_552_; lean_object* v___y_553_; lean_object* v___y_554_; lean_object* v___y_555_; lean_object* v___y_556_; lean_object* v___y_557_; lean_object* v___y_558_; uint8_t v___y_559_; lean_object* v___y_560_; lean_object* v___y_561_; lean_object* v___y_566_; lean_object* v___y_567_; lean_object* v___y_568_; uint8_t v___y_569_; lean_object* v___y_570_; lean_object* v___y_571_; uint8_t v___y_572_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_575_; lean_object* v___y_576_; lean_object* v___y_577_; uint8_t v___y_578_; lean_object* v___y_579_; lean_object* v___y_580_; lean_object* v___y_581_; lean_object* v___y_582_; lean_object* v___y_583_; lean_object* v___y_584_; uint8_t v___y_585_; lean_object* v___y_586_; lean_object* v___y_587_; lean_object* v___y_606_; lean_object* v___y_607_; lean_object* v___y_608_; uint8_t v___y_609_; lean_object* v___y_610_; lean_object* v___y_611_; uint8_t v___y_612_; lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v___y_615_; lean_object* v___y_616_; lean_object* v___y_617_; uint8_t v___y_618_; lean_object* v___y_619_; lean_object* v___y_620_; lean_object* v___y_621_; lean_object* v___y_622_; lean_object* v___y_623_; lean_object* v___y_624_; uint8_t v___y_625_; lean_object* v___y_626_; lean_object* v___y_627_; lean_object* v___y_638_; lean_object* v___y_639_; lean_object* v___y_640_; lean_object* v___y_641_; uint8_t v___y_642_; lean_object* v___y_643_; lean_object* v___y_644_; uint8_t v___y_645_; lean_object* v___y_646_; lean_object* v___y_647_; lean_object* v___y_648_; lean_object* v___y_649_; uint8_t v___y_650_; lean_object* v___y_651_; lean_object* v___y_652_; lean_object* v___y_653_; lean_object* v___y_654_; lean_object* v___y_655_; lean_object* v___y_656_; uint8_t v___y_657_; lean_object* v___y_658_; lean_object* v___y_659_; lean_object* v___y_670_; lean_object* v___y_671_; lean_object* v___y_672_; lean_object* v___y_673_; uint8_t v___y_674_; lean_object* v___y_675_; lean_object* v___y_676_; uint8_t v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_680_; uint8_t v___y_681_; lean_object* v___y_682_; lean_object* v___y_683_; lean_object* v___y_684_; lean_object* v___y_685_; lean_object* v___y_686_; lean_object* v___y_687_; uint8_t v___y_688_; lean_object* v___y_689_; lean_object* v___y_690_; lean_object* v___y_691_; lean_object* v___y_712_; lean_object* v___y_713_; lean_object* v___y_714_; lean_object* v___y_715_; uint8_t v___y_716_; lean_object* v___y_717_; lean_object* v___y_718_; uint8_t v___y_719_; lean_object* v___y_720_; lean_object* v___y_721_; lean_object* v___y_722_; lean_object* v___y_723_; uint8_t v___y_724_; lean_object* v___y_725_; lean_object* v___y_726_; lean_object* v___y_727_; lean_object* v___y_728_; lean_object* v___y_729_; uint8_t v___y_730_; lean_object* v___y_731_; lean_object* v___y_732_; lean_object* v___y_733_; lean_object* v___y_751_; lean_object* v___y_752_; lean_object* v___y_753_; lean_object* v___y_754_; uint8_t v___y_755_; lean_object* v___y_756_; lean_object* v___y_757_; uint8_t v___y_758_; lean_object* v___y_759_; lean_object* v___y_760_; lean_object* v___y_761_; uint8_t v___y_762_; lean_object* v___y_763_; lean_object* v___y_764_; lean_object* v___y_765_; lean_object* v___y_766_; lean_object* v___y_767_; lean_object* v___y_768_; uint8_t v___y_769_; lean_object* v___y_770_; lean_object* v___y_771_; lean_object* v_val_772_; lean_object* v___y_775_; lean_object* v___y_776_; lean_object* v___y_777_; uint8_t v___y_778_; lean_object* v___y_779_; lean_object* v___y_780_; lean_object* v___y_781_; lean_object* v___y_782_; lean_object* v___y_783_; lean_object* v___y_784_; uint8_t v___y_785_; lean_object* v___y_786_; lean_object* v___y_787_; lean_object* v___y_788_; lean_object* v___y_789_; lean_object* v___y_790_; uint8_t v___y_791_; lean_object* v___y_792_; lean_object* v___y_793_; lean_object* v___y_794_; lean_object* v___y_804_; lean_object* v___y_805_; lean_object* v___y_806_; uint8_t v___y_807_; lean_object* v___y_808_; lean_object* v___y_809_; lean_object* v___y_810_; lean_object* v___y_811_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; uint8_t v___y_815_; lean_object* v___y_816_; lean_object* v___y_817_; lean_object* v___y_818_; lean_object* v___y_819_; uint8_t v___y_820_; lean_object* v___y_821_; lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___y_828_; lean_object* v___y_829_; lean_object* v___y_830_; lean_object* v___y_831_; lean_object* v___y_832_; lean_object* v___y_833_; lean_object* v___y_834_; lean_object* v___y_835_; lean_object* v___y_836_; lean_object* v___y_837_; lean_object* v___y_838_; lean_object* v___y_839_; lean_object* v___y_840_; lean_object* v___y_841_; lean_object* v___y_842_; lean_object* v___y_843_; lean_object* v___y_844_; lean_object* v___y_845_; lean_object* v___y_846_; uint8_t v___y_847_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_859_; lean_object* v___y_860_; lean_object* v___y_861_; lean_object* v___y_862_; lean_object* v___y_863_; lean_object* v___y_864_; lean_object* v___y_865_; lean_object* v___y_866_; lean_object* v___y_867_; lean_object* v___y_868_; lean_object* v___y_869_; lean_object* v___y_870_; lean_object* v___y_871_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; lean_object* v___y_879_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v___y_884_; lean_object* v___y_885_; lean_object* v___y_886_; lean_object* v___y_887_; lean_object* v___y_888_; lean_object* v___y_889_; lean_object* v___y_890_; lean_object* v___y_891_; lean_object* v___y_892_; lean_object* v___y_893_; lean_object* v___y_894_; lean_object* v___y_895_; lean_object* v___y_903_; lean_object* v___y_904_; lean_object* v___y_905_; lean_object* v_a_906_; lean_object* v_a_942_; lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_954_ = ((lean_object*)(l_Lake_Env_compute___closed__21));
v___x_955_ = lean_io_getenv(v___x_954_);
if (lean_obj_tag(v___x_955_) == 1)
{
lean_object* v_val_956_; lean_object* v___x_957_; 
v_val_956_ = lean_ctor_get(v___x_955_, 0);
lean_inc(v_val_956_);
lean_dec_ref_known(v___x_955_, 1);
v___x_957_ = l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(v_val_956_);
v_a_942_ = v___x_957_;
goto v___jp_941_;
}
else
{
lean_object* v___x_958_; 
lean_dec(v___x_955_);
v___x_958_ = ((lean_object*)(l_Lake_Env_compute___closed__22));
v_a_942_ = v___x_958_;
goto v___jp_941_;
}
v___jp_539_:
{
lean_object* v___x_562_; lean_object* v___y_563_; uint8_t v___y_564_; 
lean_inc_ref(v___y_540_);
lean_inc_n(v___y_541_, 2);
lean_inc(v_elan_x3f_536_);
v___x_562_ = lean_alloc_ctor(0, 21, 4);
lean_ctor_set(v___x_562_, 0, v_lake_534_);
lean_ctor_set(v___x_562_, 1, v_lean_535_);
lean_ctor_set(v___x_562_, 2, v_elan_x3f_536_);
lean_ctor_set(v___x_562_, 3, v___y_560_);
lean_ctor_set(v___x_562_, 4, v___y_552_);
lean_ctor_set(v___x_562_, 5, v___y_546_);
lean_ctor_set(v___x_562_, 6, v___y_553_);
lean_ctor_set(v___x_562_, 7, v___y_547_);
lean_ctor_set(v___x_562_, 8, v___y_541_);
lean_ctor_set(v___x_562_, 9, v___y_541_);
lean_ctor_set(v___x_562_, 10, v___y_556_);
lean_ctor_set(v___x_562_, 11, v___y_558_);
lean_ctor_set(v___x_562_, 12, v___y_549_);
lean_ctor_set(v___x_562_, 13, v___y_544_);
lean_ctor_set(v___x_562_, 14, v___y_555_);
lean_ctor_set(v___x_562_, 15, v___y_561_);
lean_ctor_set(v___x_562_, 16, v___y_554_);
lean_ctor_set(v___x_562_, 17, v___y_543_);
lean_ctor_set(v___x_562_, 18, v___y_548_);
lean_ctor_set(v___x_562_, 19, v___y_550_);
lean_ctor_set(v___x_562_, 20, v___y_540_);
lean_ctor_set_uint8(v___x_562_, sizeof(void*)*21, v___y_542_);
lean_ctor_set_uint8(v___x_562_, sizeof(void*)*21 + 1, v___y_559_);
lean_ctor_set_uint8(v___x_562_, sizeof(void*)*21 + 2, v___y_551_);
lean_ctor_set_uint8(v___x_562_, sizeof(void*)*21 + 3, v___y_545_);
{
struct lean_results_1 _res = l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs(v_elan_x3f_536_, v___y_557_, v___y_540_, v___x_562_);
v___y_563_ = _res.v0;
v___y_564_ = _res.v1;
}
lean_dec_ref(v___y_540_);
struct lean_results_1 _res = {v___y_563_, v___y_564_};
return _res;
}
v___jp_565_:
{
if (!lean_is_scalar(v___y_566_))
{
lean_object* v_val_589_; lean_object* v___x_591_; uint8_t v_isShared_592_; uint8_t v_isSharedCheck_604_; 
v_val_589_ = lean_ctor_get(v___y_566_, 0);
v_isSharedCheck_604_ = !lean_is_exclusive(v___y_566_);
if (v_isSharedCheck_604_ == 0)
{
v___x_591_ = v___y_566_;
v_isShared_592_ = v_isSharedCheck_604_;
goto v_resetjp_590_;
}
else
{
lean_inc(v_val_589_);
lean_dec(v___y_566_);
v___x_591_ = lean_box(0);
v_isShared_592_ = v_isSharedCheck_604_;
goto v_resetjp_590_;
}
v_resetjp_590_:
{
lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v_str_597_; lean_object* v_startInclusive_598_; lean_object* v_endExclusive_599_; lean_object* v___x_600_; lean_object* v___x_602_; 
v___x_593_ = lean_unsigned_to_nat(0u);
v___x_594_ = lean_string_utf8_byte_size(v_val_589_);
v___x_595_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_595_, 0, v_val_589_);
lean_ctor_set(v___x_595_, 1, v___x_593_);
lean_ctor_set(v___x_595_, 2, v___x_594_);
v___x_596_ = l_String_Slice_trimAscii(v___x_595_);
v_str_597_ = lean_ctor_get(v___x_596_, 0);
lean_inc_ref(v_str_597_);
v_startInclusive_598_ = lean_ctor_get(v___x_596_, 1);
lean_inc(v_startInclusive_598_);
v_endExclusive_599_ = lean_ctor_get(v___x_596_, 2);
lean_inc(v_endExclusive_599_);
lean_dec_ref(v___x_596_);
v___x_600_ = lean_string_utf8_extract_fast(v_str_597_, v_startInclusive_598_, v_endExclusive_599_);
lean_dec(v_endExclusive_599_);
lean_dec(v_startInclusive_598_);
lean_dec_ref(v_str_597_);
if (v_isShared_592_ == 0)
{
lean_ctor_set(v___x_591_, 0, v___x_600_);
v___x_602_ = v___x_591_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v___x_600_);
v___x_602_ = v_reuseFailAlloc_603_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
v___y_540_ = v___y_567_;
v___y_541_ = v___y_568_;
v___y_542_ = v___y_569_;
v___y_543_ = v___y_570_;
v___y_544_ = v___y_571_;
v___y_545_ = v___y_572_;
v___y_546_ = v___y_573_;
v___y_547_ = v___y_574_;
v___y_548_ = v___y_575_;
v___y_549_ = v___y_576_;
v___y_550_ = v___y_577_;
v___y_551_ = v___y_578_;
v___y_552_ = v___y_579_;
v___y_553_ = v___y_580_;
v___y_554_ = v___y_581_;
v___y_555_ = v___y_587_;
v___y_556_ = v___y_582_;
v___y_557_ = v___y_584_;
v___y_558_ = v___y_583_;
v___y_559_ = v___y_585_;
v___y_560_ = v___y_586_;
v___y_561_ = v___x_602_;
goto v___jp_539_;
}
}
}
else
{
lean_object* v___x_588_; 
v___x_588_ = lean_box(0);
v___y_540_ = v___y_567_;
v___y_541_ = v___y_568_;
v___y_542_ = v___y_569_;
v___y_543_ = v___y_570_;
v___y_544_ = v___y_571_;
v___y_545_ = v___y_572_;
v___y_546_ = v___y_573_;
v___y_547_ = v___y_574_;
v___y_548_ = v___y_575_;
v___y_549_ = v___y_576_;
v___y_550_ = v___y_577_;
v___y_551_ = v___y_578_;
v___y_552_ = v___y_579_;
v___y_553_ = v___y_580_;
v___y_554_ = v___y_581_;
v___y_555_ = v___y_587_;
v___y_556_ = v___y_582_;
v___y_557_ = v___y_584_;
v___y_558_ = v___y_583_;
v___y_559_ = v___y_585_;
v___y_560_ = v___y_586_;
v___y_561_ = v___x_588_;
goto v___jp_539_;
}
}
v___jp_605_:
{
if (!lean_is_scalar(v___y_610_))
{
lean_object* v_val_628_; lean_object* v___x_630_; uint8_t v_isShared_631_; uint8_t v_isSharedCheck_636_; 
v_val_628_ = lean_ctor_get(v___y_610_, 0);
v_isSharedCheck_636_ = !lean_is_exclusive(v___y_610_);
if (v_isSharedCheck_636_ == 0)
{
v___x_630_ = v___y_610_;
v_isShared_631_ = v_isSharedCheck_636_;
goto v_resetjp_629_;
}
else
{
lean_inc(v_val_628_);
lean_dec(v___y_610_);
v___x_630_ = lean_box(0);
v_isShared_631_ = v_isSharedCheck_636_;
goto v_resetjp_629_;
}
v_resetjp_629_:
{
lean_object* v___x_632_; lean_object* v___x_634_; 
v___x_632_ = l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(v_val_628_);
if (v_isShared_631_ == 0)
{
lean_ctor_set(v___x_630_, 0, v___x_632_);
v___x_634_ = v___x_630_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v___x_632_);
v___x_634_ = v_reuseFailAlloc_635_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
v___y_566_ = v___y_606_;
v___y_567_ = v___y_607_;
v___y_568_ = v___y_608_;
v___y_569_ = v___y_609_;
v___y_570_ = v___y_611_;
v___y_571_ = v___y_627_;
v___y_572_ = v___y_612_;
v___y_573_ = v___y_613_;
v___y_574_ = v___y_614_;
v___y_575_ = v___y_615_;
v___y_576_ = v___y_616_;
v___y_577_ = v___y_617_;
v___y_578_ = v___y_618_;
v___y_579_ = v___y_619_;
v___y_580_ = v___y_620_;
v___y_581_ = v___y_621_;
v___y_582_ = v___y_622_;
v___y_583_ = v___y_624_;
v___y_584_ = v___y_623_;
v___y_585_ = v___y_625_;
v___y_586_ = v___y_626_;
v___y_587_ = v___x_634_;
goto v___jp_565_;
}
}
}
else
{
v___y_566_ = v___y_606_;
v___y_567_ = v___y_607_;
v___y_568_ = v___y_608_;
v___y_569_ = v___y_609_;
v___y_570_ = v___y_611_;
v___y_571_ = v___y_627_;
v___y_572_ = v___y_612_;
v___y_573_ = v___y_613_;
v___y_574_ = v___y_614_;
v___y_575_ = v___y_615_;
v___y_576_ = v___y_616_;
v___y_577_ = v___y_617_;
v___y_578_ = v___y_618_;
v___y_579_ = v___y_619_;
v___y_580_ = v___y_620_;
v___y_581_ = v___y_621_;
v___y_582_ = v___y_622_;
v___y_583_ = v___y_624_;
v___y_584_ = v___y_623_;
v___y_585_ = v___y_625_;
v___y_586_ = v___y_626_;
v___y_587_ = v___y_610_;
goto v___jp_565_;
}
}
v___jp_637_:
{
if (!lean_is_scalar(v___y_638_))
{
lean_object* v_val_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_668_; 
v_val_660_ = lean_ctor_get(v___y_638_, 0);
v_isSharedCheck_668_ = !lean_is_exclusive(v___y_638_);
if (v_isSharedCheck_668_ == 0)
{
v___x_662_ = v___y_638_;
v_isShared_663_ = v_isSharedCheck_668_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_val_660_);
lean_dec(v___y_638_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_668_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v___x_664_; lean_object* v___x_666_; 
v___x_664_ = l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(v_val_660_);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 0, v___x_664_);
v___x_666_ = v___x_662_;
goto v_reusejp_665_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v___x_664_);
v___x_666_ = v_reuseFailAlloc_667_;
goto v_reusejp_665_;
}
v_reusejp_665_:
{
v___y_606_ = v___y_639_;
v___y_607_ = v___y_640_;
v___y_608_ = v___y_641_;
v___y_609_ = v___y_642_;
v___y_610_ = v___y_643_;
v___y_611_ = v___y_644_;
v___y_612_ = v___y_645_;
v___y_613_ = v___y_646_;
v___y_614_ = v___y_647_;
v___y_615_ = v___y_648_;
v___y_616_ = v___y_659_;
v___y_617_ = v___y_649_;
v___y_618_ = v___y_650_;
v___y_619_ = v___y_651_;
v___y_620_ = v___y_652_;
v___y_621_ = v___y_653_;
v___y_622_ = v___y_654_;
v___y_623_ = v___y_656_;
v___y_624_ = v___y_655_;
v___y_625_ = v___y_657_;
v___y_626_ = v___y_658_;
v___y_627_ = v___x_666_;
goto v___jp_605_;
}
}
}
else
{
v___y_606_ = v___y_639_;
v___y_607_ = v___y_640_;
v___y_608_ = v___y_641_;
v___y_609_ = v___y_642_;
v___y_610_ = v___y_643_;
v___y_611_ = v___y_644_;
v___y_612_ = v___y_645_;
v___y_613_ = v___y_646_;
v___y_614_ = v___y_647_;
v___y_615_ = v___y_648_;
v___y_616_ = v___y_659_;
v___y_617_ = v___y_649_;
v___y_618_ = v___y_650_;
v___y_619_ = v___y_651_;
v___y_620_ = v___y_652_;
v___y_621_ = v___y_653_;
v___y_622_ = v___y_654_;
v___y_623_ = v___y_656_;
v___y_624_ = v___y_655_;
v___y_625_ = v___y_657_;
v___y_626_ = v___y_658_;
v___y_627_ = v___y_638_;
goto v___jp_605_;
}
}
v___jp_669_:
{
if (!lean_is_scalar(v___y_689_))
{
lean_object* v_val_692_; lean_object* v___x_694_; uint8_t v_isShared_695_; uint8_t v_isSharedCheck_710_; 
v_val_692_ = lean_ctor_get(v___y_689_, 0);
v_isSharedCheck_710_ = !lean_is_exclusive(v___y_689_);
if (v_isSharedCheck_710_ == 0)
{
v___x_694_ = v___y_689_;
v_isShared_695_ = v_isSharedCheck_710_;
goto v_resetjp_693_;
}
else
{
lean_inc(v_val_692_);
lean_dec(v___y_689_);
v___x_694_ = lean_box(0);
v_isShared_695_ = v_isSharedCheck_710_;
goto v_resetjp_693_;
}
v_resetjp_693_:
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v_str_700_; lean_object* v_startInclusive_701_; lean_object* v_endExclusive_702_; lean_object* v___x_703_; lean_object* v___x_704_; uint8_t v___x_705_; 
v___x_696_ = lean_unsigned_to_nat(0u);
v___x_697_ = lean_string_utf8_byte_size(v_val_692_);
v___x_698_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_698_, 0, v_val_692_);
lean_ctor_set(v___x_698_, 1, v___x_696_);
lean_ctor_set(v___x_698_, 2, v___x_697_);
v___x_699_ = l_String_Slice_trimAscii(v___x_698_);
v_str_700_ = lean_ctor_get(v___x_699_, 0);
lean_inc_ref(v_str_700_);
v_startInclusive_701_ = lean_ctor_get(v___x_699_, 1);
lean_inc(v_startInclusive_701_);
v_endExclusive_702_ = lean_ctor_get(v___x_699_, 2);
lean_inc(v_endExclusive_702_);
lean_dec_ref(v___x_699_);
v___x_703_ = lean_string_utf8_extract_fast(v_str_700_, v_startInclusive_701_, v_endExclusive_702_);
lean_dec(v_endExclusive_702_);
lean_dec(v_startInclusive_701_);
lean_dec_ref(v_str_700_);
v___x_704_ = lean_string_utf8_byte_size(v___x_703_);
v___x_705_ = lean_nat_dec_eq(v___x_704_, v___x_696_);
if (v___x_705_ == 0)
{
lean_object* v___x_707_; 
if (v_isShared_695_ == 0)
{
lean_ctor_set(v___x_694_, 0, v___x_703_);
v___x_707_ = v___x_694_;
goto v_reusejp_706_;
}
else
{
lean_object* v_reuseFailAlloc_708_; 
v_reuseFailAlloc_708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_708_, 0, v___x_703_);
v___x_707_ = v_reuseFailAlloc_708_;
goto v_reusejp_706_;
}
v_reusejp_706_:
{
v___y_638_ = v___y_670_;
v___y_639_ = v___y_671_;
v___y_640_ = v___y_672_;
v___y_641_ = v___y_673_;
v___y_642_ = v___y_674_;
v___y_643_ = v___y_675_;
v___y_644_ = v___y_676_;
v___y_645_ = v___y_677_;
v___y_646_ = v___y_678_;
v___y_647_ = v___y_679_;
v___y_648_ = v___y_680_;
v___y_649_ = v___y_682_;
v___y_650_ = v___y_681_;
v___y_651_ = v___y_683_;
v___y_652_ = v___y_684_;
v___y_653_ = v___y_685_;
v___y_654_ = v___y_686_;
v___y_655_ = v___y_691_;
v___y_656_ = v___y_687_;
v___y_657_ = v___y_688_;
v___y_658_ = v___y_690_;
v___y_659_ = v___x_707_;
goto v___jp_637_;
}
}
else
{
lean_object* v___x_709_; 
lean_dec_ref(v___x_703_);
lean_del_object(v___x_694_);
v___x_709_ = lean_box(0);
v___y_638_ = v___y_670_;
v___y_639_ = v___y_671_;
v___y_640_ = v___y_672_;
v___y_641_ = v___y_673_;
v___y_642_ = v___y_674_;
v___y_643_ = v___y_675_;
v___y_644_ = v___y_676_;
v___y_645_ = v___y_677_;
v___y_646_ = v___y_678_;
v___y_647_ = v___y_679_;
v___y_648_ = v___y_680_;
v___y_649_ = v___y_682_;
v___y_650_ = v___y_681_;
v___y_651_ = v___y_683_;
v___y_652_ = v___y_684_;
v___y_653_ = v___y_685_;
v___y_654_ = v___y_686_;
v___y_655_ = v___y_691_;
v___y_656_ = v___y_687_;
v___y_657_ = v___y_688_;
v___y_658_ = v___y_690_;
v___y_659_ = v___x_709_;
goto v___jp_637_;
}
}
}
else
{
v___y_638_ = v___y_670_;
v___y_639_ = v___y_671_;
v___y_640_ = v___y_672_;
v___y_641_ = v___y_673_;
v___y_642_ = v___y_674_;
v___y_643_ = v___y_675_;
v___y_644_ = v___y_676_;
v___y_645_ = v___y_677_;
v___y_646_ = v___y_678_;
v___y_647_ = v___y_679_;
v___y_648_ = v___y_680_;
v___y_649_ = v___y_682_;
v___y_650_ = v___y_681_;
v___y_651_ = v___y_683_;
v___y_652_ = v___y_684_;
v___y_653_ = v___y_685_;
v___y_654_ = v___y_686_;
v___y_655_ = v___y_691_;
v___y_656_ = v___y_687_;
v___y_657_ = v___y_688_;
v___y_658_ = v___y_690_;
v___y_659_ = v___y_689_;
goto v___jp_637_;
}
}
v___jp_711_:
{
if (!lean_is_scalar(v___y_725_))
{
lean_object* v_val_734_; lean_object* v___x_736_; uint8_t v_isShared_737_; uint8_t v_isSharedCheck_749_; 
v_val_734_ = lean_ctor_get(v___y_725_, 0);
v_isSharedCheck_749_ = !lean_is_exclusive(v___y_725_);
if (v_isSharedCheck_749_ == 0)
{
v___x_736_ = v___y_725_;
v_isShared_737_ = v_isSharedCheck_749_;
goto v_resetjp_735_;
}
else
{
lean_inc(v_val_734_);
lean_dec(v___y_725_);
v___x_736_ = lean_box(0);
v_isShared_737_ = v_isSharedCheck_749_;
goto v_resetjp_735_;
}
v_resetjp_735_:
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v_str_742_; lean_object* v_startInclusive_743_; lean_object* v_endExclusive_744_; lean_object* v___x_745_; lean_object* v___x_747_; 
v___x_738_ = lean_unsigned_to_nat(0u);
v___x_739_ = lean_string_utf8_byte_size(v_val_734_);
v___x_740_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_740_, 0, v_val_734_);
lean_ctor_set(v___x_740_, 1, v___x_738_);
lean_ctor_set(v___x_740_, 2, v___x_739_);
v___x_741_ = l_String_Slice_trimAscii(v___x_740_);
v_str_742_ = lean_ctor_get(v___x_741_, 0);
lean_inc_ref(v_str_742_);
v_startInclusive_743_ = lean_ctor_get(v___x_741_, 1);
lean_inc(v_startInclusive_743_);
v_endExclusive_744_ = lean_ctor_get(v___x_741_, 2);
lean_inc(v_endExclusive_744_);
lean_dec_ref(v___x_741_);
v___x_745_ = lean_string_utf8_extract_fast(v_str_742_, v_startInclusive_743_, v_endExclusive_744_);
lean_dec(v_endExclusive_744_);
lean_dec(v_startInclusive_743_);
lean_dec_ref(v_str_742_);
if (v_isShared_737_ == 0)
{
lean_ctor_set(v___x_736_, 0, v___x_745_);
v___x_747_ = v___x_736_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v___x_745_);
v___x_747_ = v_reuseFailAlloc_748_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
v___y_670_ = v___y_712_;
v___y_671_ = v___y_713_;
v___y_672_ = v___y_714_;
v___y_673_ = v___y_715_;
v___y_674_ = v___y_716_;
v___y_675_ = v___y_717_;
v___y_676_ = v___y_718_;
v___y_677_ = v___y_719_;
v___y_678_ = v___y_720_;
v___y_679_ = v___y_721_;
v___y_680_ = v___y_722_;
v___y_681_ = v___y_724_;
v___y_682_ = v___y_723_;
v___y_683_ = v___y_726_;
v___y_684_ = v___y_727_;
v___y_685_ = v___y_728_;
v___y_686_ = v___y_733_;
v___y_687_ = v___y_729_;
v___y_688_ = v___y_730_;
v___y_689_ = v___y_732_;
v___y_690_ = v___y_731_;
v___y_691_ = v___x_747_;
goto v___jp_669_;
}
}
}
else
{
v___y_670_ = v___y_712_;
v___y_671_ = v___y_713_;
v___y_672_ = v___y_714_;
v___y_673_ = v___y_715_;
v___y_674_ = v___y_716_;
v___y_675_ = v___y_717_;
v___y_676_ = v___y_718_;
v___y_677_ = v___y_719_;
v___y_678_ = v___y_720_;
v___y_679_ = v___y_721_;
v___y_680_ = v___y_722_;
v___y_681_ = v___y_724_;
v___y_682_ = v___y_723_;
v___y_683_ = v___y_726_;
v___y_684_ = v___y_727_;
v___y_685_ = v___y_728_;
v___y_686_ = v___y_733_;
v___y_687_ = v___y_729_;
v___y_688_ = v___y_730_;
v___y_689_ = v___y_732_;
v___y_690_ = v___y_731_;
v___y_691_ = v___y_725_;
goto v___jp_669_;
}
}
v___jp_750_:
{
lean_object* v___x_773_; 
v___x_773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_773_, 0, v_val_772_);
v___y_712_ = v___y_751_;
v___y_713_ = v___y_752_;
v___y_714_ = v___y_753_;
v___y_715_ = v___y_754_;
v___y_716_ = v___y_755_;
v___y_717_ = v___y_756_;
v___y_718_ = v___y_757_;
v___y_719_ = v___y_758_;
v___y_720_ = v___y_759_;
v___y_721_ = v___y_760_;
v___y_722_ = v___y_761_;
v___y_723_ = v___y_763_;
v___y_724_ = v___y_762_;
v___y_725_ = v___y_764_;
v___y_726_ = v___y_765_;
v___y_727_ = v___y_766_;
v___y_728_ = v___y_767_;
v___y_729_ = v___y_768_;
v___y_730_ = v___y_769_;
v___y_731_ = v___y_771_;
v___y_732_ = v___y_770_;
v___y_733_ = v___x_773_;
goto v___jp_711_;
}
v___jp_774_:
{
uint8_t v___x_795_; lean_object* v___x_796_; 
v___x_795_ = 0;
v___x_796_ = lean_box(0);
if (!lean_is_scalar(v___y_779_))
{
lean_object* v_val_802_; 
v_val_802_ = lean_ctor_get(v___y_779_, 0);
lean_inc(v_val_802_);
lean_dec_ref_known(v___y_779_, 1);
v___y_751_ = v___y_775_;
v___y_752_ = v___y_776_;
v___y_753_ = v___y_777_;
v___y_754_ = v___x_796_;
v___y_755_ = v___y_778_;
v___y_756_ = v___y_780_;
v___y_757_ = v___y_781_;
v___y_758_ = v___x_795_;
v___y_759_ = v___y_782_;
v___y_760_ = v___y_794_;
v___y_761_ = v___y_783_;
v___y_762_ = v___y_785_;
v___y_763_ = v___y_784_;
v___y_764_ = v___y_786_;
v___y_765_ = v___y_787_;
v___y_766_ = v___y_788_;
v___y_767_ = v___y_789_;
v___y_768_ = v___y_790_;
v___y_769_ = v___y_791_;
v___y_770_ = v___y_792_;
v___y_771_ = v___y_793_;
v_val_772_ = v_val_802_;
goto v___jp_750_;
}
else
{
if (!lean_is_scalar(v___y_790_))
{
lean_object* v_val_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; 
v_val_797_ = lean_ctor_get(v___y_790_, 0);
v___x_798_ = ((lean_object*)(l_Lake_Env_compute___closed__0));
lean_inc(v_val_797_);
v___x_799_ = l_System_FilePath_join(v_val_797_, v___x_798_);
v___x_800_ = ((lean_object*)(l_Lake_Env_compute___closed__1));
v___x_801_ = l_System_FilePath_join(v___x_799_, v___x_800_);
v___y_751_ = v___y_775_;
v___y_752_ = v___y_776_;
v___y_753_ = v___y_777_;
v___y_754_ = v___x_796_;
v___y_755_ = v___y_778_;
v___y_756_ = v___y_780_;
v___y_757_ = v___y_781_;
v___y_758_ = v___x_795_;
v___y_759_ = v___y_782_;
v___y_760_ = v___y_794_;
v___y_761_ = v___y_783_;
v___y_762_ = v___y_785_;
v___y_763_ = v___y_784_;
v___y_764_ = v___y_786_;
v___y_765_ = v___y_787_;
v___y_766_ = v___y_788_;
v___y_767_ = v___y_789_;
v___y_768_ = v___y_790_;
v___y_769_ = v___y_791_;
v___y_770_ = v___y_792_;
v___y_771_ = v___y_793_;
v_val_772_ = v___x_801_;
goto v___jp_750_;
}
else
{
v___y_712_ = v___y_775_;
v___y_713_ = v___y_776_;
v___y_714_ = v___y_777_;
v___y_715_ = v___x_796_;
v___y_716_ = v___y_778_;
v___y_717_ = v___y_780_;
v___y_718_ = v___y_781_;
v___y_719_ = v___x_795_;
v___y_720_ = v___y_782_;
v___y_721_ = v___y_794_;
v___y_722_ = v___y_783_;
v___y_723_ = v___y_784_;
v___y_724_ = v___y_785_;
v___y_725_ = v___y_786_;
v___y_726_ = v___y_787_;
v___y_727_ = v___y_788_;
v___y_728_ = v___y_789_;
v___y_729_ = v___y_790_;
v___y_730_ = v___y_791_;
v___y_731_ = v___y_793_;
v___y_732_ = v___y_792_;
v___y_733_ = v___y_790_;
goto v___jp_711_;
}
}
}
v___jp_803_:
{
if (!lean_is_scalar(v___y_811_))
{
lean_object* v_val_825_; lean_object* v___x_826_; 
v_val_825_ = lean_ctor_get(v___y_811_, 0);
lean_inc(v_val_825_);
lean_dec_ref_known(v___y_811_, 1);
v___x_826_ = l_Lake_envToBool_x3f(v_val_825_);
v___y_775_ = v___y_804_;
v___y_776_ = v___y_805_;
v___y_777_ = v___y_806_;
v___y_778_ = v___y_807_;
v___y_779_ = v___y_808_;
v___y_780_ = v___y_809_;
v___y_781_ = v___y_810_;
v___y_782_ = v___y_812_;
v___y_783_ = v___y_813_;
v___y_784_ = v___y_814_;
v___y_785_ = v___y_815_;
v___y_786_ = v___y_816_;
v___y_787_ = v___y_817_;
v___y_788_ = v___y_823_;
v___y_789_ = v___y_818_;
v___y_790_ = v___y_819_;
v___y_791_ = v___y_820_;
v___y_792_ = v___y_822_;
v___y_793_ = v___y_821_;
v___y_794_ = v___x_826_;
goto v___jp_774_;
}
else
{
lean_object* v___x_824_; 
v___x_824_ = lean_box(0);
v___y_775_ = v___y_804_;
v___y_776_ = v___y_805_;
v___y_777_ = v___y_806_;
v___y_778_ = v___y_807_;
v___y_779_ = v___y_808_;
v___y_780_ = v___y_809_;
v___y_781_ = v___y_810_;
v___y_782_ = v___y_812_;
v___y_783_ = v___y_813_;
v___y_784_ = v___y_814_;
v___y_785_ = v___y_815_;
v___y_786_ = v___y_816_;
v___y_787_ = v___y_817_;
v___y_788_ = v___y_823_;
v___y_789_ = v___y_818_;
v___y_790_ = v___y_819_;
v___y_791_ = v___y_820_;
v___y_792_ = v___y_822_;
v___y_793_ = v___y_821_;
v___y_794_ = v___x_824_;
goto v___jp_774_;
}
}
v___jp_827_:
{
lean_object* v___x_848_; uint8_t v___x_849_; uint8_t v___x_850_; 
v___x_848_ = ((lean_object*)(l_Lake_Env_compute___closed__3));
v___x_849_ = l_instBEqOption_beq___at___00Lake_Env_compute_spec__0(v___y_843_, v___x_848_);
lean_dec(v___y_843_);
v___x_850_ = l_instBEqOption_beq___at___00Lake_Env_compute_spec__0(v___y_837_, v___x_848_);
lean_dec(v___y_837_);
if (!lean_is_scalar(v___y_831_))
{
lean_object* v_val_852_; lean_object* v___x_853_; 
v_val_852_ = lean_ctor_get(v___y_831_, 0);
lean_inc(v_val_852_);
lean_dec_ref_known(v___y_831_, 1);
v___x_853_ = l_Lake_envToBool_x3f(v_val_852_);
v___y_804_ = v___y_828_;
v___y_805_ = v___y_829_;
v___y_806_ = v___y_830_;
v___y_807_ = v___y_847_;
v___y_808_ = v___y_832_;
v___y_809_ = v___y_833_;
v___y_810_ = v___y_834_;
v___y_811_ = v___y_835_;
v___y_812_ = v___y_836_;
v___y_813_ = v___y_838_;
v___y_814_ = v___y_839_;
v___y_815_ = v___x_850_;
v___y_816_ = v___y_840_;
v___y_817_ = v___y_841_;
v___y_818_ = v___y_842_;
v___y_819_ = v___y_844_;
v___y_820_ = v___x_849_;
v___y_821_ = v___y_846_;
v___y_822_ = v___y_845_;
v___y_823_ = v___x_853_;
goto v___jp_803_;
}
else
{
lean_object* v___x_851_; 
v___x_851_ = lean_box(0);
v___y_804_ = v___y_828_;
v___y_805_ = v___y_829_;
v___y_806_ = v___y_830_;
v___y_807_ = v___y_847_;
v___y_808_ = v___y_832_;
v___y_809_ = v___y_833_;
v___y_810_ = v___y_834_;
v___y_811_ = v___y_835_;
v___y_812_ = v___y_836_;
v___y_813_ = v___y_838_;
v___y_814_ = v___y_839_;
v___y_815_ = v___x_850_;
v___y_816_ = v___y_840_;
v___y_817_ = v___y_841_;
v___y_818_ = v___y_842_;
v___y_819_ = v___y_844_;
v___y_820_ = v___x_849_;
v___y_821_ = v___y_846_;
v___y_822_ = v___y_845_;
v___y_823_ = v___x_851_;
goto v___jp_803_;
}
}
v___jp_854_:
{
uint8_t v___x_874_; 
v___x_874_ = 0;
v___y_828_ = v___y_855_;
v___y_829_ = v___y_856_;
v___y_830_ = v___y_857_;
v___y_831_ = v___y_858_;
v___y_832_ = v___y_859_;
v___y_833_ = v___y_860_;
v___y_834_ = v___y_861_;
v___y_835_ = v___y_862_;
v___y_836_ = v___y_863_;
v___y_837_ = v___y_864_;
v___y_838_ = v___y_865_;
v___y_839_ = v___y_866_;
v___y_840_ = v___y_867_;
v___y_841_ = v___y_868_;
v___y_842_ = v___y_870_;
v___y_843_ = v___y_869_;
v___y_844_ = v___y_871_;
v___y_845_ = v___y_873_;
v___y_846_ = v___y_872_;
v___y_847_ = v___x_874_;
goto v___jp_827_;
}
v___jp_875_:
{
if (!lean_is_scalar(v_noCache_537_))
{
lean_object* v_val_900_; uint8_t v___x_901_; 
lean_dec(v___y_888_);
v_val_900_ = lean_ctor_get(v_noCache_537_, 0);
v___x_901_ = lean_unbox(v_val_900_);
v___y_828_ = v___y_876_;
v___y_829_ = v___y_877_;
v___y_830_ = v___y_878_;
v___y_831_ = v___y_879_;
v___y_832_ = v___y_880_;
v___y_833_ = v___y_881_;
v___y_834_ = v___y_882_;
v___y_835_ = v___y_883_;
v___y_836_ = v___y_884_;
v___y_837_ = v___y_885_;
v___y_838_ = v___y_886_;
v___y_839_ = v___y_887_;
v___y_840_ = v___y_889_;
v___y_841_ = v___y_895_;
v___y_842_ = v___y_891_;
v___y_843_ = v___y_890_;
v___y_844_ = v___y_892_;
v___y_845_ = v___y_894_;
v___y_846_ = v___y_893_;
v___y_847_ = v___x_901_;
goto v___jp_827_;
}
else
{
if (!lean_is_scalar(v___y_888_))
{
lean_object* v_val_896_; lean_object* v___x_897_; 
v_val_896_ = lean_ctor_get(v___y_888_, 0);
lean_inc(v_val_896_);
lean_dec_ref_known(v___y_888_, 1);
v___x_897_ = l_Lake_envToBool_x3f(v_val_896_);
if (!lean_is_scalar(v___x_897_))
{
lean_object* v_val_898_; uint8_t v___x_899_; 
v_val_898_ = lean_ctor_get(v___x_897_, 0);
lean_inc(v_val_898_);
lean_dec_ref_known(v___x_897_, 1);
v___x_899_ = lean_unbox(v_val_898_);
lean_dec(v_val_898_);
v___y_828_ = v___y_876_;
v___y_829_ = v___y_877_;
v___y_830_ = v___y_878_;
v___y_831_ = v___y_879_;
v___y_832_ = v___y_880_;
v___y_833_ = v___y_881_;
v___y_834_ = v___y_882_;
v___y_835_ = v___y_883_;
v___y_836_ = v___y_884_;
v___y_837_ = v___y_885_;
v___y_838_ = v___y_886_;
v___y_839_ = v___y_887_;
v___y_840_ = v___y_889_;
v___y_841_ = v___y_895_;
v___y_842_ = v___y_891_;
v___y_843_ = v___y_890_;
v___y_844_ = v___y_892_;
v___y_845_ = v___y_894_;
v___y_846_ = v___y_893_;
v___y_847_ = v___x_899_;
goto v___jp_827_;
}
else
{
v___y_855_ = v___y_876_;
v___y_856_ = v___y_877_;
v___y_857_ = v___y_878_;
v___y_858_ = v___y_879_;
v___y_859_ = v___y_880_;
v___y_860_ = v___y_881_;
v___y_861_ = v___y_882_;
v___y_862_ = v___y_883_;
v___y_863_ = v___y_884_;
v___y_864_ = v___y_885_;
v___y_865_ = v___y_886_;
v___y_866_ = v___y_887_;
v___y_867_ = v___y_889_;
v___y_868_ = v___y_895_;
v___y_869_ = v___y_890_;
v___y_870_ = v___y_891_;
v___y_871_ = v___y_892_;
v___y_872_ = v___y_893_;
v___y_873_ = v___y_894_;
goto v___jp_854_;
}
}
else
{
v___y_855_ = v___y_876_;
v___y_856_ = v___y_877_;
v___y_857_ = v___y_878_;
v___y_858_ = v___y_879_;
v___y_859_ = v___y_880_;
v___y_860_ = v___y_881_;
v___y_861_ = v___y_882_;
v___y_862_ = v___y_883_;
v___y_863_ = v___y_884_;
v___y_864_ = v___y_885_;
v___y_865_ = v___y_886_;
v___y_866_ = v___y_887_;
v___y_867_ = v___y_889_;
v___y_868_ = v___y_895_;
v___y_869_ = v___y_890_;
v___y_870_ = v___y_891_;
v___y_871_ = v___y_892_;
v___y_872_ = v___y_893_;
v___y_873_ = v___y_894_;
goto v___jp_854_;
}
}
}
v___jp_902_:
{
lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_907_ = ((lean_object*)(l_Lake_Env_compute___closed__4));
v___x_908_ = lean_io_getenv(v___x_907_);
v___x_909_ = ((lean_object*)(l_Lake_Env_compute___closed__5));
v___x_910_ = lean_io_getenv(v___x_909_);
v___x_911_ = ((lean_object*)(l_Lake_Env_compute___closed__6));
v___x_912_ = lean_io_getenv(v___x_911_);
v___x_913_ = ((lean_object*)(l_Lake_Env_compute___closed__7));
v___x_914_ = lean_io_getenv(v___x_913_);
v___x_915_ = ((lean_object*)(l_Lake_Env_compute___closed__8));
v___x_916_ = lean_io_getenv(v___x_915_);
v___x_917_ = ((lean_object*)(l_Lake_Env_compute___closed__9));
v___x_918_ = lean_io_getenv(v___x_917_);
v___x_919_ = ((lean_object*)(l_Lake_Env_compute___closed__10));
v___x_920_ = lean_io_getenv(v___x_919_);
v___x_921_ = ((lean_object*)(l_Lake_Env_compute___closed__11));
v___x_922_ = lean_io_getenv(v___x_921_);
v___x_923_ = ((lean_object*)(l_Lake_Env_compute___closed__12));
v___x_924_ = lean_io_getenv(v___x_923_);
v___x_925_ = ((lean_object*)(l_Lake_Env_compute___closed__13));
v___x_926_ = lean_io_getenv(v___x_925_);
v___x_927_ = ((lean_object*)(l_Lake_Env_compute___closed__14));
v___x_928_ = lean_io_getenv(v___x_927_);
v___x_929_ = ((lean_object*)(l_Lake_Env_compute___closed__15));
v___x_930_ = lean_io_getenv(v___x_929_);
v___x_931_ = ((lean_object*)(l_Lake_Env_compute___closed__16));
v___x_932_ = l_Lake_getSearchPath(v___x_931_);
v___x_933_ = ((lean_object*)(l_Lake_Env_compute___closed__17));
v___x_934_ = l_Lake_getSearchPath(v___x_933_);
v___x_935_ = l_Lake_sharedLibPathEnvVar;
v___x_936_ = l_Lake_getSearchPath(v___x_935_);
v___x_937_ = ((lean_object*)(l_Lake_Env_compute___closed__18));
v___x_938_ = l_Lake_getSearchPath(v___x_937_);
if (!lean_is_scalar(v___x_930_))
{
lean_object* v_val_940_; 
v_val_940_ = lean_ctor_get(v___x_930_, 0);
lean_inc(v_val_940_);
lean_dec_ref_known(v___x_930_, 1);
v___y_876_ = v___x_924_;
v___y_877_ = v___x_928_;
v___y_878_ = v___y_903_;
v___y_879_ = v___x_914_;
v___y_880_ = v___x_918_;
v___y_881_ = v___x_926_;
v___y_882_ = v___x_934_;
v___y_883_ = v___x_916_;
v___y_884_ = v___y_904_;
v___y_885_ = v___x_912_;
v___y_886_ = v___x_936_;
v___y_887_ = v___x_938_;
v___y_888_ = v___x_908_;
v___y_889_ = v___x_920_;
v___y_890_ = v___x_910_;
v___y_891_ = v___x_932_;
v___y_892_ = v___y_905_;
v___y_893_ = v_a_906_;
v___y_894_ = v___x_922_;
v___y_895_ = v_val_940_;
goto v___jp_875_;
}
else
{
lean_object* v___x_939_; 
v___x_939_ = ((lean_object*)(l_Lake_instInhabitedEnv_default___closed__0));
v___y_876_ = v___x_924_;
v___y_877_ = v___x_928_;
v___y_878_ = v___y_903_;
v___y_879_ = v___x_914_;
v___y_880_ = v___x_918_;
v___y_881_ = v___x_926_;
v___y_882_ = v___x_934_;
v___y_883_ = v___x_916_;
v___y_884_ = v___y_904_;
v___y_885_ = v___x_912_;
v___y_886_ = v___x_936_;
v___y_887_ = v___x_938_;
v___y_888_ = v___x_908_;
v___y_889_ = v___x_920_;
v___y_890_ = v___x_910_;
v___y_891_ = v___x_932_;
v___y_892_ = v___y_905_;
v___y_893_ = v_a_906_;
v___y_894_ = v___x_922_;
v___y_895_ = v___x_939_;
goto v___jp_875_;
}
}
v___jp_941_:
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___y_945_; uint8_t v___y_946_; 
v___x_943_ = l_Lake_Env_computeToolchain();
v___x_944_ = l_Lake_getUserHome_x3f();
{
struct lean_results_1 _res = l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap();
v___y_945_ = _res.v0;
v___y_946_ = _res.v1;
}
if (v___y_946_ == 0)
{
lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_947_ = ((lean_object*)(l_Lake_Env_compute___closed__19));
v___x_948_ = lean_io_getenv(v___x_947_);
if (lean_obj_tag(v___x_948_) == 1)
{
lean_object* v_val_949_; lean_object* v___x_950_; 
lean_dec_ref(v_a_942_);
v_val_949_ = lean_ctor_get(v___x_948_, 0);
lean_inc(v_val_949_);
lean_dec_ref_known(v___x_948_, 1);
v___x_950_ = l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(v_val_949_);
v___y_903_ = v___x_943_;
v___y_904_ = v___y_945_;
v___y_905_ = v___x_944_;
v_a_906_ = v___x_950_;
goto v___jp_902_;
}
else
{
lean_object* v___x_951_; lean_object* v___x_952_; 
lean_dec(v___x_948_);
v___x_951_ = ((lean_object*)(l_Lake_Env_compute___closed__20));
v___x_952_ = lean_string_append(v_a_942_, v___x_951_);
v___y_903_ = v___x_943_;
v___y_904_ = v___y_945_;
v___y_905_ = v___x_944_;
v_a_906_ = v___x_952_;
goto v___jp_902_;
}
}
else
{
uint8_t v_tag_953_; 
lean_dec(v___x_944_);
lean_dec_ref(v___x_943_);
lean_dec_ref(v_a_942_);
lean_dec(v_elan_x3f_536_);
lean_dec_ref(v_lean_535_);
lean_dec_ref(v_lake_534_);
v_tag_953_ = 1;
struct lean_results_1 _res = {v___y_945_, v_tag_953_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_compute___boxed(lean_object* v_lake_959_, lean_object* v_lean_960_, lean_object* v_elan_x3f_961_, lean_object* v_noCache_962_, lean_object* v_a_963_){
_start:
{
lean_object* v_res_964_; 
{
struct lean_results_1 _res = l_Lake_Env_compute(v_lake_959_, v_lean_960_, v_elan_x3f_961_, v_noCache_962_);
v_res_964_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_964_, 0, _res.v0);
}
lean_dec(v_noCache_962_);
return v_res_964_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_cacheToolchain(lean_object* v_env_965_){
_start:
{
lean_object* v_toolchain_966_; 
v_toolchain_966_ = lean_ctor_get(v_env_965_, 20);
lean_inc_ref(v_toolchain_966_);
return v_toolchain_966_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_cacheToolchain___boxed(lean_object* v_env_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = l_Lake_Env_cacheToolchain(v_env_967_);
lean_dec_ref(v_env_967_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanGithash(lean_object* v_env_969_){
_start:
{
lean_object* v_lean_970_; lean_object* v_githashOverride_971_; lean_object* v___x_972_; lean_object* v___x_973_; uint8_t v___x_974_; 
v_lean_970_ = lean_ctor_get(v_env_969_, 1);
v_githashOverride_971_ = lean_ctor_get(v_env_969_, 4);
v___x_972_ = lean_string_utf8_byte_size(v_githashOverride_971_);
v___x_973_ = lean_unsigned_to_nat(0u);
v___x_974_ = lean_nat_dec_eq(v___x_972_, v___x_973_);
if (v___x_974_ == 0)
{
lean_inc_ref(v_githashOverride_971_);
return v_githashOverride_971_;
}
else
{
lean_object* v_githash_975_; 
v_githash_975_ = lean_ctor_get(v_lean_970_, 1);
lean_inc_ref(v_githash_975_);
return v_githash_975_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanGithash___boxed(lean_object* v_env_976_){
_start:
{
lean_object* v_res_977_; 
v_res_977_ = l_Lake_Env_leanGithash(v_env_976_);
lean_dec_ref(v_env_976_);
return v_res_977_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_path(lean_object* v_env_978_){
_start:
{
lean_object* v_lake_979_; lean_object* v_lean_980_; lean_object* v_initPath_981_; lean_object* v_binDir_982_; lean_object* v_binDir_983_; uint8_t v___x_984_; 
v_lake_979_ = lean_ctor_get(v_env_978_, 0);
v_lean_980_ = lean_ctor_get(v_env_978_, 1);
v_initPath_981_ = lean_ctor_get(v_env_978_, 19);
v_binDir_982_ = lean_ctor_get(v_lake_979_, 2);
v_binDir_983_ = lean_ctor_get(v_lean_980_, 6);
v___x_984_ = lean_string_dec_eq(v_binDir_982_, v_binDir_983_);
if (v___x_984_ == 0)
{
lean_object* v___x_985_; lean_object* v___x_986_; 
lean_inc(v_initPath_981_);
lean_inc_ref(v_binDir_983_);
v___x_985_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_985_, 0, v_binDir_983_);
lean_ctor_set(v___x_985_, 1, v_initPath_981_);
lean_inc_ref(v_binDir_982_);
v___x_986_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_986_, 0, v_binDir_982_);
lean_ctor_set(v___x_986_, 1, v___x_985_);
return v___x_986_;
}
else
{
lean_object* v___x_987_; 
lean_inc(v_initPath_981_);
lean_inc_ref(v_binDir_983_);
v___x_987_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_987_, 0, v_binDir_983_);
lean_ctor_set(v___x_987_, 1, v_initPath_981_);
return v___x_987_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_path___boxed(lean_object* v_env_988_){
_start:
{
lean_object* v_res_989_; 
v_res_989_ = l_Lake_Env_path(v_env_988_);
lean_dec_ref(v_env_988_);
return v_res_989_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanPath(lean_object* v_env_990_){
_start:
{
lean_object* v_lake_991_; lean_object* v_initLeanPath_992_; lean_object* v_libDir_993_; lean_object* v___x_994_; 
v_lake_991_ = lean_ctor_get(v_env_990_, 0);
v_initLeanPath_992_ = lean_ctor_get(v_env_990_, 16);
v_libDir_993_ = lean_ctor_get(v_lake_991_, 3);
lean_inc(v_initLeanPath_992_);
lean_inc_ref(v_libDir_993_);
v___x_994_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_994_, 0, v_libDir_993_);
lean_ctor_set(v___x_994_, 1, v_initLeanPath_992_);
return v___x_994_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanPath___boxed(lean_object* v_env_995_){
_start:
{
lean_object* v_res_996_; 
v_res_996_ = l_Lake_Env_leanPath(v_env_995_);
lean_dec_ref(v_env_995_);
return v_res_996_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanSrcPath(lean_object* v_env_997_){
_start:
{
lean_object* v_lake_998_; lean_object* v_initLeanSrcPath_999_; lean_object* v_srcDir_1000_; lean_object* v___x_1001_; 
v_lake_998_ = lean_ctor_get(v_env_997_, 0);
v_initLeanSrcPath_999_ = lean_ctor_get(v_env_997_, 17);
v_srcDir_1000_ = lean_ctor_get(v_lake_998_, 1);
lean_inc(v_initLeanSrcPath_999_);
lean_inc_ref(v_srcDir_1000_);
v___x_1001_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1001_, 0, v_srcDir_1000_);
lean_ctor_set(v___x_1001_, 1, v_initLeanSrcPath_999_);
return v___x_1001_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanSrcPath___boxed(lean_object* v_env_1002_){
_start:
{
lean_object* v_res_1003_; 
v_res_1003_ = l_Lake_Env_leanSrcPath(v_env_1002_);
lean_dec_ref(v_env_1002_);
return v_res_1003_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_sharedLibPath(lean_object* v_env_1004_){
_start:
{
lean_object* v_lean_1005_; lean_object* v_initSharedLibPath_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; 
v_lean_1005_ = lean_ctor_get(v_env_1004_, 1);
lean_inc_ref(v_lean_1005_);
v_initSharedLibPath_1006_ = lean_ctor_get(v_env_1004_, 18);
lean_inc(v_initSharedLibPath_1006_);
lean_dec_ref(v_env_1004_);
v___x_1007_ = l_Lake_LeanInstall_sharedLibPath(v_lean_1005_);
lean_dec_ref(v_lean_1005_);
v___x_1008_ = l_List_appendTR___redArg(v___x_1007_, v_initSharedLibPath_1006_);
return v___x_1008_;
}
}
static lean_object* _init_l_Lake_Env_noToolchainVars___closed__14(void){
_start:
{
lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; 
v___x_1039_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__0));
v___x_1040_ = lean_unsigned_to_nat(9u);
v___x_1041_ = lean_mk_empty_array_with_capacity(v___x_1040_);
v___x_1042_ = lean_array_push(v___x_1041_, v___x_1039_);
return v___x_1042_;
}
}
static lean_object* _init_l_Lake_Env_noToolchainVars___closed__15(void){
_start:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; 
v___x_1043_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__2));
v___x_1044_ = lean_obj_once(&l_Lake_Env_noToolchainVars___closed__14, &l_Lake_Env_noToolchainVars___closed__14_once, _init_l_Lake_Env_noToolchainVars___closed__14);
v___x_1045_ = lean_array_push(v___x_1044_, v___x_1043_);
return v___x_1045_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_noToolchainVars(lean_object* v_env_1048_){
_start:
{
uint8_t v_noSystemCache_1049_; lean_object* v_lakeSystemCache_x3f_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___y_1054_; 
v_noSystemCache_1049_ = lean_ctor_get_uint8(v_env_1048_, sizeof(void*)*21 + 3);
v_lakeSystemCache_x3f_1050_ = lean_ctor_get(v_env_1048_, 9);
lean_inc(v_lakeSystemCache_x3f_1050_);
lean_dec_ref(v_env_1048_);
v___x_1051_ = lean_box(0);
v___x_1052_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0));
if (v_noSystemCache_1049_ == 0)
{
if (!lean_is_scalar(v_lakeSystemCache_x3f_1050_))
{
lean_object* v_val_1070_; lean_object* v___x_1072_; uint8_t v_isShared_1073_; uint8_t v_isSharedCheck_1077_; 
v_val_1070_ = lean_ctor_get(v_lakeSystemCache_x3f_1050_, 0);
v_isSharedCheck_1077_ = !lean_is_exclusive(v_lakeSystemCache_x3f_1050_);
if (v_isSharedCheck_1077_ == 0)
{
v___x_1072_ = v_lakeSystemCache_x3f_1050_;
v_isShared_1073_ = v_isSharedCheck_1077_;
goto v_resetjp_1071_;
}
else
{
lean_inc(v_val_1070_);
lean_dec(v_lakeSystemCache_x3f_1050_);
v___x_1072_ = lean_box(0);
v_isShared_1073_ = v_isSharedCheck_1077_;
goto v_resetjp_1071_;
}
v_resetjp_1071_:
{
lean_object* v___x_1075_; 
if (v_isShared_1073_ == 0)
{
v___x_1075_ = v___x_1072_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1076_; 
v_reuseFailAlloc_1076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1076_, 0, v_val_1070_);
v___x_1075_ = v_reuseFailAlloc_1076_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
v___y_1054_ = v___x_1075_;
goto v___jp_1053_;
}
}
}
else
{
v___y_1054_ = v___x_1051_;
goto v___jp_1053_;
}
}
else
{
lean_object* v___x_1078_; 
lean_dec(v_lakeSystemCache_x3f_1050_);
v___x_1078_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__16));
v___y_1054_ = v___x_1078_;
goto v___jp_1053_;
}
v___jp_1053_:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; 
v___x_1055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1055_, 0, v___x_1052_);
lean_ctor_set(v___x_1055_, 1, v___y_1054_);
v___x_1056_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__4));
v___x_1057_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__6));
v___x_1058_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__8));
v___x_1059_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__9));
v___x_1060_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__11));
v___x_1061_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__13));
v___x_1062_ = lean_obj_once(&l_Lake_Env_noToolchainVars___closed__15, &l_Lake_Env_noToolchainVars___closed__15_once, _init_l_Lake_Env_noToolchainVars___closed__15);
v___x_1063_ = lean_array_push(v___x_1062_, v___x_1055_);
v___x_1064_ = lean_array_push(v___x_1063_, v___x_1056_);
v___x_1065_ = lean_array_push(v___x_1064_, v___x_1057_);
v___x_1066_ = lean_array_push(v___x_1065_, v___x_1058_);
v___x_1067_ = lean_array_push(v___x_1066_, v___x_1059_);
v___x_1068_ = lean_array_push(v___x_1067_, v___x_1060_);
v___x_1069_ = lean_array_push(v___x_1068_, v___x_1061_);
return v___x_1069_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_1079_){
_start:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; 
v___x_1080_ = lean_box(1);
v___x_1081_ = lean_panic_fn_borrowed(v___x_1080_, v_msg_1079_);
return v___x_1081_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1085_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__2));
v___x_1086_ = lean_unsigned_to_nat(35u);
v___x_1087_ = lean_unsigned_to_nat(182u);
v___x_1088_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__1));
v___x_1089_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0));
v___x_1090_ = l_mkPanicMessageWithDecl(v___x_1089_, v___x_1088_, v___x_1087_, v___x_1086_, v___x_1085_);
return v___x_1090_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; 
v___x_1091_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__2));
v___x_1092_ = lean_unsigned_to_nat(21u);
v___x_1093_ = lean_unsigned_to_nat(183u);
v___x_1094_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__1));
v___x_1095_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0));
v___x_1096_ = l_mkPanicMessageWithDecl(v___x_1095_, v___x_1094_, v___x_1093_, v___x_1092_, v___x_1091_);
return v___x_1096_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; 
v___x_1099_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__6));
v___x_1100_ = lean_unsigned_to_nat(35u);
v___x_1101_ = lean_unsigned_to_nat(276u);
v___x_1102_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__5));
v___x_1103_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0));
v___x_1104_ = l_mkPanicMessageWithDecl(v___x_1103_, v___x_1102_, v___x_1101_, v___x_1100_, v___x_1099_);
return v___x_1104_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; 
v___x_1105_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__6));
v___x_1106_ = lean_unsigned_to_nat(21u);
v___x_1107_ = lean_unsigned_to_nat(277u);
v___x_1108_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__5));
v___x_1109_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0));
v___x_1110_ = l_mkPanicMessageWithDecl(v___x_1109_, v___x_1108_, v___x_1107_, v___x_1106_, v___x_1105_);
return v___x_1110_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(lean_object* v_k_1111_, lean_object* v_v_1112_, lean_object* v_t_1113_){
_start:
{
if (!lean_is_scalar(v_t_1113_))
{
lean_object* v_size_1114_; lean_object* v_k_1115_; lean_object* v_v_1116_; lean_object* v_l_1117_; lean_object* v_r_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1456_; 
v_size_1114_ = lean_ctor_get(v_t_1113_, 0);
v_k_1115_ = lean_ctor_get(v_t_1113_, 1);
v_v_1116_ = lean_ctor_get(v_t_1113_, 2);
v_l_1117_ = lean_ctor_get(v_t_1113_, 3);
v_r_1118_ = lean_ctor_get(v_t_1113_, 4);
v_isSharedCheck_1456_ = !lean_is_exclusive(v_t_1113_);
if (v_isSharedCheck_1456_ == 0)
{
v___x_1120_ = v_t_1113_;
v_isShared_1121_ = v_isSharedCheck_1456_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_r_1118_);
lean_inc(v_l_1117_);
lean_inc(v_v_1116_);
lean_inc(v_k_1115_);
lean_inc(v_size_1114_);
lean_dec(v_t_1113_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1456_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
uint8_t v___x_1122_; 
v___x_1122_ = lean_string_compare(v_k_1111_, v_k_1115_);
switch(v___x_1122_)
{
case 0:
{
lean_object* v___x_1123_; 
lean_dec(v_size_1114_);
v___x_1123_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(v_k_1111_, v_v_1112_, v_l_1117_);
if (!lean_is_scalar(v_r_1118_))
{
if (!lean_is_scalar(v___x_1123_))
{
lean_object* v_size_1124_; lean_object* v_size_1125_; lean_object* v_k_1126_; lean_object* v_v_1127_; lean_object* v_l_1128_; lean_object* v_r_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; uint8_t v___x_1132_; 
v_size_1124_ = lean_ctor_get(v_r_1118_, 0);
v_size_1125_ = lean_ctor_get(v___x_1123_, 0);
v_k_1126_ = lean_ctor_get(v___x_1123_, 1);
v_v_1127_ = lean_ctor_get(v___x_1123_, 2);
v_l_1128_ = lean_ctor_get(v___x_1123_, 3);
v_r_1129_ = lean_ctor_get(v___x_1123_, 4);
lean_inc(v_r_1129_);
v___x_1130_ = lean_unsigned_to_nat(3u);
v___x_1131_ = lean_nat_mul(v___x_1130_, v_size_1124_);
v___x_1132_ = lean_nat_dec_lt(v___x_1131_, v_size_1125_);
lean_dec(v___x_1131_);
if (v___x_1132_ == 0)
{
lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1137_; 
lean_dec(v_r_1129_);
v___x_1133_ = lean_unsigned_to_nat(1u);
v___x_1134_ = lean_nat_add(v___x_1133_, v_size_1125_);
v___x_1135_ = lean_nat_add(v___x_1134_, v_size_1124_);
lean_dec(v___x_1134_);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 3, v___x_1123_);
lean_ctor_set(v___x_1120_, 0, v___x_1135_);
v___x_1137_ = v___x_1120_;
goto v_reusejp_1136_;
}
else
{
lean_object* v_reuseFailAlloc_1138_; 
v_reuseFailAlloc_1138_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1138_, 0, v___x_1135_);
lean_ctor_set(v_reuseFailAlloc_1138_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1138_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1138_, 3, v___x_1123_);
lean_ctor_set(v_reuseFailAlloc_1138_, 4, v_r_1118_);
v___x_1137_ = v_reuseFailAlloc_1138_;
goto v_reusejp_1136_;
}
v_reusejp_1136_:
{
return v___x_1137_;
}
}
else
{
lean_object* v___x_1140_; uint8_t v_isShared_1141_; uint8_t v_isSharedCheck_1201_; 
lean_inc(v_l_1128_);
lean_inc(v_v_1127_);
lean_inc(v_k_1126_);
lean_inc(v_size_1125_);
v_isSharedCheck_1201_ = !lean_is_exclusive(v___x_1123_);
if (v_isSharedCheck_1201_ == 0)
{
lean_object* v_unused_1202_; lean_object* v_unused_1203_; lean_object* v_unused_1204_; lean_object* v_unused_1205_; lean_object* v_unused_1206_; 
v_unused_1202_ = lean_ctor_get(v___x_1123_, 4);
lean_dec(v_unused_1202_);
v_unused_1203_ = lean_ctor_get(v___x_1123_, 3);
lean_dec(v_unused_1203_);
v_unused_1204_ = lean_ctor_get(v___x_1123_, 2);
lean_dec(v_unused_1204_);
v_unused_1205_ = lean_ctor_get(v___x_1123_, 1);
lean_dec(v_unused_1205_);
v_unused_1206_ = lean_ctor_get(v___x_1123_, 0);
lean_dec(v_unused_1206_);
v___x_1140_ = v___x_1123_;
v_isShared_1141_ = v_isSharedCheck_1201_;
goto v_resetjp_1139_;
}
else
{
lean_dec(v___x_1123_);
v___x_1140_ = lean_box(0);
v_isShared_1141_ = v_isSharedCheck_1201_;
goto v_resetjp_1139_;
}
v_resetjp_1139_:
{
if (!lean_is_scalar(v_l_1128_))
{
if (!lean_is_scalar(v_r_1129_))
{
lean_object* v_size_1142_; lean_object* v_size_1143_; lean_object* v_k_1144_; lean_object* v_v_1145_; lean_object* v_l_1146_; lean_object* v_r_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; uint8_t v___x_1150_; 
v_size_1142_ = lean_ctor_get(v_l_1128_, 0);
v_size_1143_ = lean_ctor_get(v_r_1129_, 0);
v_k_1144_ = lean_ctor_get(v_r_1129_, 1);
v_v_1145_ = lean_ctor_get(v_r_1129_, 2);
v_l_1146_ = lean_ctor_get(v_r_1129_, 3);
v_r_1147_ = lean_ctor_get(v_r_1129_, 4);
v___x_1148_ = lean_unsigned_to_nat(2u);
v___x_1149_ = lean_nat_mul(v___x_1148_, v_size_1142_);
v___x_1150_ = lean_nat_dec_lt(v_size_1143_, v___x_1149_);
lean_dec(v___x_1149_);
if (v___x_1150_ == 0)
{
lean_object* v___x_1152_; uint8_t v_isShared_1153_; uint8_t v_isSharedCheck_1180_; 
lean_inc(v_r_1147_);
lean_inc(v_l_1146_);
lean_inc(v_v_1145_);
lean_inc(v_k_1144_);
v_isSharedCheck_1180_ = !lean_is_exclusive(v_r_1129_);
if (v_isSharedCheck_1180_ == 0)
{
lean_object* v_unused_1181_; lean_object* v_unused_1182_; lean_object* v_unused_1183_; lean_object* v_unused_1184_; lean_object* v_unused_1185_; 
v_unused_1181_ = lean_ctor_get(v_r_1129_, 4);
lean_dec(v_unused_1181_);
v_unused_1182_ = lean_ctor_get(v_r_1129_, 3);
lean_dec(v_unused_1182_);
v_unused_1183_ = lean_ctor_get(v_r_1129_, 2);
lean_dec(v_unused_1183_);
v_unused_1184_ = lean_ctor_get(v_r_1129_, 1);
lean_dec(v_unused_1184_);
v_unused_1185_ = lean_ctor_get(v_r_1129_, 0);
lean_dec(v_unused_1185_);
v___x_1152_ = v_r_1129_;
v_isShared_1153_ = v_isSharedCheck_1180_;
goto v_resetjp_1151_;
}
else
{
lean_dec(v_r_1129_);
v___x_1152_ = lean_box(0);
v_isShared_1153_ = v_isSharedCheck_1180_;
goto v_resetjp_1151_;
}
v_resetjp_1151_:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___y_1158_; lean_object* v___y_1159_; lean_object* v___y_1160_; lean_object* v___x_1168_; lean_object* v___y_1170_; 
v___x_1154_ = lean_unsigned_to_nat(1u);
v___x_1155_ = lean_nat_add(v___x_1154_, v_size_1125_);
lean_dec(v_size_1125_);
v___x_1156_ = lean_nat_add(v___x_1155_, v_size_1124_);
lean_dec(v___x_1155_);
v___x_1168_ = lean_nat_add(v___x_1154_, v_size_1142_);
if (!lean_is_scalar(v_l_1146_))
{
lean_object* v_size_1178_; 
v_size_1178_ = lean_ctor_get(v_l_1146_, 0);
lean_inc(v_size_1178_);
v___y_1170_ = v_size_1178_;
goto v___jp_1169_;
}
else
{
lean_object* v___x_1179_; 
v___x_1179_ = lean_unsigned_to_nat(0u);
v___y_1170_ = v___x_1179_;
goto v___jp_1169_;
}
v___jp_1157_:
{
lean_object* v___x_1161_; lean_object* v___x_1163_; 
v___x_1161_ = lean_nat_add(v___y_1159_, v___y_1160_);
lean_dec(v___y_1160_);
lean_dec(v___y_1159_);
if (v_isShared_1153_ == 0)
{
lean_ctor_set(v___x_1152_, 4, v_r_1118_);
lean_ctor_set(v___x_1152_, 3, v_r_1147_);
lean_ctor_set(v___x_1152_, 2, v_v_1116_);
lean_ctor_set(v___x_1152_, 1, v_k_1115_);
lean_ctor_set(v___x_1152_, 0, v___x_1161_);
v___x_1163_ = v___x_1152_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v___x_1161_);
lean_ctor_set(v_reuseFailAlloc_1167_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1167_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1167_, 3, v_r_1147_);
lean_ctor_set(v_reuseFailAlloc_1167_, 4, v_r_1118_);
v___x_1163_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
lean_object* v___x_1165_; 
if (v_isShared_1141_ == 0)
{
lean_ctor_set(v___x_1140_, 4, v___x_1163_);
lean_ctor_set(v___x_1140_, 3, v___y_1158_);
lean_ctor_set(v___x_1140_, 2, v_v_1145_);
lean_ctor_set(v___x_1140_, 1, v_k_1144_);
lean_ctor_set(v___x_1140_, 0, v___x_1156_);
v___x_1165_ = v___x_1140_;
goto v_reusejp_1164_;
}
else
{
lean_object* v_reuseFailAlloc_1166_; 
v_reuseFailAlloc_1166_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1166_, 0, v___x_1156_);
lean_ctor_set(v_reuseFailAlloc_1166_, 1, v_k_1144_);
lean_ctor_set(v_reuseFailAlloc_1166_, 2, v_v_1145_);
lean_ctor_set(v_reuseFailAlloc_1166_, 3, v___y_1158_);
lean_ctor_set(v_reuseFailAlloc_1166_, 4, v___x_1163_);
v___x_1165_ = v_reuseFailAlloc_1166_;
goto v_reusejp_1164_;
}
v_reusejp_1164_:
{
return v___x_1165_;
}
}
}
v___jp_1169_:
{
lean_object* v___x_1171_; lean_object* v___x_1173_; 
v___x_1171_ = lean_nat_add(v___x_1168_, v___y_1170_);
lean_dec(v___y_1170_);
lean_dec(v___x_1168_);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v_l_1146_);
lean_ctor_set(v___x_1120_, 3, v_l_1128_);
lean_ctor_set(v___x_1120_, 2, v_v_1127_);
lean_ctor_set(v___x_1120_, 1, v_k_1126_);
lean_ctor_set(v___x_1120_, 0, v___x_1171_);
v___x_1173_ = v___x_1120_;
goto v_reusejp_1172_;
}
else
{
lean_object* v_reuseFailAlloc_1177_; 
v_reuseFailAlloc_1177_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1177_, 0, v___x_1171_);
lean_ctor_set(v_reuseFailAlloc_1177_, 1, v_k_1126_);
lean_ctor_set(v_reuseFailAlloc_1177_, 2, v_v_1127_);
lean_ctor_set(v_reuseFailAlloc_1177_, 3, v_l_1128_);
lean_ctor_set(v_reuseFailAlloc_1177_, 4, v_l_1146_);
v___x_1173_ = v_reuseFailAlloc_1177_;
goto v_reusejp_1172_;
}
v_reusejp_1172_:
{
lean_object* v___x_1174_; 
v___x_1174_ = lean_nat_add(v___x_1154_, v_size_1124_);
if (!lean_is_scalar(v_r_1147_))
{
lean_object* v_size_1175_; 
v_size_1175_ = lean_ctor_get(v_r_1147_, 0);
lean_inc(v_size_1175_);
v___y_1158_ = v___x_1173_;
v___y_1159_ = v___x_1174_;
v___y_1160_ = v_size_1175_;
goto v___jp_1157_;
}
else
{
lean_object* v___x_1176_; 
v___x_1176_ = lean_unsigned_to_nat(0u);
v___y_1158_ = v___x_1173_;
v___y_1159_ = v___x_1174_;
v___y_1160_ = v___x_1176_;
goto v___jp_1157_;
}
}
}
}
}
else
{
lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1192_; 
v___x_1186_ = lean_unsigned_to_nat(1u);
v___x_1187_ = lean_nat_add(v___x_1186_, v_size_1125_);
lean_dec(v_size_1125_);
v___x_1188_ = lean_nat_add(v___x_1187_, v_size_1124_);
lean_dec(v___x_1187_);
v___x_1189_ = lean_nat_add(v___x_1186_, v_size_1124_);
v___x_1190_ = lean_nat_add(v___x_1189_, v_size_1143_);
lean_dec(v___x_1189_);
if (v_isShared_1141_ == 0)
{
lean_ctor_set(v___x_1140_, 4, v_r_1118_);
lean_ctor_set(v___x_1140_, 3, v_r_1129_);
lean_ctor_set(v___x_1140_, 2, v_v_1116_);
lean_ctor_set(v___x_1140_, 1, v_k_1115_);
lean_ctor_set(v___x_1140_, 0, v___x_1190_);
v___x_1192_ = v___x_1140_;
goto v_reusejp_1191_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v___x_1190_);
lean_ctor_set(v_reuseFailAlloc_1196_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1196_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1196_, 3, v_r_1129_);
lean_ctor_set(v_reuseFailAlloc_1196_, 4, v_r_1118_);
v___x_1192_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1191_;
}
v_reusejp_1191_:
{
lean_object* v___x_1194_; 
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v___x_1192_);
lean_ctor_set(v___x_1120_, 3, v_l_1128_);
lean_ctor_set(v___x_1120_, 2, v_v_1127_);
lean_ctor_set(v___x_1120_, 1, v_k_1126_);
lean_ctor_set(v___x_1120_, 0, v___x_1188_);
v___x_1194_ = v___x_1120_;
goto v_reusejp_1193_;
}
else
{
lean_object* v_reuseFailAlloc_1195_; 
v_reuseFailAlloc_1195_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1195_, 0, v___x_1188_);
lean_ctor_set(v_reuseFailAlloc_1195_, 1, v_k_1126_);
lean_ctor_set(v_reuseFailAlloc_1195_, 2, v_v_1127_);
lean_ctor_set(v_reuseFailAlloc_1195_, 3, v_l_1128_);
lean_ctor_set(v_reuseFailAlloc_1195_, 4, v___x_1192_);
v___x_1194_ = v_reuseFailAlloc_1195_;
goto v_reusejp_1193_;
}
v_reusejp_1193_:
{
return v___x_1194_;
}
}
}
}
else
{
lean_object* v___x_1197_; lean_object* v___x_1198_; 
lean_dec_ref_known(v_l_1128_, 5);
lean_del_object(v___x_1140_);
lean_dec(v_v_1127_);
lean_dec(v_k_1126_);
lean_dec(v_size_1125_);
lean_dec_ref_known(v_r_1118_, 5);
lean_del_object(v___x_1120_);
lean_dec(v_v_1116_);
lean_dec(v_k_1115_);
v___x_1197_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__3);
v___x_1198_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v___x_1197_);
return v___x_1198_;
}
}
else
{
lean_object* v___x_1199_; lean_object* v___x_1200_; 
lean_del_object(v___x_1140_);
lean_dec(v_r_1129_);
lean_dec(v_v_1127_);
lean_dec(v_k_1126_);
lean_dec(v_size_1125_);
lean_dec_ref_known(v_r_1118_, 5);
lean_del_object(v___x_1120_);
lean_dec(v_v_1116_);
lean_dec(v_k_1115_);
v___x_1199_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__4);
v___x_1200_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v___x_1199_);
return v___x_1200_;
}
}
}
}
else
{
lean_object* v_size_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1211_; 
v_size_1207_ = lean_ctor_get(v_r_1118_, 0);
v___x_1208_ = lean_unsigned_to_nat(1u);
v___x_1209_ = lean_nat_add(v___x_1208_, v_size_1207_);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 3, v___x_1123_);
lean_ctor_set(v___x_1120_, 0, v___x_1209_);
v___x_1211_ = v___x_1120_;
goto v_reusejp_1210_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v___x_1209_);
lean_ctor_set(v_reuseFailAlloc_1212_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1212_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1212_, 3, v___x_1123_);
lean_ctor_set(v_reuseFailAlloc_1212_, 4, v_r_1118_);
v___x_1211_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1210_;
}
v_reusejp_1210_:
{
return v___x_1211_;
}
}
}
else
{
if (!lean_is_scalar(v___x_1123_))
{
lean_object* v_l_1213_; 
v_l_1213_ = lean_ctor_get(v___x_1123_, 3);
if (!lean_is_scalar(v_l_1213_))
{
lean_object* v_r_1214_; 
lean_inc_ref(v_l_1213_);
v_r_1214_ = lean_ctor_get(v___x_1123_, 4);
lean_inc(v_r_1214_);
if (!lean_is_scalar(v_r_1214_))
{
lean_object* v_size_1215_; lean_object* v_k_1216_; lean_object* v_v_1217_; lean_object* v___x_1219_; uint8_t v_isShared_1220_; uint8_t v_isSharedCheck_1231_; 
v_size_1215_ = lean_ctor_get(v___x_1123_, 0);
v_k_1216_ = lean_ctor_get(v___x_1123_, 1);
v_v_1217_ = lean_ctor_get(v___x_1123_, 2);
v_isSharedCheck_1231_ = !lean_is_exclusive(v___x_1123_);
if (v_isSharedCheck_1231_ == 0)
{
lean_object* v_unused_1232_; lean_object* v_unused_1233_; 
v_unused_1232_ = lean_ctor_get(v___x_1123_, 4);
lean_dec(v_unused_1232_);
v_unused_1233_ = lean_ctor_get(v___x_1123_, 3);
lean_dec(v_unused_1233_);
v___x_1219_ = v___x_1123_;
v_isShared_1220_ = v_isSharedCheck_1231_;
goto v_resetjp_1218_;
}
else
{
lean_inc(v_v_1217_);
lean_inc(v_k_1216_);
lean_inc(v_size_1215_);
lean_dec(v___x_1123_);
v___x_1219_ = lean_box(0);
v_isShared_1220_ = v_isSharedCheck_1231_;
goto v_resetjp_1218_;
}
v_resetjp_1218_:
{
lean_object* v_size_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1226_; 
v_size_1221_ = lean_ctor_get(v_r_1214_, 0);
v___x_1222_ = lean_unsigned_to_nat(1u);
v___x_1223_ = lean_nat_add(v___x_1222_, v_size_1215_);
lean_dec(v_size_1215_);
v___x_1224_ = lean_nat_add(v___x_1222_, v_size_1221_);
if (v_isShared_1220_ == 0)
{
lean_ctor_set(v___x_1219_, 4, v_r_1118_);
lean_ctor_set(v___x_1219_, 3, v_r_1214_);
lean_ctor_set(v___x_1219_, 2, v_v_1116_);
lean_ctor_set(v___x_1219_, 1, v_k_1115_);
lean_ctor_set(v___x_1219_, 0, v___x_1224_);
v___x_1226_ = v___x_1219_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1230_; 
v_reuseFailAlloc_1230_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1230_, 0, v___x_1224_);
lean_ctor_set(v_reuseFailAlloc_1230_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1230_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1230_, 3, v_r_1214_);
lean_ctor_set(v_reuseFailAlloc_1230_, 4, v_r_1118_);
v___x_1226_ = v_reuseFailAlloc_1230_;
goto v_reusejp_1225_;
}
v_reusejp_1225_:
{
lean_object* v___x_1228_; 
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v___x_1226_);
lean_ctor_set(v___x_1120_, 3, v_l_1213_);
lean_ctor_set(v___x_1120_, 2, v_v_1217_);
lean_ctor_set(v___x_1120_, 1, v_k_1216_);
lean_ctor_set(v___x_1120_, 0, v___x_1223_);
v___x_1228_ = v___x_1120_;
goto v_reusejp_1227_;
}
else
{
lean_object* v_reuseFailAlloc_1229_; 
v_reuseFailAlloc_1229_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1229_, 0, v___x_1223_);
lean_ctor_set(v_reuseFailAlloc_1229_, 1, v_k_1216_);
lean_ctor_set(v_reuseFailAlloc_1229_, 2, v_v_1217_);
lean_ctor_set(v_reuseFailAlloc_1229_, 3, v_l_1213_);
lean_ctor_set(v_reuseFailAlloc_1229_, 4, v___x_1226_);
v___x_1228_ = v_reuseFailAlloc_1229_;
goto v_reusejp_1227_;
}
v_reusejp_1227_:
{
return v___x_1228_;
}
}
}
}
else
{
lean_object* v_k_1234_; lean_object* v_v_1235_; lean_object* v___x_1237_; uint8_t v_isShared_1238_; uint8_t v_isSharedCheck_1247_; 
v_k_1234_ = lean_ctor_get(v___x_1123_, 1);
v_v_1235_ = lean_ctor_get(v___x_1123_, 2);
v_isSharedCheck_1247_ = !lean_is_exclusive(v___x_1123_);
if (v_isSharedCheck_1247_ == 0)
{
lean_object* v_unused_1248_; lean_object* v_unused_1249_; lean_object* v_unused_1250_; 
v_unused_1248_ = lean_ctor_get(v___x_1123_, 4);
lean_dec(v_unused_1248_);
v_unused_1249_ = lean_ctor_get(v___x_1123_, 3);
lean_dec(v_unused_1249_);
v_unused_1250_ = lean_ctor_get(v___x_1123_, 0);
lean_dec(v_unused_1250_);
v___x_1237_ = v___x_1123_;
v_isShared_1238_ = v_isSharedCheck_1247_;
goto v_resetjp_1236_;
}
else
{
lean_inc(v_v_1235_);
lean_inc(v_k_1234_);
lean_dec(v___x_1123_);
v___x_1237_ = lean_box(0);
v_isShared_1238_ = v_isSharedCheck_1247_;
goto v_resetjp_1236_;
}
v_resetjp_1236_:
{
lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1242_; 
v___x_1239_ = lean_unsigned_to_nat(3u);
v___x_1240_ = lean_unsigned_to_nat(1u);
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 3, v_r_1214_);
lean_ctor_set(v___x_1237_, 2, v_v_1116_);
lean_ctor_set(v___x_1237_, 1, v_k_1115_);
lean_ctor_set(v___x_1237_, 0, v___x_1240_);
v___x_1242_ = v___x_1237_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v___x_1240_);
lean_ctor_set(v_reuseFailAlloc_1246_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1246_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1246_, 3, v_r_1214_);
lean_ctor_set(v_reuseFailAlloc_1246_, 4, v_r_1214_);
v___x_1242_ = v_reuseFailAlloc_1246_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
lean_object* v___x_1244_; 
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v___x_1242_);
lean_ctor_set(v___x_1120_, 3, v_l_1213_);
lean_ctor_set(v___x_1120_, 2, v_v_1235_);
lean_ctor_set(v___x_1120_, 1, v_k_1234_);
lean_ctor_set(v___x_1120_, 0, v___x_1239_);
v___x_1244_ = v___x_1120_;
goto v_reusejp_1243_;
}
else
{
lean_object* v_reuseFailAlloc_1245_; 
v_reuseFailAlloc_1245_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1245_, 0, v___x_1239_);
lean_ctor_set(v_reuseFailAlloc_1245_, 1, v_k_1234_);
lean_ctor_set(v_reuseFailAlloc_1245_, 2, v_v_1235_);
lean_ctor_set(v_reuseFailAlloc_1245_, 3, v_l_1213_);
lean_ctor_set(v_reuseFailAlloc_1245_, 4, v___x_1242_);
v___x_1244_ = v_reuseFailAlloc_1245_;
goto v_reusejp_1243_;
}
v_reusejp_1243_:
{
return v___x_1244_;
}
}
}
}
}
else
{
lean_object* v_r_1251_; 
v_r_1251_ = lean_ctor_get(v___x_1123_, 4);
lean_inc(v_r_1251_);
if (!lean_is_scalar(v_r_1251_))
{
lean_object* v_k_1252_; lean_object* v_v_1253_; lean_object* v___x_1255_; uint8_t v_isShared_1256_; uint8_t v_isSharedCheck_1277_; 
lean_inc(v_l_1213_);
v_k_1252_ = lean_ctor_get(v___x_1123_, 1);
v_v_1253_ = lean_ctor_get(v___x_1123_, 2);
v_isSharedCheck_1277_ = !lean_is_exclusive(v___x_1123_);
if (v_isSharedCheck_1277_ == 0)
{
lean_object* v_unused_1278_; lean_object* v_unused_1279_; lean_object* v_unused_1280_; 
v_unused_1278_ = lean_ctor_get(v___x_1123_, 4);
lean_dec(v_unused_1278_);
v_unused_1279_ = lean_ctor_get(v___x_1123_, 3);
lean_dec(v_unused_1279_);
v_unused_1280_ = lean_ctor_get(v___x_1123_, 0);
lean_dec(v_unused_1280_);
v___x_1255_ = v___x_1123_;
v_isShared_1256_ = v_isSharedCheck_1277_;
goto v_resetjp_1254_;
}
else
{
lean_inc(v_v_1253_);
lean_inc(v_k_1252_);
lean_dec(v___x_1123_);
v___x_1255_ = lean_box(0);
v_isShared_1256_ = v_isSharedCheck_1277_;
goto v_resetjp_1254_;
}
v_resetjp_1254_:
{
lean_object* v_k_1257_; lean_object* v_v_1258_; lean_object* v___x_1260_; uint8_t v_isShared_1261_; uint8_t v_isSharedCheck_1273_; 
v_k_1257_ = lean_ctor_get(v_r_1251_, 1);
v_v_1258_ = lean_ctor_get(v_r_1251_, 2);
v_isSharedCheck_1273_ = !lean_is_exclusive(v_r_1251_);
if (v_isSharedCheck_1273_ == 0)
{
lean_object* v_unused_1274_; lean_object* v_unused_1275_; lean_object* v_unused_1276_; 
v_unused_1274_ = lean_ctor_get(v_r_1251_, 4);
lean_dec(v_unused_1274_);
v_unused_1275_ = lean_ctor_get(v_r_1251_, 3);
lean_dec(v_unused_1275_);
v_unused_1276_ = lean_ctor_get(v_r_1251_, 0);
lean_dec(v_unused_1276_);
v___x_1260_ = v_r_1251_;
v_isShared_1261_ = v_isSharedCheck_1273_;
goto v_resetjp_1259_;
}
else
{
lean_inc(v_v_1258_);
lean_inc(v_k_1257_);
lean_dec(v_r_1251_);
v___x_1260_ = lean_box(0);
v_isShared_1261_ = v_isSharedCheck_1273_;
goto v_resetjp_1259_;
}
v_resetjp_1259_:
{
lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1265_; 
v___x_1262_ = lean_unsigned_to_nat(3u);
v___x_1263_ = lean_unsigned_to_nat(1u);
if (v_isShared_1261_ == 0)
{
lean_ctor_set(v___x_1260_, 4, v_l_1213_);
lean_ctor_set(v___x_1260_, 3, v_l_1213_);
lean_ctor_set(v___x_1260_, 2, v_v_1253_);
lean_ctor_set(v___x_1260_, 1, v_k_1252_);
lean_ctor_set(v___x_1260_, 0, v___x_1263_);
v___x_1265_ = v___x_1260_;
goto v_reusejp_1264_;
}
else
{
lean_object* v_reuseFailAlloc_1272_; 
v_reuseFailAlloc_1272_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1272_, 0, v___x_1263_);
lean_ctor_set(v_reuseFailAlloc_1272_, 1, v_k_1252_);
lean_ctor_set(v_reuseFailAlloc_1272_, 2, v_v_1253_);
lean_ctor_set(v_reuseFailAlloc_1272_, 3, v_l_1213_);
lean_ctor_set(v_reuseFailAlloc_1272_, 4, v_l_1213_);
v___x_1265_ = v_reuseFailAlloc_1272_;
goto v_reusejp_1264_;
}
v_reusejp_1264_:
{
lean_object* v___x_1267_; 
if (v_isShared_1256_ == 0)
{
lean_ctor_set(v___x_1255_, 4, v_l_1213_);
lean_ctor_set(v___x_1255_, 2, v_v_1116_);
lean_ctor_set(v___x_1255_, 1, v_k_1115_);
lean_ctor_set(v___x_1255_, 0, v___x_1263_);
v___x_1267_ = v___x_1255_;
goto v_reusejp_1266_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v___x_1263_);
lean_ctor_set(v_reuseFailAlloc_1271_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1271_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1271_, 3, v_l_1213_);
lean_ctor_set(v_reuseFailAlloc_1271_, 4, v_l_1213_);
v___x_1267_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1266_;
}
v_reusejp_1266_:
{
lean_object* v___x_1269_; 
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v___x_1267_);
lean_ctor_set(v___x_1120_, 3, v___x_1265_);
lean_ctor_set(v___x_1120_, 2, v_v_1258_);
lean_ctor_set(v___x_1120_, 1, v_k_1257_);
lean_ctor_set(v___x_1120_, 0, v___x_1262_);
v___x_1269_ = v___x_1120_;
goto v_reusejp_1268_;
}
else
{
lean_object* v_reuseFailAlloc_1270_; 
v_reuseFailAlloc_1270_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1270_, 0, v___x_1262_);
lean_ctor_set(v_reuseFailAlloc_1270_, 1, v_k_1257_);
lean_ctor_set(v_reuseFailAlloc_1270_, 2, v_v_1258_);
lean_ctor_set(v_reuseFailAlloc_1270_, 3, v___x_1265_);
lean_ctor_set(v_reuseFailAlloc_1270_, 4, v___x_1267_);
v___x_1269_ = v_reuseFailAlloc_1270_;
goto v_reusejp_1268_;
}
v_reusejp_1268_:
{
return v___x_1269_;
}
}
}
}
}
}
else
{
lean_object* v___x_1281_; lean_object* v___x_1283_; 
v___x_1281_ = lean_unsigned_to_nat(2u);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v_r_1251_);
lean_ctor_set(v___x_1120_, 3, v___x_1123_);
lean_ctor_set(v___x_1120_, 0, v___x_1281_);
v___x_1283_ = v___x_1120_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v___x_1281_);
lean_ctor_set(v_reuseFailAlloc_1284_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1284_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1284_, 3, v___x_1123_);
lean_ctor_set(v_reuseFailAlloc_1284_, 4, v_r_1251_);
v___x_1283_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
return v___x_1283_;
}
}
}
}
else
{
lean_object* v___x_1285_; lean_object* v___x_1287_; 
v___x_1285_ = lean_unsigned_to_nat(1u);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v___x_1123_);
lean_ctor_set(v___x_1120_, 3, v___x_1123_);
lean_ctor_set(v___x_1120_, 0, v___x_1285_);
v___x_1287_ = v___x_1120_;
goto v_reusejp_1286_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v___x_1285_);
lean_ctor_set(v_reuseFailAlloc_1288_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1288_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1288_, 3, v___x_1123_);
lean_ctor_set(v_reuseFailAlloc_1288_, 4, v___x_1123_);
v___x_1287_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1286_;
}
v_reusejp_1286_:
{
return v___x_1287_;
}
}
}
}
case 1:
{
lean_object* v___x_1290_; 
lean_dec(v_v_1116_);
lean_dec(v_k_1115_);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 2, v_v_1112_);
lean_ctor_set(v___x_1120_, 1, v_k_1111_);
v___x_1290_ = v___x_1120_;
goto v_reusejp_1289_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v_size_1114_);
lean_ctor_set(v_reuseFailAlloc_1291_, 1, v_k_1111_);
lean_ctor_set(v_reuseFailAlloc_1291_, 2, v_v_1112_);
lean_ctor_set(v_reuseFailAlloc_1291_, 3, v_l_1117_);
lean_ctor_set(v_reuseFailAlloc_1291_, 4, v_r_1118_);
v___x_1290_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1289_;
}
v_reusejp_1289_:
{
return v___x_1290_;
}
}
case 2:
{
lean_object* v___x_1292_; 
lean_dec(v_size_1114_);
v___x_1292_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(v_k_1111_, v_v_1112_, v_r_1118_);
if (!lean_is_scalar(v_l_1117_))
{
if (!lean_is_scalar(v___x_1292_))
{
lean_object* v_size_1293_; lean_object* v_size_1294_; lean_object* v_k_1295_; lean_object* v_v_1296_; lean_object* v_l_1297_; lean_object* v_r_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; uint8_t v___x_1301_; 
v_size_1293_ = lean_ctor_get(v_l_1117_, 0);
v_size_1294_ = lean_ctor_get(v___x_1292_, 0);
v_k_1295_ = lean_ctor_get(v___x_1292_, 1);
v_v_1296_ = lean_ctor_get(v___x_1292_, 2);
v_l_1297_ = lean_ctor_get(v___x_1292_, 3);
lean_inc(v_l_1297_);
v_r_1298_ = lean_ctor_get(v___x_1292_, 4);
v___x_1299_ = lean_unsigned_to_nat(3u);
v___x_1300_ = lean_nat_mul(v___x_1299_, v_size_1293_);
v___x_1301_ = lean_nat_dec_lt(v___x_1300_, v_size_1294_);
lean_dec(v___x_1300_);
if (v___x_1301_ == 0)
{
lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1306_; 
lean_dec(v_l_1297_);
v___x_1302_ = lean_unsigned_to_nat(1u);
v___x_1303_ = lean_nat_add(v___x_1302_, v_size_1293_);
v___x_1304_ = lean_nat_add(v___x_1303_, v_size_1294_);
lean_dec(v___x_1303_);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v___x_1292_);
lean_ctor_set(v___x_1120_, 0, v___x_1304_);
v___x_1306_ = v___x_1120_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v___x_1304_);
lean_ctor_set(v_reuseFailAlloc_1307_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1307_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1307_, 3, v_l_1117_);
lean_ctor_set(v_reuseFailAlloc_1307_, 4, v___x_1292_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
return v___x_1306_;
}
}
else
{
lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1368_; 
lean_inc(v_r_1298_);
lean_inc(v_v_1296_);
lean_inc(v_k_1295_);
lean_inc(v_size_1294_);
v_isSharedCheck_1368_ = !lean_is_exclusive(v___x_1292_);
if (v_isSharedCheck_1368_ == 0)
{
lean_object* v_unused_1369_; lean_object* v_unused_1370_; lean_object* v_unused_1371_; lean_object* v_unused_1372_; lean_object* v_unused_1373_; 
v_unused_1369_ = lean_ctor_get(v___x_1292_, 4);
lean_dec(v_unused_1369_);
v_unused_1370_ = lean_ctor_get(v___x_1292_, 3);
lean_dec(v_unused_1370_);
v_unused_1371_ = lean_ctor_get(v___x_1292_, 2);
lean_dec(v_unused_1371_);
v_unused_1372_ = lean_ctor_get(v___x_1292_, 1);
lean_dec(v_unused_1372_);
v_unused_1373_ = lean_ctor_get(v___x_1292_, 0);
lean_dec(v_unused_1373_);
v___x_1309_ = v___x_1292_;
v_isShared_1310_ = v_isSharedCheck_1368_;
goto v_resetjp_1308_;
}
else
{
lean_dec(v___x_1292_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1368_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
if (!lean_is_scalar(v_l_1297_))
{
if (!lean_is_scalar(v_r_1298_))
{
lean_object* v_size_1311_; lean_object* v_k_1312_; lean_object* v_v_1313_; lean_object* v_l_1314_; lean_object* v_r_1315_; lean_object* v_size_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; uint8_t v___x_1319_; 
v_size_1311_ = lean_ctor_get(v_l_1297_, 0);
v_k_1312_ = lean_ctor_get(v_l_1297_, 1);
v_v_1313_ = lean_ctor_get(v_l_1297_, 2);
v_l_1314_ = lean_ctor_get(v_l_1297_, 3);
v_r_1315_ = lean_ctor_get(v_l_1297_, 4);
v_size_1316_ = lean_ctor_get(v_r_1298_, 0);
v___x_1317_ = lean_unsigned_to_nat(2u);
v___x_1318_ = lean_nat_mul(v___x_1317_, v_size_1316_);
v___x_1319_ = lean_nat_dec_lt(v_size_1311_, v___x_1318_);
lean_dec(v___x_1318_);
if (v___x_1319_ == 0)
{
lean_object* v___x_1321_; uint8_t v_isShared_1322_; uint8_t v_isSharedCheck_1348_; 
lean_inc(v_r_1315_);
lean_inc(v_l_1314_);
lean_inc(v_v_1313_);
lean_inc(v_k_1312_);
v_isSharedCheck_1348_ = !lean_is_exclusive(v_l_1297_);
if (v_isSharedCheck_1348_ == 0)
{
lean_object* v_unused_1349_; lean_object* v_unused_1350_; lean_object* v_unused_1351_; lean_object* v_unused_1352_; lean_object* v_unused_1353_; 
v_unused_1349_ = lean_ctor_get(v_l_1297_, 4);
lean_dec(v_unused_1349_);
v_unused_1350_ = lean_ctor_get(v_l_1297_, 3);
lean_dec(v_unused_1350_);
v_unused_1351_ = lean_ctor_get(v_l_1297_, 2);
lean_dec(v_unused_1351_);
v_unused_1352_ = lean_ctor_get(v_l_1297_, 1);
lean_dec(v_unused_1352_);
v_unused_1353_ = lean_ctor_get(v_l_1297_, 0);
lean_dec(v_unused_1353_);
v___x_1321_ = v_l_1297_;
v_isShared_1322_ = v_isSharedCheck_1348_;
goto v_resetjp_1320_;
}
else
{
lean_dec(v_l_1297_);
v___x_1321_ = lean_box(0);
v_isShared_1322_ = v_isSharedCheck_1348_;
goto v_resetjp_1320_;
}
v_resetjp_1320_:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___y_1327_; lean_object* v___y_1328_; lean_object* v___y_1329_; lean_object* v___y_1338_; 
v___x_1323_ = lean_unsigned_to_nat(1u);
v___x_1324_ = lean_nat_add(v___x_1323_, v_size_1293_);
v___x_1325_ = lean_nat_add(v___x_1324_, v_size_1294_);
lean_dec(v_size_1294_);
if (!lean_is_scalar(v_l_1314_))
{
lean_object* v_size_1346_; 
v_size_1346_ = lean_ctor_get(v_l_1314_, 0);
lean_inc(v_size_1346_);
v___y_1338_ = v_size_1346_;
goto v___jp_1337_;
}
else
{
lean_object* v___x_1347_; 
v___x_1347_ = lean_unsigned_to_nat(0u);
v___y_1338_ = v___x_1347_;
goto v___jp_1337_;
}
v___jp_1326_:
{
lean_object* v___x_1330_; lean_object* v___x_1332_; 
v___x_1330_ = lean_nat_add(v___y_1327_, v___y_1329_);
lean_dec(v___y_1329_);
lean_dec(v___y_1327_);
if (v_isShared_1322_ == 0)
{
lean_ctor_set(v___x_1321_, 4, v_r_1298_);
lean_ctor_set(v___x_1321_, 3, v_r_1315_);
lean_ctor_set(v___x_1321_, 2, v_v_1296_);
lean_ctor_set(v___x_1321_, 1, v_k_1295_);
lean_ctor_set(v___x_1321_, 0, v___x_1330_);
v___x_1332_ = v___x_1321_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v___x_1330_);
lean_ctor_set(v_reuseFailAlloc_1336_, 1, v_k_1295_);
lean_ctor_set(v_reuseFailAlloc_1336_, 2, v_v_1296_);
lean_ctor_set(v_reuseFailAlloc_1336_, 3, v_r_1315_);
lean_ctor_set(v_reuseFailAlloc_1336_, 4, v_r_1298_);
v___x_1332_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
lean_object* v___x_1334_; 
if (v_isShared_1310_ == 0)
{
lean_ctor_set(v___x_1309_, 4, v___x_1332_);
lean_ctor_set(v___x_1309_, 3, v___y_1328_);
lean_ctor_set(v___x_1309_, 2, v_v_1313_);
lean_ctor_set(v___x_1309_, 1, v_k_1312_);
lean_ctor_set(v___x_1309_, 0, v___x_1325_);
v___x_1334_ = v___x_1309_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1335_; 
v_reuseFailAlloc_1335_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1335_, 0, v___x_1325_);
lean_ctor_set(v_reuseFailAlloc_1335_, 1, v_k_1312_);
lean_ctor_set(v_reuseFailAlloc_1335_, 2, v_v_1313_);
lean_ctor_set(v_reuseFailAlloc_1335_, 3, v___y_1328_);
lean_ctor_set(v_reuseFailAlloc_1335_, 4, v___x_1332_);
v___x_1334_ = v_reuseFailAlloc_1335_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
return v___x_1334_;
}
}
}
v___jp_1337_:
{
lean_object* v___x_1339_; lean_object* v___x_1341_; 
v___x_1339_ = lean_nat_add(v___x_1324_, v___y_1338_);
lean_dec(v___y_1338_);
lean_dec(v___x_1324_);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v_l_1314_);
lean_ctor_set(v___x_1120_, 0, v___x_1339_);
v___x_1341_ = v___x_1120_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v___x_1339_);
lean_ctor_set(v_reuseFailAlloc_1345_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1345_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1345_, 3, v_l_1117_);
lean_ctor_set(v_reuseFailAlloc_1345_, 4, v_l_1314_);
v___x_1341_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
lean_object* v___x_1342_; 
v___x_1342_ = lean_nat_add(v___x_1323_, v_size_1316_);
if (!lean_is_scalar(v_r_1315_))
{
lean_object* v_size_1343_; 
v_size_1343_ = lean_ctor_get(v_r_1315_, 0);
lean_inc(v_size_1343_);
v___y_1327_ = v___x_1342_;
v___y_1328_ = v___x_1341_;
v___y_1329_ = v_size_1343_;
goto v___jp_1326_;
}
else
{
lean_object* v___x_1344_; 
v___x_1344_ = lean_unsigned_to_nat(0u);
v___y_1327_ = v___x_1342_;
v___y_1328_ = v___x_1341_;
v___y_1329_ = v___x_1344_;
goto v___jp_1326_;
}
}
}
}
}
else
{
lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1359_; 
v___x_1354_ = lean_unsigned_to_nat(1u);
v___x_1355_ = lean_nat_add(v___x_1354_, v_size_1293_);
v___x_1356_ = lean_nat_add(v___x_1355_, v_size_1294_);
lean_dec(v_size_1294_);
v___x_1357_ = lean_nat_add(v___x_1355_, v_size_1311_);
lean_dec(v___x_1355_);
if (v_isShared_1310_ == 0)
{
lean_ctor_set(v___x_1309_, 4, v_l_1297_);
lean_ctor_set(v___x_1309_, 3, v_l_1117_);
lean_ctor_set(v___x_1309_, 2, v_v_1116_);
lean_ctor_set(v___x_1309_, 1, v_k_1115_);
lean_ctor_set(v___x_1309_, 0, v___x_1357_);
v___x_1359_ = v___x_1309_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1363_; 
v_reuseFailAlloc_1363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1363_, 0, v___x_1357_);
lean_ctor_set(v_reuseFailAlloc_1363_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1363_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1363_, 3, v_l_1117_);
lean_ctor_set(v_reuseFailAlloc_1363_, 4, v_l_1297_);
v___x_1359_ = v_reuseFailAlloc_1363_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
lean_object* v___x_1361_; 
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v_r_1298_);
lean_ctor_set(v___x_1120_, 3, v___x_1359_);
lean_ctor_set(v___x_1120_, 2, v_v_1296_);
lean_ctor_set(v___x_1120_, 1, v_k_1295_);
lean_ctor_set(v___x_1120_, 0, v___x_1356_);
v___x_1361_ = v___x_1120_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1362_; 
v_reuseFailAlloc_1362_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1362_, 0, v___x_1356_);
lean_ctor_set(v_reuseFailAlloc_1362_, 1, v_k_1295_);
lean_ctor_set(v_reuseFailAlloc_1362_, 2, v_v_1296_);
lean_ctor_set(v_reuseFailAlloc_1362_, 3, v___x_1359_);
lean_ctor_set(v_reuseFailAlloc_1362_, 4, v_r_1298_);
v___x_1361_ = v_reuseFailAlloc_1362_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
return v___x_1361_;
}
}
}
}
else
{
lean_object* v___x_1364_; lean_object* v___x_1365_; 
lean_dec_ref_known(v_l_1297_, 5);
lean_del_object(v___x_1309_);
lean_dec(v_v_1296_);
lean_dec(v_k_1295_);
lean_dec(v_size_1294_);
lean_dec_ref_known(v_l_1117_, 5);
lean_del_object(v___x_1120_);
lean_dec(v_v_1116_);
lean_dec(v_k_1115_);
v___x_1364_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__7);
v___x_1365_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v___x_1364_);
return v___x_1365_;
}
}
else
{
lean_object* v___x_1366_; lean_object* v___x_1367_; 
lean_del_object(v___x_1309_);
lean_dec(v_r_1298_);
lean_dec(v_v_1296_);
lean_dec(v_k_1295_);
lean_dec(v_size_1294_);
lean_dec_ref_known(v_l_1117_, 5);
lean_del_object(v___x_1120_);
lean_dec(v_v_1116_);
lean_dec(v_k_1115_);
v___x_1366_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__8);
v___x_1367_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v___x_1366_);
return v___x_1367_;
}
}
}
}
else
{
lean_object* v_size_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1378_; 
v_size_1374_ = lean_ctor_get(v_l_1117_, 0);
v___x_1375_ = lean_unsigned_to_nat(1u);
v___x_1376_ = lean_nat_add(v___x_1375_, v_size_1374_);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v___x_1292_);
lean_ctor_set(v___x_1120_, 0, v___x_1376_);
v___x_1378_ = v___x_1120_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v___x_1376_);
lean_ctor_set(v_reuseFailAlloc_1379_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1379_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1379_, 3, v_l_1117_);
lean_ctor_set(v_reuseFailAlloc_1379_, 4, v___x_1292_);
v___x_1378_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
return v___x_1378_;
}
}
}
else
{
if (!lean_is_scalar(v___x_1292_))
{
lean_object* v_l_1380_; 
v_l_1380_ = lean_ctor_get(v___x_1292_, 3);
lean_inc(v_l_1380_);
if (!lean_is_scalar(v_l_1380_))
{
lean_object* v_r_1381_; 
v_r_1381_ = lean_ctor_get(v___x_1292_, 4);
lean_inc(v_r_1381_);
if (!lean_is_scalar(v_r_1381_))
{
lean_object* v_size_1382_; lean_object* v_k_1383_; lean_object* v_v_1384_; lean_object* v___x_1386_; uint8_t v_isShared_1387_; uint8_t v_isSharedCheck_1398_; 
v_size_1382_ = lean_ctor_get(v___x_1292_, 0);
v_k_1383_ = lean_ctor_get(v___x_1292_, 1);
v_v_1384_ = lean_ctor_get(v___x_1292_, 2);
v_isSharedCheck_1398_ = !lean_is_exclusive(v___x_1292_);
if (v_isSharedCheck_1398_ == 0)
{
lean_object* v_unused_1399_; lean_object* v_unused_1400_; 
v_unused_1399_ = lean_ctor_get(v___x_1292_, 4);
lean_dec(v_unused_1399_);
v_unused_1400_ = lean_ctor_get(v___x_1292_, 3);
lean_dec(v_unused_1400_);
v___x_1386_ = v___x_1292_;
v_isShared_1387_ = v_isSharedCheck_1398_;
goto v_resetjp_1385_;
}
else
{
lean_inc(v_v_1384_);
lean_inc(v_k_1383_);
lean_inc(v_size_1382_);
lean_dec(v___x_1292_);
v___x_1386_ = lean_box(0);
v_isShared_1387_ = v_isSharedCheck_1398_;
goto v_resetjp_1385_;
}
v_resetjp_1385_:
{
lean_object* v_size_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1393_; 
v_size_1388_ = lean_ctor_get(v_l_1380_, 0);
v___x_1389_ = lean_unsigned_to_nat(1u);
v___x_1390_ = lean_nat_add(v___x_1389_, v_size_1382_);
lean_dec(v_size_1382_);
v___x_1391_ = lean_nat_add(v___x_1389_, v_size_1388_);
if (v_isShared_1387_ == 0)
{
lean_ctor_set(v___x_1386_, 4, v_l_1380_);
lean_ctor_set(v___x_1386_, 3, v_l_1117_);
lean_ctor_set(v___x_1386_, 2, v_v_1116_);
lean_ctor_set(v___x_1386_, 1, v_k_1115_);
lean_ctor_set(v___x_1386_, 0, v___x_1391_);
v___x_1393_ = v___x_1386_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v___x_1391_);
lean_ctor_set(v_reuseFailAlloc_1397_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1397_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1397_, 3, v_l_1117_);
lean_ctor_set(v_reuseFailAlloc_1397_, 4, v_l_1380_);
v___x_1393_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
lean_object* v___x_1395_; 
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v_r_1381_);
lean_ctor_set(v___x_1120_, 3, v___x_1393_);
lean_ctor_set(v___x_1120_, 2, v_v_1384_);
lean_ctor_set(v___x_1120_, 1, v_k_1383_);
lean_ctor_set(v___x_1120_, 0, v___x_1390_);
v___x_1395_ = v___x_1120_;
goto v_reusejp_1394_;
}
else
{
lean_object* v_reuseFailAlloc_1396_; 
v_reuseFailAlloc_1396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1396_, 0, v___x_1390_);
lean_ctor_set(v_reuseFailAlloc_1396_, 1, v_k_1383_);
lean_ctor_set(v_reuseFailAlloc_1396_, 2, v_v_1384_);
lean_ctor_set(v_reuseFailAlloc_1396_, 3, v___x_1393_);
lean_ctor_set(v_reuseFailAlloc_1396_, 4, v_r_1381_);
v___x_1395_ = v_reuseFailAlloc_1396_;
goto v_reusejp_1394_;
}
v_reusejp_1394_:
{
return v___x_1395_;
}
}
}
}
else
{
lean_object* v_k_1401_; lean_object* v_v_1402_; lean_object* v___x_1404_; uint8_t v_isShared_1405_; uint8_t v_isSharedCheck_1426_; 
v_k_1401_ = lean_ctor_get(v___x_1292_, 1);
v_v_1402_ = lean_ctor_get(v___x_1292_, 2);
v_isSharedCheck_1426_ = !lean_is_exclusive(v___x_1292_);
if (v_isSharedCheck_1426_ == 0)
{
lean_object* v_unused_1427_; lean_object* v_unused_1428_; lean_object* v_unused_1429_; 
v_unused_1427_ = lean_ctor_get(v___x_1292_, 4);
lean_dec(v_unused_1427_);
v_unused_1428_ = lean_ctor_get(v___x_1292_, 3);
lean_dec(v_unused_1428_);
v_unused_1429_ = lean_ctor_get(v___x_1292_, 0);
lean_dec(v_unused_1429_);
v___x_1404_ = v___x_1292_;
v_isShared_1405_ = v_isSharedCheck_1426_;
goto v_resetjp_1403_;
}
else
{
lean_inc(v_v_1402_);
lean_inc(v_k_1401_);
lean_dec(v___x_1292_);
v___x_1404_ = lean_box(0);
v_isShared_1405_ = v_isSharedCheck_1426_;
goto v_resetjp_1403_;
}
v_resetjp_1403_:
{
lean_object* v_k_1406_; lean_object* v_v_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1422_; 
v_k_1406_ = lean_ctor_get(v_l_1380_, 1);
v_v_1407_ = lean_ctor_get(v_l_1380_, 2);
v_isSharedCheck_1422_ = !lean_is_exclusive(v_l_1380_);
if (v_isSharedCheck_1422_ == 0)
{
lean_object* v_unused_1423_; lean_object* v_unused_1424_; lean_object* v_unused_1425_; 
v_unused_1423_ = lean_ctor_get(v_l_1380_, 4);
lean_dec(v_unused_1423_);
v_unused_1424_ = lean_ctor_get(v_l_1380_, 3);
lean_dec(v_unused_1424_);
v_unused_1425_ = lean_ctor_get(v_l_1380_, 0);
lean_dec(v_unused_1425_);
v___x_1409_ = v_l_1380_;
v_isShared_1410_ = v_isSharedCheck_1422_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_v_1407_);
lean_inc(v_k_1406_);
lean_dec(v_l_1380_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1422_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1414_; 
v___x_1411_ = lean_unsigned_to_nat(3u);
v___x_1412_ = lean_unsigned_to_nat(1u);
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 4, v_r_1381_);
lean_ctor_set(v___x_1409_, 3, v_r_1381_);
lean_ctor_set(v___x_1409_, 2, v_v_1116_);
lean_ctor_set(v___x_1409_, 1, v_k_1115_);
lean_ctor_set(v___x_1409_, 0, v___x_1412_);
v___x_1414_ = v___x_1409_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v___x_1412_);
lean_ctor_set(v_reuseFailAlloc_1421_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1421_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1421_, 3, v_r_1381_);
lean_ctor_set(v_reuseFailAlloc_1421_, 4, v_r_1381_);
v___x_1414_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
lean_object* v___x_1416_; 
if (v_isShared_1405_ == 0)
{
lean_ctor_set(v___x_1404_, 3, v_r_1381_);
lean_ctor_set(v___x_1404_, 0, v___x_1412_);
v___x_1416_ = v___x_1404_;
goto v_reusejp_1415_;
}
else
{
lean_object* v_reuseFailAlloc_1420_; 
v_reuseFailAlloc_1420_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1420_, 0, v___x_1412_);
lean_ctor_set(v_reuseFailAlloc_1420_, 1, v_k_1401_);
lean_ctor_set(v_reuseFailAlloc_1420_, 2, v_v_1402_);
lean_ctor_set(v_reuseFailAlloc_1420_, 3, v_r_1381_);
lean_ctor_set(v_reuseFailAlloc_1420_, 4, v_r_1381_);
v___x_1416_ = v_reuseFailAlloc_1420_;
goto v_reusejp_1415_;
}
v_reusejp_1415_:
{
lean_object* v___x_1418_; 
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v___x_1416_);
lean_ctor_set(v___x_1120_, 3, v___x_1414_);
lean_ctor_set(v___x_1120_, 2, v_v_1407_);
lean_ctor_set(v___x_1120_, 1, v_k_1406_);
lean_ctor_set(v___x_1120_, 0, v___x_1411_);
v___x_1418_ = v___x_1120_;
goto v_reusejp_1417_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v___x_1411_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v_k_1406_);
lean_ctor_set(v_reuseFailAlloc_1419_, 2, v_v_1407_);
lean_ctor_set(v_reuseFailAlloc_1419_, 3, v___x_1414_);
lean_ctor_set(v_reuseFailAlloc_1419_, 4, v___x_1416_);
v___x_1418_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1417_;
}
v_reusejp_1417_:
{
return v___x_1418_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1430_; 
v_r_1430_ = lean_ctor_get(v___x_1292_, 4);
lean_inc(v_r_1430_);
if (!lean_is_scalar(v_r_1430_))
{
lean_object* v_k_1431_; lean_object* v_v_1432_; lean_object* v___x_1434_; uint8_t v_isShared_1435_; uint8_t v_isSharedCheck_1444_; 
v_k_1431_ = lean_ctor_get(v___x_1292_, 1);
v_v_1432_ = lean_ctor_get(v___x_1292_, 2);
v_isSharedCheck_1444_ = !lean_is_exclusive(v___x_1292_);
if (v_isSharedCheck_1444_ == 0)
{
lean_object* v_unused_1445_; lean_object* v_unused_1446_; lean_object* v_unused_1447_; 
v_unused_1445_ = lean_ctor_get(v___x_1292_, 4);
lean_dec(v_unused_1445_);
v_unused_1446_ = lean_ctor_get(v___x_1292_, 3);
lean_dec(v_unused_1446_);
v_unused_1447_ = lean_ctor_get(v___x_1292_, 0);
lean_dec(v_unused_1447_);
v___x_1434_ = v___x_1292_;
v_isShared_1435_ = v_isSharedCheck_1444_;
goto v_resetjp_1433_;
}
else
{
lean_inc(v_v_1432_);
lean_inc(v_k_1431_);
lean_dec(v___x_1292_);
v___x_1434_ = lean_box(0);
v_isShared_1435_ = v_isSharedCheck_1444_;
goto v_resetjp_1433_;
}
v_resetjp_1433_:
{
lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1439_; 
v___x_1436_ = lean_unsigned_to_nat(3u);
v___x_1437_ = lean_unsigned_to_nat(1u);
if (v_isShared_1435_ == 0)
{
lean_ctor_set(v___x_1434_, 4, v_l_1380_);
lean_ctor_set(v___x_1434_, 2, v_v_1116_);
lean_ctor_set(v___x_1434_, 1, v_k_1115_);
lean_ctor_set(v___x_1434_, 0, v___x_1437_);
v___x_1439_ = v___x_1434_;
goto v_reusejp_1438_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v___x_1437_);
lean_ctor_set(v_reuseFailAlloc_1443_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1443_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1443_, 3, v_l_1380_);
lean_ctor_set(v_reuseFailAlloc_1443_, 4, v_l_1380_);
v___x_1439_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1438_;
}
v_reusejp_1438_:
{
lean_object* v___x_1441_; 
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v_r_1430_);
lean_ctor_set(v___x_1120_, 3, v___x_1439_);
lean_ctor_set(v___x_1120_, 2, v_v_1432_);
lean_ctor_set(v___x_1120_, 1, v_k_1431_);
lean_ctor_set(v___x_1120_, 0, v___x_1436_);
v___x_1441_ = v___x_1120_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v___x_1436_);
lean_ctor_set(v_reuseFailAlloc_1442_, 1, v_k_1431_);
lean_ctor_set(v_reuseFailAlloc_1442_, 2, v_v_1432_);
lean_ctor_set(v_reuseFailAlloc_1442_, 3, v___x_1439_);
lean_ctor_set(v_reuseFailAlloc_1442_, 4, v_r_1430_);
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
else
{
lean_object* v___x_1448_; lean_object* v___x_1450_; 
v___x_1448_ = lean_unsigned_to_nat(2u);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v___x_1292_);
lean_ctor_set(v___x_1120_, 3, v_r_1430_);
lean_ctor_set(v___x_1120_, 0, v___x_1448_);
v___x_1450_ = v___x_1120_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v___x_1448_);
lean_ctor_set(v_reuseFailAlloc_1451_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1451_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1451_, 3, v_r_1430_);
lean_ctor_set(v_reuseFailAlloc_1451_, 4, v___x_1292_);
v___x_1450_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
return v___x_1450_;
}
}
}
}
else
{
lean_object* v___x_1452_; lean_object* v___x_1454_; 
v___x_1452_ = lean_unsigned_to_nat(1u);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v___x_1292_);
lean_ctor_set(v___x_1120_, 3, v___x_1292_);
lean_ctor_set(v___x_1120_, 0, v___x_1452_);
v___x_1454_ = v___x_1120_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1455_; 
v_reuseFailAlloc_1455_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1455_, 0, v___x_1452_);
lean_ctor_set(v_reuseFailAlloc_1455_, 1, v_k_1115_);
lean_ctor_set(v_reuseFailAlloc_1455_, 2, v_v_1116_);
lean_ctor_set(v_reuseFailAlloc_1455_, 3, v___x_1292_);
lean_ctor_set(v_reuseFailAlloc_1455_, 4, v___x_1292_);
v___x_1454_ = v_reuseFailAlloc_1455_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
return v___x_1454_;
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
lean_object* v___x_1457_; lean_object* v___x_1458_; 
v___x_1457_ = lean_unsigned_to_nat(1u);
v___x_1458_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1458_, 0, v___x_1457_);
lean_ctor_set(v___x_1458_, 1, v_k_1111_);
lean_ctor_set(v___x_1458_, 2, v_v_1112_);
lean_ctor_set(v___x_1458_, 3, v_t_1113_);
lean_ctor_set(v___x_1458_, 4, v_t_1113_);
return v___x_1458_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1_spec__3(lean_object* v_init_1459_, lean_object* v_x_1460_){
_start:
{
if (!lean_is_scalar(v_x_1460_))
{
lean_object* v_k_1461_; lean_object* v_v_1462_; lean_object* v_l_1463_; lean_object* v_r_1464_; lean_object* v___x_1465_; uint8_t v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; 
v_k_1461_ = lean_ctor_get(v_x_1460_, 1);
lean_inc(v_k_1461_);
v_v_1462_ = lean_ctor_get(v_x_1460_, 2);
lean_inc(v_v_1462_);
v_l_1463_ = lean_ctor_get(v_x_1460_, 3);
lean_inc(v_l_1463_);
v_r_1464_ = lean_ctor_get(v_x_1460_, 4);
lean_inc(v_r_1464_);
lean_dec_ref_known(v_x_1460_, 5);
v___x_1465_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1_spec__3(v_init_1459_, v_l_1463_);
v___x_1466_ = 1;
v___x_1467_ = l_Lean_Name_toString(v_k_1461_, v___x_1466_);
v___x_1468_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1468_, 0, v_v_1462_);
v___x_1469_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(v___x_1467_, v___x_1468_, v___x_1465_);
v_init_1459_ = v___x_1469_;
v_x_1460_ = v_r_1464_;
goto _start;
}
else
{
return v_init_1459_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0(lean_object* v_m_1471_){
_start:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; 
v___x_1472_ = lean_box(1);
v___x_1473_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1_spec__3(v___x_1472_, v_m_1471_);
v___x_1474_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1474_, 0, v___x_1473_);
return v___x_1474_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_baseVars(lean_object* v_env_1480_){
_start:
{
lean_object* v_lake_1481_; lean_object* v_lean_1482_; lean_object* v_elan_x3f_1483_; lean_object* v_pkgUrlMap_1484_; uint8_t v_noCache_1485_; uint8_t v_sandbox_1486_; uint8_t v_noSandbox_1487_; lean_object* v_lakeConfig_x3f_1488_; lean_object* v_cacheKey_x3f_1489_; lean_object* v_cacheSessionToken_x3f_1490_; lean_object* v_cacheArtifactEndpoint_x3f_1491_; lean_object* v_cacheRevisionEndpoint_x3f_1492_; lean_object* v_cacheService_x3f_1493_; lean_object* v_toolchain_1494_; lean_object* v___y_1496_; lean_object* v___y_1497_; lean_object* v___y_1498_; lean_object* v___y_1499_; lean_object* v___y_1500_; lean_object* v___y_1501_; lean_object* v___y_1502_; lean_object* v___y_1503_; lean_object* v___y_1504_; lean_object* v___y_1505_; lean_object* v___y_1506_; lean_object* v___y_1507_; lean_object* v___y_1508_; lean_object* v___y_1509_; lean_object* v___y_1510_; lean_object* v___y_1511_; lean_object* v___y_1550_; lean_object* v___y_1551_; lean_object* v___y_1552_; lean_object* v___y_1553_; lean_object* v___y_1554_; lean_object* v___y_1555_; lean_object* v___y_1556_; lean_object* v___y_1557_; lean_object* v___y_1558_; lean_object* v___y_1559_; lean_object* v___y_1560_; lean_object* v___y_1581_; lean_object* v___y_1582_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___y_1585_; lean_object* v___y_1586_; lean_object* v___y_1587_; lean_object* v___y_1588_; lean_object* v___y_1589_; lean_object* v___y_1590_; lean_object* v___y_1596_; lean_object* v___y_1597_; lean_object* v___y_1598_; lean_object* v___y_1599_; lean_object* v___y_1600_; lean_object* v___y_1601_; lean_object* v___y_1602_; lean_object* v___y_1603_; lean_object* v___y_1604_; lean_object* v___y_1611_; lean_object* v___y_1612_; lean_object* v___y_1613_; lean_object* v___y_1614_; lean_object* v___y_1615_; lean_object* v___y_1616_; lean_object* v___y_1617_; lean_object* v___y_1628_; lean_object* v___y_1629_; lean_object* v___y_1630_; lean_object* v___y_1631_; lean_object* v___y_1652_; lean_object* v___y_1653_; lean_object* v___y_1654_; lean_object* v___x_1662_; lean_object* v___y_1664_; 
v_lake_1481_ = lean_ctor_get(v_env_1480_, 0);
lean_inc_ref(v_lake_1481_);
v_lean_1482_ = lean_ctor_get(v_env_1480_, 1);
lean_inc_ref(v_lean_1482_);
v_elan_x3f_1483_ = lean_ctor_get(v_env_1480_, 2);
lean_inc(v_elan_x3f_1483_);
v_pkgUrlMap_1484_ = lean_ctor_get(v_env_1480_, 5);
lean_inc(v_pkgUrlMap_1484_);
v_noCache_1485_ = lean_ctor_get_uint8(v_env_1480_, sizeof(void*)*21);
v_sandbox_1486_ = lean_ctor_get_uint8(v_env_1480_, sizeof(void*)*21 + 1);
v_noSandbox_1487_ = lean_ctor_get_uint8(v_env_1480_, sizeof(void*)*21 + 2);
v_lakeConfig_x3f_1488_ = lean_ctor_get(v_env_1480_, 10);
lean_inc(v_lakeConfig_x3f_1488_);
v_cacheKey_x3f_1489_ = lean_ctor_get(v_env_1480_, 11);
lean_inc(v_cacheKey_x3f_1489_);
v_cacheSessionToken_x3f_1490_ = lean_ctor_get(v_env_1480_, 12);
lean_inc(v_cacheSessionToken_x3f_1490_);
v_cacheArtifactEndpoint_x3f_1491_ = lean_ctor_get(v_env_1480_, 13);
lean_inc(v_cacheArtifactEndpoint_x3f_1491_);
v_cacheRevisionEndpoint_x3f_1492_ = lean_ctor_get(v_env_1480_, 14);
lean_inc(v_cacheRevisionEndpoint_x3f_1492_);
v_cacheService_x3f_1493_ = lean_ctor_get(v_env_1480_, 15);
lean_inc(v_cacheService_x3f_1493_);
v_toolchain_1494_ = lean_ctor_get(v_env_1480_, 20);
lean_inc_ref(v_toolchain_1494_);
lean_dec_ref(v_env_1480_);
v___x_1662_ = ((lean_object*)(l_Lake_Env_baseVars___closed__3));
if (!lean_is_scalar(v_elan_x3f_1483_))
{
lean_object* v_val_1678_; lean_object* v_elan_1679_; lean_object* v___x_1680_; 
v_val_1678_ = lean_ctor_get(v_elan_x3f_1483_, 0);
v_elan_1679_ = lean_ctor_get(v_val_1678_, 1);
lean_inc_ref(v_elan_1679_);
v___x_1680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1680_, 0, v_elan_1679_);
v___y_1664_ = v___x_1680_;
goto v___jp_1663_;
}
else
{
lean_object* v___x_1677_; 
v___x_1677_ = lean_box(0);
v___y_1664_ = v___x_1677_;
goto v___jp_1663_;
}
v___jp_1495_:
{
lean_object* v_sysroot_1512_; lean_object* v_lean_1513_; lean_object* v_ar_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; 
v_sysroot_1512_ = lean_ctor_get(v_lean_1482_, 0);
v_lean_1513_ = lean_ctor_get(v_lean_1482_, 7);
v_ar_1514_ = lean_ctor_get(v_lean_1482_, 13);
lean_inc_ref(v___y_1508_);
v___x_1515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1515_, 0, v___y_1508_);
lean_ctor_set(v___x_1515_, 1, v___y_1511_);
v___x_1516_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__7));
lean_inc_ref(v_lean_1513_);
v___x_1517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1517_, 0, v_lean_1513_);
v___x_1518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1516_);
lean_ctor_set(v___x_1518_, 1, v___x_1517_);
v___x_1519_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__10));
lean_inc_ref(v_sysroot_1512_);
v___x_1520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1520_, 0, v_sysroot_1512_);
v___x_1521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1521_, 0, v___x_1519_);
lean_ctor_set(v___x_1521_, 1, v___x_1520_);
v___x_1522_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__12));
lean_inc_ref(v_ar_1514_);
v___x_1523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1523_, 0, v_ar_1514_);
v___x_1524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1522_);
lean_ctor_set(v___x_1524_, 1, v___x_1523_);
v___x_1525_ = ((lean_object*)(l_Lake_Env_baseVars___closed__0));
v___x_1526_ = l_Lake_LeanInstall_leanCc_x3f(v_lean_1482_);
lean_dec_ref(v_lean_1482_);
v___x_1527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1527_, 0, v___x_1525_);
lean_ctor_set(v___x_1527_, 1, v___x_1526_);
v___x_1528_ = lean_unsigned_to_nat(19u);
v___x_1529_ = lean_mk_empty_array_with_capacity(v___x_1528_);
v___x_1530_ = lean_array_push(v___x_1529_, v___y_1502_);
v___x_1531_ = lean_array_push(v___x_1530_, v___y_1504_);
v___x_1532_ = lean_array_push(v___x_1531_, v___y_1507_);
v___x_1533_ = lean_array_push(v___x_1532_, v___y_1506_);
v___x_1534_ = lean_array_push(v___x_1533_, v___y_1501_);
v___x_1535_ = lean_array_push(v___x_1534_, v___y_1500_);
v___x_1536_ = lean_array_push(v___x_1535_, v___y_1503_);
v___x_1537_ = lean_array_push(v___x_1536_, v___y_1499_);
v___x_1538_ = lean_array_push(v___x_1537_, v___y_1510_);
v___x_1539_ = lean_array_push(v___x_1538_, v___y_1509_);
v___x_1540_ = lean_array_push(v___x_1539_, v___y_1496_);
v___x_1541_ = lean_array_push(v___x_1540_, v___y_1498_);
v___x_1542_ = lean_array_push(v___x_1541_, v___y_1505_);
v___x_1543_ = lean_array_push(v___x_1542_, v___y_1497_);
v___x_1544_ = lean_array_push(v___x_1543_, v___x_1515_);
v___x_1545_ = lean_array_push(v___x_1544_, v___x_1518_);
v___x_1546_ = lean_array_push(v___x_1545_, v___x_1521_);
v___x_1547_ = lean_array_push(v___x_1546_, v___x_1524_);
v___x_1548_ = lean_array_push(v___x_1547_, v___x_1527_);
return v___x_1548_;
}
v___jp_1549_:
{
lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; 
lean_inc(v___y_1560_);
lean_inc_ref(v___y_1558_);
v___x_1561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1561_, 0, v___y_1558_);
lean_ctor_set(v___x_1561_, 1, v___y_1560_);
v___x_1562_ = ((lean_object*)(l_Lake_Env_compute___closed__10));
v___x_1563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1563_, 0, v___x_1562_);
lean_ctor_set(v___x_1563_, 1, v_cacheKey_x3f_1489_);
v___x_1564_ = ((lean_object*)(l_Lake_Env_compute___closed__11));
v___x_1565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1565_, 0, v___x_1564_);
lean_ctor_set(v___x_1565_, 1, v_cacheSessionToken_x3f_1490_);
v___x_1566_ = ((lean_object*)(l_Lake_Env_compute___closed__12));
v___x_1567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1567_, 0, v___x_1566_);
lean_ctor_set(v___x_1567_, 1, v_cacheArtifactEndpoint_x3f_1491_);
v___x_1568_ = ((lean_object*)(l_Lake_Env_compute___closed__13));
v___x_1569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1569_, 0, v___x_1568_);
lean_ctor_set(v___x_1569_, 1, v_cacheRevisionEndpoint_x3f_1492_);
v___x_1570_ = ((lean_object*)(l_Lake_Env_compute___closed__14));
if (!lean_is_scalar(v_cacheService_x3f_1493_))
{
lean_object* v_val_1572_; lean_object* v___x_1574_; uint8_t v_isShared_1575_; uint8_t v_isSharedCheck_1579_; 
v_val_1572_ = lean_ctor_get(v_cacheService_x3f_1493_, 0);
v_isSharedCheck_1579_ = !lean_is_exclusive(v_cacheService_x3f_1493_);
if (v_isSharedCheck_1579_ == 0)
{
v___x_1574_ = v_cacheService_x3f_1493_;
v_isShared_1575_ = v_isSharedCheck_1579_;
goto v_resetjp_1573_;
}
else
{
lean_inc(v_val_1572_);
lean_dec(v_cacheService_x3f_1493_);
v___x_1574_ = lean_box(0);
v_isShared_1575_ = v_isSharedCheck_1579_;
goto v_resetjp_1573_;
}
v_resetjp_1573_:
{
lean_object* v___x_1577_; 
if (v_isShared_1575_ == 0)
{
v___x_1577_ = v___x_1574_;
goto v_reusejp_1576_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v_val_1572_);
v___x_1577_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1576_;
}
v_reusejp_1576_:
{
v___y_1496_ = v___x_1563_;
v___y_1497_ = v___x_1569_;
v___y_1498_ = v___x_1565_;
v___y_1499_ = v___y_1553_;
v___y_1500_ = v___y_1556_;
v___y_1501_ = v___y_1557_;
v___y_1502_ = v___y_1550_;
v___y_1503_ = v___y_1551_;
v___y_1504_ = v___y_1552_;
v___y_1505_ = v___x_1567_;
v___y_1506_ = v___y_1554_;
v___y_1507_ = v___y_1555_;
v___y_1508_ = v___x_1570_;
v___y_1509_ = v___x_1561_;
v___y_1510_ = v___y_1559_;
v___y_1511_ = v___x_1577_;
goto v___jp_1495_;
}
}
}
else
{
lean_object* v___x_1571_; 
v___x_1571_ = lean_box(0);
v___y_1496_ = v___x_1563_;
v___y_1497_ = v___x_1569_;
v___y_1498_ = v___x_1565_;
v___y_1499_ = v___y_1553_;
v___y_1500_ = v___y_1556_;
v___y_1501_ = v___y_1557_;
v___y_1502_ = v___y_1550_;
v___y_1503_ = v___y_1551_;
v___y_1504_ = v___y_1552_;
v___y_1505_ = v___x_1567_;
v___y_1506_ = v___y_1554_;
v___y_1507_ = v___y_1555_;
v___y_1508_ = v___x_1570_;
v___y_1509_ = v___x_1561_;
v___y_1510_ = v___y_1559_;
v___y_1511_ = v___x_1571_;
goto v___jp_1495_;
}
}
v___jp_1580_:
{
lean_object* v___x_1591_; lean_object* v___x_1592_; 
lean_inc(v___y_1590_);
lean_inc_ref(v___y_1585_);
v___x_1591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1591_, 0, v___y_1585_);
lean_ctor_set(v___x_1591_, 1, v___y_1590_);
v___x_1592_ = ((lean_object*)(l_Lake_Env_compute___closed__6));
if (v_noSandbox_1487_ == 0)
{
lean_object* v___x_1593_; 
v___x_1593_ = lean_box(0);
v___y_1550_ = v___y_1581_;
v___y_1551_ = v___y_1582_;
v___y_1552_ = v___y_1583_;
v___y_1553_ = v___y_1584_;
v___y_1554_ = v___y_1586_;
v___y_1555_ = v___y_1588_;
v___y_1556_ = v___y_1587_;
v___y_1557_ = v___y_1589_;
v___y_1558_ = v___x_1592_;
v___y_1559_ = v___x_1591_;
v___y_1560_ = v___x_1593_;
goto v___jp_1549_;
}
else
{
lean_object* v___x_1594_; 
v___x_1594_ = ((lean_object*)(l_Lake_Env_compute___closed__3));
v___y_1550_ = v___y_1581_;
v___y_1551_ = v___y_1582_;
v___y_1552_ = v___y_1583_;
v___y_1553_ = v___y_1584_;
v___y_1554_ = v___y_1586_;
v___y_1555_ = v___y_1588_;
v___y_1556_ = v___y_1587_;
v___y_1557_ = v___y_1589_;
v___y_1558_ = v___x_1592_;
v___y_1559_ = v___x_1591_;
v___y_1560_ = v___x_1594_;
goto v___jp_1549_;
}
}
v___jp_1595_:
{
lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; 
lean_inc_ref(v___y_1604_);
v___x_1605_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1605_, 0, v___y_1604_);
lean_inc_ref(v___y_1598_);
v___x_1606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___y_1598_);
lean_ctor_set(v___x_1606_, 1, v___x_1605_);
v___x_1607_ = ((lean_object*)(l_Lake_Env_compute___closed__5));
if (v_sandbox_1486_ == 0)
{
lean_object* v___x_1608_; 
v___x_1608_ = lean_box(0);
v___y_1581_ = v___y_1596_;
v___y_1582_ = v___y_1597_;
v___y_1583_ = v___y_1599_;
v___y_1584_ = v___x_1606_;
v___y_1585_ = v___x_1607_;
v___y_1586_ = v___y_1600_;
v___y_1587_ = v___y_1602_;
v___y_1588_ = v___y_1601_;
v___y_1589_ = v___y_1603_;
v___y_1590_ = v___x_1608_;
goto v___jp_1580_;
}
else
{
lean_object* v___x_1609_; 
v___x_1609_ = ((lean_object*)(l_Lake_Env_compute___closed__3));
v___y_1581_ = v___y_1596_;
v___y_1582_ = v___y_1597_;
v___y_1583_ = v___y_1599_;
v___y_1584_ = v___x_1606_;
v___y_1585_ = v___x_1607_;
v___y_1586_ = v___y_1600_;
v___y_1587_ = v___y_1602_;
v___y_1588_ = v___y_1601_;
v___y_1589_ = v___y_1603_;
v___y_1590_ = v___x_1609_;
goto v___jp_1580_;
}
}
v___jp_1610_:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; 
lean_inc_ref(v___y_1613_);
v___x_1618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1618_, 0, v___y_1613_);
lean_ctor_set(v___x_1618_, 1, v___y_1617_);
v___x_1619_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__0));
v___x_1620_ = l_Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0(v_pkgUrlMap_1484_);
v___x_1621_ = l_Lean_Json_compress(v___x_1620_);
v___x_1622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1622_, 0, v___x_1621_);
v___x_1623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1623_, 0, v___x_1619_);
lean_ctor_set(v___x_1623_, 1, v___x_1622_);
v___x_1624_ = ((lean_object*)(l_Lake_Env_compute___closed__4));
if (v_noCache_1485_ == 0)
{
lean_object* v___x_1625_; 
v___x_1625_ = ((lean_object*)(l_Lake_Env_baseVars___closed__1));
v___y_1596_ = v___y_1611_;
v___y_1597_ = v___x_1623_;
v___y_1598_ = v___x_1624_;
v___y_1599_ = v___y_1612_;
v___y_1600_ = v___y_1614_;
v___y_1601_ = v___y_1615_;
v___y_1602_ = v___x_1618_;
v___y_1603_ = v___y_1616_;
v___y_1604_ = v___x_1625_;
goto v___jp_1595_;
}
else
{
lean_object* v___x_1626_; 
v___x_1626_ = ((lean_object*)(l_Lake_Env_baseVars___closed__2));
v___y_1596_ = v___y_1611_;
v___y_1597_ = v___x_1623_;
v___y_1598_ = v___x_1624_;
v___y_1599_ = v___y_1612_;
v___y_1600_ = v___y_1614_;
v___y_1601_ = v___y_1615_;
v___y_1602_ = v___x_1618_;
v___y_1603_ = v___y_1616_;
v___y_1604_ = v___x_1626_;
goto v___jp_1595_;
}
}
v___jp_1627_:
{
lean_object* v_home_1632_; lean_object* v_lake_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
v_home_1632_ = lean_ctor_get(v_lake_1481_, 0);
lean_inc_ref(v_home_1632_);
v_lake_1633_ = lean_ctor_get(v_lake_1481_, 5);
lean_inc_ref(v_lake_1633_);
lean_dec_ref(v_lake_1481_);
lean_inc_ref(v___y_1630_);
v___x_1634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1634_, 0, v___y_1630_);
lean_ctor_set(v___x_1634_, 1, v___y_1631_);
v___x_1635_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__1));
v___x_1636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1636_, 0, v_lake_1633_);
v___x_1637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1637_, 0, v___x_1635_);
lean_ctor_set(v___x_1637_, 1, v___x_1636_);
v___x_1638_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__5));
v___x_1639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1639_, 0, v_home_1632_);
v___x_1640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1640_, 0, v___x_1638_);
lean_ctor_set(v___x_1640_, 1, v___x_1639_);
v___x_1641_ = ((lean_object*)(l_Lake_Env_compute___closed__9));
if (lean_obj_tag(v_lakeConfig_x3f_1488_) == 1)
{
lean_object* v_val_1642_; lean_object* v___x_1644_; uint8_t v_isShared_1645_; uint8_t v_isSharedCheck_1649_; 
v_val_1642_ = lean_ctor_get(v_lakeConfig_x3f_1488_, 0);
v_isSharedCheck_1649_ = !lean_is_exclusive(v_lakeConfig_x3f_1488_);
if (v_isSharedCheck_1649_ == 0)
{
v___x_1644_ = v_lakeConfig_x3f_1488_;
v_isShared_1645_ = v_isSharedCheck_1649_;
goto v_resetjp_1643_;
}
else
{
lean_inc(v_val_1642_);
lean_dec(v_lakeConfig_x3f_1488_);
v___x_1644_ = lean_box(0);
v_isShared_1645_ = v_isSharedCheck_1649_;
goto v_resetjp_1643_;
}
v_resetjp_1643_:
{
lean_object* v___x_1647_; 
if (v_isShared_1645_ == 0)
{
v___x_1647_ = v___x_1644_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v_val_1642_);
v___x_1647_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
v___y_1611_ = v___y_1628_;
v___y_1612_ = v___y_1629_;
v___y_1613_ = v___x_1641_;
v___y_1614_ = v___x_1637_;
v___y_1615_ = v___x_1634_;
v___y_1616_ = v___x_1640_;
v___y_1617_ = v___x_1647_;
goto v___jp_1610_;
}
}
}
else
{
lean_object* v___x_1650_; 
lean_dec(v_lakeConfig_x3f_1488_);
v___x_1650_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__16));
v___y_1611_ = v___y_1628_;
v___y_1612_ = v___y_1629_;
v___y_1613_ = v___x_1641_;
v___y_1614_ = v___x_1637_;
v___y_1615_ = v___x_1634_;
v___y_1616_ = v___x_1640_;
v___y_1617_ = v___x_1650_;
goto v___jp_1610_;
}
}
v___jp_1651_:
{
lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; uint8_t v___x_1659_; 
lean_inc_ref(v___y_1653_);
v___x_1655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1655_, 0, v___y_1653_);
lean_ctor_set(v___x_1655_, 1, v___y_1654_);
v___x_1656_ = ((lean_object*)(l_Lake_Env_computeToolchain___closed__0));
v___x_1657_ = lean_string_utf8_byte_size(v_toolchain_1494_);
v___x_1658_ = lean_unsigned_to_nat(0u);
v___x_1659_ = lean_nat_dec_eq(v___x_1657_, v___x_1658_);
if (v___x_1659_ == 0)
{
lean_object* v___x_1660_; 
v___x_1660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1660_, 0, v_toolchain_1494_);
v___y_1628_ = v___y_1652_;
v___y_1629_ = v___x_1655_;
v___y_1630_ = v___x_1656_;
v___y_1631_ = v___x_1660_;
goto v___jp_1627_;
}
else
{
lean_object* v___x_1661_; 
lean_dec_ref(v_toolchain_1494_);
v___x_1661_ = lean_box(0);
v___y_1628_ = v___y_1652_;
v___y_1629_ = v___x_1655_;
v___y_1630_ = v___x_1656_;
v___y_1631_ = v___x_1661_;
goto v___jp_1627_;
}
}
v___jp_1663_:
{
lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1665_, 0, v___x_1662_);
lean_ctor_set(v___x_1665_, 1, v___y_1664_);
v___x_1666_ = ((lean_object*)(l_Lake_Env_baseVars___closed__4));
if (!lean_is_scalar(v_elan_x3f_1483_))
{
lean_object* v_val_1668_; lean_object* v___x_1670_; uint8_t v_isShared_1671_; uint8_t v_isSharedCheck_1676_; 
v_val_1668_ = lean_ctor_get(v_elan_x3f_1483_, 0);
v_isSharedCheck_1676_ = !lean_is_exclusive(v_elan_x3f_1483_);
if (v_isSharedCheck_1676_ == 0)
{
v___x_1670_ = v_elan_x3f_1483_;
v_isShared_1671_ = v_isSharedCheck_1676_;
goto v_resetjp_1669_;
}
else
{
lean_inc(v_val_1668_);
lean_dec(v_elan_x3f_1483_);
v___x_1670_ = lean_box(0);
v_isShared_1671_ = v_isSharedCheck_1676_;
goto v_resetjp_1669_;
}
v_resetjp_1669_:
{
lean_object* v_home_1672_; lean_object* v___x_1674_; 
v_home_1672_ = lean_ctor_get(v_val_1668_, 0);
lean_inc_ref(v_home_1672_);
lean_dec(v_val_1668_);
if (v_isShared_1671_ == 0)
{
lean_ctor_set(v___x_1670_, 0, v_home_1672_);
v___x_1674_ = v___x_1670_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1675_; 
v_reuseFailAlloc_1675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1675_, 0, v_home_1672_);
v___x_1674_ = v_reuseFailAlloc_1675_;
goto v_reusejp_1673_;
}
v_reusejp_1673_:
{
v___y_1652_ = v___x_1665_;
v___y_1653_ = v___x_1666_;
v___y_1654_ = v___x_1674_;
goto v___jp_1651_;
}
}
}
else
{
lean_object* v___x_1667_; 
v___x_1667_ = lean_box(0);
v___y_1652_ = v___x_1665_;
v___y_1653_ = v___x_1666_;
v___y_1654_ = v___x_1667_;
goto v___jp_1651_;
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1681_, lean_object* v_msg_1682_){
_start:
{
lean_object* v___x_1683_; 
v___x_1683_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v_msg_1682_);
return v___x_1683_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0(lean_object* v_00_u03b2_1684_, lean_object* v_k_1685_, lean_object* v_v_1686_, lean_object* v_t_1687_){
_start:
{
lean_object* v___x_1688_; 
v___x_1688_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(v_k_1685_, v_v_1686_, v_t_1687_);
return v___x_1688_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1(lean_object* v_init_1689_, lean_object* v_t_1690_){
_start:
{
lean_object* v___x_1691_; 
v___x_1691_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1_spec__3(v_init_1689_, v_t_1690_);
return v___x_1691_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__0(lean_object* v_x_1692_){
_start:
{
lean_object* v___x_1693_; 
v___x_1693_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__16));
return v___x_1693_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__0___boxed(lean_object* v_x_1694_){
_start:
{
lean_object* v_res_1695_; 
v_res_1695_ = l_Lake_Env_vars___lam__0(v_x_1694_);
lean_dec(v_x_1694_);
return v_res_1695_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__1(uint8_t v_b_1700_){
_start:
{
if (v_b_1700_ == 0)
{
lean_object* v___x_1701_; 
v___x_1701_ = ((lean_object*)(l_Lake_Env_vars___lam__1___closed__0));
return v___x_1701_;
}
else
{
lean_object* v___x_1702_; 
v___x_1702_ = ((lean_object*)(l_Lake_Env_vars___lam__1___closed__1));
return v___x_1702_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__1___boxed(lean_object* v_b_1703_){
_start:
{
uint8_t v_b_boxed_1704_; lean_object* v_res_1705_; 
v_b_boxed_1704_ = lean_unbox(v_b_1703_);
v_res_1705_ = l_Lake_Env_vars___lam__1(v_b_boxed_1704_);
return v_res_1705_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars(lean_object* v_env_1706_){
_start:
{
lean_object* v_enableArtifactCache_x3f_1707_; lean_object* v_restoreAllArtifacts_x3f_1708_; lean_object* v_lakeCache_x3f_1709_; lean_object* v___x_1710_; lean_object* v___y_1712_; lean_object* v___y_1713_; lean_object* v___y_1714_; lean_object* v___y_1715_; lean_object* v___y_1754_; lean_object* v___y_1755_; lean_object* v___y_1756_; lean_object* v___x_1763_; lean_object* v___y_1765_; 
v_enableArtifactCache_x3f_1707_ = lean_ctor_get(v_env_1706_, 6);
v_restoreAllArtifacts_x3f_1708_ = lean_ctor_get(v_env_1706_, 7);
v_lakeCache_x3f_1709_ = lean_ctor_get(v_env_1706_, 8);
lean_inc(v_lakeCache_x3f_1709_);
lean_inc_ref(v_env_1706_);
v___x_1710_ = l_Lake_Env_baseVars(v_env_1706_);
v___x_1763_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0));
if (lean_obj_tag(v_lakeCache_x3f_1709_) == 1)
{
lean_object* v_val_1772_; lean_object* v___x_1774_; uint8_t v_isShared_1775_; uint8_t v_isSharedCheck_1779_; 
v_val_1772_ = lean_ctor_get(v_lakeCache_x3f_1709_, 0);
v_isSharedCheck_1779_ = !lean_is_exclusive(v_lakeCache_x3f_1709_);
if (v_isSharedCheck_1779_ == 0)
{
v___x_1774_ = v_lakeCache_x3f_1709_;
v_isShared_1775_ = v_isSharedCheck_1779_;
goto v_resetjp_1773_;
}
else
{
lean_inc(v_val_1772_);
lean_dec(v_lakeCache_x3f_1709_);
v___x_1774_ = lean_box(0);
v_isShared_1775_ = v_isSharedCheck_1779_;
goto v_resetjp_1773_;
}
v_resetjp_1773_:
{
lean_object* v___x_1777_; 
if (v_isShared_1775_ == 0)
{
v___x_1777_ = v___x_1774_;
goto v_reusejp_1776_;
}
else
{
lean_object* v_reuseFailAlloc_1778_; 
v_reuseFailAlloc_1778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1778_, 0, v_val_1772_);
v___x_1777_ = v_reuseFailAlloc_1778_;
goto v_reusejp_1776_;
}
v_reusejp_1776_:
{
v___y_1765_ = v___x_1777_;
goto v___jp_1764_;
}
}
}
else
{
lean_object* v___x_1780_; 
lean_dec(v_lakeCache_x3f_1709_);
v___x_1780_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__16));
v___y_1765_ = v___x_1780_;
goto v___jp_1764_;
}
v___jp_1711_:
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v_vars_1745_; uint8_t v___x_1746_; 
lean_inc_ref(v___y_1712_);
v___x_1716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1716_, 0, v___y_1712_);
lean_ctor_set(v___x_1716_, 1, v___y_1715_);
v___x_1717_ = ((lean_object*)(l_Lake_Env_compute___closed__16));
v___x_1718_ = l_Lake_Env_leanPath(v_env_1706_);
v___x_1719_ = l_System_SearchPath_toString(v___x_1718_);
v___x_1720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1720_, 0, v___x_1719_);
v___x_1721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1721_, 0, v___x_1717_);
lean_ctor_set(v___x_1721_, 1, v___x_1720_);
v___x_1722_ = ((lean_object*)(l_Lake_Env_compute___closed__17));
v___x_1723_ = l_Lake_Env_leanSrcPath(v_env_1706_);
v___x_1724_ = l_System_SearchPath_toString(v___x_1723_);
v___x_1725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1725_, 0, v___x_1724_);
v___x_1726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1726_, 0, v___x_1722_);
lean_ctor_set(v___x_1726_, 1, v___x_1725_);
v___x_1727_ = ((lean_object*)(l_Lake_Env_compute___closed__15));
v___x_1728_ = l_Lake_Env_leanGithash(v_env_1706_);
v___x_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1728_);
v___x_1730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1727_);
lean_ctor_set(v___x_1730_, 1, v___x_1729_);
v___x_1731_ = ((lean_object*)(l_Lake_Env_compute___closed__18));
v___x_1732_ = l_Lake_Env_path(v_env_1706_);
v___x_1733_ = l_System_SearchPath_toString(v___x_1732_);
v___x_1734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1734_, 0, v___x_1733_);
v___x_1735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1735_, 0, v___x_1731_);
lean_ctor_set(v___x_1735_, 1, v___x_1734_);
v___x_1736_ = lean_unsigned_to_nat(7u);
v___x_1737_ = lean_mk_empty_array_with_capacity(v___x_1736_);
v___x_1738_ = lean_array_push(v___x_1737_, v___y_1714_);
v___x_1739_ = lean_array_push(v___x_1738_, v___y_1713_);
v___x_1740_ = lean_array_push(v___x_1739_, v___x_1716_);
v___x_1741_ = lean_array_push(v___x_1740_, v___x_1721_);
v___x_1742_ = lean_array_push(v___x_1741_, v___x_1726_);
v___x_1743_ = lean_array_push(v___x_1742_, v___x_1730_);
v___x_1744_ = lean_array_push(v___x_1743_, v___x_1735_);
v_vars_1745_ = l_Array_append___redArg(v___x_1710_, v___x_1744_);
lean_dec_ref(v___x_1744_);
v___x_1746_ = l_System_Platform_isWindows;
if (v___x_1746_ == 0)
{
lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; 
v___x_1747_ = l_Lake_sharedLibPathEnvVar;
v___x_1748_ = l_Lake_Env_sharedLibPath(v_env_1706_);
v___x_1749_ = l_System_SearchPath_toString(v___x_1748_);
v___x_1750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1750_, 0, v___x_1749_);
v___x_1751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1751_, 0, v___x_1747_);
lean_ctor_set(v___x_1751_, 1, v___x_1750_);
v___x_1752_ = lean_array_push(v_vars_1745_, v___x_1751_);
return v___x_1752_;
}
else
{
lean_dec_ref(v_env_1706_);
return v_vars_1745_;
}
}
v___jp_1753_:
{
lean_object* v___x_1757_; lean_object* v___x_1758_; 
lean_inc_ref(v___y_1755_);
v___x_1757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1757_, 0, v___y_1755_);
lean_ctor_set(v___x_1757_, 1, v___y_1756_);
v___x_1758_ = ((lean_object*)(l_Lake_Env_compute___closed__8));
if (lean_obj_tag(v_restoreAllArtifacts_x3f_1708_) == 1)
{
lean_object* v_val_1759_; uint8_t v___x_1760_; lean_object* v___x_1761_; 
v_val_1759_ = lean_ctor_get(v_restoreAllArtifacts_x3f_1708_, 0);
v___x_1760_ = lean_unbox(v_val_1759_);
v___x_1761_ = l_Lake_Env_vars___lam__1(v___x_1760_);
v___y_1712_ = v___x_1758_;
v___y_1713_ = v___x_1757_;
v___y_1714_ = v___y_1754_;
v___y_1715_ = v___x_1761_;
goto v___jp_1711_;
}
else
{
lean_object* v___x_1762_; 
v___x_1762_ = l_Lake_Env_vars___lam__0(v_restoreAllArtifacts_x3f_1708_);
v___y_1712_ = v___x_1758_;
v___y_1713_ = v___x_1757_;
v___y_1714_ = v___y_1754_;
v___y_1715_ = v___x_1762_;
goto v___jp_1711_;
}
}
v___jp_1764_:
{
lean_object* v___x_1766_; lean_object* v___x_1767_; 
v___x_1766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1766_, 0, v___x_1763_);
lean_ctor_set(v___x_1766_, 1, v___y_1765_);
v___x_1767_ = ((lean_object*)(l_Lake_Env_compute___closed__7));
if (lean_obj_tag(v_enableArtifactCache_x3f_1707_) == 1)
{
lean_object* v_val_1768_; uint8_t v___x_1769_; lean_object* v___x_1770_; 
v_val_1768_ = lean_ctor_get(v_enableArtifactCache_x3f_1707_, 0);
v___x_1769_ = lean_unbox(v_val_1768_);
v___x_1770_ = l_Lake_Env_vars___lam__1(v___x_1769_);
v___y_1754_ = v___x_1766_;
v___y_1755_ = v___x_1767_;
v___y_1756_ = v___x_1770_;
goto v___jp_1753_;
}
else
{
lean_object* v___x_1771_; 
v___x_1771_ = l_Lake_Env_vars___lam__0(v_enableArtifactCache_x3f_1707_);
v___y_1754_ = v___x_1766_;
v___y_1755_ = v___x_1767_;
v___y_1756_ = v___x_1771_;
goto v___jp_1753_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanSearchPath(lean_object* v_env_1781_){
_start:
{
lean_object* v_lake_1782_; lean_object* v_lean_1783_; lean_object* v_libDir_1784_; lean_object* v_leanLibDir_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; 
v_lake_1782_ = lean_ctor_get(v_env_1781_, 0);
v_lean_1783_ = lean_ctor_get(v_env_1781_, 1);
v_libDir_1784_ = lean_ctor_get(v_lake_1782_, 3);
v_leanLibDir_1785_ = lean_ctor_get(v_lean_1783_, 3);
v___x_1786_ = l_Lake_Env_leanPath(v_env_1781_);
lean_inc_ref(v_leanLibDir_1785_);
v___x_1787_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1787_, 0, v_leanLibDir_1785_);
lean_ctor_set(v___x_1787_, 1, v___x_1786_);
lean_inc_ref(v_libDir_1784_);
v___x_1788_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1788_, 0, v_libDir_1784_);
lean_ctor_set(v___x_1788_, 1, v___x_1787_);
return v___x_1788_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanSearchPath___boxed(lean_object* v_env_1789_){
_start:
{
lean_object* v_res_1790_; 
v_res_1790_ = l_Lake_Env_leanSearchPath(v_env_1789_);
lean_dec_ref(v_env_1789_);
return v_res_1790_;
}
}
lean_object* runtime_initialize_Lake_Config_Cache(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_InstallPath(uint8_t builtin);
lean_object* runtime_initialize_Init_System_Platform(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Config_Env(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_Cache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_InstallPath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_instInhabitedEnv_default = _init_l_Lake_instInhabitedEnv_default();
lean_mark_persistent(l_Lake_instInhabitedEnv_default);
l_Lake_instInhabitedEnv = _init_l_Lake_instInhabitedEnv();
lean_mark_persistent(l_Lake_instInhabitedEnv);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Config_Env(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_Cache(uint8_t builtin);
lean_object* initialize_Lake_Config_InstallPath(uint8_t builtin);
lean_object* initialize_Init_System_Platform(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Config_Env(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_Cache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_InstallPath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Env(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Config_Env(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Config_Env(builtin);
}
#ifdef __cplusplus
}
#endif
