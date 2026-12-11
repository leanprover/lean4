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
lean_object* l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_String_Slice_Pos_prevn(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_get_x3f(lean_object*, lean_object*);
lean_object* l_Lake_envToBool_x3f(lean_object*);
lean_object* l_Lake_getSearchPath(lean_object*);
extern lean_object* l_Lake_sharedLibPathEnvVar;
extern lean_object* l_Lean_toolchain;
extern uint8_t l_System_Platform_isWindows;
lean_object* l_Lean_Json_parse(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "[anonymous]"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "expected a `Name`, got '"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "expected a `NameMap`, got '"};
static const lean_object* l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0___closed__0 = (const lean_object*)&l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0(lean_object*);
static const lean_string_object l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "LAKE_PKG_URL_MAP"};
static const lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__0 = (const lean_object*)&l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__0_value;
static const lean_string_object l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "'LAKE_PKG_URL_MAP' has invalid JSON: "};
static const lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__1 = (const lean_object*)&l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap();
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(lean_object*);
static const lean_string_object l_Lake_Env_compute___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ".lake"};
static const lean_object* l_Lake_Env_compute___closed__0 = (const lean_object*)&l_Lake_Env_compute___closed__0_value;
static const lean_string_object l_Lake_Env_compute___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "config.toml"};
static const lean_object* l_Lake_Env_compute___closed__1 = (const lean_object*)&l_Lake_Env_compute___closed__1_value;
static const lean_string_object l_Lake_Env_compute___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "LAKE_NO_CACHE"};
static const lean_object* l_Lake_Env_compute___closed__2 = (const lean_object*)&l_Lake_Env_compute___closed__2_value;
static const lean_string_object l_Lake_Env_compute___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "LAKE_ARTIFACT_CACHE"};
static const lean_object* l_Lake_Env_compute___closed__3 = (const lean_object*)&l_Lake_Env_compute___closed__3_value;
static const lean_string_object l_Lake_Env_compute___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "LAKE_RESTORE_ARTIFACTS"};
static const lean_object* l_Lake_Env_compute___closed__4 = (const lean_object*)&l_Lake_Env_compute___closed__4_value;
static const lean_string_object l_Lake_Env_compute___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "LAKE_CONFIG"};
static const lean_object* l_Lake_Env_compute___closed__5 = (const lean_object*)&l_Lake_Env_compute___closed__5_value;
static const lean_string_object l_Lake_Env_compute___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "LAKE_CACHE_KEY"};
static const lean_object* l_Lake_Env_compute___closed__6 = (const lean_object*)&l_Lake_Env_compute___closed__6_value;
static const lean_string_object l_Lake_Env_compute___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "LAKE_CACHE_SESSION_TOKEN"};
static const lean_object* l_Lake_Env_compute___closed__7 = (const lean_object*)&l_Lake_Env_compute___closed__7_value;
static const lean_string_object l_Lake_Env_compute___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "LAKE_CACHE_ARTIFACT_ENDPOINT"};
static const lean_object* l_Lake_Env_compute___closed__8 = (const lean_object*)&l_Lake_Env_compute___closed__8_value;
static const lean_string_object l_Lake_Env_compute___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "LAKE_CACHE_REVISION_ENDPOINT"};
static const lean_object* l_Lake_Env_compute___closed__9 = (const lean_object*)&l_Lake_Env_compute___closed__9_value;
static const lean_string_object l_Lake_Env_compute___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "LAKE_CACHE_SERVICE"};
static const lean_object* l_Lake_Env_compute___closed__10 = (const lean_object*)&l_Lake_Env_compute___closed__10_value;
static const lean_string_object l_Lake_Env_compute___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "LEAN_GITHASH"};
static const lean_object* l_Lake_Env_compute___closed__11 = (const lean_object*)&l_Lake_Env_compute___closed__11_value;
static const lean_string_object l_Lake_Env_compute___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "LEAN_PATH"};
static const lean_object* l_Lake_Env_compute___closed__12 = (const lean_object*)&l_Lake_Env_compute___closed__12_value;
static const lean_string_object l_Lake_Env_compute___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "LEAN_SRC_PATH"};
static const lean_object* l_Lake_Env_compute___closed__13 = (const lean_object*)&l_Lake_Env_compute___closed__13_value;
static const lean_string_object l_Lake_Env_compute___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "PATH"};
static const lean_object* l_Lake_Env_compute___closed__14 = (const lean_object*)&l_Lake_Env_compute___closed__14_value;
static const lean_string_object l_Lake_Env_compute___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "RESERVOIR_API_URL"};
static const lean_object* l_Lake_Env_compute___closed__15 = (const lean_object*)&l_Lake_Env_compute___closed__15_value;
static const lean_string_object l_Lake_Env_compute___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "/v1"};
static const lean_object* l_Lake_Env_compute___closed__16 = (const lean_object*)&l_Lake_Env_compute___closed__16_value;
static const lean_string_object l_Lake_Env_compute___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "RESERVOIR_API_BASE_URL"};
static const lean_object* l_Lake_Env_compute___closed__17 = (const lean_object*)&l_Lake_Env_compute___closed__17_value;
static const lean_string_object l_Lake_Env_compute___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "https://reservoir.lean-lang.org/api"};
static const lean_object* l_Lake_Env_compute___closed__18 = (const lean_object*)&l_Lake_Env_compute___closed__18_value;
LEAN_EXPORT lean_object* l_Lake_Env_compute(lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_ctor_object l_Lake_Env_noToolchainVars___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Env_compute___closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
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
v___x_9_ = lean_alloc_ctor(0, 21, 2);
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
if (lean_obj_tag(v___x_18_) == 0)
{
lean_object* v___x_19_; 
v___x_19_ = lean_box(0);
return v___x_19_;
}
else
{
lean_object* v_val_20_; lean_object* v___x_22_; uint8_t v_isShared_23_; uint8_t v_isSharedCheck_27_; 
v_val_20_ = lean_ctor_get(v___x_18_, 0);
v_isSharedCheck_27_ = !lean_is_exclusive(v___x_18_);
if (v_isSharedCheck_27_ == 0)
{
v___x_22_ = v___x_18_;
v_isShared_23_ = v_isSharedCheck_27_;
goto v_resetjp_21_;
}
else
{
lean_inc(v_val_20_);
lean_dec(v___x_18_);
v___x_22_ = lean_box(0);
v_isShared_23_ = v_isSharedCheck_27_;
goto v_resetjp_21_;
}
v_resetjp_21_:
{
lean_object* v___x_25_; 
if (v_isShared_23_ == 0)
{
v___x_25_ = v___x_22_;
goto v_reusejp_24_;
}
else
{
lean_object* v_reuseFailAlloc_26_; 
v_reuseFailAlloc_26_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_26_, 0, v_val_20_);
v___x_25_ = v_reuseFailAlloc_26_;
goto v_reusejp_24_;
}
v_reusejp_24_:
{
return v___x_25_;
}
}
}
}
else
{
lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_28_ = ((lean_object*)(l_Lake_getUserHome_x3f___closed__1));
v___x_29_ = lean_io_getenv(v___x_28_);
if (lean_obj_tag(v___x_29_) == 0)
{
lean_object* v___x_30_; 
v___x_30_ = lean_box(0);
return v___x_30_;
}
else
{
lean_object* v_val_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v_val_31_ = lean_ctor_get(v___x_29_, 0);
lean_inc(v_val_31_);
lean_dec_ref_known(v___x_29_, 1);
v___x_32_ = ((lean_object*)(l_Lake_getUserHome_x3f___closed__2));
v___x_33_ = lean_io_getenv(v___x_32_);
if (lean_obj_tag(v___x_33_) == 0)
{
lean_object* v___x_34_; 
lean_dec(v_val_31_);
v___x_34_ = lean_box(0);
return v___x_34_;
}
else
{
lean_object* v_val_35_; lean_object* v___x_37_; uint8_t v_isShared_38_; uint8_t v_isSharedCheck_43_; 
v_val_35_ = lean_ctor_get(v___x_33_, 0);
v_isSharedCheck_43_ = !lean_is_exclusive(v___x_33_);
if (v_isSharedCheck_43_ == 0)
{
v___x_37_ = v___x_33_;
v_isShared_38_ = v_isSharedCheck_43_;
goto v_resetjp_36_;
}
else
{
lean_inc(v_val_35_);
lean_dec(v___x_33_);
v___x_37_ = lean_box(0);
v_isShared_38_ = v_isSharedCheck_43_;
goto v_resetjp_36_;
}
v_resetjp_36_:
{
lean_object* v___x_39_; lean_object* v___x_41_; 
v___x_39_ = lean_string_append(v_val_31_, v_val_35_);
lean_dec(v_val_35_);
if (v_isShared_38_ == 0)
{
lean_ctor_set(v___x_37_, 0, v___x_39_);
v___x_41_ = v___x_37_;
goto v_reusejp_40_;
}
else
{
lean_object* v_reuseFailAlloc_42_; 
v_reuseFailAlloc_42_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_42_, 0, v___x_39_);
v___x_41_ = v_reuseFailAlloc_42_;
goto v_reusejp_40_;
}
v_reusejp_40_:
{
return v___x_41_;
}
}
}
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
if (lean_obj_tag(v___x_51_) == 0)
{
if (lean_obj_tag(v_userHome_x3f_48_) == 0)
{
return v_userHome_x3f_48_;
}
else
{
lean_object* v_val_52_; lean_object* v___x_54_; uint8_t v_isShared_55_; uint8_t v_isSharedCheck_61_; 
v_val_52_ = lean_ctor_get(v_userHome_x3f_48_, 0);
v_isSharedCheck_61_ = !lean_is_exclusive(v_userHome_x3f_48_);
if (v_isSharedCheck_61_ == 0)
{
v___x_54_ = v_userHome_x3f_48_;
v_isShared_55_ = v_isSharedCheck_61_;
goto v_resetjp_53_;
}
else
{
lean_inc(v_val_52_);
lean_dec(v_userHome_x3f_48_);
v___x_54_ = lean_box(0);
v_isShared_55_ = v_isSharedCheck_61_;
goto v_resetjp_53_;
}
v_resetjp_53_:
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_59_; 
v___x_56_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___closed__1));
v___x_57_ = l_System_FilePath_join(v_val_52_, v___x_56_);
if (v_isShared_55_ == 0)
{
lean_ctor_set(v___x_54_, 0, v___x_57_);
v___x_59_ = v___x_54_;
goto v_reusejp_58_;
}
else
{
lean_object* v_reuseFailAlloc_60_; 
v_reuseFailAlloc_60_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_60_, 0, v___x_57_);
v___x_59_ = v_reuseFailAlloc_60_;
goto v_reusejp_58_;
}
v_reusejp_58_:
{
return v___x_59_;
}
}
}
}
else
{
lean_object* v_val_62_; lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_69_; 
lean_dec(v_userHome_x3f_48_);
v_val_62_ = lean_ctor_get(v___x_51_, 0);
v_isSharedCheck_69_ = !lean_is_exclusive(v___x_51_);
if (v_isSharedCheck_69_ == 0)
{
v___x_64_ = v___x_51_;
v_isShared_65_ = v_isSharedCheck_69_;
goto v_resetjp_63_;
}
else
{
lean_inc(v_val_62_);
lean_dec(v___x_51_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_69_;
goto v_resetjp_63_;
}
v_resetjp_63_:
{
lean_object* v___x_67_; 
if (v_isShared_65_ == 0)
{
v___x_67_ = v___x_64_;
goto v_reusejp_66_;
}
else
{
lean_object* v_reuseFailAlloc_68_; 
v_reuseFailAlloc_68_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_68_, 0, v_val_62_);
v___x_67_ = v_reuseFailAlloc_68_;
goto v_reusejp_66_;
}
v_reusejp_66_:
{
return v___x_67_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___boxed(lean_object* v_userHome_x3f_70_, lean_object* v_a_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f(v_userHome_x3f_70_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l_Lake_getSystemCacheHome_x3f(){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_74_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___closed__0));
v___x_75_ = lean_io_getenv(v___x_74_);
if (lean_obj_tag(v___x_75_) == 0)
{
lean_object* v___x_76_; 
v___x_76_ = l_Lake_getUserHome_x3f();
if (lean_obj_tag(v___x_76_) == 0)
{
return v___x_76_;
}
else
{
lean_object* v_val_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_86_; 
v_val_77_ = lean_ctor_get(v___x_76_, 0);
v_isSharedCheck_86_ = !lean_is_exclusive(v___x_76_);
if (v_isSharedCheck_86_ == 0)
{
v___x_79_ = v___x_76_;
v_isShared_80_ = v_isSharedCheck_86_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_val_77_);
lean_dec(v___x_76_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_86_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_84_; 
v___x_81_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f___closed__1));
v___x_82_ = l_System_FilePath_join(v_val_77_, v___x_81_);
if (v_isShared_80_ == 0)
{
lean_ctor_set(v___x_79_, 0, v___x_82_);
v___x_84_ = v___x_79_;
goto v_reusejp_83_;
}
else
{
lean_object* v_reuseFailAlloc_85_; 
v_reuseFailAlloc_85_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_85_, 0, v___x_82_);
v___x_84_ = v_reuseFailAlloc_85_;
goto v_reusejp_83_;
}
v_reusejp_83_:
{
return v___x_84_;
}
}
}
}
else
{
lean_object* v_val_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_94_; 
v_val_87_ = lean_ctor_get(v___x_75_, 0);
v_isSharedCheck_94_ = !lean_is_exclusive(v___x_75_);
if (v_isSharedCheck_94_ == 0)
{
v___x_89_ = v___x_75_;
v_isShared_90_ = v_isSharedCheck_94_;
goto v_resetjp_88_;
}
else
{
lean_inc(v_val_87_);
lean_dec(v___x_75_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_94_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
lean_object* v___x_92_; 
if (v_isShared_90_ == 0)
{
v___x_92_ = v___x_89_;
goto v_reusejp_91_;
}
else
{
lean_object* v_reuseFailAlloc_93_; 
v_reuseFailAlloc_93_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_93_, 0, v_val_87_);
v___x_92_ = v_reuseFailAlloc_93_;
goto v_reusejp_91_;
}
v_reusejp_91_:
{
return v___x_92_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_getSystemCacheHome_x3f___boxed(lean_object* v_a_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = l_Lake_getSystemCacheHome_x3f();
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache(lean_object* v_elan_99_, lean_object* v_toolchain_100_){
_start:
{
lean_object* v_toolchainsDir_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
v_toolchainsDir_101_ = lean_ctor_get(v_elan_99_, 3);
lean_inc_ref(v_toolchainsDir_101_);
lean_dec_ref(v_elan_99_);
v___x_102_ = ((lean_object*)(l_Lake_instInhabitedEnv_default___closed__0));
v___x_103_ = lean_unsigned_to_nat(0u);
v___x_104_ = l___private_Lake_Config_InstallPath_0__Lake_toolchain2Dir_go(v_toolchain_100_, v___x_102_, v___x_103_);
v___x_105_ = l_System_FilePath_join(v_toolchainsDir_101_, v___x_104_);
v___x_106_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__0));
v___x_107_ = l_System_FilePath_join(v___x_105_, v___x_106_);
v___x_108_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__1));
v___x_109_ = l_System_FilePath_join(v___x_107_, v___x_108_);
return v___x_109_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___boxed(lean_object* v_elan_110_, lean_object* v_toolchain_111_){
_start:
{
lean_object* v_res_112_; 
v_res_112_ = l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache(v_elan_110_, v_toolchain_111_);
lean_dec_ref(v_toolchain_111_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache_x3f(lean_object* v_elan_113_, lean_object* v_toolchain_114_){
_start:
{
lean_object* v___x_115_; lean_object* v___x_116_; uint8_t v___x_117_; 
v___x_115_ = lean_string_utf8_byte_size(v_toolchain_114_);
v___x_116_ = lean_unsigned_to_nat(0u);
v___x_117_ = lean_nat_dec_eq(v___x_115_, v___x_116_);
if (v___x_117_ == 0)
{
lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_118_ = l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache(v_elan_113_, v_toolchain_114_);
v___x_119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_119_, 0, v___x_118_);
return v___x_119_;
}
else
{
lean_object* v___x_120_; 
lean_dec_ref(v_elan_113_);
v___x_120_ = lean_box(0);
return v___x_120_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache_x3f___boxed(lean_object* v_elan_121_, lean_object* v_toolchain_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache_x3f(v_elan_121_, v_toolchain_122_);
lean_dec_ref(v_toolchain_122_);
return v_res_123_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_computeToolchain(){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_126_ = ((lean_object*)(l_Lake_Env_computeToolchain___closed__0));
v___x_127_ = lean_io_getenv(v___x_126_);
if (lean_obj_tag(v___x_127_) == 0)
{
lean_object* v___x_128_; 
v___x_128_ = l_Lean_toolchain;
return v___x_128_;
}
else
{
lean_object* v_val_129_; 
v_val_129_ = lean_ctor_get(v___x_127_, 0);
lean_inc(v_val_129_);
lean_dec_ref_known(v___x_127_, 1);
return v_val_129_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_computeToolchain___boxed(lean_object* v_a_130_){
_start:
{
lean_object* v_res_131_; 
v_res_131_ = l_Lake_Env_computeToolchain();
return v_res_131_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f(){
_start:
{
lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_134_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0));
v___x_135_ = lean_io_getenv(v___x_134_);
if (lean_obj_tag(v___x_135_) == 0)
{
lean_object* v___x_136_; 
v___x_136_ = lean_box(0);
return v___x_136_;
}
else
{
lean_object* v_val_137_; lean_object* v___x_139_; uint8_t v_isShared_140_; uint8_t v_isSharedCheck_148_; 
v_val_137_ = lean_ctor_get(v___x_135_, 0);
v_isSharedCheck_148_ = !lean_is_exclusive(v___x_135_);
if (v_isSharedCheck_148_ == 0)
{
v___x_139_ = v___x_135_;
v_isShared_140_ = v_isSharedCheck_148_;
goto v_resetjp_138_;
}
else
{
lean_inc(v_val_137_);
lean_dec(v___x_135_);
v___x_139_ = lean_box(0);
v_isShared_140_ = v_isSharedCheck_148_;
goto v_resetjp_138_;
}
v_resetjp_138_:
{
lean_object* v___x_141_; lean_object* v___x_142_; uint8_t v___x_143_; 
v___x_141_ = lean_string_utf8_byte_size(v_val_137_);
v___x_142_ = lean_unsigned_to_nat(0u);
v___x_143_ = lean_nat_dec_eq(v___x_141_, v___x_142_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; 
lean_del_object(v___x_139_);
lean_dec(v_val_137_);
v___x_144_ = lean_box(0);
return v___x_144_;
}
else
{
lean_object* v___x_146_; 
if (v_isShared_140_ == 0)
{
v___x_146_ = v___x_139_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v_val_137_);
v___x_146_ = v_reuseFailAlloc_147_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
return v___x_146_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___boxed(lean_object* v_a_149_){
_start:
{
lean_object* v_res_150_; 
v_res_150_ = l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f();
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_cacheOfSystem_x3f(lean_object* v_cacheHome_x3f_151_){
_start:
{
if (lean_obj_tag(v_cacheHome_x3f_151_) == 0)
{
lean_object* v___x_152_; 
v___x_152_ = lean_box(0);
return v___x_152_;
}
else
{
lean_object* v_val_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_162_; 
v_val_153_ = lean_ctor_get(v_cacheHome_x3f_151_, 0);
v_isSharedCheck_162_ = !lean_is_exclusive(v_cacheHome_x3f_151_);
if (v_isSharedCheck_162_ == 0)
{
v___x_155_ = v_cacheHome_x3f_151_;
v_isShared_156_ = v_isSharedCheck_162_;
goto v_resetjp_154_;
}
else
{
lean_inc(v_val_153_);
lean_dec(v_cacheHome_x3f_151_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_162_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_160_; 
v___x_157_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__0));
v___x_158_ = l_System_FilePath_join(v_val_153_, v___x_157_);
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 0, v___x_158_);
v___x_160_ = v___x_155_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v___x_158_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_cacheOfToolchain_x3f(lean_object* v_elan_x3f_163_, lean_object* v_toolchain_164_){
_start:
{
if (lean_obj_tag(v_elan_x3f_163_) == 0)
{
lean_object* v___x_165_; 
v___x_165_ = lean_box(0);
return v___x_165_;
}
else
{
lean_object* v_val_166_; lean_object* v___x_168_; uint8_t v_isShared_169_; uint8_t v_isSharedCheck_178_; 
v_val_166_ = lean_ctor_get(v_elan_x3f_163_, 0);
v_isSharedCheck_178_ = !lean_is_exclusive(v_elan_x3f_163_);
if (v_isSharedCheck_178_ == 0)
{
v___x_168_ = v_elan_x3f_163_;
v_isShared_169_ = v_isSharedCheck_178_;
goto v_resetjp_167_;
}
else
{
lean_inc(v_val_166_);
lean_dec(v_elan_x3f_163_);
v___x_168_ = lean_box(0);
v_isShared_169_ = v_isSharedCheck_178_;
goto v_resetjp_167_;
}
v_resetjp_167_:
{
lean_object* v___x_170_; lean_object* v___x_171_; uint8_t v___x_172_; 
v___x_170_ = lean_string_utf8_byte_size(v_toolchain_164_);
v___x_171_ = lean_unsigned_to_nat(0u);
v___x_172_ = lean_nat_dec_eq(v___x_170_, v___x_171_);
if (v___x_172_ == 0)
{
lean_object* v___x_173_; lean_object* v___x_175_; 
v___x_173_ = l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache(v_val_166_, v_toolchain_164_);
if (v_isShared_169_ == 0)
{
lean_ctor_set(v___x_168_, 0, v___x_173_);
v___x_175_ = v___x_168_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v___x_173_);
v___x_175_ = v_reuseFailAlloc_176_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
return v___x_175_;
}
}
else
{
lean_object* v___x_177_; 
lean_del_object(v___x_168_);
lean_dec(v_val_166_);
v___x_177_ = lean_box(0);
return v___x_177_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_cacheOfToolchain_x3f___boxed(lean_object* v_elan_x3f_179_, lean_object* v_toolchain_180_){
_start:
{
lean_object* v_res_181_; 
v_res_181_ = l___private_Lake_Config_Env_0__Lake_Env_cacheOfToolchain_x3f(v_elan_x3f_179_, v_toolchain_180_);
lean_dec_ref(v_toolchain_180_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_computeCache_x3f(lean_object* v_elan_x3f_182_, lean_object* v_toolchain_183_){
_start:
{
lean_object* v_cache_186_; lean_object* v___y_189_; lean_object* v_val_195_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_201_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0));
v___x_202_ = lean_io_getenv(v___x_201_);
if (lean_obj_tag(v___x_202_) == 0)
{
lean_object* v___x_203_; 
v___x_203_ = lean_box(0);
v_val_195_ = v___x_203_;
goto v___jp_194_;
}
else
{
lean_object* v_val_204_; lean_object* v___x_205_; lean_object* v___x_206_; uint8_t v___x_207_; 
v_val_204_ = lean_ctor_get(v___x_202_, 0);
lean_inc(v_val_204_);
lean_dec_ref_known(v___x_202_, 1);
v___x_205_ = lean_string_utf8_byte_size(v_val_204_);
v___x_206_ = lean_unsigned_to_nat(0u);
v___x_207_ = lean_nat_dec_eq(v___x_205_, v___x_206_);
if (v___x_207_ == 0)
{
lean_object* v___x_208_; 
lean_dec(v_val_204_);
v___x_208_ = lean_box(0);
v_val_195_ = v___x_208_;
goto v___jp_194_;
}
else
{
lean_dec(v_elan_x3f_182_);
v_cache_186_ = v_val_204_;
goto v___jp_185_;
}
}
v___jp_185_:
{
lean_object* v___x_187_; 
v___x_187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_187_, 0, v_cache_186_);
return v___x_187_;
}
v___jp_188_:
{
lean_object* v___x_190_; 
v___x_190_ = l_Lake_getSystemCacheHome_x3f();
if (lean_obj_tag(v___x_190_) == 0)
{
lean_inc(v___y_189_);
return v___y_189_;
}
else
{
lean_object* v_val_191_; lean_object* v___x_192_; lean_object* v___x_193_; 
v_val_191_ = lean_ctor_get(v___x_190_, 0);
lean_inc(v_val_191_);
lean_dec_ref_known(v___x_190_, 1);
v___x_192_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__0));
v___x_193_ = l_System_FilePath_join(v_val_191_, v___x_192_);
v_cache_186_ = v___x_193_;
goto v___jp_185_;
}
}
v___jp_194_:
{
if (lean_obj_tag(v_elan_x3f_182_) == 0)
{
v___y_189_ = v_val_195_;
goto v___jp_188_;
}
else
{
lean_object* v_val_196_; lean_object* v___x_197_; lean_object* v___x_198_; uint8_t v___x_199_; 
v_val_196_ = lean_ctor_get(v_elan_x3f_182_, 0);
lean_inc(v_val_196_);
lean_dec_ref_known(v_elan_x3f_182_, 1);
v___x_197_ = lean_string_utf8_byte_size(v_toolchain_183_);
v___x_198_ = lean_unsigned_to_nat(0u);
v___x_199_ = lean_nat_dec_eq(v___x_197_, v___x_198_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; 
v___x_200_ = l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache(v_val_196_, v_toolchain_183_);
v_cache_186_ = v___x_200_;
goto v___jp_185_;
}
else
{
lean_dec(v_val_196_);
v___y_189_ = v_val_195_;
goto v___jp_188_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_computeCache_x3f___boxed(lean_object* v_elan_x3f_209_, lean_object* v_toolchain_210_, lean_object* v_a_211_){
_start:
{
lean_object* v_res_212_; 
v_res_212_ = l_Lake_Env_computeCache_x3f(v_elan_x3f_209_, v_toolchain_210_);
lean_dec_ref(v_toolchain_210_);
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs(lean_object* v_elan_x3f_213_, lean_object* v_userHome_x3f_214_, lean_object* v_toolchain_215_, lean_object* v_env_216_){
_start:
{
lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_218_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0));
v___x_219_ = lean_io_getenv(v___x_218_);
if (lean_obj_tag(v___x_219_) == 0)
{
if (lean_obj_tag(v_elan_x3f_213_) == 0)
{
goto v___jp_220_;
}
else
{
lean_object* v_val_264_; lean_object* v___x_266_; uint8_t v_isShared_267_; uint8_t v_isSharedCheck_320_; 
v_val_264_ = lean_ctor_get(v_elan_x3f_213_, 0);
v_isSharedCheck_320_ = !lean_is_exclusive(v_elan_x3f_213_);
if (v_isSharedCheck_320_ == 0)
{
v___x_266_ = v_elan_x3f_213_;
v_isShared_267_ = v_isSharedCheck_320_;
goto v_resetjp_265_;
}
else
{
lean_inc(v_val_264_);
lean_dec(v_elan_x3f_213_);
v___x_266_ = lean_box(0);
v_isShared_267_ = v_isSharedCheck_320_;
goto v_resetjp_265_;
}
v_resetjp_265_:
{
lean_object* v___x_268_; lean_object* v___x_269_; uint8_t v___x_270_; 
v___x_268_ = lean_string_utf8_byte_size(v_toolchain_215_);
v___x_269_ = lean_unsigned_to_nat(0u);
v___x_270_ = lean_nat_dec_eq(v___x_268_, v___x_269_);
if (v___x_270_ == 0)
{
lean_object* v___x_271_; lean_object* v___x_273_; 
v___x_271_ = l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache(v_val_264_, v_toolchain_215_);
if (v_isShared_267_ == 0)
{
lean_ctor_set(v___x_266_, 0, v___x_271_);
v___x_273_ = v___x_266_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v___x_271_);
v___x_273_ = v_reuseFailAlloc_319_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
lean_object* v___x_274_; lean_object* v___y_276_; 
v___x_274_ = l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f(v_userHome_x3f_214_);
if (lean_obj_tag(v___x_274_) == 0)
{
lean_object* v___x_308_; 
v___x_308_ = lean_box(0);
v___y_276_ = v___x_308_;
goto v___jp_275_;
}
else
{
lean_object* v_val_309_; lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_318_; 
v_val_309_ = lean_ctor_get(v___x_274_, 0);
v_isSharedCheck_318_ = !lean_is_exclusive(v___x_274_);
if (v_isSharedCheck_318_ == 0)
{
v___x_311_ = v___x_274_;
v_isShared_312_ = v_isSharedCheck_318_;
goto v_resetjp_310_;
}
else
{
lean_inc(v_val_309_);
lean_dec(v___x_274_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_318_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_316_; 
v___x_313_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__0));
v___x_314_ = l_System_FilePath_join(v_val_309_, v___x_313_);
if (v_isShared_312_ == 0)
{
lean_ctor_set(v___x_311_, 0, v___x_314_);
v___x_316_ = v___x_311_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v___x_314_);
v___x_316_ = v_reuseFailAlloc_317_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
v___y_276_ = v___x_316_;
goto v___jp_275_;
}
}
}
v___jp_275_:
{
lean_object* v_lake_277_; lean_object* v_lean_278_; lean_object* v_elan_x3f_279_; lean_object* v_reservoirApiUrl_280_; lean_object* v_githashOverride_281_; lean_object* v_pkgUrlMap_282_; uint8_t v_noCache_283_; lean_object* v_enableArtifactCache_x3f_284_; lean_object* v_restoreAllArtifacts_x3f_285_; uint8_t v_noSystemCache_286_; lean_object* v_lakeConfig_x3f_287_; lean_object* v_cacheKey_x3f_288_; lean_object* v_cacheSessionToken_x3f_289_; lean_object* v_cacheArtifactEndpoint_x3f_290_; lean_object* v_cacheRevisionEndpoint_x3f_291_; lean_object* v_cacheService_x3f_292_; lean_object* v_initLeanPath_293_; lean_object* v_initLeanSrcPath_294_; lean_object* v_initSharedLibPath_295_; lean_object* v_initPath_296_; lean_object* v_toolchain_297_; lean_object* v___x_299_; uint8_t v_isShared_300_; uint8_t v_isSharedCheck_305_; 
v_lake_277_ = lean_ctor_get(v_env_216_, 0);
v_lean_278_ = lean_ctor_get(v_env_216_, 1);
v_elan_x3f_279_ = lean_ctor_get(v_env_216_, 2);
v_reservoirApiUrl_280_ = lean_ctor_get(v_env_216_, 3);
v_githashOverride_281_ = lean_ctor_get(v_env_216_, 4);
v_pkgUrlMap_282_ = lean_ctor_get(v_env_216_, 5);
v_noCache_283_ = lean_ctor_get_uint8(v_env_216_, sizeof(void*)*21);
v_enableArtifactCache_x3f_284_ = lean_ctor_get(v_env_216_, 6);
v_restoreAllArtifacts_x3f_285_ = lean_ctor_get(v_env_216_, 7);
v_noSystemCache_286_ = lean_ctor_get_uint8(v_env_216_, sizeof(void*)*21 + 1);
v_lakeConfig_x3f_287_ = lean_ctor_get(v_env_216_, 10);
v_cacheKey_x3f_288_ = lean_ctor_get(v_env_216_, 11);
v_cacheSessionToken_x3f_289_ = lean_ctor_get(v_env_216_, 12);
v_cacheArtifactEndpoint_x3f_290_ = lean_ctor_get(v_env_216_, 13);
v_cacheRevisionEndpoint_x3f_291_ = lean_ctor_get(v_env_216_, 14);
v_cacheService_x3f_292_ = lean_ctor_get(v_env_216_, 15);
v_initLeanPath_293_ = lean_ctor_get(v_env_216_, 16);
v_initLeanSrcPath_294_ = lean_ctor_get(v_env_216_, 17);
v_initSharedLibPath_295_ = lean_ctor_get(v_env_216_, 18);
v_initPath_296_ = lean_ctor_get(v_env_216_, 19);
v_toolchain_297_ = lean_ctor_get(v_env_216_, 20);
v_isSharedCheck_305_ = !lean_is_exclusive(v_env_216_);
if (v_isSharedCheck_305_ == 0)
{
lean_object* v_unused_306_; lean_object* v_unused_307_; 
v_unused_306_ = lean_ctor_get(v_env_216_, 9);
lean_dec(v_unused_306_);
v_unused_307_ = lean_ctor_get(v_env_216_, 8);
lean_dec(v_unused_307_);
v___x_299_ = v_env_216_;
v_isShared_300_ = v_isSharedCheck_305_;
goto v_resetjp_298_;
}
else
{
lean_inc(v_toolchain_297_);
lean_inc(v_initPath_296_);
lean_inc(v_initSharedLibPath_295_);
lean_inc(v_initLeanSrcPath_294_);
lean_inc(v_initLeanPath_293_);
lean_inc(v_cacheService_x3f_292_);
lean_inc(v_cacheRevisionEndpoint_x3f_291_);
lean_inc(v_cacheArtifactEndpoint_x3f_290_);
lean_inc(v_cacheSessionToken_x3f_289_);
lean_inc(v_cacheKey_x3f_288_);
lean_inc(v_lakeConfig_x3f_287_);
lean_inc(v_restoreAllArtifacts_x3f_285_);
lean_inc(v_enableArtifactCache_x3f_284_);
lean_inc(v_pkgUrlMap_282_);
lean_inc(v_githashOverride_281_);
lean_inc(v_reservoirApiUrl_280_);
lean_inc(v_elan_x3f_279_);
lean_inc(v_lean_278_);
lean_inc(v_lake_277_);
lean_dec(v_env_216_);
v___x_299_ = lean_box(0);
v_isShared_300_ = v_isSharedCheck_305_;
goto v_resetjp_298_;
}
v_resetjp_298_:
{
lean_object* v___x_302_; 
if (v_isShared_300_ == 0)
{
lean_ctor_set(v___x_299_, 9, v___y_276_);
lean_ctor_set(v___x_299_, 8, v___x_273_);
v___x_302_ = v___x_299_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(0, 21, 2);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_lake_277_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_lean_278_);
lean_ctor_set(v_reuseFailAlloc_304_, 2, v_elan_x3f_279_);
lean_ctor_set(v_reuseFailAlloc_304_, 3, v_reservoirApiUrl_280_);
lean_ctor_set(v_reuseFailAlloc_304_, 4, v_githashOverride_281_);
lean_ctor_set(v_reuseFailAlloc_304_, 5, v_pkgUrlMap_282_);
lean_ctor_set(v_reuseFailAlloc_304_, 6, v_enableArtifactCache_x3f_284_);
lean_ctor_set(v_reuseFailAlloc_304_, 7, v_restoreAllArtifacts_x3f_285_);
lean_ctor_set(v_reuseFailAlloc_304_, 8, v___x_273_);
lean_ctor_set(v_reuseFailAlloc_304_, 9, v___y_276_);
lean_ctor_set(v_reuseFailAlloc_304_, 10, v_lakeConfig_x3f_287_);
lean_ctor_set(v_reuseFailAlloc_304_, 11, v_cacheKey_x3f_288_);
lean_ctor_set(v_reuseFailAlloc_304_, 12, v_cacheSessionToken_x3f_289_);
lean_ctor_set(v_reuseFailAlloc_304_, 13, v_cacheArtifactEndpoint_x3f_290_);
lean_ctor_set(v_reuseFailAlloc_304_, 14, v_cacheRevisionEndpoint_x3f_291_);
lean_ctor_set(v_reuseFailAlloc_304_, 15, v_cacheService_x3f_292_);
lean_ctor_set(v_reuseFailAlloc_304_, 16, v_initLeanPath_293_);
lean_ctor_set(v_reuseFailAlloc_304_, 17, v_initLeanSrcPath_294_);
lean_ctor_set(v_reuseFailAlloc_304_, 18, v_initSharedLibPath_295_);
lean_ctor_set(v_reuseFailAlloc_304_, 19, v_initPath_296_);
lean_ctor_set(v_reuseFailAlloc_304_, 20, v_toolchain_297_);
lean_ctor_set_uint8(v_reuseFailAlloc_304_, sizeof(void*)*21, v_noCache_283_);
lean_ctor_set_uint8(v_reuseFailAlloc_304_, sizeof(void*)*21 + 1, v_noSystemCache_286_);
v___x_302_ = v_reuseFailAlloc_304_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
lean_object* v___x_303_; 
v___x_303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_303_, 0, v___x_302_);
return v___x_303_;
}
}
}
}
}
else
{
lean_del_object(v___x_266_);
lean_dec(v_val_264_);
goto v___jp_220_;
}
}
}
}
else
{
lean_object* v_val_321_; lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_392_; 
lean_dec(v_userHome_x3f_214_);
lean_dec(v_elan_x3f_213_);
v_val_321_ = lean_ctor_get(v___x_219_, 0);
v_isSharedCheck_392_ = !lean_is_exclusive(v___x_219_);
if (v_isSharedCheck_392_ == 0)
{
v___x_323_ = v___x_219_;
v_isShared_324_ = v_isSharedCheck_392_;
goto v_resetjp_322_;
}
else
{
lean_inc(v_val_321_);
lean_dec(v___x_219_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_392_;
goto v_resetjp_322_;
}
v_resetjp_322_:
{
lean_object* v___x_325_; lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_325_ = lean_string_utf8_byte_size(v_val_321_);
v___x_326_ = lean_unsigned_to_nat(0u);
v___x_327_ = lean_nat_dec_eq(v___x_325_, v___x_326_);
if (v___x_327_ == 0)
{
lean_object* v_lake_328_; lean_object* v_lean_329_; lean_object* v_elan_x3f_330_; lean_object* v_reservoirApiUrl_331_; lean_object* v_githashOverride_332_; lean_object* v_pkgUrlMap_333_; uint8_t v_noCache_334_; lean_object* v_enableArtifactCache_x3f_335_; lean_object* v_restoreAllArtifacts_x3f_336_; uint8_t v_noSystemCache_337_; lean_object* v_lakeConfig_x3f_338_; lean_object* v_cacheKey_x3f_339_; lean_object* v_cacheSessionToken_x3f_340_; lean_object* v_cacheArtifactEndpoint_x3f_341_; lean_object* v_cacheRevisionEndpoint_x3f_342_; lean_object* v_cacheService_x3f_343_; lean_object* v_initLeanPath_344_; lean_object* v_initLeanSrcPath_345_; lean_object* v_initSharedLibPath_346_; lean_object* v_initPath_347_; lean_object* v_toolchain_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_359_; 
v_lake_328_ = lean_ctor_get(v_env_216_, 0);
v_lean_329_ = lean_ctor_get(v_env_216_, 1);
v_elan_x3f_330_ = lean_ctor_get(v_env_216_, 2);
v_reservoirApiUrl_331_ = lean_ctor_get(v_env_216_, 3);
v_githashOverride_332_ = lean_ctor_get(v_env_216_, 4);
v_pkgUrlMap_333_ = lean_ctor_get(v_env_216_, 5);
v_noCache_334_ = lean_ctor_get_uint8(v_env_216_, sizeof(void*)*21);
v_enableArtifactCache_x3f_335_ = lean_ctor_get(v_env_216_, 6);
v_restoreAllArtifacts_x3f_336_ = lean_ctor_get(v_env_216_, 7);
v_noSystemCache_337_ = lean_ctor_get_uint8(v_env_216_, sizeof(void*)*21 + 1);
v_lakeConfig_x3f_338_ = lean_ctor_get(v_env_216_, 10);
v_cacheKey_x3f_339_ = lean_ctor_get(v_env_216_, 11);
v_cacheSessionToken_x3f_340_ = lean_ctor_get(v_env_216_, 12);
v_cacheArtifactEndpoint_x3f_341_ = lean_ctor_get(v_env_216_, 13);
v_cacheRevisionEndpoint_x3f_342_ = lean_ctor_get(v_env_216_, 14);
v_cacheService_x3f_343_ = lean_ctor_get(v_env_216_, 15);
v_initLeanPath_344_ = lean_ctor_get(v_env_216_, 16);
v_initLeanSrcPath_345_ = lean_ctor_get(v_env_216_, 17);
v_initSharedLibPath_346_ = lean_ctor_get(v_env_216_, 18);
v_initPath_347_ = lean_ctor_get(v_env_216_, 19);
v_toolchain_348_ = lean_ctor_get(v_env_216_, 20);
v_isSharedCheck_359_ = !lean_is_exclusive(v_env_216_);
if (v_isSharedCheck_359_ == 0)
{
lean_object* v_unused_360_; lean_object* v_unused_361_; 
v_unused_360_ = lean_ctor_get(v_env_216_, 9);
lean_dec(v_unused_360_);
v_unused_361_ = lean_ctor_get(v_env_216_, 8);
lean_dec(v_unused_361_);
v___x_350_ = v_env_216_;
v_isShared_351_ = v_isSharedCheck_359_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_toolchain_348_);
lean_inc(v_initPath_347_);
lean_inc(v_initSharedLibPath_346_);
lean_inc(v_initLeanSrcPath_345_);
lean_inc(v_initLeanPath_344_);
lean_inc(v_cacheService_x3f_343_);
lean_inc(v_cacheRevisionEndpoint_x3f_342_);
lean_inc(v_cacheArtifactEndpoint_x3f_341_);
lean_inc(v_cacheSessionToken_x3f_340_);
lean_inc(v_cacheKey_x3f_339_);
lean_inc(v_lakeConfig_x3f_338_);
lean_inc(v_restoreAllArtifacts_x3f_336_);
lean_inc(v_enableArtifactCache_x3f_335_);
lean_inc(v_pkgUrlMap_333_);
lean_inc(v_githashOverride_332_);
lean_inc(v_reservoirApiUrl_331_);
lean_inc(v_elan_x3f_330_);
lean_inc(v_lean_329_);
lean_inc(v_lake_328_);
lean_dec(v_env_216_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_359_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_353_; 
if (v_isShared_324_ == 0)
{
v___x_353_ = v___x_323_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v_val_321_);
v___x_353_ = v_reuseFailAlloc_358_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
lean_object* v___x_355_; 
lean_inc_ref(v___x_353_);
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 9, v___x_353_);
lean_ctor_set(v___x_350_, 8, v___x_353_);
v___x_355_ = v___x_350_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(0, 21, 2);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v_lake_328_);
lean_ctor_set(v_reuseFailAlloc_357_, 1, v_lean_329_);
lean_ctor_set(v_reuseFailAlloc_357_, 2, v_elan_x3f_330_);
lean_ctor_set(v_reuseFailAlloc_357_, 3, v_reservoirApiUrl_331_);
lean_ctor_set(v_reuseFailAlloc_357_, 4, v_githashOverride_332_);
lean_ctor_set(v_reuseFailAlloc_357_, 5, v_pkgUrlMap_333_);
lean_ctor_set(v_reuseFailAlloc_357_, 6, v_enableArtifactCache_x3f_335_);
lean_ctor_set(v_reuseFailAlloc_357_, 7, v_restoreAllArtifacts_x3f_336_);
lean_ctor_set(v_reuseFailAlloc_357_, 8, v___x_353_);
lean_ctor_set(v_reuseFailAlloc_357_, 9, v___x_353_);
lean_ctor_set(v_reuseFailAlloc_357_, 10, v_lakeConfig_x3f_338_);
lean_ctor_set(v_reuseFailAlloc_357_, 11, v_cacheKey_x3f_339_);
lean_ctor_set(v_reuseFailAlloc_357_, 12, v_cacheSessionToken_x3f_340_);
lean_ctor_set(v_reuseFailAlloc_357_, 13, v_cacheArtifactEndpoint_x3f_341_);
lean_ctor_set(v_reuseFailAlloc_357_, 14, v_cacheRevisionEndpoint_x3f_342_);
lean_ctor_set(v_reuseFailAlloc_357_, 15, v_cacheService_x3f_343_);
lean_ctor_set(v_reuseFailAlloc_357_, 16, v_initLeanPath_344_);
lean_ctor_set(v_reuseFailAlloc_357_, 17, v_initLeanSrcPath_345_);
lean_ctor_set(v_reuseFailAlloc_357_, 18, v_initSharedLibPath_346_);
lean_ctor_set(v_reuseFailAlloc_357_, 19, v_initPath_347_);
lean_ctor_set(v_reuseFailAlloc_357_, 20, v_toolchain_348_);
lean_ctor_set_uint8(v_reuseFailAlloc_357_, sizeof(void*)*21, v_noCache_334_);
lean_ctor_set_uint8(v_reuseFailAlloc_357_, sizeof(void*)*21 + 1, v_noSystemCache_337_);
v___x_355_ = v_reuseFailAlloc_357_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
lean_object* v___x_356_; 
v___x_356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_356_, 0, v___x_355_);
return v___x_356_;
}
}
}
}
else
{
lean_object* v_lake_362_; lean_object* v_lean_363_; lean_object* v_elan_x3f_364_; lean_object* v_reservoirApiUrl_365_; lean_object* v_githashOverride_366_; lean_object* v_pkgUrlMap_367_; uint8_t v_noCache_368_; lean_object* v_enableArtifactCache_x3f_369_; lean_object* v_restoreAllArtifacts_x3f_370_; lean_object* v_lakeCache_x3f_371_; lean_object* v_lakeSystemCache_x3f_372_; lean_object* v_lakeConfig_x3f_373_; lean_object* v_cacheKey_x3f_374_; lean_object* v_cacheSessionToken_x3f_375_; lean_object* v_cacheArtifactEndpoint_x3f_376_; lean_object* v_cacheRevisionEndpoint_x3f_377_; lean_object* v_cacheService_x3f_378_; lean_object* v_initLeanPath_379_; lean_object* v_initLeanSrcPath_380_; lean_object* v_initSharedLibPath_381_; lean_object* v_initPath_382_; lean_object* v_toolchain_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_391_; 
lean_del_object(v___x_323_);
lean_dec(v_val_321_);
v_lake_362_ = lean_ctor_get(v_env_216_, 0);
v_lean_363_ = lean_ctor_get(v_env_216_, 1);
v_elan_x3f_364_ = lean_ctor_get(v_env_216_, 2);
v_reservoirApiUrl_365_ = lean_ctor_get(v_env_216_, 3);
v_githashOverride_366_ = lean_ctor_get(v_env_216_, 4);
v_pkgUrlMap_367_ = lean_ctor_get(v_env_216_, 5);
v_noCache_368_ = lean_ctor_get_uint8(v_env_216_, sizeof(void*)*21);
v_enableArtifactCache_x3f_369_ = lean_ctor_get(v_env_216_, 6);
v_restoreAllArtifacts_x3f_370_ = lean_ctor_get(v_env_216_, 7);
v_lakeCache_x3f_371_ = lean_ctor_get(v_env_216_, 8);
v_lakeSystemCache_x3f_372_ = lean_ctor_get(v_env_216_, 9);
v_lakeConfig_x3f_373_ = lean_ctor_get(v_env_216_, 10);
v_cacheKey_x3f_374_ = lean_ctor_get(v_env_216_, 11);
v_cacheSessionToken_x3f_375_ = lean_ctor_get(v_env_216_, 12);
v_cacheArtifactEndpoint_x3f_376_ = lean_ctor_get(v_env_216_, 13);
v_cacheRevisionEndpoint_x3f_377_ = lean_ctor_get(v_env_216_, 14);
v_cacheService_x3f_378_ = lean_ctor_get(v_env_216_, 15);
v_initLeanPath_379_ = lean_ctor_get(v_env_216_, 16);
v_initLeanSrcPath_380_ = lean_ctor_get(v_env_216_, 17);
v_initSharedLibPath_381_ = lean_ctor_get(v_env_216_, 18);
v_initPath_382_ = lean_ctor_get(v_env_216_, 19);
v_toolchain_383_ = lean_ctor_get(v_env_216_, 20);
v_isSharedCheck_391_ = !lean_is_exclusive(v_env_216_);
if (v_isSharedCheck_391_ == 0)
{
v___x_385_ = v_env_216_;
v_isShared_386_ = v_isSharedCheck_391_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_toolchain_383_);
lean_inc(v_initPath_382_);
lean_inc(v_initSharedLibPath_381_);
lean_inc(v_initLeanSrcPath_380_);
lean_inc(v_initLeanPath_379_);
lean_inc(v_cacheService_x3f_378_);
lean_inc(v_cacheRevisionEndpoint_x3f_377_);
lean_inc(v_cacheArtifactEndpoint_x3f_376_);
lean_inc(v_cacheSessionToken_x3f_375_);
lean_inc(v_cacheKey_x3f_374_);
lean_inc(v_lakeConfig_x3f_373_);
lean_inc(v_lakeSystemCache_x3f_372_);
lean_inc(v_lakeCache_x3f_371_);
lean_inc(v_restoreAllArtifacts_x3f_370_);
lean_inc(v_enableArtifactCache_x3f_369_);
lean_inc(v_pkgUrlMap_367_);
lean_inc(v_githashOverride_366_);
lean_inc(v_reservoirApiUrl_365_);
lean_inc(v_elan_x3f_364_);
lean_inc(v_lean_363_);
lean_inc(v_lake_362_);
lean_dec(v_env_216_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_391_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_388_; 
if (v_isShared_386_ == 0)
{
v___x_388_ = v___x_385_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(0, 21, 2);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v_lake_362_);
lean_ctor_set(v_reuseFailAlloc_390_, 1, v_lean_363_);
lean_ctor_set(v_reuseFailAlloc_390_, 2, v_elan_x3f_364_);
lean_ctor_set(v_reuseFailAlloc_390_, 3, v_reservoirApiUrl_365_);
lean_ctor_set(v_reuseFailAlloc_390_, 4, v_githashOverride_366_);
lean_ctor_set(v_reuseFailAlloc_390_, 5, v_pkgUrlMap_367_);
lean_ctor_set(v_reuseFailAlloc_390_, 6, v_enableArtifactCache_x3f_369_);
lean_ctor_set(v_reuseFailAlloc_390_, 7, v_restoreAllArtifacts_x3f_370_);
lean_ctor_set(v_reuseFailAlloc_390_, 8, v_lakeCache_x3f_371_);
lean_ctor_set(v_reuseFailAlloc_390_, 9, v_lakeSystemCache_x3f_372_);
lean_ctor_set(v_reuseFailAlloc_390_, 10, v_lakeConfig_x3f_373_);
lean_ctor_set(v_reuseFailAlloc_390_, 11, v_cacheKey_x3f_374_);
lean_ctor_set(v_reuseFailAlloc_390_, 12, v_cacheSessionToken_x3f_375_);
lean_ctor_set(v_reuseFailAlloc_390_, 13, v_cacheArtifactEndpoint_x3f_376_);
lean_ctor_set(v_reuseFailAlloc_390_, 14, v_cacheRevisionEndpoint_x3f_377_);
lean_ctor_set(v_reuseFailAlloc_390_, 15, v_cacheService_x3f_378_);
lean_ctor_set(v_reuseFailAlloc_390_, 16, v_initLeanPath_379_);
lean_ctor_set(v_reuseFailAlloc_390_, 17, v_initLeanSrcPath_380_);
lean_ctor_set(v_reuseFailAlloc_390_, 18, v_initSharedLibPath_381_);
lean_ctor_set(v_reuseFailAlloc_390_, 19, v_initPath_382_);
lean_ctor_set(v_reuseFailAlloc_390_, 20, v_toolchain_383_);
lean_ctor_set_uint8(v_reuseFailAlloc_390_, sizeof(void*)*21, v_noCache_368_);
v___x_388_ = v_reuseFailAlloc_390_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
lean_object* v___x_389_; 
lean_ctor_set_uint8(v___x_388_, sizeof(void*)*21 + 1, v___x_327_);
v___x_389_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_389_, 0, v___x_388_);
return v___x_389_;
}
}
}
}
}
v___jp_220_:
{
lean_object* v___x_221_; 
v___x_221_ = l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f(v_userHome_x3f_214_);
if (lean_obj_tag(v___x_221_) == 0)
{
lean_object* v___x_222_; 
v___x_222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_222_, 0, v_env_216_);
return v___x_222_;
}
else
{
lean_object* v_val_223_; lean_object* v___x_225_; uint8_t v_isShared_226_; uint8_t v_isSharedCheck_263_; 
v_val_223_ = lean_ctor_get(v___x_221_, 0);
v_isSharedCheck_263_ = !lean_is_exclusive(v___x_221_);
if (v_isSharedCheck_263_ == 0)
{
v___x_225_ = v___x_221_;
v_isShared_226_ = v_isSharedCheck_263_;
goto v_resetjp_224_;
}
else
{
lean_inc(v_val_223_);
lean_dec(v___x_221_);
v___x_225_ = lean_box(0);
v_isShared_226_ = v_isSharedCheck_263_;
goto v_resetjp_224_;
}
v_resetjp_224_:
{
lean_object* v_lake_227_; lean_object* v_lean_228_; lean_object* v_elan_x3f_229_; lean_object* v_reservoirApiUrl_230_; lean_object* v_githashOverride_231_; lean_object* v_pkgUrlMap_232_; uint8_t v_noCache_233_; lean_object* v_enableArtifactCache_x3f_234_; lean_object* v_restoreAllArtifacts_x3f_235_; uint8_t v_noSystemCache_236_; lean_object* v_lakeConfig_x3f_237_; lean_object* v_cacheKey_x3f_238_; lean_object* v_cacheSessionToken_x3f_239_; lean_object* v_cacheArtifactEndpoint_x3f_240_; lean_object* v_cacheRevisionEndpoint_x3f_241_; lean_object* v_cacheService_x3f_242_; lean_object* v_initLeanPath_243_; lean_object* v_initLeanSrcPath_244_; lean_object* v_initSharedLibPath_245_; lean_object* v_initPath_246_; lean_object* v_toolchain_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_260_; 
v_lake_227_ = lean_ctor_get(v_env_216_, 0);
v_lean_228_ = lean_ctor_get(v_env_216_, 1);
v_elan_x3f_229_ = lean_ctor_get(v_env_216_, 2);
v_reservoirApiUrl_230_ = lean_ctor_get(v_env_216_, 3);
v_githashOverride_231_ = lean_ctor_get(v_env_216_, 4);
v_pkgUrlMap_232_ = lean_ctor_get(v_env_216_, 5);
v_noCache_233_ = lean_ctor_get_uint8(v_env_216_, sizeof(void*)*21);
v_enableArtifactCache_x3f_234_ = lean_ctor_get(v_env_216_, 6);
v_restoreAllArtifacts_x3f_235_ = lean_ctor_get(v_env_216_, 7);
v_noSystemCache_236_ = lean_ctor_get_uint8(v_env_216_, sizeof(void*)*21 + 1);
v_lakeConfig_x3f_237_ = lean_ctor_get(v_env_216_, 10);
v_cacheKey_x3f_238_ = lean_ctor_get(v_env_216_, 11);
v_cacheSessionToken_x3f_239_ = lean_ctor_get(v_env_216_, 12);
v_cacheArtifactEndpoint_x3f_240_ = lean_ctor_get(v_env_216_, 13);
v_cacheRevisionEndpoint_x3f_241_ = lean_ctor_get(v_env_216_, 14);
v_cacheService_x3f_242_ = lean_ctor_get(v_env_216_, 15);
v_initLeanPath_243_ = lean_ctor_get(v_env_216_, 16);
v_initLeanSrcPath_244_ = lean_ctor_get(v_env_216_, 17);
v_initSharedLibPath_245_ = lean_ctor_get(v_env_216_, 18);
v_initPath_246_ = lean_ctor_get(v_env_216_, 19);
v_toolchain_247_ = lean_ctor_get(v_env_216_, 20);
v_isSharedCheck_260_ = !lean_is_exclusive(v_env_216_);
if (v_isSharedCheck_260_ == 0)
{
lean_object* v_unused_261_; lean_object* v_unused_262_; 
v_unused_261_ = lean_ctor_get(v_env_216_, 9);
lean_dec(v_unused_261_);
v_unused_262_ = lean_ctor_get(v_env_216_, 8);
lean_dec(v_unused_262_);
v___x_249_ = v_env_216_;
v_isShared_250_ = v_isSharedCheck_260_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_toolchain_247_);
lean_inc(v_initPath_246_);
lean_inc(v_initSharedLibPath_245_);
lean_inc(v_initLeanSrcPath_244_);
lean_inc(v_initLeanPath_243_);
lean_inc(v_cacheService_x3f_242_);
lean_inc(v_cacheRevisionEndpoint_x3f_241_);
lean_inc(v_cacheArtifactEndpoint_x3f_240_);
lean_inc(v_cacheSessionToken_x3f_239_);
lean_inc(v_cacheKey_x3f_238_);
lean_inc(v_lakeConfig_x3f_237_);
lean_inc(v_restoreAllArtifacts_x3f_235_);
lean_inc(v_enableArtifactCache_x3f_234_);
lean_inc(v_pkgUrlMap_232_);
lean_inc(v_githashOverride_231_);
lean_inc(v_reservoirApiUrl_230_);
lean_inc(v_elan_x3f_229_);
lean_inc(v_lean_228_);
lean_inc(v_lake_227_);
lean_dec(v_env_216_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_260_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_254_; 
v___x_251_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_ElanInstall_lakeToolchainCache___closed__0));
v___x_252_ = l_System_FilePath_join(v_val_223_, v___x_251_);
if (v_isShared_226_ == 0)
{
lean_ctor_set(v___x_225_, 0, v___x_252_);
v___x_254_ = v___x_225_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v___x_252_);
v___x_254_ = v_reuseFailAlloc_259_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
lean_object* v___x_256_; 
lean_inc_ref(v___x_254_);
if (v_isShared_250_ == 0)
{
lean_ctor_set(v___x_249_, 9, v___x_254_);
lean_ctor_set(v___x_249_, 8, v___x_254_);
v___x_256_ = v___x_249_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_258_; 
v_reuseFailAlloc_258_ = lean_alloc_ctor(0, 21, 2);
lean_ctor_set(v_reuseFailAlloc_258_, 0, v_lake_227_);
lean_ctor_set(v_reuseFailAlloc_258_, 1, v_lean_228_);
lean_ctor_set(v_reuseFailAlloc_258_, 2, v_elan_x3f_229_);
lean_ctor_set(v_reuseFailAlloc_258_, 3, v_reservoirApiUrl_230_);
lean_ctor_set(v_reuseFailAlloc_258_, 4, v_githashOverride_231_);
lean_ctor_set(v_reuseFailAlloc_258_, 5, v_pkgUrlMap_232_);
lean_ctor_set(v_reuseFailAlloc_258_, 6, v_enableArtifactCache_x3f_234_);
lean_ctor_set(v_reuseFailAlloc_258_, 7, v_restoreAllArtifacts_x3f_235_);
lean_ctor_set(v_reuseFailAlloc_258_, 8, v___x_254_);
lean_ctor_set(v_reuseFailAlloc_258_, 9, v___x_254_);
lean_ctor_set(v_reuseFailAlloc_258_, 10, v_lakeConfig_x3f_237_);
lean_ctor_set(v_reuseFailAlloc_258_, 11, v_cacheKey_x3f_238_);
lean_ctor_set(v_reuseFailAlloc_258_, 12, v_cacheSessionToken_x3f_239_);
lean_ctor_set(v_reuseFailAlloc_258_, 13, v_cacheArtifactEndpoint_x3f_240_);
lean_ctor_set(v_reuseFailAlloc_258_, 14, v_cacheRevisionEndpoint_x3f_241_);
lean_ctor_set(v_reuseFailAlloc_258_, 15, v_cacheService_x3f_242_);
lean_ctor_set(v_reuseFailAlloc_258_, 16, v_initLeanPath_243_);
lean_ctor_set(v_reuseFailAlloc_258_, 17, v_initLeanSrcPath_244_);
lean_ctor_set(v_reuseFailAlloc_258_, 18, v_initSharedLibPath_245_);
lean_ctor_set(v_reuseFailAlloc_258_, 19, v_initPath_246_);
lean_ctor_set(v_reuseFailAlloc_258_, 20, v_toolchain_247_);
lean_ctor_set_uint8(v_reuseFailAlloc_258_, sizeof(void*)*21, v_noCache_233_);
lean_ctor_set_uint8(v_reuseFailAlloc_258_, sizeof(void*)*21 + 1, v_noSystemCache_236_);
v___x_256_ = v_reuseFailAlloc_258_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
lean_object* v___x_257_; 
v___x_257_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_257_, 0, v___x_256_);
return v___x_257_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs___boxed(lean_object* v_elan_x3f_393_, lean_object* v_userHome_x3f_394_, lean_object* v_toolchain_395_, lean_object* v_env_396_, lean_object* v_a_397_){
_start:
{
lean_object* v_res_398_; 
v_res_398_ = l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs(v_elan_x3f_393_, v_userHome_x3f_394_, v_toolchain_395_, v_env_396_);
lean_dec_ref(v_toolchain_395_);
return v_res_398_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0(lean_object* v_init_402_, lean_object* v_x_403_){
_start:
{
if (lean_obj_tag(v_x_403_) == 0)
{
lean_object* v_k_404_; lean_object* v_v_405_; lean_object* v_l_406_; lean_object* v_r_407_; lean_object* v___x_408_; 
v_k_404_ = lean_ctor_get(v_x_403_, 1);
lean_inc(v_k_404_);
v_v_405_ = lean_ctor_get(v_x_403_, 2);
lean_inc(v_v_405_);
v_l_406_ = lean_ctor_get(v_x_403_, 3);
lean_inc(v_l_406_);
v_r_407_ = lean_ctor_get(v_x_403_, 4);
lean_inc(v_r_407_);
lean_dec_ref_known(v_x_403_, 5);
v___x_408_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0(v_init_402_, v_l_406_);
if (lean_obj_tag(v___x_408_) == 0)
{
lean_dec(v_r_407_);
lean_dec(v_v_405_);
lean_dec(v_k_404_);
return v___x_408_;
}
else
{
lean_object* v_a_409_; lean_object* v___x_411_; uint8_t v_isShared_412_; uint8_t v_isSharedCheck_449_; 
v_a_409_ = lean_ctor_get(v___x_408_, 0);
v_isSharedCheck_449_ = !lean_is_exclusive(v___x_408_);
if (v_isSharedCheck_449_ == 0)
{
v___x_411_ = v___x_408_;
v_isShared_412_ = v_isSharedCheck_449_;
goto v_resetjp_410_;
}
else
{
lean_inc(v_a_409_);
lean_dec(v___x_408_);
v___x_411_ = lean_box(0);
v_isShared_412_ = v_isSharedCheck_449_;
goto v_resetjp_410_;
}
v_resetjp_410_:
{
lean_object* v___x_413_; uint8_t v___x_414_; 
v___x_413_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__0));
v___x_414_ = lean_string_dec_eq(v_k_404_, v___x_413_);
if (v___x_414_ == 0)
{
lean_object* v_n_415_; uint8_t v___x_416_; 
lean_inc(v_k_404_);
v_n_415_ = l_String_toName(v_k_404_);
v___x_416_ = l_Lean_Name_isAnonymous(v_n_415_);
if (v___x_416_ == 0)
{
lean_object* v___x_417_; 
lean_del_object(v___x_411_);
lean_dec(v_k_404_);
v___x_417_ = l_Lean_Json_getStr_x3f(v_v_405_);
if (lean_obj_tag(v___x_417_) == 0)
{
lean_object* v_a_418_; lean_object* v___x_420_; uint8_t v_isShared_421_; uint8_t v_isSharedCheck_425_; 
lean_dec(v_n_415_);
lean_dec(v_a_409_);
lean_dec(v_r_407_);
v_a_418_ = lean_ctor_get(v___x_417_, 0);
v_isSharedCheck_425_ = !lean_is_exclusive(v___x_417_);
if (v_isSharedCheck_425_ == 0)
{
v___x_420_ = v___x_417_;
v_isShared_421_ = v_isSharedCheck_425_;
goto v_resetjp_419_;
}
else
{
lean_inc(v_a_418_);
lean_dec(v___x_417_);
v___x_420_ = lean_box(0);
v_isShared_421_ = v_isSharedCheck_425_;
goto v_resetjp_419_;
}
v_resetjp_419_:
{
lean_object* v___x_423_; 
if (v_isShared_421_ == 0)
{
v___x_423_ = v___x_420_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v_a_418_);
v___x_423_ = v_reuseFailAlloc_424_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
return v___x_423_;
}
}
}
else
{
lean_object* v_a_426_; lean_object* v___x_427_; 
v_a_426_ = lean_ctor_get(v___x_417_, 0);
lean_inc(v_a_426_);
lean_dec_ref_known(v___x_417_, 1);
v___x_427_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_n_415_, v_a_426_, v_a_409_);
v_init_402_ = v___x_427_;
v_x_403_ = v_r_407_;
goto _start;
}
}
else
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_434_; 
lean_dec(v_n_415_);
lean_dec(v_a_409_);
lean_dec(v_r_407_);
lean_dec(v_v_405_);
v___x_429_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__1));
v___x_430_ = lean_string_append(v___x_429_, v_k_404_);
lean_dec(v_k_404_);
v___x_431_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__2));
v___x_432_ = lean_string_append(v___x_430_, v___x_431_);
if (v_isShared_412_ == 0)
{
lean_ctor_set_tag(v___x_411_, 0);
lean_ctor_set(v___x_411_, 0, v___x_432_);
v___x_434_ = v___x_411_;
goto v_reusejp_433_;
}
else
{
lean_object* v_reuseFailAlloc_435_; 
v_reuseFailAlloc_435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_435_, 0, v___x_432_);
v___x_434_ = v_reuseFailAlloc_435_;
goto v_reusejp_433_;
}
v_reusejp_433_:
{
return v___x_434_;
}
}
}
else
{
lean_object* v___x_436_; 
lean_del_object(v___x_411_);
lean_dec(v_k_404_);
v___x_436_ = l_Lean_Json_getStr_x3f(v_v_405_);
if (lean_obj_tag(v___x_436_) == 0)
{
lean_object* v_a_437_; lean_object* v___x_439_; uint8_t v_isShared_440_; uint8_t v_isSharedCheck_444_; 
lean_dec(v_a_409_);
lean_dec(v_r_407_);
v_a_437_ = lean_ctor_get(v___x_436_, 0);
v_isSharedCheck_444_ = !lean_is_exclusive(v___x_436_);
if (v_isSharedCheck_444_ == 0)
{
v___x_439_ = v___x_436_;
v_isShared_440_ = v_isSharedCheck_444_;
goto v_resetjp_438_;
}
else
{
lean_inc(v_a_437_);
lean_dec(v___x_436_);
v___x_439_ = lean_box(0);
v_isShared_440_ = v_isSharedCheck_444_;
goto v_resetjp_438_;
}
v_resetjp_438_:
{
lean_object* v___x_442_; 
if (v_isShared_440_ == 0)
{
v___x_442_ = v___x_439_;
goto v_reusejp_441_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v_a_437_);
v___x_442_ = v_reuseFailAlloc_443_;
goto v_reusejp_441_;
}
v_reusejp_441_:
{
return v___x_442_;
}
}
}
else
{
lean_object* v_a_445_; lean_object* v___x_446_; lean_object* v___x_447_; 
v_a_445_ = lean_ctor_get(v___x_436_, 0);
lean_inc(v_a_445_);
lean_dec_ref_known(v___x_436_, 1);
v___x_446_ = lean_box(0);
v___x_447_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_446_, v_a_445_, v_a_409_);
v_init_402_ = v___x_447_;
v_x_403_ = v_r_407_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_450_; 
v___x_450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_450_, 0, v_init_402_);
return v___x_450_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0(lean_object* v_x_452_){
_start:
{
if (lean_obj_tag(v_x_452_) == 5)
{
lean_object* v_kvPairs_453_; lean_object* v___x_454_; lean_object* v___x_455_; 
v_kvPairs_453_ = lean_ctor_get(v_x_452_, 0);
lean_inc(v_kvPairs_453_);
lean_dec_ref_known(v_x_452_, 1);
v___x_454_ = lean_box(1);
v___x_455_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0(v___x_454_, v_kvPairs_453_);
return v___x_455_;
}
else
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_456_ = ((lean_object*)(l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0___closed__0));
v___x_457_ = lean_unsigned_to_nat(80u);
v___x_458_ = l_Lean_Json_pretty(v_x_452_, v___x_457_);
v___x_459_ = lean_string_append(v___x_456_, v___x_458_);
lean_dec_ref(v___x_458_);
v___x_460_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__2));
v___x_461_ = lean_string_append(v___x_459_, v___x_460_);
v___x_462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_462_, 0, v___x_461_);
return v___x_462_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap(){
_start:
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v_a_469_; 
v___x_466_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__0));
v___x_467_ = lean_io_getenv(v___x_466_);
if (lean_obj_tag(v___x_467_) == 0)
{
lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_473_ = lean_box(1);
v___x_474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_474_, 0, v___x_473_);
return v___x_474_;
}
else
{
lean_object* v_val_475_; lean_object* v___x_476_; 
v_val_475_ = lean_ctor_get(v___x_467_, 0);
lean_inc(v_val_475_);
lean_dec_ref_known(v___x_467_, 1);
v___x_476_ = l_Lean_Json_parse(v_val_475_);
if (lean_obj_tag(v___x_476_) == 0)
{
lean_object* v_a_477_; 
v_a_477_ = lean_ctor_get(v___x_476_, 0);
lean_inc(v_a_477_);
lean_dec_ref_known(v___x_476_, 1);
v_a_469_ = v_a_477_;
goto v___jp_468_;
}
else
{
lean_object* v_a_478_; lean_object* v___x_479_; 
v_a_478_ = lean_ctor_get(v___x_476_, 0);
lean_inc(v_a_478_);
lean_dec_ref_known(v___x_476_, 1);
v___x_479_ = l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0(v_a_478_);
if (lean_obj_tag(v___x_479_) == 0)
{
lean_object* v_a_480_; 
v_a_480_ = lean_ctor_get(v___x_479_, 0);
lean_inc(v_a_480_);
lean_dec_ref_known(v___x_479_, 1);
v_a_469_ = v_a_480_;
goto v___jp_468_;
}
else
{
lean_object* v_a_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_488_; 
v_a_481_ = lean_ctor_get(v___x_479_, 0);
v_isSharedCheck_488_ = !lean_is_exclusive(v___x_479_);
if (v_isSharedCheck_488_ == 0)
{
v___x_483_ = v___x_479_;
v_isShared_484_ = v_isSharedCheck_488_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_a_481_);
lean_dec(v___x_479_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_488_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v___x_486_; 
if (v_isShared_484_ == 0)
{
lean_ctor_set_tag(v___x_483_, 0);
v___x_486_ = v___x_483_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_487_; 
v_reuseFailAlloc_487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_487_, 0, v_a_481_);
v___x_486_ = v_reuseFailAlloc_487_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
return v___x_486_;
}
}
}
}
}
v___jp_468_:
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_470_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__1));
v___x_471_ = lean_string_append(v___x_470_, v_a_469_);
lean_dec_ref(v_a_469_);
v___x_472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_472_, 0, v___x_471_);
return v___x_472_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___boxed(lean_object* v_a_489_){
_start:
{
lean_object* v_res_490_; 
v_res_490_ = l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap();
return v_res_490_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(lean_object* v_url_491_){
_start:
{
uint32_t v___y_493_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_504_ = lean_unsigned_to_nat(0u);
v___x_505_ = lean_string_utf8_byte_size(v_url_491_);
lean_inc_ref(v_url_491_);
v___x_506_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_506_, 0, v_url_491_);
lean_ctor_set(v___x_506_, 1, v___x_504_);
lean_ctor_set(v___x_506_, 2, v___x_505_);
v___x_507_ = l_String_Slice_Pos_prev_x3f(v___x_506_, v___x_505_);
if (lean_obj_tag(v___x_507_) == 0)
{
lean_dec_ref_known(v___x_506_, 3);
goto v___jp_502_;
}
else
{
lean_object* v_val_508_; lean_object* v___x_509_; 
v_val_508_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_val_508_);
lean_dec_ref_known(v___x_507_, 1);
v___x_509_ = l_String_Slice_Pos_get_x3f(v___x_506_, v_val_508_);
lean_dec(v_val_508_);
lean_dec_ref_known(v___x_506_, 3);
if (lean_obj_tag(v___x_509_) == 0)
{
goto v___jp_502_;
}
else
{
lean_object* v_val_510_; uint32_t v___x_511_; 
v_val_510_ = lean_ctor_get(v___x_509_, 0);
lean_inc(v_val_510_);
lean_dec_ref_known(v___x_509_, 1);
v___x_511_ = lean_unbox_uint32(v_val_510_);
lean_dec(v_val_510_);
v___y_493_ = v___x_511_;
goto v___jp_492_;
}
}
v___jp_492_:
{
uint32_t v___x_494_; uint8_t v___x_495_; 
v___x_494_ = 47;
v___x_495_ = lean_uint32_dec_eq(v___y_493_, v___x_494_);
if (v___x_495_ == 0)
{
return v_url_491_;
}
else
{
lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; 
v___x_496_ = lean_unsigned_to_nat(1u);
v___x_497_ = lean_unsigned_to_nat(0u);
v___x_498_ = lean_string_utf8_byte_size(v_url_491_);
lean_inc_ref(v_url_491_);
v___x_499_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_499_, 0, v_url_491_);
lean_ctor_set(v___x_499_, 1, v___x_497_);
lean_ctor_set(v___x_499_, 2, v___x_498_);
v___x_500_ = l_String_Slice_Pos_prevn(v___x_499_, v___x_498_, v___x_496_);
lean_dec_ref_known(v___x_499_, 3);
v___x_501_ = lean_string_utf8_extract_fast(v_url_491_, v___x_497_, v___x_500_);
lean_dec(v___x_500_);
lean_dec_ref(v_url_491_);
return v___x_501_;
}
}
v___jp_502_:
{
uint32_t v___x_503_; 
v___x_503_ = 65;
v___y_493_ = v___x_503_;
goto v___jp_492_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_compute(lean_object* v_lake_531_, lean_object* v_lean_532_, lean_object* v_elan_x3f_533_, lean_object* v_noCache_534_){
_start:
{
lean_object* v___y_537_; uint8_t v___y_538_; lean_object* v___y_539_; lean_object* v___y_540_; lean_object* v___y_541_; lean_object* v___y_542_; lean_object* v___y_543_; lean_object* v___y_544_; lean_object* v___y_545_; lean_object* v___y_546_; lean_object* v___y_547_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; lean_object* v___y_551_; lean_object* v___y_552_; lean_object* v___y_553_; lean_object* v___y_554_; uint8_t v___y_555_; lean_object* v___y_556_; lean_object* v___y_560_; uint8_t v___y_561_; lean_object* v___y_562_; lean_object* v___y_563_; lean_object* v___y_564_; lean_object* v___y_565_; lean_object* v___y_566_; lean_object* v___y_567_; lean_object* v___y_568_; lean_object* v___y_569_; lean_object* v___y_570_; lean_object* v___y_571_; lean_object* v___y_572_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_575_; lean_object* v___y_576_; lean_object* v___y_577_; uint8_t v___y_578_; lean_object* v___y_579_; lean_object* v___y_598_; uint8_t v___y_599_; lean_object* v___y_600_; lean_object* v___y_601_; lean_object* v___y_602_; lean_object* v___y_603_; lean_object* v___y_604_; lean_object* v___y_605_; lean_object* v___y_606_; lean_object* v___y_607_; lean_object* v___y_608_; lean_object* v___y_609_; lean_object* v___y_610_; lean_object* v___y_611_; lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v___y_615_; uint8_t v___y_616_; lean_object* v___y_617_; lean_object* v___y_628_; uint8_t v___y_629_; lean_object* v___y_630_; lean_object* v___y_631_; lean_object* v___y_632_; lean_object* v___y_633_; lean_object* v___y_634_; lean_object* v___y_635_; lean_object* v___y_636_; lean_object* v___y_637_; lean_object* v___y_638_; lean_object* v___y_639_; lean_object* v___y_640_; lean_object* v___y_641_; lean_object* v___y_642_; lean_object* v___y_643_; lean_object* v___y_644_; lean_object* v___y_645_; uint8_t v___y_646_; lean_object* v___y_647_; lean_object* v___y_658_; uint8_t v___y_659_; lean_object* v___y_660_; lean_object* v___y_661_; lean_object* v___y_662_; lean_object* v___y_663_; lean_object* v___y_664_; lean_object* v___y_665_; lean_object* v___y_666_; lean_object* v___y_667_; lean_object* v___y_668_; lean_object* v___y_669_; lean_object* v___y_670_; lean_object* v___y_671_; lean_object* v___y_672_; lean_object* v___y_673_; lean_object* v___y_674_; lean_object* v___y_675_; uint8_t v___y_676_; lean_object* v___y_677_; lean_object* v___y_698_; uint8_t v___y_699_; lean_object* v___y_700_; lean_object* v___y_701_; lean_object* v___y_702_; lean_object* v___y_703_; lean_object* v___y_704_; lean_object* v___y_705_; lean_object* v___y_706_; lean_object* v___y_707_; lean_object* v___y_708_; lean_object* v___y_709_; lean_object* v___y_710_; lean_object* v___y_711_; lean_object* v___y_712_; lean_object* v___y_713_; lean_object* v___y_714_; lean_object* v___y_715_; uint8_t v___y_716_; lean_object* v___y_717_; lean_object* v___y_735_; uint8_t v___y_736_; lean_object* v___y_737_; lean_object* v___y_738_; lean_object* v___y_739_; lean_object* v___y_740_; lean_object* v___y_741_; lean_object* v___y_742_; lean_object* v___y_743_; lean_object* v___y_744_; lean_object* v___y_745_; lean_object* v___y_746_; lean_object* v___y_747_; lean_object* v___y_748_; lean_object* v___y_749_; lean_object* v___y_750_; lean_object* v___y_751_; lean_object* v___y_752_; uint8_t v___y_753_; lean_object* v_val_754_; lean_object* v___y_757_; uint8_t v___y_758_; lean_object* v___y_759_; lean_object* v___y_760_; lean_object* v___y_761_; lean_object* v___y_762_; lean_object* v___y_763_; lean_object* v___y_764_; lean_object* v___y_765_; lean_object* v___y_766_; lean_object* v___y_767_; lean_object* v___y_768_; lean_object* v___y_769_; lean_object* v___y_770_; lean_object* v___y_771_; lean_object* v___y_772_; lean_object* v___y_773_; lean_object* v___y_774_; uint8_t v___y_784_; lean_object* v___y_785_; lean_object* v___y_786_; lean_object* v___y_787_; lean_object* v___y_788_; lean_object* v___y_789_; lean_object* v___y_790_; lean_object* v___y_791_; lean_object* v___y_792_; lean_object* v___y_793_; lean_object* v___y_794_; lean_object* v___y_795_; lean_object* v___y_796_; lean_object* v___y_797_; lean_object* v___y_798_; lean_object* v___y_799_; lean_object* v___y_800_; lean_object* v___y_801_; lean_object* v___y_806_; lean_object* v___y_807_; lean_object* v___y_808_; lean_object* v___y_809_; lean_object* v___y_810_; lean_object* v___y_811_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v___y_817_; lean_object* v___y_818_; lean_object* v___y_819_; lean_object* v___y_820_; lean_object* v___y_821_; lean_object* v___y_822_; uint8_t v___y_823_; lean_object* v___y_828_; lean_object* v___y_829_; lean_object* v___y_830_; lean_object* v___y_831_; lean_object* v___y_832_; lean_object* v___y_833_; lean_object* v___y_834_; lean_object* v___y_835_; lean_object* v___y_836_; lean_object* v___y_837_; lean_object* v___y_838_; lean_object* v___y_839_; lean_object* v___y_840_; lean_object* v___y_841_; lean_object* v___y_842_; lean_object* v___y_843_; lean_object* v___y_844_; lean_object* v___y_847_; lean_object* v___y_848_; lean_object* v___y_849_; lean_object* v___y_850_; lean_object* v___y_851_; lean_object* v___y_852_; lean_object* v___y_853_; lean_object* v___y_854_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_859_; lean_object* v___y_860_; lean_object* v___y_861_; lean_object* v___y_862_; lean_object* v___y_863_; lean_object* v___y_864_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_874_; lean_object* v_a_875_; lean_object* v_a_907_; lean_object* v___x_926_; lean_object* v___x_927_; 
v___x_926_ = ((lean_object*)(l_Lake_Env_compute___closed__17));
v___x_927_ = lean_io_getenv(v___x_926_);
if (lean_obj_tag(v___x_927_) == 0)
{
lean_object* v___x_928_; 
v___x_928_ = ((lean_object*)(l_Lake_Env_compute___closed__18));
v_a_907_ = v___x_928_;
goto v___jp_906_;
}
else
{
lean_object* v_val_929_; lean_object* v___x_930_; 
v_val_929_ = lean_ctor_get(v___x_927_, 0);
lean_inc(v_val_929_);
lean_dec_ref_known(v___x_927_, 1);
v___x_930_ = l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(v_val_929_);
v_a_907_ = v___x_930_;
goto v___jp_906_;
}
v___jp_536_:
{
lean_object* v___x_557_; lean_object* v___x_558_; 
lean_inc_ref(v___y_542_);
lean_inc_n(v___y_550_, 2);
lean_inc(v_elan_x3f_533_);
v___x_557_ = lean_alloc_ctor(0, 21, 2);
lean_ctor_set(v___x_557_, 0, v_lake_531_);
lean_ctor_set(v___x_557_, 1, v_lean_532_);
lean_ctor_set(v___x_557_, 2, v_elan_x3f_533_);
lean_ctor_set(v___x_557_, 3, v___y_540_);
lean_ctor_set(v___x_557_, 4, v___y_544_);
lean_ctor_set(v___x_557_, 5, v___y_541_);
lean_ctor_set(v___x_557_, 6, v___y_537_);
lean_ctor_set(v___x_557_, 7, v___y_546_);
lean_ctor_set(v___x_557_, 8, v___y_550_);
lean_ctor_set(v___x_557_, 9, v___y_550_);
lean_ctor_set(v___x_557_, 10, v___y_552_);
lean_ctor_set(v___x_557_, 11, v___y_553_);
lean_ctor_set(v___x_557_, 12, v___y_545_);
lean_ctor_set(v___x_557_, 13, v___y_554_);
lean_ctor_set(v___x_557_, 14, v___y_547_);
lean_ctor_set(v___x_557_, 15, v___y_556_);
lean_ctor_set(v___x_557_, 16, v___y_549_);
lean_ctor_set(v___x_557_, 17, v___y_543_);
lean_ctor_set(v___x_557_, 18, v___y_551_);
lean_ctor_set(v___x_557_, 19, v___y_548_);
lean_ctor_set(v___x_557_, 20, v___y_542_);
lean_ctor_set_uint8(v___x_557_, sizeof(void*)*21, v___y_538_);
lean_ctor_set_uint8(v___x_557_, sizeof(void*)*21 + 1, v___y_555_);
v___x_558_ = l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs(v_elan_x3f_533_, v___y_539_, v___y_542_, v___x_557_);
lean_dec_ref(v___y_542_);
return v___x_558_;
}
v___jp_559_:
{
if (lean_obj_tag(v___y_564_) == 0)
{
lean_object* v___x_580_; 
v___x_580_ = lean_box(0);
v___y_537_ = v___y_560_;
v___y_538_ = v___y_561_;
v___y_539_ = v___y_562_;
v___y_540_ = v___y_563_;
v___y_541_ = v___y_565_;
v___y_542_ = v___y_566_;
v___y_543_ = v___y_567_;
v___y_544_ = v___y_568_;
v___y_545_ = v___y_569_;
v___y_546_ = v___y_570_;
v___y_547_ = v___y_579_;
v___y_548_ = v___y_571_;
v___y_549_ = v___y_572_;
v___y_550_ = v___y_573_;
v___y_551_ = v___y_575_;
v___y_552_ = v___y_574_;
v___y_553_ = v___y_577_;
v___y_554_ = v___y_576_;
v___y_555_ = v___y_578_;
v___y_556_ = v___x_580_;
goto v___jp_536_;
}
else
{
lean_object* v_val_581_; lean_object* v___x_583_; uint8_t v_isShared_584_; uint8_t v_isSharedCheck_596_; 
v_val_581_ = lean_ctor_get(v___y_564_, 0);
v_isSharedCheck_596_ = !lean_is_exclusive(v___y_564_);
if (v_isSharedCheck_596_ == 0)
{
v___x_583_ = v___y_564_;
v_isShared_584_ = v_isSharedCheck_596_;
goto v_resetjp_582_;
}
else
{
lean_inc(v_val_581_);
lean_dec(v___y_564_);
v___x_583_ = lean_box(0);
v_isShared_584_ = v_isSharedCheck_596_;
goto v_resetjp_582_;
}
v_resetjp_582_:
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v_str_589_; lean_object* v_startInclusive_590_; lean_object* v_endExclusive_591_; lean_object* v___x_592_; lean_object* v___x_594_; 
v___x_585_ = lean_unsigned_to_nat(0u);
v___x_586_ = lean_string_utf8_byte_size(v_val_581_);
v___x_587_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_587_, 0, v_val_581_);
lean_ctor_set(v___x_587_, 1, v___x_585_);
lean_ctor_set(v___x_587_, 2, v___x_586_);
v___x_588_ = l_String_Slice_trimAscii(v___x_587_);
v_str_589_ = lean_ctor_get(v___x_588_, 0);
lean_inc_ref(v_str_589_);
v_startInclusive_590_ = lean_ctor_get(v___x_588_, 1);
lean_inc(v_startInclusive_590_);
v_endExclusive_591_ = lean_ctor_get(v___x_588_, 2);
lean_inc(v_endExclusive_591_);
lean_dec_ref(v___x_588_);
v___x_592_ = lean_string_utf8_extract_fast(v_str_589_, v_startInclusive_590_, v_endExclusive_591_);
lean_dec(v_endExclusive_591_);
lean_dec(v_startInclusive_590_);
lean_dec_ref(v_str_589_);
if (v_isShared_584_ == 0)
{
lean_ctor_set(v___x_583_, 0, v___x_592_);
v___x_594_ = v___x_583_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_595_, 0, v___x_592_);
v___x_594_ = v_reuseFailAlloc_595_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
v___y_537_ = v___y_560_;
v___y_538_ = v___y_561_;
v___y_539_ = v___y_562_;
v___y_540_ = v___y_563_;
v___y_541_ = v___y_565_;
v___y_542_ = v___y_566_;
v___y_543_ = v___y_567_;
v___y_544_ = v___y_568_;
v___y_545_ = v___y_569_;
v___y_546_ = v___y_570_;
v___y_547_ = v___y_579_;
v___y_548_ = v___y_571_;
v___y_549_ = v___y_572_;
v___y_550_ = v___y_573_;
v___y_551_ = v___y_575_;
v___y_552_ = v___y_574_;
v___y_553_ = v___y_577_;
v___y_554_ = v___y_576_;
v___y_555_ = v___y_578_;
v___y_556_ = v___x_594_;
goto v___jp_536_;
}
}
}
}
v___jp_597_:
{
if (lean_obj_tag(v___y_609_) == 0)
{
v___y_560_ = v___y_598_;
v___y_561_ = v___y_599_;
v___y_562_ = v___y_600_;
v___y_563_ = v___y_601_;
v___y_564_ = v___y_602_;
v___y_565_ = v___y_603_;
v___y_566_ = v___y_604_;
v___y_567_ = v___y_605_;
v___y_568_ = v___y_606_;
v___y_569_ = v___y_607_;
v___y_570_ = v___y_608_;
v___y_571_ = v___y_610_;
v___y_572_ = v___y_611_;
v___y_573_ = v___y_612_;
v___y_574_ = v___y_614_;
v___y_575_ = v___y_613_;
v___y_576_ = v___y_617_;
v___y_577_ = v___y_615_;
v___y_578_ = v___y_616_;
v___y_579_ = v___y_609_;
goto v___jp_559_;
}
else
{
lean_object* v_val_618_; lean_object* v___x_620_; uint8_t v_isShared_621_; uint8_t v_isSharedCheck_626_; 
v_val_618_ = lean_ctor_get(v___y_609_, 0);
v_isSharedCheck_626_ = !lean_is_exclusive(v___y_609_);
if (v_isSharedCheck_626_ == 0)
{
v___x_620_ = v___y_609_;
v_isShared_621_ = v_isSharedCheck_626_;
goto v_resetjp_619_;
}
else
{
lean_inc(v_val_618_);
lean_dec(v___y_609_);
v___x_620_ = lean_box(0);
v_isShared_621_ = v_isSharedCheck_626_;
goto v_resetjp_619_;
}
v_resetjp_619_:
{
lean_object* v___x_622_; lean_object* v___x_624_; 
v___x_622_ = l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(v_val_618_);
if (v_isShared_621_ == 0)
{
lean_ctor_set(v___x_620_, 0, v___x_622_);
v___x_624_ = v___x_620_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v___x_622_);
v___x_624_ = v_reuseFailAlloc_625_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
v___y_560_ = v___y_598_;
v___y_561_ = v___y_599_;
v___y_562_ = v___y_600_;
v___y_563_ = v___y_601_;
v___y_564_ = v___y_602_;
v___y_565_ = v___y_603_;
v___y_566_ = v___y_604_;
v___y_567_ = v___y_605_;
v___y_568_ = v___y_606_;
v___y_569_ = v___y_607_;
v___y_570_ = v___y_608_;
v___y_571_ = v___y_610_;
v___y_572_ = v___y_611_;
v___y_573_ = v___y_612_;
v___y_574_ = v___y_614_;
v___y_575_ = v___y_613_;
v___y_576_ = v___y_617_;
v___y_577_ = v___y_615_;
v___y_578_ = v___y_616_;
v___y_579_ = v___x_624_;
goto v___jp_559_;
}
}
}
}
v___jp_627_:
{
if (lean_obj_tag(v___y_641_) == 0)
{
v___y_598_ = v___y_628_;
v___y_599_ = v___y_629_;
v___y_600_ = v___y_630_;
v___y_601_ = v___y_631_;
v___y_602_ = v___y_632_;
v___y_603_ = v___y_633_;
v___y_604_ = v___y_634_;
v___y_605_ = v___y_635_;
v___y_606_ = v___y_636_;
v___y_607_ = v___y_647_;
v___y_608_ = v___y_637_;
v___y_609_ = v___y_638_;
v___y_610_ = v___y_639_;
v___y_611_ = v___y_640_;
v___y_612_ = v___y_642_;
v___y_613_ = v___y_644_;
v___y_614_ = v___y_643_;
v___y_615_ = v___y_645_;
v___y_616_ = v___y_646_;
v___y_617_ = v___y_641_;
goto v___jp_597_;
}
else
{
lean_object* v_val_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_656_; 
v_val_648_ = lean_ctor_get(v___y_641_, 0);
v_isSharedCheck_656_ = !lean_is_exclusive(v___y_641_);
if (v_isSharedCheck_656_ == 0)
{
v___x_650_ = v___y_641_;
v_isShared_651_ = v_isSharedCheck_656_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_val_648_);
lean_dec(v___y_641_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_656_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v___x_652_; lean_object* v___x_654_; 
v___x_652_ = l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(v_val_648_);
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 0, v___x_652_);
v___x_654_ = v___x_650_;
goto v_reusejp_653_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v___x_652_);
v___x_654_ = v_reuseFailAlloc_655_;
goto v_reusejp_653_;
}
v_reusejp_653_:
{
v___y_598_ = v___y_628_;
v___y_599_ = v___y_629_;
v___y_600_ = v___y_630_;
v___y_601_ = v___y_631_;
v___y_602_ = v___y_632_;
v___y_603_ = v___y_633_;
v___y_604_ = v___y_634_;
v___y_605_ = v___y_635_;
v___y_606_ = v___y_636_;
v___y_607_ = v___y_647_;
v___y_608_ = v___y_637_;
v___y_609_ = v___y_638_;
v___y_610_ = v___y_639_;
v___y_611_ = v___y_640_;
v___y_612_ = v___y_642_;
v___y_613_ = v___y_644_;
v___y_614_ = v___y_643_;
v___y_615_ = v___y_645_;
v___y_616_ = v___y_646_;
v___y_617_ = v___x_654_;
goto v___jp_597_;
}
}
}
}
v___jp_657_:
{
if (lean_obj_tag(v___y_672_) == 0)
{
v___y_628_ = v___y_658_;
v___y_629_ = v___y_659_;
v___y_630_ = v___y_660_;
v___y_631_ = v___y_661_;
v___y_632_ = v___y_662_;
v___y_633_ = v___y_663_;
v___y_634_ = v___y_664_;
v___y_635_ = v___y_665_;
v___y_636_ = v___y_666_;
v___y_637_ = v___y_667_;
v___y_638_ = v___y_668_;
v___y_639_ = v___y_669_;
v___y_640_ = v___y_670_;
v___y_641_ = v___y_671_;
v___y_642_ = v___y_673_;
v___y_643_ = v___y_675_;
v___y_644_ = v___y_674_;
v___y_645_ = v___y_677_;
v___y_646_ = v___y_676_;
v___y_647_ = v___y_672_;
goto v___jp_627_;
}
else
{
lean_object* v_val_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_696_; 
v_val_678_ = lean_ctor_get(v___y_672_, 0);
v_isSharedCheck_696_ = !lean_is_exclusive(v___y_672_);
if (v_isSharedCheck_696_ == 0)
{
v___x_680_ = v___y_672_;
v_isShared_681_ = v_isSharedCheck_696_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_val_678_);
lean_dec(v___y_672_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_696_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v_str_686_; lean_object* v_startInclusive_687_; lean_object* v_endExclusive_688_; lean_object* v___x_689_; lean_object* v___x_690_; uint8_t v___x_691_; 
v___x_682_ = lean_unsigned_to_nat(0u);
v___x_683_ = lean_string_utf8_byte_size(v_val_678_);
v___x_684_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_684_, 0, v_val_678_);
lean_ctor_set(v___x_684_, 1, v___x_682_);
lean_ctor_set(v___x_684_, 2, v___x_683_);
v___x_685_ = l_String_Slice_trimAscii(v___x_684_);
v_str_686_ = lean_ctor_get(v___x_685_, 0);
lean_inc_ref(v_str_686_);
v_startInclusive_687_ = lean_ctor_get(v___x_685_, 1);
lean_inc(v_startInclusive_687_);
v_endExclusive_688_ = lean_ctor_get(v___x_685_, 2);
lean_inc(v_endExclusive_688_);
lean_dec_ref(v___x_685_);
v___x_689_ = lean_string_utf8_extract_fast(v_str_686_, v_startInclusive_687_, v_endExclusive_688_);
lean_dec(v_endExclusive_688_);
lean_dec(v_startInclusive_687_);
lean_dec_ref(v_str_686_);
v___x_690_ = lean_string_utf8_byte_size(v___x_689_);
v___x_691_ = lean_nat_dec_eq(v___x_690_, v___x_682_);
if (v___x_691_ == 0)
{
lean_object* v___x_693_; 
if (v_isShared_681_ == 0)
{
lean_ctor_set(v___x_680_, 0, v___x_689_);
v___x_693_ = v___x_680_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v___x_689_);
v___x_693_ = v_reuseFailAlloc_694_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
v___y_628_ = v___y_658_;
v___y_629_ = v___y_659_;
v___y_630_ = v___y_660_;
v___y_631_ = v___y_661_;
v___y_632_ = v___y_662_;
v___y_633_ = v___y_663_;
v___y_634_ = v___y_664_;
v___y_635_ = v___y_665_;
v___y_636_ = v___y_666_;
v___y_637_ = v___y_667_;
v___y_638_ = v___y_668_;
v___y_639_ = v___y_669_;
v___y_640_ = v___y_670_;
v___y_641_ = v___y_671_;
v___y_642_ = v___y_673_;
v___y_643_ = v___y_675_;
v___y_644_ = v___y_674_;
v___y_645_ = v___y_677_;
v___y_646_ = v___y_676_;
v___y_647_ = v___x_693_;
goto v___jp_627_;
}
}
else
{
lean_object* v___x_695_; 
lean_dec_ref(v___x_689_);
lean_del_object(v___x_680_);
v___x_695_ = lean_box(0);
v___y_628_ = v___y_658_;
v___y_629_ = v___y_659_;
v___y_630_ = v___y_660_;
v___y_631_ = v___y_661_;
v___y_632_ = v___y_662_;
v___y_633_ = v___y_663_;
v___y_634_ = v___y_664_;
v___y_635_ = v___y_665_;
v___y_636_ = v___y_666_;
v___y_637_ = v___y_667_;
v___y_638_ = v___y_668_;
v___y_639_ = v___y_669_;
v___y_640_ = v___y_670_;
v___y_641_ = v___y_671_;
v___y_642_ = v___y_673_;
v___y_643_ = v___y_675_;
v___y_644_ = v___y_674_;
v___y_645_ = v___y_677_;
v___y_646_ = v___y_676_;
v___y_647_ = v___x_695_;
goto v___jp_627_;
}
}
}
}
v___jp_697_:
{
if (lean_obj_tag(v___y_707_) == 0)
{
v___y_658_ = v___y_698_;
v___y_659_ = v___y_699_;
v___y_660_ = v___y_700_;
v___y_661_ = v___y_701_;
v___y_662_ = v___y_702_;
v___y_663_ = v___y_703_;
v___y_664_ = v___y_704_;
v___y_665_ = v___y_705_;
v___y_666_ = v___y_706_;
v___y_667_ = v___y_708_;
v___y_668_ = v___y_709_;
v___y_669_ = v___y_710_;
v___y_670_ = v___y_711_;
v___y_671_ = v___y_712_;
v___y_672_ = v___y_714_;
v___y_673_ = v___y_713_;
v___y_674_ = v___y_715_;
v___y_675_ = v___y_717_;
v___y_676_ = v___y_716_;
v___y_677_ = v___y_707_;
goto v___jp_657_;
}
else
{
lean_object* v_val_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_733_; 
v_val_718_ = lean_ctor_get(v___y_707_, 0);
v_isSharedCheck_733_ = !lean_is_exclusive(v___y_707_);
if (v_isSharedCheck_733_ == 0)
{
v___x_720_ = v___y_707_;
v_isShared_721_ = v_isSharedCheck_733_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_val_718_);
lean_dec(v___y_707_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_733_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v_str_726_; lean_object* v_startInclusive_727_; lean_object* v_endExclusive_728_; lean_object* v___x_729_; lean_object* v___x_731_; 
v___x_722_ = lean_unsigned_to_nat(0u);
v___x_723_ = lean_string_utf8_byte_size(v_val_718_);
v___x_724_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_724_, 0, v_val_718_);
lean_ctor_set(v___x_724_, 1, v___x_722_);
lean_ctor_set(v___x_724_, 2, v___x_723_);
v___x_725_ = l_String_Slice_trimAscii(v___x_724_);
v_str_726_ = lean_ctor_get(v___x_725_, 0);
lean_inc_ref(v_str_726_);
v_startInclusive_727_ = lean_ctor_get(v___x_725_, 1);
lean_inc(v_startInclusive_727_);
v_endExclusive_728_ = lean_ctor_get(v___x_725_, 2);
lean_inc(v_endExclusive_728_);
lean_dec_ref(v___x_725_);
v___x_729_ = lean_string_utf8_extract_fast(v_str_726_, v_startInclusive_727_, v_endExclusive_728_);
lean_dec(v_endExclusive_728_);
lean_dec(v_startInclusive_727_);
lean_dec_ref(v_str_726_);
if (v_isShared_721_ == 0)
{
lean_ctor_set(v___x_720_, 0, v___x_729_);
v___x_731_ = v___x_720_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v___x_729_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
v___y_658_ = v___y_698_;
v___y_659_ = v___y_699_;
v___y_660_ = v___y_700_;
v___y_661_ = v___y_701_;
v___y_662_ = v___y_702_;
v___y_663_ = v___y_703_;
v___y_664_ = v___y_704_;
v___y_665_ = v___y_705_;
v___y_666_ = v___y_706_;
v___y_667_ = v___y_708_;
v___y_668_ = v___y_709_;
v___y_669_ = v___y_710_;
v___y_670_ = v___y_711_;
v___y_671_ = v___y_712_;
v___y_672_ = v___y_714_;
v___y_673_ = v___y_713_;
v___y_674_ = v___y_715_;
v___y_675_ = v___y_717_;
v___y_676_ = v___y_716_;
v___y_677_ = v___x_731_;
goto v___jp_657_;
}
}
}
}
v___jp_734_:
{
lean_object* v___x_755_; 
v___x_755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_755_, 0, v_val_754_);
v___y_698_ = v___y_735_;
v___y_699_ = v___y_736_;
v___y_700_ = v___y_737_;
v___y_701_ = v___y_738_;
v___y_702_ = v___y_739_;
v___y_703_ = v___y_740_;
v___y_704_ = v___y_741_;
v___y_705_ = v___y_742_;
v___y_706_ = v___y_743_;
v___y_707_ = v___y_744_;
v___y_708_ = v___y_745_;
v___y_709_ = v___y_746_;
v___y_710_ = v___y_747_;
v___y_711_ = v___y_748_;
v___y_712_ = v___y_749_;
v___y_713_ = v___y_751_;
v___y_714_ = v___y_750_;
v___y_715_ = v___y_752_;
v___y_716_ = v___y_753_;
v___y_717_ = v___x_755_;
goto v___jp_697_;
}
v___jp_756_:
{
uint8_t v___x_775_; lean_object* v___x_776_; 
v___x_775_ = 0;
v___x_776_ = lean_box(0);
if (lean_obj_tag(v___y_768_) == 0)
{
if (lean_obj_tag(v___y_759_) == 0)
{
v___y_698_ = v___y_757_;
v___y_699_ = v___y_758_;
v___y_700_ = v___y_759_;
v___y_701_ = v___y_760_;
v___y_702_ = v___y_761_;
v___y_703_ = v___y_762_;
v___y_704_ = v___y_763_;
v___y_705_ = v___y_764_;
v___y_706_ = v___y_765_;
v___y_707_ = v___y_766_;
v___y_708_ = v___y_774_;
v___y_709_ = v___y_767_;
v___y_710_ = v___y_769_;
v___y_711_ = v___y_770_;
v___y_712_ = v___y_771_;
v___y_713_ = v___x_776_;
v___y_714_ = v___y_772_;
v___y_715_ = v___y_773_;
v___y_716_ = v___x_775_;
v___y_717_ = v___y_759_;
goto v___jp_697_;
}
else
{
lean_object* v_val_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; 
v_val_777_ = lean_ctor_get(v___y_759_, 0);
v___x_778_ = ((lean_object*)(l_Lake_Env_compute___closed__0));
lean_inc(v_val_777_);
v___x_779_ = l_System_FilePath_join(v_val_777_, v___x_778_);
v___x_780_ = ((lean_object*)(l_Lake_Env_compute___closed__1));
v___x_781_ = l_System_FilePath_join(v___x_779_, v___x_780_);
v___y_735_ = v___y_757_;
v___y_736_ = v___y_758_;
v___y_737_ = v___y_759_;
v___y_738_ = v___y_760_;
v___y_739_ = v___y_761_;
v___y_740_ = v___y_762_;
v___y_741_ = v___y_763_;
v___y_742_ = v___y_764_;
v___y_743_ = v___y_765_;
v___y_744_ = v___y_766_;
v___y_745_ = v___y_774_;
v___y_746_ = v___y_767_;
v___y_747_ = v___y_769_;
v___y_748_ = v___y_770_;
v___y_749_ = v___y_771_;
v___y_750_ = v___y_772_;
v___y_751_ = v___x_776_;
v___y_752_ = v___y_773_;
v___y_753_ = v___x_775_;
v_val_754_ = v___x_781_;
goto v___jp_734_;
}
}
else
{
lean_object* v_val_782_; 
v_val_782_ = lean_ctor_get(v___y_768_, 0);
lean_inc(v_val_782_);
lean_dec_ref_known(v___y_768_, 1);
v___y_735_ = v___y_757_;
v___y_736_ = v___y_758_;
v___y_737_ = v___y_759_;
v___y_738_ = v___y_760_;
v___y_739_ = v___y_761_;
v___y_740_ = v___y_762_;
v___y_741_ = v___y_763_;
v___y_742_ = v___y_764_;
v___y_743_ = v___y_765_;
v___y_744_ = v___y_766_;
v___y_745_ = v___y_774_;
v___y_746_ = v___y_767_;
v___y_747_ = v___y_769_;
v___y_748_ = v___y_770_;
v___y_749_ = v___y_771_;
v___y_750_ = v___y_772_;
v___y_751_ = v___x_776_;
v___y_752_ = v___y_773_;
v___y_753_ = v___x_775_;
v_val_754_ = v_val_782_;
goto v___jp_734_;
}
}
v___jp_783_:
{
if (lean_obj_tag(v___y_793_) == 0)
{
lean_object* v___x_802_; 
v___x_802_ = lean_box(0);
v___y_757_ = v___y_801_;
v___y_758_ = v___y_784_;
v___y_759_ = v___y_785_;
v___y_760_ = v___y_786_;
v___y_761_ = v___y_787_;
v___y_762_ = v___y_788_;
v___y_763_ = v___y_789_;
v___y_764_ = v___y_790_;
v___y_765_ = v___y_791_;
v___y_766_ = v___y_792_;
v___y_767_ = v___y_794_;
v___y_768_ = v___y_795_;
v___y_769_ = v___y_796_;
v___y_770_ = v___y_797_;
v___y_771_ = v___y_798_;
v___y_772_ = v___y_799_;
v___y_773_ = v___y_800_;
v___y_774_ = v___x_802_;
goto v___jp_756_;
}
else
{
lean_object* v_val_803_; lean_object* v___x_804_; 
v_val_803_ = lean_ctor_get(v___y_793_, 0);
lean_inc(v_val_803_);
lean_dec_ref_known(v___y_793_, 1);
v___x_804_ = l_Lake_envToBool_x3f(v_val_803_);
v___y_757_ = v___y_801_;
v___y_758_ = v___y_784_;
v___y_759_ = v___y_785_;
v___y_760_ = v___y_786_;
v___y_761_ = v___y_787_;
v___y_762_ = v___y_788_;
v___y_763_ = v___y_789_;
v___y_764_ = v___y_790_;
v___y_765_ = v___y_791_;
v___y_766_ = v___y_792_;
v___y_767_ = v___y_794_;
v___y_768_ = v___y_795_;
v___y_769_ = v___y_796_;
v___y_770_ = v___y_797_;
v___y_771_ = v___y_798_;
v___y_772_ = v___y_799_;
v___y_773_ = v___y_800_;
v___y_774_ = v___x_804_;
goto v___jp_756_;
}
}
v___jp_805_:
{
if (lean_obj_tag(v___y_810_) == 0)
{
lean_object* v___x_824_; 
v___x_824_ = lean_box(0);
v___y_784_ = v___y_823_;
v___y_785_ = v___y_806_;
v___y_786_ = v___y_807_;
v___y_787_ = v___y_808_;
v___y_788_ = v___y_809_;
v___y_789_ = v___y_811_;
v___y_790_ = v___y_812_;
v___y_791_ = v___y_813_;
v___y_792_ = v___y_814_;
v___y_793_ = v___y_815_;
v___y_794_ = v___y_816_;
v___y_795_ = v___y_817_;
v___y_796_ = v___y_818_;
v___y_797_ = v___y_819_;
v___y_798_ = v___y_820_;
v___y_799_ = v___y_821_;
v___y_800_ = v___y_822_;
v___y_801_ = v___x_824_;
goto v___jp_783_;
}
else
{
lean_object* v_val_825_; lean_object* v___x_826_; 
v_val_825_ = lean_ctor_get(v___y_810_, 0);
lean_inc(v_val_825_);
lean_dec_ref_known(v___y_810_, 1);
v___x_826_ = l_Lake_envToBool_x3f(v_val_825_);
v___y_784_ = v___y_823_;
v___y_785_ = v___y_806_;
v___y_786_ = v___y_807_;
v___y_787_ = v___y_808_;
v___y_788_ = v___y_809_;
v___y_789_ = v___y_811_;
v___y_790_ = v___y_812_;
v___y_791_ = v___y_813_;
v___y_792_ = v___y_814_;
v___y_793_ = v___y_815_;
v___y_794_ = v___y_816_;
v___y_795_ = v___y_817_;
v___y_796_ = v___y_818_;
v___y_797_ = v___y_819_;
v___y_798_ = v___y_820_;
v___y_799_ = v___y_821_;
v___y_800_ = v___y_822_;
v___y_801_ = v___x_826_;
goto v___jp_783_;
}
}
v___jp_827_:
{
uint8_t v___x_845_; 
v___x_845_ = 0;
v___y_806_ = v___y_828_;
v___y_807_ = v___y_829_;
v___y_808_ = v___y_830_;
v___y_809_ = v___y_831_;
v___y_810_ = v___y_832_;
v___y_811_ = v___y_833_;
v___y_812_ = v___y_834_;
v___y_813_ = v___y_835_;
v___y_814_ = v___y_836_;
v___y_815_ = v___y_837_;
v___y_816_ = v___y_838_;
v___y_817_ = v___y_839_;
v___y_818_ = v___y_840_;
v___y_819_ = v___y_841_;
v___y_820_ = v___y_842_;
v___y_821_ = v___y_843_;
v___y_822_ = v___y_844_;
v___y_823_ = v___x_845_;
goto v___jp_805_;
}
v___jp_846_:
{
if (lean_obj_tag(v_noCache_534_) == 0)
{
if (lean_obj_tag(v___y_855_) == 0)
{
v___y_828_ = v___y_847_;
v___y_829_ = v___y_848_;
v___y_830_ = v___y_849_;
v___y_831_ = v___y_850_;
v___y_832_ = v___y_851_;
v___y_833_ = v___y_852_;
v___y_834_ = v___y_853_;
v___y_835_ = v___y_864_;
v___y_836_ = v___y_854_;
v___y_837_ = v___y_856_;
v___y_838_ = v___y_857_;
v___y_839_ = v___y_858_;
v___y_840_ = v___y_859_;
v___y_841_ = v___y_860_;
v___y_842_ = v___y_861_;
v___y_843_ = v___y_862_;
v___y_844_ = v___y_863_;
goto v___jp_827_;
}
else
{
lean_object* v_val_865_; lean_object* v___x_866_; 
v_val_865_ = lean_ctor_get(v___y_855_, 0);
lean_inc(v_val_865_);
lean_dec_ref_known(v___y_855_, 1);
v___x_866_ = l_Lake_envToBool_x3f(v_val_865_);
if (lean_obj_tag(v___x_866_) == 0)
{
v___y_828_ = v___y_847_;
v___y_829_ = v___y_848_;
v___y_830_ = v___y_849_;
v___y_831_ = v___y_850_;
v___y_832_ = v___y_851_;
v___y_833_ = v___y_852_;
v___y_834_ = v___y_853_;
v___y_835_ = v___y_864_;
v___y_836_ = v___y_854_;
v___y_837_ = v___y_856_;
v___y_838_ = v___y_857_;
v___y_839_ = v___y_858_;
v___y_840_ = v___y_859_;
v___y_841_ = v___y_860_;
v___y_842_ = v___y_861_;
v___y_843_ = v___y_862_;
v___y_844_ = v___y_863_;
goto v___jp_827_;
}
else
{
lean_object* v_val_867_; uint8_t v___x_868_; 
v_val_867_ = lean_ctor_get(v___x_866_, 0);
lean_inc(v_val_867_);
lean_dec_ref_known(v___x_866_, 1);
v___x_868_ = lean_unbox(v_val_867_);
lean_dec(v_val_867_);
v___y_806_ = v___y_847_;
v___y_807_ = v___y_848_;
v___y_808_ = v___y_849_;
v___y_809_ = v___y_850_;
v___y_810_ = v___y_851_;
v___y_811_ = v___y_852_;
v___y_812_ = v___y_853_;
v___y_813_ = v___y_864_;
v___y_814_ = v___y_854_;
v___y_815_ = v___y_856_;
v___y_816_ = v___y_857_;
v___y_817_ = v___y_858_;
v___y_818_ = v___y_859_;
v___y_819_ = v___y_860_;
v___y_820_ = v___y_861_;
v___y_821_ = v___y_862_;
v___y_822_ = v___y_863_;
v___y_823_ = v___x_868_;
goto v___jp_805_;
}
}
}
else
{
lean_object* v_val_869_; uint8_t v___x_870_; 
lean_dec(v___y_855_);
v_val_869_ = lean_ctor_get(v_noCache_534_, 0);
v___x_870_ = lean_unbox(v_val_869_);
v___y_806_ = v___y_847_;
v___y_807_ = v___y_848_;
v___y_808_ = v___y_849_;
v___y_809_ = v___y_850_;
v___y_810_ = v___y_851_;
v___y_811_ = v___y_852_;
v___y_812_ = v___y_853_;
v___y_813_ = v___y_864_;
v___y_814_ = v___y_854_;
v___y_815_ = v___y_856_;
v___y_816_ = v___y_857_;
v___y_817_ = v___y_858_;
v___y_818_ = v___y_859_;
v___y_819_ = v___y_860_;
v___y_820_ = v___y_861_;
v___y_821_ = v___y_862_;
v___y_822_ = v___y_863_;
v___y_823_ = v___x_870_;
goto v___jp_805_;
}
}
v___jp_871_:
{
lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_876_ = ((lean_object*)(l_Lake_Env_compute___closed__2));
v___x_877_ = lean_io_getenv(v___x_876_);
v___x_878_ = ((lean_object*)(l_Lake_Env_compute___closed__3));
v___x_879_ = lean_io_getenv(v___x_878_);
v___x_880_ = ((lean_object*)(l_Lake_Env_compute___closed__4));
v___x_881_ = lean_io_getenv(v___x_880_);
v___x_882_ = ((lean_object*)(l_Lake_Env_compute___closed__5));
v___x_883_ = lean_io_getenv(v___x_882_);
v___x_884_ = ((lean_object*)(l_Lake_Env_compute___closed__6));
v___x_885_ = lean_io_getenv(v___x_884_);
v___x_886_ = ((lean_object*)(l_Lake_Env_compute___closed__7));
v___x_887_ = lean_io_getenv(v___x_886_);
v___x_888_ = ((lean_object*)(l_Lake_Env_compute___closed__8));
v___x_889_ = lean_io_getenv(v___x_888_);
v___x_890_ = ((lean_object*)(l_Lake_Env_compute___closed__9));
v___x_891_ = lean_io_getenv(v___x_890_);
v___x_892_ = ((lean_object*)(l_Lake_Env_compute___closed__10));
v___x_893_ = lean_io_getenv(v___x_892_);
v___x_894_ = ((lean_object*)(l_Lake_Env_compute___closed__11));
v___x_895_ = lean_io_getenv(v___x_894_);
v___x_896_ = ((lean_object*)(l_Lake_Env_compute___closed__12));
v___x_897_ = l_Lake_getSearchPath(v___x_896_);
v___x_898_ = ((lean_object*)(l_Lake_Env_compute___closed__13));
v___x_899_ = l_Lake_getSearchPath(v___x_898_);
v___x_900_ = l_Lake_sharedLibPathEnvVar;
v___x_901_ = l_Lake_getSearchPath(v___x_900_);
v___x_902_ = ((lean_object*)(l_Lake_Env_compute___closed__14));
v___x_903_ = l_Lake_getSearchPath(v___x_902_);
if (lean_obj_tag(v___x_895_) == 0)
{
lean_object* v___x_904_; 
v___x_904_ = ((lean_object*)(l_Lake_instInhabitedEnv_default___closed__0));
v___y_847_ = v___y_872_;
v___y_848_ = v_a_875_;
v___y_849_ = v___x_893_;
v___y_850_ = v___y_873_;
v___y_851_ = v___x_879_;
v___y_852_ = v___y_874_;
v___y_853_ = v___x_899_;
v___y_854_ = v___x_885_;
v___y_855_ = v___x_877_;
v___y_856_ = v___x_881_;
v___y_857_ = v___x_891_;
v___y_858_ = v___x_883_;
v___y_859_ = v___x_903_;
v___y_860_ = v___x_897_;
v___y_861_ = v___x_889_;
v___y_862_ = v___x_887_;
v___y_863_ = v___x_901_;
v___y_864_ = v___x_904_;
goto v___jp_846_;
}
else
{
lean_object* v_val_905_; 
v_val_905_ = lean_ctor_get(v___x_895_, 0);
lean_inc(v_val_905_);
lean_dec_ref_known(v___x_895_, 1);
v___y_847_ = v___y_872_;
v___y_848_ = v_a_875_;
v___y_849_ = v___x_893_;
v___y_850_ = v___y_873_;
v___y_851_ = v___x_879_;
v___y_852_ = v___y_874_;
v___y_853_ = v___x_899_;
v___y_854_ = v___x_885_;
v___y_855_ = v___x_877_;
v___y_856_ = v___x_881_;
v___y_857_ = v___x_891_;
v___y_858_ = v___x_883_;
v___y_859_ = v___x_903_;
v___y_860_ = v___x_897_;
v___y_861_ = v___x_889_;
v___y_862_ = v___x_887_;
v___y_863_ = v___x_901_;
v___y_864_ = v_val_905_;
goto v___jp_846_;
}
}
v___jp_906_:
{
lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
v___x_908_ = l_Lake_Env_computeToolchain();
v___x_909_ = l_Lake_getUserHome_x3f();
v___x_910_ = l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap();
if (lean_obj_tag(v___x_910_) == 0)
{
lean_object* v_a_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
v_a_911_ = lean_ctor_get(v___x_910_, 0);
lean_inc(v_a_911_);
lean_dec_ref_known(v___x_910_, 1);
v___x_912_ = ((lean_object*)(l_Lake_Env_compute___closed__15));
v___x_913_ = lean_io_getenv(v___x_912_);
if (lean_obj_tag(v___x_913_) == 0)
{
lean_object* v___x_914_; lean_object* v___x_915_; 
v___x_914_ = ((lean_object*)(l_Lake_Env_compute___closed__16));
v___x_915_ = lean_string_append(v_a_907_, v___x_914_);
v___y_872_ = v___x_909_;
v___y_873_ = v_a_911_;
v___y_874_ = v___x_908_;
v_a_875_ = v___x_915_;
goto v___jp_871_;
}
else
{
lean_object* v_val_916_; lean_object* v___x_917_; 
lean_dec_ref(v_a_907_);
v_val_916_ = lean_ctor_get(v___x_913_, 0);
lean_inc(v_val_916_);
lean_dec_ref_known(v___x_913_, 1);
v___x_917_ = l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(v_val_916_);
v___y_872_ = v___x_909_;
v___y_873_ = v_a_911_;
v___y_874_ = v___x_908_;
v_a_875_ = v___x_917_;
goto v___jp_871_;
}
}
else
{
lean_object* v_a_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_925_; 
lean_dec(v___x_909_);
lean_dec_ref(v___x_908_);
lean_dec_ref(v_a_907_);
lean_dec(v_elan_x3f_533_);
lean_dec_ref(v_lean_532_);
lean_dec_ref(v_lake_531_);
v_a_918_ = lean_ctor_get(v___x_910_, 0);
v_isSharedCheck_925_ = !lean_is_exclusive(v___x_910_);
if (v_isSharedCheck_925_ == 0)
{
v___x_920_ = v___x_910_;
v_isShared_921_ = v_isSharedCheck_925_;
goto v_resetjp_919_;
}
else
{
lean_inc(v_a_918_);
lean_dec(v___x_910_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_925_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v___x_923_; 
if (v_isShared_921_ == 0)
{
v___x_923_ = v___x_920_;
goto v_reusejp_922_;
}
else
{
lean_object* v_reuseFailAlloc_924_; 
v_reuseFailAlloc_924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_924_, 0, v_a_918_);
v___x_923_ = v_reuseFailAlloc_924_;
goto v_reusejp_922_;
}
v_reusejp_922_:
{
return v___x_923_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_compute___boxed(lean_object* v_lake_931_, lean_object* v_lean_932_, lean_object* v_elan_x3f_933_, lean_object* v_noCache_934_, lean_object* v_a_935_){
_start:
{
lean_object* v_res_936_; 
v_res_936_ = l_Lake_Env_compute(v_lake_931_, v_lean_932_, v_elan_x3f_933_, v_noCache_934_);
lean_dec(v_noCache_934_);
return v_res_936_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_cacheToolchain(lean_object* v_env_937_){
_start:
{
lean_object* v_toolchain_938_; 
v_toolchain_938_ = lean_ctor_get(v_env_937_, 20);
lean_inc_ref(v_toolchain_938_);
return v_toolchain_938_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_cacheToolchain___boxed(lean_object* v_env_939_){
_start:
{
lean_object* v_res_940_; 
v_res_940_ = l_Lake_Env_cacheToolchain(v_env_939_);
lean_dec_ref(v_env_939_);
return v_res_940_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanGithash(lean_object* v_env_941_){
_start:
{
lean_object* v_lean_942_; lean_object* v_githashOverride_943_; lean_object* v___x_944_; lean_object* v___x_945_; uint8_t v___x_946_; 
v_lean_942_ = lean_ctor_get(v_env_941_, 1);
v_githashOverride_943_ = lean_ctor_get(v_env_941_, 4);
v___x_944_ = lean_string_utf8_byte_size(v_githashOverride_943_);
v___x_945_ = lean_unsigned_to_nat(0u);
v___x_946_ = lean_nat_dec_eq(v___x_944_, v___x_945_);
if (v___x_946_ == 0)
{
lean_inc_ref(v_githashOverride_943_);
return v_githashOverride_943_;
}
else
{
lean_object* v_githash_947_; 
v_githash_947_ = lean_ctor_get(v_lean_942_, 1);
lean_inc_ref(v_githash_947_);
return v_githash_947_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanGithash___boxed(lean_object* v_env_948_){
_start:
{
lean_object* v_res_949_; 
v_res_949_ = l_Lake_Env_leanGithash(v_env_948_);
lean_dec_ref(v_env_948_);
return v_res_949_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_path(lean_object* v_env_950_){
_start:
{
lean_object* v_lake_951_; lean_object* v_lean_952_; lean_object* v_initPath_953_; lean_object* v_binDir_954_; lean_object* v_binDir_955_; uint8_t v___x_956_; 
v_lake_951_ = lean_ctor_get(v_env_950_, 0);
v_lean_952_ = lean_ctor_get(v_env_950_, 1);
v_initPath_953_ = lean_ctor_get(v_env_950_, 19);
v_binDir_954_ = lean_ctor_get(v_lake_951_, 2);
v_binDir_955_ = lean_ctor_get(v_lean_952_, 6);
v___x_956_ = lean_string_dec_eq(v_binDir_954_, v_binDir_955_);
if (v___x_956_ == 0)
{
lean_object* v___x_957_; lean_object* v___x_958_; 
lean_inc(v_initPath_953_);
lean_inc_ref(v_binDir_955_);
v___x_957_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_957_, 0, v_binDir_955_);
lean_ctor_set(v___x_957_, 1, v_initPath_953_);
lean_inc_ref(v_binDir_954_);
v___x_958_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_958_, 0, v_binDir_954_);
lean_ctor_set(v___x_958_, 1, v___x_957_);
return v___x_958_;
}
else
{
lean_object* v___x_959_; 
lean_inc(v_initPath_953_);
lean_inc_ref(v_binDir_955_);
v___x_959_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_959_, 0, v_binDir_955_);
lean_ctor_set(v___x_959_, 1, v_initPath_953_);
return v___x_959_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_path___boxed(lean_object* v_env_960_){
_start:
{
lean_object* v_res_961_; 
v_res_961_ = l_Lake_Env_path(v_env_960_);
lean_dec_ref(v_env_960_);
return v_res_961_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanPath(lean_object* v_env_962_){
_start:
{
lean_object* v_lake_963_; lean_object* v_initLeanPath_964_; lean_object* v_libDir_965_; lean_object* v___x_966_; 
v_lake_963_ = lean_ctor_get(v_env_962_, 0);
v_initLeanPath_964_ = lean_ctor_get(v_env_962_, 16);
v_libDir_965_ = lean_ctor_get(v_lake_963_, 3);
lean_inc(v_initLeanPath_964_);
lean_inc_ref(v_libDir_965_);
v___x_966_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_966_, 0, v_libDir_965_);
lean_ctor_set(v___x_966_, 1, v_initLeanPath_964_);
return v___x_966_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanPath___boxed(lean_object* v_env_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = l_Lake_Env_leanPath(v_env_967_);
lean_dec_ref(v_env_967_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanSrcPath(lean_object* v_env_969_){
_start:
{
lean_object* v_lake_970_; lean_object* v_initLeanSrcPath_971_; lean_object* v_srcDir_972_; lean_object* v___x_973_; 
v_lake_970_ = lean_ctor_get(v_env_969_, 0);
v_initLeanSrcPath_971_ = lean_ctor_get(v_env_969_, 17);
v_srcDir_972_ = lean_ctor_get(v_lake_970_, 1);
lean_inc(v_initLeanSrcPath_971_);
lean_inc_ref(v_srcDir_972_);
v___x_973_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_973_, 0, v_srcDir_972_);
lean_ctor_set(v___x_973_, 1, v_initLeanSrcPath_971_);
return v___x_973_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanSrcPath___boxed(lean_object* v_env_974_){
_start:
{
lean_object* v_res_975_; 
v_res_975_ = l_Lake_Env_leanSrcPath(v_env_974_);
lean_dec_ref(v_env_974_);
return v_res_975_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_sharedLibPath(lean_object* v_env_976_){
_start:
{
lean_object* v_lean_977_; lean_object* v_initSharedLibPath_978_; lean_object* v___x_979_; lean_object* v___x_980_; 
v_lean_977_ = lean_ctor_get(v_env_976_, 1);
lean_inc_ref(v_lean_977_);
v_initSharedLibPath_978_ = lean_ctor_get(v_env_976_, 18);
lean_inc(v_initSharedLibPath_978_);
lean_dec_ref(v_env_976_);
v___x_979_ = l_Lake_LeanInstall_sharedLibPath(v_lean_977_);
lean_dec_ref(v_lean_977_);
v___x_980_ = l_List_appendTR___redArg(v___x_979_, v_initSharedLibPath_978_);
return v___x_980_;
}
}
static lean_object* _init_l_Lake_Env_noToolchainVars___closed__14(void){
_start:
{
lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; 
v___x_1011_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__0));
v___x_1012_ = lean_unsigned_to_nat(9u);
v___x_1013_ = lean_mk_empty_array_with_capacity(v___x_1012_);
v___x_1014_ = lean_array_push(v___x_1013_, v___x_1011_);
return v___x_1014_;
}
}
static lean_object* _init_l_Lake_Env_noToolchainVars___closed__15(void){
_start:
{
lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; 
v___x_1015_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__2));
v___x_1016_ = lean_obj_once(&l_Lake_Env_noToolchainVars___closed__14, &l_Lake_Env_noToolchainVars___closed__14_once, _init_l_Lake_Env_noToolchainVars___closed__14);
v___x_1017_ = lean_array_push(v___x_1016_, v___x_1015_);
return v___x_1017_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_noToolchainVars(lean_object* v_env_1020_){
_start:
{
uint8_t v_noSystemCache_1021_; lean_object* v_lakeSystemCache_x3f_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___y_1026_; 
v_noSystemCache_1021_ = lean_ctor_get_uint8(v_env_1020_, sizeof(void*)*21 + 1);
v_lakeSystemCache_x3f_1022_ = lean_ctor_get(v_env_1020_, 9);
lean_inc(v_lakeSystemCache_x3f_1022_);
lean_dec_ref(v_env_1020_);
v___x_1023_ = lean_box(0);
v___x_1024_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0));
if (v_noSystemCache_1021_ == 0)
{
if (lean_obj_tag(v_lakeSystemCache_x3f_1022_) == 0)
{
v___y_1026_ = v___x_1023_;
goto v___jp_1025_;
}
else
{
lean_object* v_val_1042_; lean_object* v___x_1044_; uint8_t v_isShared_1045_; uint8_t v_isSharedCheck_1049_; 
v_val_1042_ = lean_ctor_get(v_lakeSystemCache_x3f_1022_, 0);
v_isSharedCheck_1049_ = !lean_is_exclusive(v_lakeSystemCache_x3f_1022_);
if (v_isSharedCheck_1049_ == 0)
{
v___x_1044_ = v_lakeSystemCache_x3f_1022_;
v_isShared_1045_ = v_isSharedCheck_1049_;
goto v_resetjp_1043_;
}
else
{
lean_inc(v_val_1042_);
lean_dec(v_lakeSystemCache_x3f_1022_);
v___x_1044_ = lean_box(0);
v_isShared_1045_ = v_isSharedCheck_1049_;
goto v_resetjp_1043_;
}
v_resetjp_1043_:
{
lean_object* v___x_1047_; 
if (v_isShared_1045_ == 0)
{
v___x_1047_ = v___x_1044_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v_val_1042_);
v___x_1047_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
v___y_1026_ = v___x_1047_;
goto v___jp_1025_;
}
}
}
}
else
{
lean_object* v___x_1050_; 
lean_dec(v_lakeSystemCache_x3f_1022_);
v___x_1050_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__16));
v___y_1026_ = v___x_1050_;
goto v___jp_1025_;
}
v___jp_1025_:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; 
v___x_1027_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1024_);
lean_ctor_set(v___x_1027_, 1, v___y_1026_);
v___x_1028_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__4));
v___x_1029_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__6));
v___x_1030_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__8));
v___x_1031_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__9));
v___x_1032_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__11));
v___x_1033_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__13));
v___x_1034_ = lean_obj_once(&l_Lake_Env_noToolchainVars___closed__15, &l_Lake_Env_noToolchainVars___closed__15_once, _init_l_Lake_Env_noToolchainVars___closed__15);
v___x_1035_ = lean_array_push(v___x_1034_, v___x_1027_);
v___x_1036_ = lean_array_push(v___x_1035_, v___x_1028_);
v___x_1037_ = lean_array_push(v___x_1036_, v___x_1029_);
v___x_1038_ = lean_array_push(v___x_1037_, v___x_1030_);
v___x_1039_ = lean_array_push(v___x_1038_, v___x_1031_);
v___x_1040_ = lean_array_push(v___x_1039_, v___x_1032_);
v___x_1041_ = lean_array_push(v___x_1040_, v___x_1033_);
return v___x_1041_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_1051_){
_start:
{
lean_object* v___x_1052_; lean_object* v___x_1053_; 
v___x_1052_ = lean_box(1);
v___x_1053_ = lean_panic_fn_borrowed(v___x_1052_, v_msg_1051_);
return v___x_1053_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; 
v___x_1057_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__2));
v___x_1058_ = lean_unsigned_to_nat(35u);
v___x_1059_ = lean_unsigned_to_nat(182u);
v___x_1060_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__1));
v___x_1061_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0));
v___x_1062_ = l_mkPanicMessageWithDecl(v___x_1061_, v___x_1060_, v___x_1059_, v___x_1058_, v___x_1057_);
return v___x_1062_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; 
v___x_1063_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__2));
v___x_1064_ = lean_unsigned_to_nat(21u);
v___x_1065_ = lean_unsigned_to_nat(183u);
v___x_1066_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__1));
v___x_1067_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0));
v___x_1068_ = l_mkPanicMessageWithDecl(v___x_1067_, v___x_1066_, v___x_1065_, v___x_1064_, v___x_1063_);
return v___x_1068_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; 
v___x_1071_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__6));
v___x_1072_ = lean_unsigned_to_nat(35u);
v___x_1073_ = lean_unsigned_to_nat(276u);
v___x_1074_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__5));
v___x_1075_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0));
v___x_1076_ = l_mkPanicMessageWithDecl(v___x_1075_, v___x_1074_, v___x_1073_, v___x_1072_, v___x_1071_);
return v___x_1076_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; 
v___x_1077_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__6));
v___x_1078_ = lean_unsigned_to_nat(21u);
v___x_1079_ = lean_unsigned_to_nat(277u);
v___x_1080_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__5));
v___x_1081_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0));
v___x_1082_ = l_mkPanicMessageWithDecl(v___x_1081_, v___x_1080_, v___x_1079_, v___x_1078_, v___x_1077_);
return v___x_1082_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(lean_object* v_k_1083_, lean_object* v_v_1084_, lean_object* v_t_1085_){
_start:
{
if (lean_obj_tag(v_t_1085_) == 0)
{
lean_object* v_size_1086_; lean_object* v_k_1087_; lean_object* v_v_1088_; lean_object* v_l_1089_; lean_object* v_r_1090_; lean_object* v___x_1092_; uint8_t v_isShared_1093_; uint8_t v_isSharedCheck_1446_; 
v_size_1086_ = lean_ctor_get(v_t_1085_, 0);
v_k_1087_ = lean_ctor_get(v_t_1085_, 1);
v_v_1088_ = lean_ctor_get(v_t_1085_, 2);
v_l_1089_ = lean_ctor_get(v_t_1085_, 3);
v_r_1090_ = lean_ctor_get(v_t_1085_, 4);
v_isSharedCheck_1446_ = !lean_is_exclusive(v_t_1085_);
if (v_isSharedCheck_1446_ == 0)
{
v___x_1092_ = v_t_1085_;
v_isShared_1093_ = v_isSharedCheck_1446_;
goto v_resetjp_1091_;
}
else
{
lean_inc(v_r_1090_);
lean_inc(v_l_1089_);
lean_inc(v_v_1088_);
lean_inc(v_k_1087_);
lean_inc(v_size_1086_);
lean_dec(v_t_1085_);
v___x_1092_ = lean_box(0);
v_isShared_1093_ = v_isSharedCheck_1446_;
goto v_resetjp_1091_;
}
v_resetjp_1091_:
{
uint8_t v___x_1094_; 
v___x_1094_ = lean_string_compare(v_k_1083_, v_k_1087_);
switch(v___x_1094_)
{
case 0:
{
lean_object* v___x_1095_; 
lean_dec(v_size_1086_);
v___x_1095_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(v_k_1083_, v_v_1084_, v_l_1089_);
if (lean_obj_tag(v_r_1090_) == 0)
{
if (lean_obj_tag(v___x_1095_) == 0)
{
lean_object* v_size_1096_; lean_object* v_size_1097_; lean_object* v_k_1098_; lean_object* v_v_1099_; lean_object* v_l_1100_; lean_object* v_r_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; uint8_t v___x_1104_; 
v_size_1096_ = lean_ctor_get(v_r_1090_, 0);
v_size_1097_ = lean_ctor_get(v___x_1095_, 0);
v_k_1098_ = lean_ctor_get(v___x_1095_, 1);
v_v_1099_ = lean_ctor_get(v___x_1095_, 2);
v_l_1100_ = lean_ctor_get(v___x_1095_, 3);
v_r_1101_ = lean_ctor_get(v___x_1095_, 4);
lean_inc(v_r_1101_);
v___x_1102_ = lean_unsigned_to_nat(3u);
v___x_1103_ = lean_nat_mul(v___x_1102_, v_size_1096_);
v___x_1104_ = lean_nat_dec_lt(v___x_1103_, v_size_1097_);
lean_dec(v___x_1103_);
if (v___x_1104_ == 0)
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1109_; 
lean_dec(v_r_1101_);
v___x_1105_ = lean_unsigned_to_nat(1u);
v___x_1106_ = lean_nat_add(v___x_1105_, v_size_1097_);
v___x_1107_ = lean_nat_add(v___x_1106_, v_size_1096_);
lean_dec(v___x_1106_);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 3, v___x_1095_);
lean_ctor_set(v___x_1092_, 0, v___x_1107_);
v___x_1109_ = v___x_1092_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1110_; 
v_reuseFailAlloc_1110_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1110_, 0, v___x_1107_);
lean_ctor_set(v_reuseFailAlloc_1110_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1110_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1110_, 3, v___x_1095_);
lean_ctor_set(v_reuseFailAlloc_1110_, 4, v_r_1090_);
v___x_1109_ = v_reuseFailAlloc_1110_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
return v___x_1109_;
}
}
else
{
lean_object* v___x_1112_; uint8_t v_isShared_1113_; uint8_t v_isSharedCheck_1182_; 
lean_inc(v_l_1100_);
lean_inc(v_v_1099_);
lean_inc(v_k_1098_);
lean_inc(v_size_1097_);
v_isSharedCheck_1182_ = !lean_is_exclusive(v___x_1095_);
if (v_isSharedCheck_1182_ == 0)
{
lean_object* v_unused_1183_; lean_object* v_unused_1184_; lean_object* v_unused_1185_; lean_object* v_unused_1186_; lean_object* v_unused_1187_; 
v_unused_1183_ = lean_ctor_get(v___x_1095_, 4);
lean_dec(v_unused_1183_);
v_unused_1184_ = lean_ctor_get(v___x_1095_, 3);
lean_dec(v_unused_1184_);
v_unused_1185_ = lean_ctor_get(v___x_1095_, 2);
lean_dec(v_unused_1185_);
v_unused_1186_ = lean_ctor_get(v___x_1095_, 1);
lean_dec(v_unused_1186_);
v_unused_1187_ = lean_ctor_get(v___x_1095_, 0);
lean_dec(v_unused_1187_);
v___x_1112_ = v___x_1095_;
v_isShared_1113_ = v_isSharedCheck_1182_;
goto v_resetjp_1111_;
}
else
{
lean_dec(v___x_1095_);
v___x_1112_ = lean_box(0);
v_isShared_1113_ = v_isSharedCheck_1182_;
goto v_resetjp_1111_;
}
v_resetjp_1111_:
{
if (lean_obj_tag(v_l_1100_) == 0)
{
if (lean_obj_tag(v_r_1101_) == 0)
{
lean_object* v_size_1114_; lean_object* v_size_1115_; lean_object* v_k_1116_; lean_object* v_v_1117_; lean_object* v_l_1118_; lean_object* v_r_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; uint8_t v___x_1122_; 
v_size_1114_ = lean_ctor_get(v_l_1100_, 0);
v_size_1115_ = lean_ctor_get(v_r_1101_, 0);
v_k_1116_ = lean_ctor_get(v_r_1101_, 1);
v_v_1117_ = lean_ctor_get(v_r_1101_, 2);
v_l_1118_ = lean_ctor_get(v_r_1101_, 3);
v_r_1119_ = lean_ctor_get(v_r_1101_, 4);
v___x_1120_ = lean_unsigned_to_nat(2u);
v___x_1121_ = lean_nat_mul(v___x_1120_, v_size_1114_);
v___x_1122_ = lean_nat_dec_lt(v_size_1115_, v___x_1121_);
lean_dec(v___x_1121_);
if (v___x_1122_ == 0)
{
lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1152_; 
lean_inc(v_r_1119_);
lean_inc(v_l_1118_);
lean_inc(v_v_1117_);
lean_inc(v_k_1116_);
v_isSharedCheck_1152_ = !lean_is_exclusive(v_r_1101_);
if (v_isSharedCheck_1152_ == 0)
{
lean_object* v_unused_1153_; lean_object* v_unused_1154_; lean_object* v_unused_1155_; lean_object* v_unused_1156_; lean_object* v_unused_1157_; 
v_unused_1153_ = lean_ctor_get(v_r_1101_, 4);
lean_dec(v_unused_1153_);
v_unused_1154_ = lean_ctor_get(v_r_1101_, 3);
lean_dec(v_unused_1154_);
v_unused_1155_ = lean_ctor_get(v_r_1101_, 2);
lean_dec(v_unused_1155_);
v_unused_1156_ = lean_ctor_get(v_r_1101_, 1);
lean_dec(v_unused_1156_);
v_unused_1157_ = lean_ctor_get(v_r_1101_, 0);
lean_dec(v_unused_1157_);
v___x_1124_ = v_r_1101_;
v_isShared_1125_ = v_isSharedCheck_1152_;
goto v_resetjp_1123_;
}
else
{
lean_dec(v_r_1101_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1152_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___y_1130_; lean_object* v___y_1131_; lean_object* v___y_1132_; lean_object* v___x_1140_; lean_object* v___y_1142_; 
v___x_1126_ = lean_unsigned_to_nat(1u);
v___x_1127_ = lean_nat_add(v___x_1126_, v_size_1097_);
lean_dec(v_size_1097_);
v___x_1128_ = lean_nat_add(v___x_1127_, v_size_1096_);
lean_dec(v___x_1127_);
v___x_1140_ = lean_nat_add(v___x_1126_, v_size_1114_);
if (lean_obj_tag(v_l_1118_) == 0)
{
lean_object* v_size_1150_; 
v_size_1150_ = lean_ctor_get(v_l_1118_, 0);
lean_inc(v_size_1150_);
v___y_1142_ = v_size_1150_;
goto v___jp_1141_;
}
else
{
lean_object* v___x_1151_; 
v___x_1151_ = lean_unsigned_to_nat(0u);
v___y_1142_ = v___x_1151_;
goto v___jp_1141_;
}
v___jp_1129_:
{
lean_object* v___x_1133_; lean_object* v___x_1135_; 
v___x_1133_ = lean_nat_add(v___y_1130_, v___y_1132_);
lean_dec(v___y_1132_);
lean_dec(v___y_1130_);
if (v_isShared_1125_ == 0)
{
lean_ctor_set(v___x_1124_, 4, v_r_1090_);
lean_ctor_set(v___x_1124_, 3, v_r_1119_);
lean_ctor_set(v___x_1124_, 2, v_v_1088_);
lean_ctor_set(v___x_1124_, 1, v_k_1087_);
lean_ctor_set(v___x_1124_, 0, v___x_1133_);
v___x_1135_ = v___x_1124_;
goto v_reusejp_1134_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v___x_1133_);
lean_ctor_set(v_reuseFailAlloc_1139_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1139_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1139_, 3, v_r_1119_);
lean_ctor_set(v_reuseFailAlloc_1139_, 4, v_r_1090_);
v___x_1135_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1134_;
}
v_reusejp_1134_:
{
lean_object* v___x_1137_; 
if (v_isShared_1113_ == 0)
{
lean_ctor_set(v___x_1112_, 4, v___x_1135_);
lean_ctor_set(v___x_1112_, 3, v___y_1131_);
lean_ctor_set(v___x_1112_, 2, v_v_1117_);
lean_ctor_set(v___x_1112_, 1, v_k_1116_);
lean_ctor_set(v___x_1112_, 0, v___x_1128_);
v___x_1137_ = v___x_1112_;
goto v_reusejp_1136_;
}
else
{
lean_object* v_reuseFailAlloc_1138_; 
v_reuseFailAlloc_1138_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1138_, 0, v___x_1128_);
lean_ctor_set(v_reuseFailAlloc_1138_, 1, v_k_1116_);
lean_ctor_set(v_reuseFailAlloc_1138_, 2, v_v_1117_);
lean_ctor_set(v_reuseFailAlloc_1138_, 3, v___y_1131_);
lean_ctor_set(v_reuseFailAlloc_1138_, 4, v___x_1135_);
v___x_1137_ = v_reuseFailAlloc_1138_;
goto v_reusejp_1136_;
}
v_reusejp_1136_:
{
return v___x_1137_;
}
}
}
v___jp_1141_:
{
lean_object* v___x_1143_; lean_object* v___x_1145_; 
v___x_1143_ = lean_nat_add(v___x_1140_, v___y_1142_);
lean_dec(v___y_1142_);
lean_dec(v___x_1140_);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v_l_1118_);
lean_ctor_set(v___x_1092_, 3, v_l_1100_);
lean_ctor_set(v___x_1092_, 2, v_v_1099_);
lean_ctor_set(v___x_1092_, 1, v_k_1098_);
lean_ctor_set(v___x_1092_, 0, v___x_1143_);
v___x_1145_ = v___x_1092_;
goto v_reusejp_1144_;
}
else
{
lean_object* v_reuseFailAlloc_1149_; 
v_reuseFailAlloc_1149_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1149_, 0, v___x_1143_);
lean_ctor_set(v_reuseFailAlloc_1149_, 1, v_k_1098_);
lean_ctor_set(v_reuseFailAlloc_1149_, 2, v_v_1099_);
lean_ctor_set(v_reuseFailAlloc_1149_, 3, v_l_1100_);
lean_ctor_set(v_reuseFailAlloc_1149_, 4, v_l_1118_);
v___x_1145_ = v_reuseFailAlloc_1149_;
goto v_reusejp_1144_;
}
v_reusejp_1144_:
{
lean_object* v___x_1146_; 
v___x_1146_ = lean_nat_add(v___x_1126_, v_size_1096_);
if (lean_obj_tag(v_r_1119_) == 0)
{
lean_object* v_size_1147_; 
v_size_1147_ = lean_ctor_get(v_r_1119_, 0);
lean_inc(v_size_1147_);
v___y_1130_ = v___x_1146_;
v___y_1131_ = v___x_1145_;
v___y_1132_ = v_size_1147_;
goto v___jp_1129_;
}
else
{
lean_object* v___x_1148_; 
v___x_1148_ = lean_unsigned_to_nat(0u);
v___y_1130_ = v___x_1146_;
v___y_1131_ = v___x_1145_;
v___y_1132_ = v___x_1148_;
goto v___jp_1129_;
}
}
}
}
}
else
{
lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1164_; 
lean_del_object(v___x_1092_);
v___x_1158_ = lean_unsigned_to_nat(1u);
v___x_1159_ = lean_nat_add(v___x_1158_, v_size_1097_);
lean_dec(v_size_1097_);
v___x_1160_ = lean_nat_add(v___x_1159_, v_size_1096_);
lean_dec(v___x_1159_);
v___x_1161_ = lean_nat_add(v___x_1158_, v_size_1096_);
v___x_1162_ = lean_nat_add(v___x_1161_, v_size_1115_);
lean_dec(v___x_1161_);
lean_inc_ref(v_r_1090_);
if (v_isShared_1113_ == 0)
{
lean_ctor_set(v___x_1112_, 4, v_r_1090_);
lean_ctor_set(v___x_1112_, 3, v_r_1101_);
lean_ctor_set(v___x_1112_, 2, v_v_1088_);
lean_ctor_set(v___x_1112_, 1, v_k_1087_);
lean_ctor_set(v___x_1112_, 0, v___x_1162_);
v___x_1164_ = v___x_1112_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1177_; 
v_reuseFailAlloc_1177_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1177_, 0, v___x_1162_);
lean_ctor_set(v_reuseFailAlloc_1177_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1177_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1177_, 3, v_r_1101_);
lean_ctor_set(v_reuseFailAlloc_1177_, 4, v_r_1090_);
v___x_1164_ = v_reuseFailAlloc_1177_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1171_; 
v_isSharedCheck_1171_ = !lean_is_exclusive(v_r_1090_);
if (v_isSharedCheck_1171_ == 0)
{
lean_object* v_unused_1172_; lean_object* v_unused_1173_; lean_object* v_unused_1174_; lean_object* v_unused_1175_; lean_object* v_unused_1176_; 
v_unused_1172_ = lean_ctor_get(v_r_1090_, 4);
lean_dec(v_unused_1172_);
v_unused_1173_ = lean_ctor_get(v_r_1090_, 3);
lean_dec(v_unused_1173_);
v_unused_1174_ = lean_ctor_get(v_r_1090_, 2);
lean_dec(v_unused_1174_);
v_unused_1175_ = lean_ctor_get(v_r_1090_, 1);
lean_dec(v_unused_1175_);
v_unused_1176_ = lean_ctor_get(v_r_1090_, 0);
lean_dec(v_unused_1176_);
v___x_1166_ = v_r_1090_;
v_isShared_1167_ = v_isSharedCheck_1171_;
goto v_resetjp_1165_;
}
else
{
lean_dec(v_r_1090_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1171_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v___x_1169_; 
if (v_isShared_1167_ == 0)
{
lean_ctor_set(v___x_1166_, 4, v___x_1164_);
lean_ctor_set(v___x_1166_, 3, v_l_1100_);
lean_ctor_set(v___x_1166_, 2, v_v_1099_);
lean_ctor_set(v___x_1166_, 1, v_k_1098_);
lean_ctor_set(v___x_1166_, 0, v___x_1160_);
v___x_1169_ = v___x_1166_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v___x_1160_);
lean_ctor_set(v_reuseFailAlloc_1170_, 1, v_k_1098_);
lean_ctor_set(v_reuseFailAlloc_1170_, 2, v_v_1099_);
lean_ctor_set(v_reuseFailAlloc_1170_, 3, v_l_1100_);
lean_ctor_set(v_reuseFailAlloc_1170_, 4, v___x_1164_);
v___x_1169_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
return v___x_1169_;
}
}
}
}
}
else
{
lean_object* v___x_1178_; lean_object* v___x_1179_; 
lean_dec_ref_known(v_l_1100_, 5);
lean_del_object(v___x_1112_);
lean_dec(v_v_1099_);
lean_dec(v_k_1098_);
lean_dec(v_size_1097_);
lean_dec_ref_known(v_r_1090_, 5);
lean_del_object(v___x_1092_);
lean_dec(v_v_1088_);
lean_dec(v_k_1087_);
v___x_1178_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__3);
v___x_1179_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v___x_1178_);
return v___x_1179_;
}
}
else
{
lean_object* v___x_1180_; lean_object* v___x_1181_; 
lean_del_object(v___x_1112_);
lean_dec(v_r_1101_);
lean_dec(v_v_1099_);
lean_dec(v_k_1098_);
lean_dec(v_size_1097_);
lean_dec_ref_known(v_r_1090_, 5);
lean_del_object(v___x_1092_);
lean_dec(v_v_1088_);
lean_dec(v_k_1087_);
v___x_1180_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__4);
v___x_1181_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v___x_1180_);
return v___x_1181_;
}
}
}
}
else
{
lean_object* v_size_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1192_; 
v_size_1188_ = lean_ctor_get(v_r_1090_, 0);
v___x_1189_ = lean_unsigned_to_nat(1u);
v___x_1190_ = lean_nat_add(v___x_1189_, v_size_1188_);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 3, v___x_1095_);
lean_ctor_set(v___x_1092_, 0, v___x_1190_);
v___x_1192_ = v___x_1092_;
goto v_reusejp_1191_;
}
else
{
lean_object* v_reuseFailAlloc_1193_; 
v_reuseFailAlloc_1193_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1193_, 0, v___x_1190_);
lean_ctor_set(v_reuseFailAlloc_1193_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1193_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1193_, 3, v___x_1095_);
lean_ctor_set(v_reuseFailAlloc_1193_, 4, v_r_1090_);
v___x_1192_ = v_reuseFailAlloc_1193_;
goto v_reusejp_1191_;
}
v_reusejp_1191_:
{
return v___x_1192_;
}
}
}
else
{
if (lean_obj_tag(v___x_1095_) == 0)
{
lean_object* v_l_1194_; 
v_l_1194_ = lean_ctor_get(v___x_1095_, 3);
if (lean_obj_tag(v_l_1194_) == 0)
{
lean_object* v_r_1195_; 
lean_inc_ref(v_l_1194_);
v_r_1195_ = lean_ctor_get(v___x_1095_, 4);
lean_inc(v_r_1195_);
if (lean_obj_tag(v_r_1195_) == 0)
{
lean_object* v_size_1196_; lean_object* v_k_1197_; lean_object* v_v_1198_; lean_object* v___x_1200_; uint8_t v_isShared_1201_; uint8_t v_isSharedCheck_1212_; 
v_size_1196_ = lean_ctor_get(v___x_1095_, 0);
v_k_1197_ = lean_ctor_get(v___x_1095_, 1);
v_v_1198_ = lean_ctor_get(v___x_1095_, 2);
v_isSharedCheck_1212_ = !lean_is_exclusive(v___x_1095_);
if (v_isSharedCheck_1212_ == 0)
{
lean_object* v_unused_1213_; lean_object* v_unused_1214_; 
v_unused_1213_ = lean_ctor_get(v___x_1095_, 4);
lean_dec(v_unused_1213_);
v_unused_1214_ = lean_ctor_get(v___x_1095_, 3);
lean_dec(v_unused_1214_);
v___x_1200_ = v___x_1095_;
v_isShared_1201_ = v_isSharedCheck_1212_;
goto v_resetjp_1199_;
}
else
{
lean_inc(v_v_1198_);
lean_inc(v_k_1197_);
lean_inc(v_size_1196_);
lean_dec(v___x_1095_);
v___x_1200_ = lean_box(0);
v_isShared_1201_ = v_isSharedCheck_1212_;
goto v_resetjp_1199_;
}
v_resetjp_1199_:
{
lean_object* v_size_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1207_; 
v_size_1202_ = lean_ctor_get(v_r_1195_, 0);
v___x_1203_ = lean_unsigned_to_nat(1u);
v___x_1204_ = lean_nat_add(v___x_1203_, v_size_1196_);
lean_dec(v_size_1196_);
v___x_1205_ = lean_nat_add(v___x_1203_, v_size_1202_);
if (v_isShared_1201_ == 0)
{
lean_ctor_set(v___x_1200_, 4, v_r_1090_);
lean_ctor_set(v___x_1200_, 3, v_r_1195_);
lean_ctor_set(v___x_1200_, 2, v_v_1088_);
lean_ctor_set(v___x_1200_, 1, v_k_1087_);
lean_ctor_set(v___x_1200_, 0, v___x_1205_);
v___x_1207_ = v___x_1200_;
goto v_reusejp_1206_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___x_1205_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1211_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1211_, 3, v_r_1195_);
lean_ctor_set(v_reuseFailAlloc_1211_, 4, v_r_1090_);
v___x_1207_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1206_;
}
v_reusejp_1206_:
{
lean_object* v___x_1209_; 
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v___x_1207_);
lean_ctor_set(v___x_1092_, 3, v_l_1194_);
lean_ctor_set(v___x_1092_, 2, v_v_1198_);
lean_ctor_set(v___x_1092_, 1, v_k_1197_);
lean_ctor_set(v___x_1092_, 0, v___x_1204_);
v___x_1209_ = v___x_1092_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v___x_1204_);
lean_ctor_set(v_reuseFailAlloc_1210_, 1, v_k_1197_);
lean_ctor_set(v_reuseFailAlloc_1210_, 2, v_v_1198_);
lean_ctor_set(v_reuseFailAlloc_1210_, 3, v_l_1194_);
lean_ctor_set(v_reuseFailAlloc_1210_, 4, v___x_1207_);
v___x_1209_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
return v___x_1209_;
}
}
}
}
else
{
lean_object* v_k_1215_; lean_object* v_v_1216_; lean_object* v___x_1218_; uint8_t v_isShared_1219_; uint8_t v_isSharedCheck_1228_; 
v_k_1215_ = lean_ctor_get(v___x_1095_, 1);
v_v_1216_ = lean_ctor_get(v___x_1095_, 2);
v_isSharedCheck_1228_ = !lean_is_exclusive(v___x_1095_);
if (v_isSharedCheck_1228_ == 0)
{
lean_object* v_unused_1229_; lean_object* v_unused_1230_; lean_object* v_unused_1231_; 
v_unused_1229_ = lean_ctor_get(v___x_1095_, 4);
lean_dec(v_unused_1229_);
v_unused_1230_ = lean_ctor_get(v___x_1095_, 3);
lean_dec(v_unused_1230_);
v_unused_1231_ = lean_ctor_get(v___x_1095_, 0);
lean_dec(v_unused_1231_);
v___x_1218_ = v___x_1095_;
v_isShared_1219_ = v_isSharedCheck_1228_;
goto v_resetjp_1217_;
}
else
{
lean_inc(v_v_1216_);
lean_inc(v_k_1215_);
lean_dec(v___x_1095_);
v___x_1218_ = lean_box(0);
v_isShared_1219_ = v_isSharedCheck_1228_;
goto v_resetjp_1217_;
}
v_resetjp_1217_:
{
lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1223_; 
v___x_1220_ = lean_unsigned_to_nat(3u);
v___x_1221_ = lean_unsigned_to_nat(1u);
if (v_isShared_1219_ == 0)
{
lean_ctor_set(v___x_1218_, 3, v_r_1195_);
lean_ctor_set(v___x_1218_, 2, v_v_1088_);
lean_ctor_set(v___x_1218_, 1, v_k_1087_);
lean_ctor_set(v___x_1218_, 0, v___x_1221_);
v___x_1223_ = v___x_1218_;
goto v_reusejp_1222_;
}
else
{
lean_object* v_reuseFailAlloc_1227_; 
v_reuseFailAlloc_1227_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1227_, 0, v___x_1221_);
lean_ctor_set(v_reuseFailAlloc_1227_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1227_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1227_, 3, v_r_1195_);
lean_ctor_set(v_reuseFailAlloc_1227_, 4, v_r_1195_);
v___x_1223_ = v_reuseFailAlloc_1227_;
goto v_reusejp_1222_;
}
v_reusejp_1222_:
{
lean_object* v___x_1225_; 
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v___x_1223_);
lean_ctor_set(v___x_1092_, 3, v_l_1194_);
lean_ctor_set(v___x_1092_, 2, v_v_1216_);
lean_ctor_set(v___x_1092_, 1, v_k_1215_);
lean_ctor_set(v___x_1092_, 0, v___x_1220_);
v___x_1225_ = v___x_1092_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1226_; 
v_reuseFailAlloc_1226_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1226_, 0, v___x_1220_);
lean_ctor_set(v_reuseFailAlloc_1226_, 1, v_k_1215_);
lean_ctor_set(v_reuseFailAlloc_1226_, 2, v_v_1216_);
lean_ctor_set(v_reuseFailAlloc_1226_, 3, v_l_1194_);
lean_ctor_set(v_reuseFailAlloc_1226_, 4, v___x_1223_);
v___x_1225_ = v_reuseFailAlloc_1226_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
return v___x_1225_;
}
}
}
}
}
else
{
lean_object* v_r_1232_; 
v_r_1232_ = lean_ctor_get(v___x_1095_, 4);
lean_inc(v_r_1232_);
if (lean_obj_tag(v_r_1232_) == 0)
{
lean_object* v_k_1233_; lean_object* v_v_1234_; lean_object* v___x_1236_; uint8_t v_isShared_1237_; uint8_t v_isSharedCheck_1258_; 
lean_inc(v_l_1194_);
v_k_1233_ = lean_ctor_get(v___x_1095_, 1);
v_v_1234_ = lean_ctor_get(v___x_1095_, 2);
v_isSharedCheck_1258_ = !lean_is_exclusive(v___x_1095_);
if (v_isSharedCheck_1258_ == 0)
{
lean_object* v_unused_1259_; lean_object* v_unused_1260_; lean_object* v_unused_1261_; 
v_unused_1259_ = lean_ctor_get(v___x_1095_, 4);
lean_dec(v_unused_1259_);
v_unused_1260_ = lean_ctor_get(v___x_1095_, 3);
lean_dec(v_unused_1260_);
v_unused_1261_ = lean_ctor_get(v___x_1095_, 0);
lean_dec(v_unused_1261_);
v___x_1236_ = v___x_1095_;
v_isShared_1237_ = v_isSharedCheck_1258_;
goto v_resetjp_1235_;
}
else
{
lean_inc(v_v_1234_);
lean_inc(v_k_1233_);
lean_dec(v___x_1095_);
v___x_1236_ = lean_box(0);
v_isShared_1237_ = v_isSharedCheck_1258_;
goto v_resetjp_1235_;
}
v_resetjp_1235_:
{
lean_object* v_k_1238_; lean_object* v_v_1239_; lean_object* v___x_1241_; uint8_t v_isShared_1242_; uint8_t v_isSharedCheck_1254_; 
v_k_1238_ = lean_ctor_get(v_r_1232_, 1);
v_v_1239_ = lean_ctor_get(v_r_1232_, 2);
v_isSharedCheck_1254_ = !lean_is_exclusive(v_r_1232_);
if (v_isSharedCheck_1254_ == 0)
{
lean_object* v_unused_1255_; lean_object* v_unused_1256_; lean_object* v_unused_1257_; 
v_unused_1255_ = lean_ctor_get(v_r_1232_, 4);
lean_dec(v_unused_1255_);
v_unused_1256_ = lean_ctor_get(v_r_1232_, 3);
lean_dec(v_unused_1256_);
v_unused_1257_ = lean_ctor_get(v_r_1232_, 0);
lean_dec(v_unused_1257_);
v___x_1241_ = v_r_1232_;
v_isShared_1242_ = v_isSharedCheck_1254_;
goto v_resetjp_1240_;
}
else
{
lean_inc(v_v_1239_);
lean_inc(v_k_1238_);
lean_dec(v_r_1232_);
v___x_1241_ = lean_box(0);
v_isShared_1242_ = v_isSharedCheck_1254_;
goto v_resetjp_1240_;
}
v_resetjp_1240_:
{
lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1246_; 
v___x_1243_ = lean_unsigned_to_nat(3u);
v___x_1244_ = lean_unsigned_to_nat(1u);
if (v_isShared_1242_ == 0)
{
lean_ctor_set(v___x_1241_, 4, v_l_1194_);
lean_ctor_set(v___x_1241_, 3, v_l_1194_);
lean_ctor_set(v___x_1241_, 2, v_v_1234_);
lean_ctor_set(v___x_1241_, 1, v_k_1233_);
lean_ctor_set(v___x_1241_, 0, v___x_1244_);
v___x_1246_ = v___x_1241_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v___x_1244_);
lean_ctor_set(v_reuseFailAlloc_1253_, 1, v_k_1233_);
lean_ctor_set(v_reuseFailAlloc_1253_, 2, v_v_1234_);
lean_ctor_set(v_reuseFailAlloc_1253_, 3, v_l_1194_);
lean_ctor_set(v_reuseFailAlloc_1253_, 4, v_l_1194_);
v___x_1246_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
lean_object* v___x_1248_; 
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 4, v_l_1194_);
lean_ctor_set(v___x_1236_, 2, v_v_1088_);
lean_ctor_set(v___x_1236_, 1, v_k_1087_);
lean_ctor_set(v___x_1236_, 0, v___x_1244_);
v___x_1248_ = v___x_1236_;
goto v_reusejp_1247_;
}
else
{
lean_object* v_reuseFailAlloc_1252_; 
v_reuseFailAlloc_1252_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1252_, 0, v___x_1244_);
lean_ctor_set(v_reuseFailAlloc_1252_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1252_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1252_, 3, v_l_1194_);
lean_ctor_set(v_reuseFailAlloc_1252_, 4, v_l_1194_);
v___x_1248_ = v_reuseFailAlloc_1252_;
goto v_reusejp_1247_;
}
v_reusejp_1247_:
{
lean_object* v___x_1250_; 
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v___x_1248_);
lean_ctor_set(v___x_1092_, 3, v___x_1246_);
lean_ctor_set(v___x_1092_, 2, v_v_1239_);
lean_ctor_set(v___x_1092_, 1, v_k_1238_);
lean_ctor_set(v___x_1092_, 0, v___x_1243_);
v___x_1250_ = v___x_1092_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v___x_1243_);
lean_ctor_set(v_reuseFailAlloc_1251_, 1, v_k_1238_);
lean_ctor_set(v_reuseFailAlloc_1251_, 2, v_v_1239_);
lean_ctor_set(v_reuseFailAlloc_1251_, 3, v___x_1246_);
lean_ctor_set(v_reuseFailAlloc_1251_, 4, v___x_1248_);
v___x_1250_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
return v___x_1250_;
}
}
}
}
}
}
else
{
lean_object* v___x_1262_; lean_object* v___x_1264_; 
v___x_1262_ = lean_unsigned_to_nat(2u);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v_r_1232_);
lean_ctor_set(v___x_1092_, 3, v___x_1095_);
lean_ctor_set(v___x_1092_, 0, v___x_1262_);
v___x_1264_ = v___x_1092_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v___x_1262_);
lean_ctor_set(v_reuseFailAlloc_1265_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1265_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1265_, 3, v___x_1095_);
lean_ctor_set(v_reuseFailAlloc_1265_, 4, v_r_1232_);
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
else
{
lean_object* v___x_1266_; lean_object* v___x_1268_; 
v___x_1266_ = lean_unsigned_to_nat(1u);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v___x_1095_);
lean_ctor_set(v___x_1092_, 3, v___x_1095_);
lean_ctor_set(v___x_1092_, 0, v___x_1266_);
v___x_1268_ = v___x_1092_;
goto v_reusejp_1267_;
}
else
{
lean_object* v_reuseFailAlloc_1269_; 
v_reuseFailAlloc_1269_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1269_, 0, v___x_1266_);
lean_ctor_set(v_reuseFailAlloc_1269_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1269_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1269_, 3, v___x_1095_);
lean_ctor_set(v_reuseFailAlloc_1269_, 4, v___x_1095_);
v___x_1268_ = v_reuseFailAlloc_1269_;
goto v_reusejp_1267_;
}
v_reusejp_1267_:
{
return v___x_1268_;
}
}
}
}
case 1:
{
lean_object* v___x_1271_; 
lean_dec(v_v_1088_);
lean_dec(v_k_1087_);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 2, v_v_1084_);
lean_ctor_set(v___x_1092_, 1, v_k_1083_);
v___x_1271_ = v___x_1092_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1272_; 
v_reuseFailAlloc_1272_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1272_, 0, v_size_1086_);
lean_ctor_set(v_reuseFailAlloc_1272_, 1, v_k_1083_);
lean_ctor_set(v_reuseFailAlloc_1272_, 2, v_v_1084_);
lean_ctor_set(v_reuseFailAlloc_1272_, 3, v_l_1089_);
lean_ctor_set(v_reuseFailAlloc_1272_, 4, v_r_1090_);
v___x_1271_ = v_reuseFailAlloc_1272_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
return v___x_1271_;
}
}
default: 
{
lean_object* v___x_1273_; 
lean_dec(v_size_1086_);
v___x_1273_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(v_k_1083_, v_v_1084_, v_r_1090_);
if (lean_obj_tag(v_l_1089_) == 0)
{
if (lean_obj_tag(v___x_1273_) == 0)
{
lean_object* v_size_1274_; lean_object* v_size_1275_; lean_object* v_k_1276_; lean_object* v_v_1277_; lean_object* v_l_1278_; lean_object* v_r_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; uint8_t v___x_1282_; 
v_size_1274_ = lean_ctor_get(v_l_1089_, 0);
v_size_1275_ = lean_ctor_get(v___x_1273_, 0);
v_k_1276_ = lean_ctor_get(v___x_1273_, 1);
v_v_1277_ = lean_ctor_get(v___x_1273_, 2);
v_l_1278_ = lean_ctor_get(v___x_1273_, 3);
lean_inc(v_l_1278_);
v_r_1279_ = lean_ctor_get(v___x_1273_, 4);
v___x_1280_ = lean_unsigned_to_nat(3u);
v___x_1281_ = lean_nat_mul(v___x_1280_, v_size_1274_);
v___x_1282_ = lean_nat_dec_lt(v___x_1281_, v_size_1275_);
lean_dec(v___x_1281_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1287_; 
lean_dec(v_l_1278_);
v___x_1283_ = lean_unsigned_to_nat(1u);
v___x_1284_ = lean_nat_add(v___x_1283_, v_size_1274_);
v___x_1285_ = lean_nat_add(v___x_1284_, v_size_1275_);
lean_dec(v___x_1284_);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v___x_1273_);
lean_ctor_set(v___x_1092_, 0, v___x_1285_);
v___x_1287_ = v___x_1092_;
goto v_reusejp_1286_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v___x_1285_);
lean_ctor_set(v_reuseFailAlloc_1288_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1288_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1288_, 3, v_l_1089_);
lean_ctor_set(v_reuseFailAlloc_1288_, 4, v___x_1273_);
v___x_1287_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1286_;
}
v_reusejp_1286_:
{
return v___x_1287_;
}
}
else
{
lean_object* v___x_1290_; uint8_t v_isShared_1291_; uint8_t v_isSharedCheck_1358_; 
lean_inc(v_r_1279_);
lean_inc(v_v_1277_);
lean_inc(v_k_1276_);
lean_inc(v_size_1275_);
v_isSharedCheck_1358_ = !lean_is_exclusive(v___x_1273_);
if (v_isSharedCheck_1358_ == 0)
{
lean_object* v_unused_1359_; lean_object* v_unused_1360_; lean_object* v_unused_1361_; lean_object* v_unused_1362_; lean_object* v_unused_1363_; 
v_unused_1359_ = lean_ctor_get(v___x_1273_, 4);
lean_dec(v_unused_1359_);
v_unused_1360_ = lean_ctor_get(v___x_1273_, 3);
lean_dec(v_unused_1360_);
v_unused_1361_ = lean_ctor_get(v___x_1273_, 2);
lean_dec(v_unused_1361_);
v_unused_1362_ = lean_ctor_get(v___x_1273_, 1);
lean_dec(v_unused_1362_);
v_unused_1363_ = lean_ctor_get(v___x_1273_, 0);
lean_dec(v_unused_1363_);
v___x_1290_ = v___x_1273_;
v_isShared_1291_ = v_isSharedCheck_1358_;
goto v_resetjp_1289_;
}
else
{
lean_dec(v___x_1273_);
v___x_1290_ = lean_box(0);
v_isShared_1291_ = v_isSharedCheck_1358_;
goto v_resetjp_1289_;
}
v_resetjp_1289_:
{
if (lean_obj_tag(v_l_1278_) == 0)
{
if (lean_obj_tag(v_r_1279_) == 0)
{
lean_object* v_size_1292_; lean_object* v_k_1293_; lean_object* v_v_1294_; lean_object* v_l_1295_; lean_object* v_r_1296_; lean_object* v_size_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; uint8_t v___x_1300_; 
v_size_1292_ = lean_ctor_get(v_l_1278_, 0);
v_k_1293_ = lean_ctor_get(v_l_1278_, 1);
v_v_1294_ = lean_ctor_get(v_l_1278_, 2);
v_l_1295_ = lean_ctor_get(v_l_1278_, 3);
v_r_1296_ = lean_ctor_get(v_l_1278_, 4);
v_size_1297_ = lean_ctor_get(v_r_1279_, 0);
v___x_1298_ = lean_unsigned_to_nat(2u);
v___x_1299_ = lean_nat_mul(v___x_1298_, v_size_1297_);
v___x_1300_ = lean_nat_dec_lt(v_size_1292_, v___x_1299_);
lean_dec(v___x_1299_);
if (v___x_1300_ == 0)
{
lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1329_; 
lean_inc(v_r_1296_);
lean_inc(v_l_1295_);
lean_inc(v_v_1294_);
lean_inc(v_k_1293_);
v_isSharedCheck_1329_ = !lean_is_exclusive(v_l_1278_);
if (v_isSharedCheck_1329_ == 0)
{
lean_object* v_unused_1330_; lean_object* v_unused_1331_; lean_object* v_unused_1332_; lean_object* v_unused_1333_; lean_object* v_unused_1334_; 
v_unused_1330_ = lean_ctor_get(v_l_1278_, 4);
lean_dec(v_unused_1330_);
v_unused_1331_ = lean_ctor_get(v_l_1278_, 3);
lean_dec(v_unused_1331_);
v_unused_1332_ = lean_ctor_get(v_l_1278_, 2);
lean_dec(v_unused_1332_);
v_unused_1333_ = lean_ctor_get(v_l_1278_, 1);
lean_dec(v_unused_1333_);
v_unused_1334_ = lean_ctor_get(v_l_1278_, 0);
lean_dec(v_unused_1334_);
v___x_1302_ = v_l_1278_;
v_isShared_1303_ = v_isSharedCheck_1329_;
goto v_resetjp_1301_;
}
else
{
lean_dec(v_l_1278_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1329_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___y_1308_; lean_object* v___y_1309_; lean_object* v___y_1310_; lean_object* v___y_1319_; 
v___x_1304_ = lean_unsigned_to_nat(1u);
v___x_1305_ = lean_nat_add(v___x_1304_, v_size_1274_);
v___x_1306_ = lean_nat_add(v___x_1305_, v_size_1275_);
lean_dec(v_size_1275_);
if (lean_obj_tag(v_l_1295_) == 0)
{
lean_object* v_size_1327_; 
v_size_1327_ = lean_ctor_get(v_l_1295_, 0);
lean_inc(v_size_1327_);
v___y_1319_ = v_size_1327_;
goto v___jp_1318_;
}
else
{
lean_object* v___x_1328_; 
v___x_1328_ = lean_unsigned_to_nat(0u);
v___y_1319_ = v___x_1328_;
goto v___jp_1318_;
}
v___jp_1307_:
{
lean_object* v___x_1311_; lean_object* v___x_1313_; 
v___x_1311_ = lean_nat_add(v___y_1308_, v___y_1310_);
lean_dec(v___y_1310_);
lean_dec(v___y_1308_);
if (v_isShared_1303_ == 0)
{
lean_ctor_set(v___x_1302_, 4, v_r_1279_);
lean_ctor_set(v___x_1302_, 3, v_r_1296_);
lean_ctor_set(v___x_1302_, 2, v_v_1277_);
lean_ctor_set(v___x_1302_, 1, v_k_1276_);
lean_ctor_set(v___x_1302_, 0, v___x_1311_);
v___x_1313_ = v___x_1302_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1317_; 
v_reuseFailAlloc_1317_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1317_, 0, v___x_1311_);
lean_ctor_set(v_reuseFailAlloc_1317_, 1, v_k_1276_);
lean_ctor_set(v_reuseFailAlloc_1317_, 2, v_v_1277_);
lean_ctor_set(v_reuseFailAlloc_1317_, 3, v_r_1296_);
lean_ctor_set(v_reuseFailAlloc_1317_, 4, v_r_1279_);
v___x_1313_ = v_reuseFailAlloc_1317_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
lean_object* v___x_1315_; 
if (v_isShared_1291_ == 0)
{
lean_ctor_set(v___x_1290_, 4, v___x_1313_);
lean_ctor_set(v___x_1290_, 3, v___y_1309_);
lean_ctor_set(v___x_1290_, 2, v_v_1294_);
lean_ctor_set(v___x_1290_, 1, v_k_1293_);
lean_ctor_set(v___x_1290_, 0, v___x_1306_);
v___x_1315_ = v___x_1290_;
goto v_reusejp_1314_;
}
else
{
lean_object* v_reuseFailAlloc_1316_; 
v_reuseFailAlloc_1316_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1316_, 0, v___x_1306_);
lean_ctor_set(v_reuseFailAlloc_1316_, 1, v_k_1293_);
lean_ctor_set(v_reuseFailAlloc_1316_, 2, v_v_1294_);
lean_ctor_set(v_reuseFailAlloc_1316_, 3, v___y_1309_);
lean_ctor_set(v_reuseFailAlloc_1316_, 4, v___x_1313_);
v___x_1315_ = v_reuseFailAlloc_1316_;
goto v_reusejp_1314_;
}
v_reusejp_1314_:
{
return v___x_1315_;
}
}
}
v___jp_1318_:
{
lean_object* v___x_1320_; lean_object* v___x_1322_; 
v___x_1320_ = lean_nat_add(v___x_1305_, v___y_1319_);
lean_dec(v___y_1319_);
lean_dec(v___x_1305_);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v_l_1295_);
lean_ctor_set(v___x_1092_, 0, v___x_1320_);
v___x_1322_ = v___x_1092_;
goto v_reusejp_1321_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v___x_1320_);
lean_ctor_set(v_reuseFailAlloc_1326_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1326_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1326_, 3, v_l_1089_);
lean_ctor_set(v_reuseFailAlloc_1326_, 4, v_l_1295_);
v___x_1322_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1321_;
}
v_reusejp_1321_:
{
lean_object* v___x_1323_; 
v___x_1323_ = lean_nat_add(v___x_1304_, v_size_1297_);
if (lean_obj_tag(v_r_1296_) == 0)
{
lean_object* v_size_1324_; 
v_size_1324_ = lean_ctor_get(v_r_1296_, 0);
lean_inc(v_size_1324_);
v___y_1308_ = v___x_1323_;
v___y_1309_ = v___x_1322_;
v___y_1310_ = v_size_1324_;
goto v___jp_1307_;
}
else
{
lean_object* v___x_1325_; 
v___x_1325_ = lean_unsigned_to_nat(0u);
v___y_1308_ = v___x_1323_;
v___y_1309_ = v___x_1322_;
v___y_1310_ = v___x_1325_;
goto v___jp_1307_;
}
}
}
}
}
else
{
lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1340_; 
lean_del_object(v___x_1092_);
v___x_1335_ = lean_unsigned_to_nat(1u);
v___x_1336_ = lean_nat_add(v___x_1335_, v_size_1274_);
v___x_1337_ = lean_nat_add(v___x_1336_, v_size_1275_);
lean_dec(v_size_1275_);
v___x_1338_ = lean_nat_add(v___x_1336_, v_size_1292_);
lean_dec(v___x_1336_);
lean_inc_ref(v_l_1089_);
if (v_isShared_1291_ == 0)
{
lean_ctor_set(v___x_1290_, 4, v_l_1278_);
lean_ctor_set(v___x_1290_, 3, v_l_1089_);
lean_ctor_set(v___x_1290_, 2, v_v_1088_);
lean_ctor_set(v___x_1290_, 1, v_k_1087_);
lean_ctor_set(v___x_1290_, 0, v___x_1338_);
v___x_1340_ = v___x_1290_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v___x_1338_);
lean_ctor_set(v_reuseFailAlloc_1353_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1353_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1353_, 3, v_l_1089_);
lean_ctor_set(v_reuseFailAlloc_1353_, 4, v_l_1278_);
v___x_1340_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
lean_object* v___x_1342_; uint8_t v_isShared_1343_; uint8_t v_isSharedCheck_1347_; 
v_isSharedCheck_1347_ = !lean_is_exclusive(v_l_1089_);
if (v_isSharedCheck_1347_ == 0)
{
lean_object* v_unused_1348_; lean_object* v_unused_1349_; lean_object* v_unused_1350_; lean_object* v_unused_1351_; lean_object* v_unused_1352_; 
v_unused_1348_ = lean_ctor_get(v_l_1089_, 4);
lean_dec(v_unused_1348_);
v_unused_1349_ = lean_ctor_get(v_l_1089_, 3);
lean_dec(v_unused_1349_);
v_unused_1350_ = lean_ctor_get(v_l_1089_, 2);
lean_dec(v_unused_1350_);
v_unused_1351_ = lean_ctor_get(v_l_1089_, 1);
lean_dec(v_unused_1351_);
v_unused_1352_ = lean_ctor_get(v_l_1089_, 0);
lean_dec(v_unused_1352_);
v___x_1342_ = v_l_1089_;
v_isShared_1343_ = v_isSharedCheck_1347_;
goto v_resetjp_1341_;
}
else
{
lean_dec(v_l_1089_);
v___x_1342_ = lean_box(0);
v_isShared_1343_ = v_isSharedCheck_1347_;
goto v_resetjp_1341_;
}
v_resetjp_1341_:
{
lean_object* v___x_1345_; 
if (v_isShared_1343_ == 0)
{
lean_ctor_set(v___x_1342_, 4, v_r_1279_);
lean_ctor_set(v___x_1342_, 3, v___x_1340_);
lean_ctor_set(v___x_1342_, 2, v_v_1277_);
lean_ctor_set(v___x_1342_, 1, v_k_1276_);
lean_ctor_set(v___x_1342_, 0, v___x_1337_);
v___x_1345_ = v___x_1342_;
goto v_reusejp_1344_;
}
else
{
lean_object* v_reuseFailAlloc_1346_; 
v_reuseFailAlloc_1346_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v___x_1337_);
lean_ctor_set(v_reuseFailAlloc_1346_, 1, v_k_1276_);
lean_ctor_set(v_reuseFailAlloc_1346_, 2, v_v_1277_);
lean_ctor_set(v_reuseFailAlloc_1346_, 3, v___x_1340_);
lean_ctor_set(v_reuseFailAlloc_1346_, 4, v_r_1279_);
v___x_1345_ = v_reuseFailAlloc_1346_;
goto v_reusejp_1344_;
}
v_reusejp_1344_:
{
return v___x_1345_;
}
}
}
}
}
else
{
lean_object* v___x_1354_; lean_object* v___x_1355_; 
lean_dec_ref_known(v_l_1278_, 5);
lean_del_object(v___x_1290_);
lean_dec(v_v_1277_);
lean_dec(v_k_1276_);
lean_dec(v_size_1275_);
lean_dec_ref_known(v_l_1089_, 5);
lean_del_object(v___x_1092_);
lean_dec(v_v_1088_);
lean_dec(v_k_1087_);
v___x_1354_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__7);
v___x_1355_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v___x_1354_);
return v___x_1355_;
}
}
else
{
lean_object* v___x_1356_; lean_object* v___x_1357_; 
lean_del_object(v___x_1290_);
lean_dec(v_r_1279_);
lean_dec(v_v_1277_);
lean_dec(v_k_1276_);
lean_dec(v_size_1275_);
lean_dec_ref_known(v_l_1089_, 5);
lean_del_object(v___x_1092_);
lean_dec(v_v_1088_);
lean_dec(v_k_1087_);
v___x_1356_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__8);
v___x_1357_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v___x_1356_);
return v___x_1357_;
}
}
}
}
else
{
lean_object* v_size_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1368_; 
v_size_1364_ = lean_ctor_get(v_l_1089_, 0);
v___x_1365_ = lean_unsigned_to_nat(1u);
v___x_1366_ = lean_nat_add(v___x_1365_, v_size_1364_);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v___x_1273_);
lean_ctor_set(v___x_1092_, 0, v___x_1366_);
v___x_1368_ = v___x_1092_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1369_; 
v_reuseFailAlloc_1369_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1369_, 0, v___x_1366_);
lean_ctor_set(v_reuseFailAlloc_1369_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1369_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1369_, 3, v_l_1089_);
lean_ctor_set(v_reuseFailAlloc_1369_, 4, v___x_1273_);
v___x_1368_ = v_reuseFailAlloc_1369_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
return v___x_1368_;
}
}
}
else
{
if (lean_obj_tag(v___x_1273_) == 0)
{
lean_object* v_l_1370_; 
v_l_1370_ = lean_ctor_get(v___x_1273_, 3);
lean_inc(v_l_1370_);
if (lean_obj_tag(v_l_1370_) == 0)
{
lean_object* v_r_1371_; 
v_r_1371_ = lean_ctor_get(v___x_1273_, 4);
lean_inc(v_r_1371_);
if (lean_obj_tag(v_r_1371_) == 0)
{
lean_object* v_size_1372_; lean_object* v_k_1373_; lean_object* v_v_1374_; lean_object* v___x_1376_; uint8_t v_isShared_1377_; uint8_t v_isSharedCheck_1388_; 
v_size_1372_ = lean_ctor_get(v___x_1273_, 0);
v_k_1373_ = lean_ctor_get(v___x_1273_, 1);
v_v_1374_ = lean_ctor_get(v___x_1273_, 2);
v_isSharedCheck_1388_ = !lean_is_exclusive(v___x_1273_);
if (v_isSharedCheck_1388_ == 0)
{
lean_object* v_unused_1389_; lean_object* v_unused_1390_; 
v_unused_1389_ = lean_ctor_get(v___x_1273_, 4);
lean_dec(v_unused_1389_);
v_unused_1390_ = lean_ctor_get(v___x_1273_, 3);
lean_dec(v_unused_1390_);
v___x_1376_ = v___x_1273_;
v_isShared_1377_ = v_isSharedCheck_1388_;
goto v_resetjp_1375_;
}
else
{
lean_inc(v_v_1374_);
lean_inc(v_k_1373_);
lean_inc(v_size_1372_);
lean_dec(v___x_1273_);
v___x_1376_ = lean_box(0);
v_isShared_1377_ = v_isSharedCheck_1388_;
goto v_resetjp_1375_;
}
v_resetjp_1375_:
{
lean_object* v_size_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1383_; 
v_size_1378_ = lean_ctor_get(v_l_1370_, 0);
v___x_1379_ = lean_unsigned_to_nat(1u);
v___x_1380_ = lean_nat_add(v___x_1379_, v_size_1372_);
lean_dec(v_size_1372_);
v___x_1381_ = lean_nat_add(v___x_1379_, v_size_1378_);
if (v_isShared_1377_ == 0)
{
lean_ctor_set(v___x_1376_, 4, v_l_1370_);
lean_ctor_set(v___x_1376_, 3, v_l_1089_);
lean_ctor_set(v___x_1376_, 2, v_v_1088_);
lean_ctor_set(v___x_1376_, 1, v_k_1087_);
lean_ctor_set(v___x_1376_, 0, v___x_1381_);
v___x_1383_ = v___x_1376_;
goto v_reusejp_1382_;
}
else
{
lean_object* v_reuseFailAlloc_1387_; 
v_reuseFailAlloc_1387_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1387_, 0, v___x_1381_);
lean_ctor_set(v_reuseFailAlloc_1387_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1387_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1387_, 3, v_l_1089_);
lean_ctor_set(v_reuseFailAlloc_1387_, 4, v_l_1370_);
v___x_1383_ = v_reuseFailAlloc_1387_;
goto v_reusejp_1382_;
}
v_reusejp_1382_:
{
lean_object* v___x_1385_; 
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v_r_1371_);
lean_ctor_set(v___x_1092_, 3, v___x_1383_);
lean_ctor_set(v___x_1092_, 2, v_v_1374_);
lean_ctor_set(v___x_1092_, 1, v_k_1373_);
lean_ctor_set(v___x_1092_, 0, v___x_1380_);
v___x_1385_ = v___x_1092_;
goto v_reusejp_1384_;
}
else
{
lean_object* v_reuseFailAlloc_1386_; 
v_reuseFailAlloc_1386_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1386_, 0, v___x_1380_);
lean_ctor_set(v_reuseFailAlloc_1386_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1386_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1386_, 3, v___x_1383_);
lean_ctor_set(v_reuseFailAlloc_1386_, 4, v_r_1371_);
v___x_1385_ = v_reuseFailAlloc_1386_;
goto v_reusejp_1384_;
}
v_reusejp_1384_:
{
return v___x_1385_;
}
}
}
}
else
{
lean_object* v_k_1391_; lean_object* v_v_1392_; lean_object* v___x_1394_; uint8_t v_isShared_1395_; uint8_t v_isSharedCheck_1416_; 
v_k_1391_ = lean_ctor_get(v___x_1273_, 1);
v_v_1392_ = lean_ctor_get(v___x_1273_, 2);
v_isSharedCheck_1416_ = !lean_is_exclusive(v___x_1273_);
if (v_isSharedCheck_1416_ == 0)
{
lean_object* v_unused_1417_; lean_object* v_unused_1418_; lean_object* v_unused_1419_; 
v_unused_1417_ = lean_ctor_get(v___x_1273_, 4);
lean_dec(v_unused_1417_);
v_unused_1418_ = lean_ctor_get(v___x_1273_, 3);
lean_dec(v_unused_1418_);
v_unused_1419_ = lean_ctor_get(v___x_1273_, 0);
lean_dec(v_unused_1419_);
v___x_1394_ = v___x_1273_;
v_isShared_1395_ = v_isSharedCheck_1416_;
goto v_resetjp_1393_;
}
else
{
lean_inc(v_v_1392_);
lean_inc(v_k_1391_);
lean_dec(v___x_1273_);
v___x_1394_ = lean_box(0);
v_isShared_1395_ = v_isSharedCheck_1416_;
goto v_resetjp_1393_;
}
v_resetjp_1393_:
{
lean_object* v_k_1396_; lean_object* v_v_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1412_; 
v_k_1396_ = lean_ctor_get(v_l_1370_, 1);
v_v_1397_ = lean_ctor_get(v_l_1370_, 2);
v_isSharedCheck_1412_ = !lean_is_exclusive(v_l_1370_);
if (v_isSharedCheck_1412_ == 0)
{
lean_object* v_unused_1413_; lean_object* v_unused_1414_; lean_object* v_unused_1415_; 
v_unused_1413_ = lean_ctor_get(v_l_1370_, 4);
lean_dec(v_unused_1413_);
v_unused_1414_ = lean_ctor_get(v_l_1370_, 3);
lean_dec(v_unused_1414_);
v_unused_1415_ = lean_ctor_get(v_l_1370_, 0);
lean_dec(v_unused_1415_);
v___x_1399_ = v_l_1370_;
v_isShared_1400_ = v_isSharedCheck_1412_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_v_1397_);
lean_inc(v_k_1396_);
lean_dec(v_l_1370_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1412_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1404_; 
v___x_1401_ = lean_unsigned_to_nat(3u);
v___x_1402_ = lean_unsigned_to_nat(1u);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 4, v_r_1371_);
lean_ctor_set(v___x_1399_, 3, v_r_1371_);
lean_ctor_set(v___x_1399_, 2, v_v_1088_);
lean_ctor_set(v___x_1399_, 1, v_k_1087_);
lean_ctor_set(v___x_1399_, 0, v___x_1402_);
v___x_1404_ = v___x_1399_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v___x_1402_);
lean_ctor_set(v_reuseFailAlloc_1411_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1411_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1411_, 3, v_r_1371_);
lean_ctor_set(v_reuseFailAlloc_1411_, 4, v_r_1371_);
v___x_1404_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
lean_object* v___x_1406_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 3, v_r_1371_);
lean_ctor_set(v___x_1394_, 0, v___x_1402_);
v___x_1406_ = v___x_1394_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1410_; 
v_reuseFailAlloc_1410_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1410_, 0, v___x_1402_);
lean_ctor_set(v_reuseFailAlloc_1410_, 1, v_k_1391_);
lean_ctor_set(v_reuseFailAlloc_1410_, 2, v_v_1392_);
lean_ctor_set(v_reuseFailAlloc_1410_, 3, v_r_1371_);
lean_ctor_set(v_reuseFailAlloc_1410_, 4, v_r_1371_);
v___x_1406_ = v_reuseFailAlloc_1410_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
lean_object* v___x_1408_; 
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v___x_1406_);
lean_ctor_set(v___x_1092_, 3, v___x_1404_);
lean_ctor_set(v___x_1092_, 2, v_v_1397_);
lean_ctor_set(v___x_1092_, 1, v_k_1396_);
lean_ctor_set(v___x_1092_, 0, v___x_1401_);
v___x_1408_ = v___x_1092_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1409_; 
v_reuseFailAlloc_1409_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1409_, 0, v___x_1401_);
lean_ctor_set(v_reuseFailAlloc_1409_, 1, v_k_1396_);
lean_ctor_set(v_reuseFailAlloc_1409_, 2, v_v_1397_);
lean_ctor_set(v_reuseFailAlloc_1409_, 3, v___x_1404_);
lean_ctor_set(v_reuseFailAlloc_1409_, 4, v___x_1406_);
v___x_1408_ = v_reuseFailAlloc_1409_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
return v___x_1408_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1420_; 
v_r_1420_ = lean_ctor_get(v___x_1273_, 4);
lean_inc(v_r_1420_);
if (lean_obj_tag(v_r_1420_) == 0)
{
lean_object* v_k_1421_; lean_object* v_v_1422_; lean_object* v___x_1424_; uint8_t v_isShared_1425_; uint8_t v_isSharedCheck_1434_; 
v_k_1421_ = lean_ctor_get(v___x_1273_, 1);
v_v_1422_ = lean_ctor_get(v___x_1273_, 2);
v_isSharedCheck_1434_ = !lean_is_exclusive(v___x_1273_);
if (v_isSharedCheck_1434_ == 0)
{
lean_object* v_unused_1435_; lean_object* v_unused_1436_; lean_object* v_unused_1437_; 
v_unused_1435_ = lean_ctor_get(v___x_1273_, 4);
lean_dec(v_unused_1435_);
v_unused_1436_ = lean_ctor_get(v___x_1273_, 3);
lean_dec(v_unused_1436_);
v_unused_1437_ = lean_ctor_get(v___x_1273_, 0);
lean_dec(v_unused_1437_);
v___x_1424_ = v___x_1273_;
v_isShared_1425_ = v_isSharedCheck_1434_;
goto v_resetjp_1423_;
}
else
{
lean_inc(v_v_1422_);
lean_inc(v_k_1421_);
lean_dec(v___x_1273_);
v___x_1424_ = lean_box(0);
v_isShared_1425_ = v_isSharedCheck_1434_;
goto v_resetjp_1423_;
}
v_resetjp_1423_:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1429_; 
v___x_1426_ = lean_unsigned_to_nat(3u);
v___x_1427_ = lean_unsigned_to_nat(1u);
if (v_isShared_1425_ == 0)
{
lean_ctor_set(v___x_1424_, 4, v_l_1370_);
lean_ctor_set(v___x_1424_, 2, v_v_1088_);
lean_ctor_set(v___x_1424_, 1, v_k_1087_);
lean_ctor_set(v___x_1424_, 0, v___x_1427_);
v___x_1429_ = v___x_1424_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v___x_1427_);
lean_ctor_set(v_reuseFailAlloc_1433_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1433_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1433_, 3, v_l_1370_);
lean_ctor_set(v_reuseFailAlloc_1433_, 4, v_l_1370_);
v___x_1429_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
lean_object* v___x_1431_; 
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v_r_1420_);
lean_ctor_set(v___x_1092_, 3, v___x_1429_);
lean_ctor_set(v___x_1092_, 2, v_v_1422_);
lean_ctor_set(v___x_1092_, 1, v_k_1421_);
lean_ctor_set(v___x_1092_, 0, v___x_1426_);
v___x_1431_ = v___x_1092_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v___x_1426_);
lean_ctor_set(v_reuseFailAlloc_1432_, 1, v_k_1421_);
lean_ctor_set(v_reuseFailAlloc_1432_, 2, v_v_1422_);
lean_ctor_set(v_reuseFailAlloc_1432_, 3, v___x_1429_);
lean_ctor_set(v_reuseFailAlloc_1432_, 4, v_r_1420_);
v___x_1431_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
return v___x_1431_;
}
}
}
}
else
{
lean_object* v___x_1438_; lean_object* v___x_1440_; 
v___x_1438_ = lean_unsigned_to_nat(2u);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v___x_1273_);
lean_ctor_set(v___x_1092_, 3, v_r_1420_);
lean_ctor_set(v___x_1092_, 0, v___x_1438_);
v___x_1440_ = v___x_1092_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v___x_1438_);
lean_ctor_set(v_reuseFailAlloc_1441_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1441_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1441_, 3, v_r_1420_);
lean_ctor_set(v_reuseFailAlloc_1441_, 4, v___x_1273_);
v___x_1440_ = v_reuseFailAlloc_1441_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
return v___x_1440_;
}
}
}
}
else
{
lean_object* v___x_1442_; lean_object* v___x_1444_; 
v___x_1442_ = lean_unsigned_to_nat(1u);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v___x_1273_);
lean_ctor_set(v___x_1092_, 3, v___x_1273_);
lean_ctor_set(v___x_1092_, 0, v___x_1442_);
v___x_1444_ = v___x_1092_;
goto v_reusejp_1443_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v___x_1442_);
lean_ctor_set(v_reuseFailAlloc_1445_, 1, v_k_1087_);
lean_ctor_set(v_reuseFailAlloc_1445_, 2, v_v_1088_);
lean_ctor_set(v_reuseFailAlloc_1445_, 3, v___x_1273_);
lean_ctor_set(v_reuseFailAlloc_1445_, 4, v___x_1273_);
v___x_1444_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1443_;
}
v_reusejp_1443_:
{
return v___x_1444_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1447_; lean_object* v___x_1448_; 
v___x_1447_ = lean_unsigned_to_nat(1u);
v___x_1448_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1448_, 0, v___x_1447_);
lean_ctor_set(v___x_1448_, 1, v_k_1083_);
lean_ctor_set(v___x_1448_, 2, v_v_1084_);
lean_ctor_set(v___x_1448_, 3, v_t_1085_);
lean_ctor_set(v___x_1448_, 4, v_t_1085_);
return v___x_1448_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1_spec__3(lean_object* v_init_1449_, lean_object* v_x_1450_){
_start:
{
if (lean_obj_tag(v_x_1450_) == 0)
{
lean_object* v_k_1451_; lean_object* v_v_1452_; lean_object* v_l_1453_; lean_object* v_r_1454_; lean_object* v___x_1455_; uint8_t v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; 
v_k_1451_ = lean_ctor_get(v_x_1450_, 1);
lean_inc(v_k_1451_);
v_v_1452_ = lean_ctor_get(v_x_1450_, 2);
lean_inc(v_v_1452_);
v_l_1453_ = lean_ctor_get(v_x_1450_, 3);
lean_inc(v_l_1453_);
v_r_1454_ = lean_ctor_get(v_x_1450_, 4);
lean_inc(v_r_1454_);
lean_dec_ref_known(v_x_1450_, 5);
v___x_1455_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1_spec__3(v_init_1449_, v_l_1453_);
v___x_1456_ = 1;
v___x_1457_ = l_Lean_Name_toString(v_k_1451_, v___x_1456_);
v___x_1458_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1458_, 0, v_v_1452_);
v___x_1459_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(v___x_1457_, v___x_1458_, v___x_1455_);
v_init_1449_ = v___x_1459_;
v_x_1450_ = v_r_1454_;
goto _start;
}
else
{
return v_init_1449_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0(lean_object* v_m_1461_){
_start:
{
lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; 
v___x_1462_ = lean_box(1);
v___x_1463_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1_spec__3(v___x_1462_, v_m_1461_);
v___x_1464_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1464_, 0, v___x_1463_);
return v___x_1464_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_baseVars(lean_object* v_env_1470_){
_start:
{
lean_object* v_lake_1471_; lean_object* v_lean_1472_; lean_object* v_elan_x3f_1473_; lean_object* v_pkgUrlMap_1474_; uint8_t v_noCache_1475_; lean_object* v_lakeConfig_x3f_1476_; lean_object* v_cacheKey_x3f_1477_; lean_object* v_cacheSessionToken_x3f_1478_; lean_object* v_cacheArtifactEndpoint_x3f_1479_; lean_object* v_cacheRevisionEndpoint_x3f_1480_; lean_object* v_cacheService_x3f_1481_; lean_object* v_toolchain_1482_; lean_object* v___y_1484_; lean_object* v___y_1485_; lean_object* v___y_1486_; lean_object* v___y_1487_; lean_object* v___y_1488_; lean_object* v___y_1489_; lean_object* v___y_1490_; lean_object* v___y_1491_; lean_object* v___y_1492_; lean_object* v___y_1493_; lean_object* v___y_1494_; lean_object* v___y_1495_; lean_object* v___y_1496_; lean_object* v___y_1497_; lean_object* v___y_1534_; lean_object* v___y_1535_; lean_object* v___y_1536_; lean_object* v___y_1537_; lean_object* v___y_1538_; lean_object* v___y_1539_; lean_object* v___y_1540_; lean_object* v___y_1541_; lean_object* v___y_1542_; lean_object* v___y_1564_; lean_object* v___y_1565_; lean_object* v___y_1566_; lean_object* v___y_1567_; lean_object* v___y_1568_; lean_object* v___y_1569_; lean_object* v___y_1570_; lean_object* v___y_1581_; lean_object* v___y_1582_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___y_1605_; lean_object* v___y_1606_; lean_object* v___y_1607_; lean_object* v___x_1615_; lean_object* v___y_1617_; 
v_lake_1471_ = lean_ctor_get(v_env_1470_, 0);
lean_inc_ref(v_lake_1471_);
v_lean_1472_ = lean_ctor_get(v_env_1470_, 1);
lean_inc_ref(v_lean_1472_);
v_elan_x3f_1473_ = lean_ctor_get(v_env_1470_, 2);
lean_inc(v_elan_x3f_1473_);
v_pkgUrlMap_1474_ = lean_ctor_get(v_env_1470_, 5);
lean_inc(v_pkgUrlMap_1474_);
v_noCache_1475_ = lean_ctor_get_uint8(v_env_1470_, sizeof(void*)*21);
v_lakeConfig_x3f_1476_ = lean_ctor_get(v_env_1470_, 10);
lean_inc(v_lakeConfig_x3f_1476_);
v_cacheKey_x3f_1477_ = lean_ctor_get(v_env_1470_, 11);
lean_inc(v_cacheKey_x3f_1477_);
v_cacheSessionToken_x3f_1478_ = lean_ctor_get(v_env_1470_, 12);
lean_inc(v_cacheSessionToken_x3f_1478_);
v_cacheArtifactEndpoint_x3f_1479_ = lean_ctor_get(v_env_1470_, 13);
lean_inc(v_cacheArtifactEndpoint_x3f_1479_);
v_cacheRevisionEndpoint_x3f_1480_ = lean_ctor_get(v_env_1470_, 14);
lean_inc(v_cacheRevisionEndpoint_x3f_1480_);
v_cacheService_x3f_1481_ = lean_ctor_get(v_env_1470_, 15);
lean_inc(v_cacheService_x3f_1481_);
v_toolchain_1482_ = lean_ctor_get(v_env_1470_, 20);
lean_inc_ref(v_toolchain_1482_);
lean_dec_ref(v_env_1470_);
v___x_1615_ = ((lean_object*)(l_Lake_Env_baseVars___closed__3));
if (lean_obj_tag(v_elan_x3f_1473_) == 0)
{
lean_object* v___x_1630_; 
v___x_1630_ = lean_box(0);
v___y_1617_ = v___x_1630_;
goto v___jp_1616_;
}
else
{
lean_object* v_val_1631_; lean_object* v_elan_1632_; lean_object* v___x_1633_; 
v_val_1631_ = lean_ctor_get(v_elan_x3f_1473_, 0);
v_elan_1632_ = lean_ctor_get(v_val_1631_, 1);
lean_inc_ref(v_elan_1632_);
v___x_1633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1633_, 0, v_elan_1632_);
v___y_1617_ = v___x_1633_;
goto v___jp_1616_;
}
v___jp_1483_:
{
lean_object* v_sysroot_1498_; lean_object* v_lean_1499_; lean_object* v_ar_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; 
v_sysroot_1498_ = lean_ctor_get(v_lean_1472_, 0);
v_lean_1499_ = lean_ctor_get(v_lean_1472_, 7);
v_ar_1500_ = lean_ctor_get(v_lean_1472_, 13);
lean_inc_ref(v___y_1484_);
v___x_1501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1501_, 0, v___y_1484_);
lean_ctor_set(v___x_1501_, 1, v___y_1497_);
v___x_1502_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__7));
lean_inc_ref(v_lean_1499_);
v___x_1503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1503_, 0, v_lean_1499_);
v___x_1504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1502_);
lean_ctor_set(v___x_1504_, 1, v___x_1503_);
v___x_1505_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__10));
lean_inc_ref(v_sysroot_1498_);
v___x_1506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1506_, 0, v_sysroot_1498_);
v___x_1507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1507_, 0, v___x_1505_);
lean_ctor_set(v___x_1507_, 1, v___x_1506_);
v___x_1508_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__12));
lean_inc_ref(v_ar_1500_);
v___x_1509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1509_, 0, v_ar_1500_);
v___x_1510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1510_, 0, v___x_1508_);
lean_ctor_set(v___x_1510_, 1, v___x_1509_);
v___x_1511_ = ((lean_object*)(l_Lake_Env_baseVars___closed__0));
v___x_1512_ = l_Lake_LeanInstall_leanCc_x3f(v_lean_1472_);
lean_dec_ref(v_lean_1472_);
v___x_1513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1513_, 0, v___x_1511_);
lean_ctor_set(v___x_1513_, 1, v___x_1512_);
v___x_1514_ = lean_unsigned_to_nat(17u);
v___x_1515_ = lean_mk_empty_array_with_capacity(v___x_1514_);
v___x_1516_ = lean_array_push(v___x_1515_, v___y_1492_);
v___x_1517_ = lean_array_push(v___x_1516_, v___y_1495_);
v___x_1518_ = lean_array_push(v___x_1517_, v___y_1493_);
v___x_1519_ = lean_array_push(v___x_1518_, v___y_1491_);
v___x_1520_ = lean_array_push(v___x_1519_, v___y_1486_);
v___x_1521_ = lean_array_push(v___x_1520_, v___y_1487_);
v___x_1522_ = lean_array_push(v___x_1521_, v___y_1488_);
v___x_1523_ = lean_array_push(v___x_1522_, v___y_1485_);
v___x_1524_ = lean_array_push(v___x_1523_, v___y_1489_);
v___x_1525_ = lean_array_push(v___x_1524_, v___y_1494_);
v___x_1526_ = lean_array_push(v___x_1525_, v___y_1490_);
v___x_1527_ = lean_array_push(v___x_1526_, v___y_1496_);
v___x_1528_ = lean_array_push(v___x_1527_, v___x_1501_);
v___x_1529_ = lean_array_push(v___x_1528_, v___x_1504_);
v___x_1530_ = lean_array_push(v___x_1529_, v___x_1507_);
v___x_1531_ = lean_array_push(v___x_1530_, v___x_1510_);
v___x_1532_ = lean_array_push(v___x_1531_, v___x_1513_);
return v___x_1532_;
}
v___jp_1533_:
{
lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; 
lean_inc_ref(v___y_1542_);
v___x_1543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1543_, 0, v___y_1542_);
lean_inc_ref(v___y_1540_);
v___x_1544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1544_, 0, v___y_1540_);
lean_ctor_set(v___x_1544_, 1, v___x_1543_);
v___x_1545_ = ((lean_object*)(l_Lake_Env_compute___closed__6));
v___x_1546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1546_, 0, v___x_1545_);
lean_ctor_set(v___x_1546_, 1, v_cacheKey_x3f_1477_);
v___x_1547_ = ((lean_object*)(l_Lake_Env_compute___closed__7));
v___x_1548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1547_);
lean_ctor_set(v___x_1548_, 1, v_cacheSessionToken_x3f_1478_);
v___x_1549_ = ((lean_object*)(l_Lake_Env_compute___closed__8));
v___x_1550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1550_, 0, v___x_1549_);
lean_ctor_set(v___x_1550_, 1, v_cacheArtifactEndpoint_x3f_1479_);
v___x_1551_ = ((lean_object*)(l_Lake_Env_compute___closed__9));
v___x_1552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1552_, 0, v___x_1551_);
lean_ctor_set(v___x_1552_, 1, v_cacheRevisionEndpoint_x3f_1480_);
v___x_1553_ = ((lean_object*)(l_Lake_Env_compute___closed__10));
if (lean_obj_tag(v_cacheService_x3f_1481_) == 0)
{
lean_object* v___x_1554_; 
v___x_1554_ = lean_box(0);
v___y_1484_ = v___x_1553_;
v___y_1485_ = v___x_1544_;
v___y_1486_ = v___y_1537_;
v___y_1487_ = v___y_1539_;
v___y_1488_ = v___y_1541_;
v___y_1489_ = v___x_1546_;
v___y_1490_ = v___x_1550_;
v___y_1491_ = v___y_1534_;
v___y_1492_ = v___y_1535_;
v___y_1493_ = v___y_1536_;
v___y_1494_ = v___x_1548_;
v___y_1495_ = v___y_1538_;
v___y_1496_ = v___x_1552_;
v___y_1497_ = v___x_1554_;
goto v___jp_1483_;
}
else
{
lean_object* v_val_1555_; lean_object* v___x_1557_; uint8_t v_isShared_1558_; uint8_t v_isSharedCheck_1562_; 
v_val_1555_ = lean_ctor_get(v_cacheService_x3f_1481_, 0);
v_isSharedCheck_1562_ = !lean_is_exclusive(v_cacheService_x3f_1481_);
if (v_isSharedCheck_1562_ == 0)
{
v___x_1557_ = v_cacheService_x3f_1481_;
v_isShared_1558_ = v_isSharedCheck_1562_;
goto v_resetjp_1556_;
}
else
{
lean_inc(v_val_1555_);
lean_dec(v_cacheService_x3f_1481_);
v___x_1557_ = lean_box(0);
v_isShared_1558_ = v_isSharedCheck_1562_;
goto v_resetjp_1556_;
}
v_resetjp_1556_:
{
lean_object* v___x_1560_; 
if (v_isShared_1558_ == 0)
{
v___x_1560_ = v___x_1557_;
goto v_reusejp_1559_;
}
else
{
lean_object* v_reuseFailAlloc_1561_; 
v_reuseFailAlloc_1561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1561_, 0, v_val_1555_);
v___x_1560_ = v_reuseFailAlloc_1561_;
goto v_reusejp_1559_;
}
v_reusejp_1559_:
{
v___y_1484_ = v___x_1553_;
v___y_1485_ = v___x_1544_;
v___y_1486_ = v___y_1537_;
v___y_1487_ = v___y_1539_;
v___y_1488_ = v___y_1541_;
v___y_1489_ = v___x_1546_;
v___y_1490_ = v___x_1550_;
v___y_1491_ = v___y_1534_;
v___y_1492_ = v___y_1535_;
v___y_1493_ = v___y_1536_;
v___y_1494_ = v___x_1548_;
v___y_1495_ = v___y_1538_;
v___y_1496_ = v___x_1552_;
v___y_1497_ = v___x_1560_;
goto v___jp_1483_;
}
}
}
}
v___jp_1563_:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; 
lean_inc_ref(v___y_1567_);
v___x_1571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1571_, 0, v___y_1567_);
lean_ctor_set(v___x_1571_, 1, v___y_1570_);
v___x_1572_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__0));
v___x_1573_ = l_Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0(v_pkgUrlMap_1474_);
v___x_1574_ = l_Lean_Json_compress(v___x_1573_);
v___x_1575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1575_, 0, v___x_1574_);
v___x_1576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1576_, 0, v___x_1572_);
lean_ctor_set(v___x_1576_, 1, v___x_1575_);
v___x_1577_ = ((lean_object*)(l_Lake_Env_compute___closed__2));
if (v_noCache_1475_ == 0)
{
lean_object* v___x_1578_; 
v___x_1578_ = ((lean_object*)(l_Lake_Env_baseVars___closed__1));
v___y_1534_ = v___y_1564_;
v___y_1535_ = v___y_1565_;
v___y_1536_ = v___y_1566_;
v___y_1537_ = v___y_1568_;
v___y_1538_ = v___y_1569_;
v___y_1539_ = v___x_1571_;
v___y_1540_ = v___x_1577_;
v___y_1541_ = v___x_1576_;
v___y_1542_ = v___x_1578_;
goto v___jp_1533_;
}
else
{
lean_object* v___x_1579_; 
v___x_1579_ = ((lean_object*)(l_Lake_Env_baseVars___closed__2));
v___y_1534_ = v___y_1564_;
v___y_1535_ = v___y_1565_;
v___y_1536_ = v___y_1566_;
v___y_1537_ = v___y_1568_;
v___y_1538_ = v___y_1569_;
v___y_1539_ = v___x_1571_;
v___y_1540_ = v___x_1577_;
v___y_1541_ = v___x_1576_;
v___y_1542_ = v___x_1579_;
goto v___jp_1533_;
}
}
v___jp_1580_:
{
lean_object* v_home_1585_; lean_object* v_lake_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; 
v_home_1585_ = lean_ctor_get(v_lake_1471_, 0);
lean_inc_ref(v_home_1585_);
v_lake_1586_ = lean_ctor_get(v_lake_1471_, 5);
lean_inc_ref(v_lake_1586_);
lean_dec_ref(v_lake_1471_);
lean_inc_ref(v___y_1581_);
v___x_1587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1587_, 0, v___y_1581_);
lean_ctor_set(v___x_1587_, 1, v___y_1584_);
v___x_1588_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__1));
v___x_1589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1589_, 0, v_lake_1586_);
v___x_1590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1590_, 0, v___x_1588_);
lean_ctor_set(v___x_1590_, 1, v___x_1589_);
v___x_1591_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__5));
v___x_1592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1592_, 0, v_home_1585_);
v___x_1593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1593_, 0, v___x_1591_);
lean_ctor_set(v___x_1593_, 1, v___x_1592_);
v___x_1594_ = ((lean_object*)(l_Lake_Env_compute___closed__5));
if (lean_obj_tag(v_lakeConfig_x3f_1476_) == 0)
{
lean_object* v___x_1595_; 
v___x_1595_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__16));
v___y_1564_ = v___x_1590_;
v___y_1565_ = v___y_1582_;
v___y_1566_ = v___x_1587_;
v___y_1567_ = v___x_1594_;
v___y_1568_ = v___x_1593_;
v___y_1569_ = v___y_1583_;
v___y_1570_ = v___x_1595_;
goto v___jp_1563_;
}
else
{
lean_object* v_val_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1603_; 
v_val_1596_ = lean_ctor_get(v_lakeConfig_x3f_1476_, 0);
v_isSharedCheck_1603_ = !lean_is_exclusive(v_lakeConfig_x3f_1476_);
if (v_isSharedCheck_1603_ == 0)
{
v___x_1598_ = v_lakeConfig_x3f_1476_;
v_isShared_1599_ = v_isSharedCheck_1603_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_val_1596_);
lean_dec(v_lakeConfig_x3f_1476_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1603_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v___x_1601_; 
if (v_isShared_1599_ == 0)
{
v___x_1601_ = v___x_1598_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1602_; 
v_reuseFailAlloc_1602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1602_, 0, v_val_1596_);
v___x_1601_ = v_reuseFailAlloc_1602_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
v___y_1564_ = v___x_1590_;
v___y_1565_ = v___y_1582_;
v___y_1566_ = v___x_1587_;
v___y_1567_ = v___x_1594_;
v___y_1568_ = v___x_1593_;
v___y_1569_ = v___y_1583_;
v___y_1570_ = v___x_1601_;
goto v___jp_1563_;
}
}
}
}
v___jp_1604_:
{
lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; uint8_t v___x_1612_; 
lean_inc_ref(v___y_1605_);
v___x_1608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1608_, 0, v___y_1605_);
lean_ctor_set(v___x_1608_, 1, v___y_1607_);
v___x_1609_ = ((lean_object*)(l_Lake_Env_computeToolchain___closed__0));
v___x_1610_ = lean_string_utf8_byte_size(v_toolchain_1482_);
v___x_1611_ = lean_unsigned_to_nat(0u);
v___x_1612_ = lean_nat_dec_eq(v___x_1610_, v___x_1611_);
if (v___x_1612_ == 0)
{
lean_object* v___x_1613_; 
v___x_1613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1613_, 0, v_toolchain_1482_);
v___y_1581_ = v___x_1609_;
v___y_1582_ = v___y_1606_;
v___y_1583_ = v___x_1608_;
v___y_1584_ = v___x_1613_;
goto v___jp_1580_;
}
else
{
lean_object* v___x_1614_; 
lean_dec_ref(v_toolchain_1482_);
v___x_1614_ = lean_box(0);
v___y_1581_ = v___x_1609_;
v___y_1582_ = v___y_1606_;
v___y_1583_ = v___x_1608_;
v___y_1584_ = v___x_1614_;
goto v___jp_1580_;
}
}
v___jp_1616_:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; 
v___x_1618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1618_, 0, v___x_1615_);
lean_ctor_set(v___x_1618_, 1, v___y_1617_);
v___x_1619_ = ((lean_object*)(l_Lake_Env_baseVars___closed__4));
if (lean_obj_tag(v_elan_x3f_1473_) == 0)
{
lean_object* v___x_1620_; 
v___x_1620_ = lean_box(0);
v___y_1605_ = v___x_1619_;
v___y_1606_ = v___x_1618_;
v___y_1607_ = v___x_1620_;
goto v___jp_1604_;
}
else
{
lean_object* v_val_1621_; lean_object* v___x_1623_; uint8_t v_isShared_1624_; uint8_t v_isSharedCheck_1629_; 
v_val_1621_ = lean_ctor_get(v_elan_x3f_1473_, 0);
v_isSharedCheck_1629_ = !lean_is_exclusive(v_elan_x3f_1473_);
if (v_isSharedCheck_1629_ == 0)
{
v___x_1623_ = v_elan_x3f_1473_;
v_isShared_1624_ = v_isSharedCheck_1629_;
goto v_resetjp_1622_;
}
else
{
lean_inc(v_val_1621_);
lean_dec(v_elan_x3f_1473_);
v___x_1623_ = lean_box(0);
v_isShared_1624_ = v_isSharedCheck_1629_;
goto v_resetjp_1622_;
}
v_resetjp_1622_:
{
lean_object* v_home_1625_; lean_object* v___x_1627_; 
v_home_1625_ = lean_ctor_get(v_val_1621_, 0);
lean_inc_ref(v_home_1625_);
lean_dec(v_val_1621_);
if (v_isShared_1624_ == 0)
{
lean_ctor_set(v___x_1623_, 0, v_home_1625_);
v___x_1627_ = v___x_1623_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v_home_1625_);
v___x_1627_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
v___y_1605_ = v___x_1619_;
v___y_1606_ = v___x_1618_;
v___y_1607_ = v___x_1627_;
goto v___jp_1604_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1634_, lean_object* v_msg_1635_){
_start:
{
lean_object* v___x_1636_; 
v___x_1636_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v_msg_1635_);
return v___x_1636_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0(lean_object* v_00_u03b2_1637_, lean_object* v_k_1638_, lean_object* v_v_1639_, lean_object* v_t_1640_){
_start:
{
lean_object* v___x_1641_; 
v___x_1641_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(v_k_1638_, v_v_1639_, v_t_1640_);
return v___x_1641_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1(lean_object* v_init_1642_, lean_object* v_t_1643_){
_start:
{
lean_object* v___x_1644_; 
v___x_1644_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1_spec__3(v_init_1642_, v_t_1643_);
return v___x_1644_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__0(lean_object* v_x_1645_){
_start:
{
lean_object* v___x_1646_; 
v___x_1646_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__16));
return v___x_1646_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__0___boxed(lean_object* v_x_1647_){
_start:
{
lean_object* v_res_1648_; 
v_res_1648_ = l_Lake_Env_vars___lam__0(v_x_1647_);
lean_dec(v_x_1647_);
return v_res_1648_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__1(uint8_t v_b_1653_){
_start:
{
if (v_b_1653_ == 0)
{
lean_object* v___x_1654_; 
v___x_1654_ = ((lean_object*)(l_Lake_Env_vars___lam__1___closed__0));
return v___x_1654_;
}
else
{
lean_object* v___x_1655_; 
v___x_1655_ = ((lean_object*)(l_Lake_Env_vars___lam__1___closed__1));
return v___x_1655_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__1___boxed(lean_object* v_b_1656_){
_start:
{
uint8_t v_b_boxed_1657_; lean_object* v_res_1658_; 
v_b_boxed_1657_ = lean_unbox(v_b_1656_);
v_res_1658_ = l_Lake_Env_vars___lam__1(v_b_boxed_1657_);
return v_res_1658_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars(lean_object* v_env_1659_){
_start:
{
lean_object* v_enableArtifactCache_x3f_1660_; lean_object* v_restoreAllArtifacts_x3f_1661_; lean_object* v_lakeCache_x3f_1662_; lean_object* v___x_1663_; lean_object* v___y_1665_; lean_object* v___y_1666_; lean_object* v___y_1667_; lean_object* v___y_1668_; lean_object* v___y_1707_; lean_object* v___y_1708_; lean_object* v___y_1709_; lean_object* v___x_1716_; lean_object* v___y_1718_; 
v_enableArtifactCache_x3f_1660_ = lean_ctor_get(v_env_1659_, 6);
v_restoreAllArtifacts_x3f_1661_ = lean_ctor_get(v_env_1659_, 7);
v_lakeCache_x3f_1662_ = lean_ctor_get(v_env_1659_, 8);
lean_inc(v_lakeCache_x3f_1662_);
lean_inc_ref(v_env_1659_);
v___x_1663_ = l_Lake_Env_baseVars(v_env_1659_);
v___x_1716_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0));
if (lean_obj_tag(v_lakeCache_x3f_1662_) == 0)
{
lean_object* v___x_1725_; 
v___x_1725_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__16));
v___y_1718_ = v___x_1725_;
goto v___jp_1717_;
}
else
{
lean_object* v_val_1726_; lean_object* v___x_1728_; uint8_t v_isShared_1729_; uint8_t v_isSharedCheck_1733_; 
v_val_1726_ = lean_ctor_get(v_lakeCache_x3f_1662_, 0);
v_isSharedCheck_1733_ = !lean_is_exclusive(v_lakeCache_x3f_1662_);
if (v_isSharedCheck_1733_ == 0)
{
v___x_1728_ = v_lakeCache_x3f_1662_;
v_isShared_1729_ = v_isSharedCheck_1733_;
goto v_resetjp_1727_;
}
else
{
lean_inc(v_val_1726_);
lean_dec(v_lakeCache_x3f_1662_);
v___x_1728_ = lean_box(0);
v_isShared_1729_ = v_isSharedCheck_1733_;
goto v_resetjp_1727_;
}
v_resetjp_1727_:
{
lean_object* v___x_1731_; 
if (v_isShared_1729_ == 0)
{
v___x_1731_ = v___x_1728_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1732_; 
v_reuseFailAlloc_1732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1732_, 0, v_val_1726_);
v___x_1731_ = v_reuseFailAlloc_1732_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
v___y_1718_ = v___x_1731_;
goto v___jp_1717_;
}
}
}
v___jp_1664_:
{
lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v_vars_1698_; uint8_t v___x_1699_; 
lean_inc_ref(v___y_1667_);
v___x_1669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1669_, 0, v___y_1667_);
lean_ctor_set(v___x_1669_, 1, v___y_1668_);
v___x_1670_ = ((lean_object*)(l_Lake_Env_compute___closed__12));
v___x_1671_ = l_Lake_Env_leanPath(v_env_1659_);
v___x_1672_ = l_System_SearchPath_toString(v___x_1671_);
v___x_1673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1673_, 0, v___x_1672_);
v___x_1674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1674_, 0, v___x_1670_);
lean_ctor_set(v___x_1674_, 1, v___x_1673_);
v___x_1675_ = ((lean_object*)(l_Lake_Env_compute___closed__13));
v___x_1676_ = l_Lake_Env_leanSrcPath(v_env_1659_);
v___x_1677_ = l_System_SearchPath_toString(v___x_1676_);
v___x_1678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1678_, 0, v___x_1677_);
v___x_1679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1679_, 0, v___x_1675_);
lean_ctor_set(v___x_1679_, 1, v___x_1678_);
v___x_1680_ = ((lean_object*)(l_Lake_Env_compute___closed__11));
v___x_1681_ = l_Lake_Env_leanGithash(v_env_1659_);
v___x_1682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1682_, 0, v___x_1681_);
v___x_1683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1683_, 0, v___x_1680_);
lean_ctor_set(v___x_1683_, 1, v___x_1682_);
v___x_1684_ = ((lean_object*)(l_Lake_Env_compute___closed__14));
v___x_1685_ = l_Lake_Env_path(v_env_1659_);
v___x_1686_ = l_System_SearchPath_toString(v___x_1685_);
v___x_1687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1687_, 0, v___x_1686_);
v___x_1688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1688_, 0, v___x_1684_);
lean_ctor_set(v___x_1688_, 1, v___x_1687_);
v___x_1689_ = lean_unsigned_to_nat(7u);
v___x_1690_ = lean_mk_empty_array_with_capacity(v___x_1689_);
v___x_1691_ = lean_array_push(v___x_1690_, v___y_1666_);
v___x_1692_ = lean_array_push(v___x_1691_, v___y_1665_);
v___x_1693_ = lean_array_push(v___x_1692_, v___x_1669_);
v___x_1694_ = lean_array_push(v___x_1693_, v___x_1674_);
v___x_1695_ = lean_array_push(v___x_1694_, v___x_1679_);
v___x_1696_ = lean_array_push(v___x_1695_, v___x_1683_);
v___x_1697_ = lean_array_push(v___x_1696_, v___x_1688_);
v_vars_1698_ = l_Array_append___redArg(v___x_1663_, v___x_1697_);
lean_dec_ref(v___x_1697_);
v___x_1699_ = l_System_Platform_isWindows;
if (v___x_1699_ == 0)
{
lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; 
v___x_1700_ = l_Lake_sharedLibPathEnvVar;
v___x_1701_ = l_Lake_Env_sharedLibPath(v_env_1659_);
v___x_1702_ = l_System_SearchPath_toString(v___x_1701_);
v___x_1703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1703_, 0, v___x_1702_);
v___x_1704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1704_, 0, v___x_1700_);
lean_ctor_set(v___x_1704_, 1, v___x_1703_);
v___x_1705_ = lean_array_push(v_vars_1698_, v___x_1704_);
return v___x_1705_;
}
else
{
lean_dec_ref(v_env_1659_);
return v_vars_1698_;
}
}
v___jp_1706_:
{
lean_object* v___x_1710_; lean_object* v___x_1711_; 
lean_inc_ref(v___y_1708_);
v___x_1710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1710_, 0, v___y_1708_);
lean_ctor_set(v___x_1710_, 1, v___y_1709_);
v___x_1711_ = ((lean_object*)(l_Lake_Env_compute___closed__4));
if (lean_obj_tag(v_restoreAllArtifacts_x3f_1661_) == 0)
{
lean_object* v___x_1712_; 
v___x_1712_ = l_Lake_Env_vars___lam__0(v_restoreAllArtifacts_x3f_1661_);
v___y_1665_ = v___x_1710_;
v___y_1666_ = v___y_1707_;
v___y_1667_ = v___x_1711_;
v___y_1668_ = v___x_1712_;
goto v___jp_1664_;
}
else
{
lean_object* v_val_1713_; uint8_t v___x_1714_; lean_object* v___x_1715_; 
v_val_1713_ = lean_ctor_get(v_restoreAllArtifacts_x3f_1661_, 0);
v___x_1714_ = lean_unbox(v_val_1713_);
v___x_1715_ = l_Lake_Env_vars___lam__1(v___x_1714_);
v___y_1665_ = v___x_1710_;
v___y_1666_ = v___y_1707_;
v___y_1667_ = v___x_1711_;
v___y_1668_ = v___x_1715_;
goto v___jp_1664_;
}
}
v___jp_1717_:
{
lean_object* v___x_1719_; lean_object* v___x_1720_; 
v___x_1719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1719_, 0, v___x_1716_);
lean_ctor_set(v___x_1719_, 1, v___y_1718_);
v___x_1720_ = ((lean_object*)(l_Lake_Env_compute___closed__3));
if (lean_obj_tag(v_enableArtifactCache_x3f_1660_) == 0)
{
lean_object* v___x_1721_; 
v___x_1721_ = l_Lake_Env_vars___lam__0(v_enableArtifactCache_x3f_1660_);
v___y_1707_ = v___x_1719_;
v___y_1708_ = v___x_1720_;
v___y_1709_ = v___x_1721_;
goto v___jp_1706_;
}
else
{
lean_object* v_val_1722_; uint8_t v___x_1723_; lean_object* v___x_1724_; 
v_val_1722_ = lean_ctor_get(v_enableArtifactCache_x3f_1660_, 0);
v___x_1723_ = lean_unbox(v_val_1722_);
v___x_1724_ = l_Lake_Env_vars___lam__1(v___x_1723_);
v___y_1707_ = v___x_1719_;
v___y_1708_ = v___x_1720_;
v___y_1709_ = v___x_1724_;
goto v___jp_1706_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanSearchPath(lean_object* v_env_1734_){
_start:
{
lean_object* v_lake_1735_; lean_object* v_lean_1736_; lean_object* v_libDir_1737_; lean_object* v_leanLibDir_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; 
v_lake_1735_ = lean_ctor_get(v_env_1734_, 0);
v_lean_1736_ = lean_ctor_get(v_env_1734_, 1);
v_libDir_1737_ = lean_ctor_get(v_lake_1735_, 3);
v_leanLibDir_1738_ = lean_ctor_get(v_lean_1736_, 3);
v___x_1739_ = l_Lake_Env_leanPath(v_env_1734_);
lean_inc_ref(v_leanLibDir_1738_);
v___x_1740_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1740_, 0, v_leanLibDir_1738_);
lean_ctor_set(v___x_1740_, 1, v___x_1739_);
lean_inc_ref(v_libDir_1737_);
v___x_1741_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1741_, 0, v_libDir_1737_);
lean_ctor_set(v___x_1741_, 1, v___x_1740_);
return v___x_1741_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanSearchPath___boxed(lean_object* v_env_1742_){
_start:
{
lean_object* v_res_1743_; 
v_res_1743_ = l_Lake_Env_leanSearchPath(v_env_1742_);
lean_dec_ref(v_env_1742_);
return v_res_1743_;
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
