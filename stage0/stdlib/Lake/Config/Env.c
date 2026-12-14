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
if (lean_obj_tag(v___x_129_) == 0)
{
lean_object* v___x_130_; 
v___x_130_ = l_Lean_toolchain;
return v___x_130_;
}
else
{
lean_object* v_val_131_; 
v_val_131_ = lean_ctor_get(v___x_129_, 0);
lean_inc(v_val_131_);
lean_dec_ref_known(v___x_129_, 1);
return v_val_131_;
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
if (lean_obj_tag(v___x_137_) == 0)
{
lean_object* v___x_138_; 
v___x_138_ = lean_box(0);
return v___x_138_;
}
else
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
if (lean_obj_tag(v_cacheHome_x3f_153_) == 0)
{
lean_object* v___x_154_; 
v___x_154_ = lean_box(0);
return v___x_154_;
}
else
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
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_cacheOfToolchain_x3f(lean_object* v_elan_x3f_165_, lean_object* v_toolchain_166_){
_start:
{
if (lean_obj_tag(v_elan_x3f_165_) == 0)
{
lean_object* v___x_167_; 
v___x_167_ = lean_box(0);
return v___x_167_;
}
else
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
if (lean_obj_tag(v___x_203_) == 0)
{
goto v___jp_196_;
}
else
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
if (lean_obj_tag(v___x_191_) == 0)
{
lean_object* v___x_192_; 
v___x_192_ = lean_box(0);
return v___x_192_;
}
else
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
}
v___jp_196_:
{
if (lean_obj_tag(v_elan_x3f_184_) == 0)
{
goto v___jp_190_;
}
else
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
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs(lean_object* v_elan_x3f_212_, lean_object* v_userHome_x3f_213_, lean_object* v_toolchain_214_, lean_object* v_env_215_){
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
lean_object* v___x_302_; 
v___x_302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_302_, 0, v___x_301_);
return v___x_302_;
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
lean_object* v___x_337_; 
lean_ctor_set_uint8(v___x_336_, sizeof(void*)*21 + 3, v___x_271_);
v___x_337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_337_, 0, v___x_336_);
return v___x_337_;
}
}
}
}
}
else
{
lean_dec(v___x_218_);
if (lean_obj_tag(v_elan_x3f_212_) == 0)
{
goto v___jp_219_;
}
else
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
if (lean_obj_tag(v___x_351_) == 0)
{
lean_object* v___x_387_; 
v___x_387_ = lean_box(0);
v___y_353_ = v___x_387_;
goto v___jp_352_;
}
else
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
lean_object* v___x_382_; 
v___x_382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_382_, 0, v___x_381_);
return v___x_382_;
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
}
v___jp_219_:
{
lean_object* v___x_220_; 
v___x_220_ = l___private_Lake_Config_Env_0__Lake_getSystemCacheHomeAux_x3f(v_userHome_x3f_213_);
if (lean_obj_tag(v___x_220_) == 0)
{
lean_object* v___x_221_; 
v___x_221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_221_, 0, v_env_215_);
return v___x_221_;
}
else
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
lean_object* v___x_258_; 
v___x_258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_258_, 0, v___x_257_);
return v___x_258_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs___boxed(lean_object* v_elan_x3f_400_, lean_object* v_userHome_x3f_401_, lean_object* v_toolchain_402_, lean_object* v_env_403_, lean_object* v_a_404_){
_start:
{
lean_object* v_res_405_; 
v_res_405_ = l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs(v_elan_x3f_400_, v_userHome_x3f_401_, v_toolchain_402_, v_env_403_);
lean_dec_ref(v_toolchain_402_);
return v_res_405_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0(lean_object* v_init_409_, lean_object* v_x_410_){
_start:
{
if (lean_obj_tag(v_x_410_) == 0)
{
lean_object* v_k_411_; lean_object* v_v_412_; lean_object* v_l_413_; lean_object* v_r_414_; lean_object* v___x_415_; 
v_k_411_ = lean_ctor_get(v_x_410_, 1);
lean_inc(v_k_411_);
v_v_412_ = lean_ctor_get(v_x_410_, 2);
lean_inc(v_v_412_);
v_l_413_ = lean_ctor_get(v_x_410_, 3);
lean_inc(v_l_413_);
v_r_414_ = lean_ctor_get(v_x_410_, 4);
lean_inc(v_r_414_);
lean_dec_ref_known(v_x_410_, 5);
v___x_415_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0(v_init_409_, v_l_413_);
if (lean_obj_tag(v___x_415_) == 0)
{
lean_dec(v_r_414_);
lean_dec(v_v_412_);
lean_dec(v_k_411_);
return v___x_415_;
}
else
{
lean_object* v_a_416_; lean_object* v___x_418_; uint8_t v_isShared_419_; uint8_t v_isSharedCheck_456_; 
v_a_416_ = lean_ctor_get(v___x_415_, 0);
v_isSharedCheck_456_ = !lean_is_exclusive(v___x_415_);
if (v_isSharedCheck_456_ == 0)
{
v___x_418_ = v___x_415_;
v_isShared_419_ = v_isSharedCheck_456_;
goto v_resetjp_417_;
}
else
{
lean_inc(v_a_416_);
lean_dec(v___x_415_);
v___x_418_ = lean_box(0);
v_isShared_419_ = v_isSharedCheck_456_;
goto v_resetjp_417_;
}
v_resetjp_417_:
{
lean_object* v___x_420_; uint8_t v___x_421_; 
v___x_420_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__0));
v___x_421_ = lean_string_dec_eq(v_k_411_, v___x_420_);
if (v___x_421_ == 0)
{
lean_object* v_n_422_; uint8_t v___x_423_; 
lean_inc(v_k_411_);
v_n_422_ = l_String_toName(v_k_411_);
v___x_423_ = l_Lean_Name_isAnonymous(v_n_422_);
if (v___x_423_ == 0)
{
lean_object* v___x_424_; 
lean_del_object(v___x_418_);
lean_dec(v_k_411_);
v___x_424_ = l_Lean_Json_getStr_x3f(v_v_412_);
if (lean_obj_tag(v___x_424_) == 0)
{
lean_object* v_a_425_; lean_object* v___x_427_; uint8_t v_isShared_428_; uint8_t v_isSharedCheck_432_; 
lean_dec(v_n_422_);
lean_dec(v_a_416_);
lean_dec(v_r_414_);
v_a_425_ = lean_ctor_get(v___x_424_, 0);
v_isSharedCheck_432_ = !lean_is_exclusive(v___x_424_);
if (v_isSharedCheck_432_ == 0)
{
v___x_427_ = v___x_424_;
v_isShared_428_ = v_isSharedCheck_432_;
goto v_resetjp_426_;
}
else
{
lean_inc(v_a_425_);
lean_dec(v___x_424_);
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
v_reuseFailAlloc_431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v_a_425_);
v___x_430_ = v_reuseFailAlloc_431_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
return v___x_430_;
}
}
}
else
{
lean_object* v_a_433_; lean_object* v___x_434_; 
v_a_433_ = lean_ctor_get(v___x_424_, 0);
lean_inc(v_a_433_);
lean_dec_ref_known(v___x_424_, 1);
v___x_434_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_n_422_, v_a_433_, v_a_416_);
v_init_409_ = v___x_434_;
v_x_410_ = v_r_414_;
goto _start;
}
}
else
{
lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_441_; 
lean_dec(v_n_422_);
lean_dec(v_a_416_);
lean_dec(v_r_414_);
lean_dec(v_v_412_);
v___x_436_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__1));
v___x_437_ = lean_string_append(v___x_436_, v_k_411_);
lean_dec(v_k_411_);
v___x_438_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__2));
v___x_439_ = lean_string_append(v___x_437_, v___x_438_);
if (v_isShared_419_ == 0)
{
lean_ctor_set_tag(v___x_418_, 0);
lean_ctor_set(v___x_418_, 0, v___x_439_);
v___x_441_ = v___x_418_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_442_; 
v_reuseFailAlloc_442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_442_, 0, v___x_439_);
v___x_441_ = v_reuseFailAlloc_442_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
return v___x_441_;
}
}
}
else
{
lean_object* v___x_443_; 
lean_del_object(v___x_418_);
lean_dec(v_k_411_);
v___x_443_ = l_Lean_Json_getStr_x3f(v_v_412_);
if (lean_obj_tag(v___x_443_) == 0)
{
lean_object* v_a_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_451_; 
lean_dec(v_a_416_);
lean_dec(v_r_414_);
v_a_444_ = lean_ctor_get(v___x_443_, 0);
v_isSharedCheck_451_ = !lean_is_exclusive(v___x_443_);
if (v_isSharedCheck_451_ == 0)
{
v___x_446_ = v___x_443_;
v_isShared_447_ = v_isSharedCheck_451_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_a_444_);
lean_dec(v___x_443_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_451_;
goto v_resetjp_445_;
}
v_resetjp_445_:
{
lean_object* v___x_449_; 
if (v_isShared_447_ == 0)
{
v___x_449_ = v___x_446_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_450_; 
v_reuseFailAlloc_450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_450_, 0, v_a_444_);
v___x_449_ = v_reuseFailAlloc_450_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
return v___x_449_;
}
}
}
else
{
lean_object* v_a_452_; lean_object* v___x_453_; lean_object* v___x_454_; 
v_a_452_ = lean_ctor_get(v___x_443_, 0);
lean_inc(v_a_452_);
lean_dec_ref_known(v___x_443_, 1);
v___x_453_ = lean_box(0);
v___x_454_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_453_, v_a_452_, v_a_416_);
v_init_409_ = v___x_454_;
v_x_410_ = v_r_414_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_457_; 
v___x_457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_457_, 0, v_init_409_);
return v___x_457_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0(lean_object* v_x_459_){
_start:
{
if (lean_obj_tag(v_x_459_) == 5)
{
lean_object* v_kvPairs_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v_kvPairs_460_ = lean_ctor_get(v_x_459_, 0);
lean_inc(v_kvPairs_460_);
lean_dec_ref_known(v_x_459_, 1);
v___x_461_ = lean_box(1);
v___x_462_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0(v___x_461_, v_kvPairs_460_);
return v___x_462_;
}
else
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_463_ = ((lean_object*)(l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0___closed__0));
v___x_464_ = lean_unsigned_to_nat(80u);
v___x_465_ = l_Lean_Json_pretty(v_x_459_, v___x_464_);
v___x_466_ = lean_string_append(v___x_463_, v___x_465_);
lean_dec_ref(v___x_465_);
v___x_467_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0_spec__0___closed__2));
v___x_468_ = lean_string_append(v___x_466_, v___x_467_);
v___x_469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_469_, 0, v___x_468_);
return v___x_469_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap(){
_start:
{
lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v_a_476_; 
v___x_473_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__0));
v___x_474_ = lean_io_getenv(v___x_473_);
if (lean_obj_tag(v___x_474_) == 1)
{
lean_object* v_val_480_; lean_object* v___x_481_; 
v_val_480_ = lean_ctor_get(v___x_474_, 0);
lean_inc(v_val_480_);
lean_dec_ref_known(v___x_474_, 1);
v___x_481_ = l_Lean_Json_parse(v_val_480_);
if (lean_obj_tag(v___x_481_) == 0)
{
lean_object* v_a_482_; 
v_a_482_ = lean_ctor_get(v___x_481_, 0);
lean_inc(v_a_482_);
lean_dec_ref_known(v___x_481_, 1);
v_a_476_ = v_a_482_;
goto v___jp_475_;
}
else
{
lean_object* v_a_483_; lean_object* v___x_484_; 
v_a_483_ = lean_ctor_get(v___x_481_, 0);
lean_inc(v_a_483_);
lean_dec_ref_known(v___x_481_, 1);
v___x_484_ = l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap_spec__0(v_a_483_);
if (lean_obj_tag(v___x_484_) == 0)
{
lean_object* v_a_485_; 
v_a_485_ = lean_ctor_get(v___x_484_, 0);
lean_inc(v_a_485_);
lean_dec_ref_known(v___x_484_, 1);
v_a_476_ = v_a_485_;
goto v___jp_475_;
}
else
{
lean_object* v_a_486_; lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_493_; 
v_a_486_ = lean_ctor_get(v___x_484_, 0);
v_isSharedCheck_493_ = !lean_is_exclusive(v___x_484_);
if (v_isSharedCheck_493_ == 0)
{
v___x_488_ = v___x_484_;
v_isShared_489_ = v_isSharedCheck_493_;
goto v_resetjp_487_;
}
else
{
lean_inc(v_a_486_);
lean_dec(v___x_484_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_493_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
lean_object* v___x_491_; 
if (v_isShared_489_ == 0)
{
lean_ctor_set_tag(v___x_488_, 0);
v___x_491_ = v___x_488_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v_a_486_);
v___x_491_ = v_reuseFailAlloc_492_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
return v___x_491_;
}
}
}
}
}
else
{
lean_object* v___x_494_; lean_object* v___x_495_; 
lean_dec(v___x_474_);
v___x_494_ = lean_box(1);
v___x_495_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_495_, 0, v___x_494_);
return v___x_495_;
}
v___jp_475_:
{
lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_477_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__1));
v___x_478_ = lean_string_append(v___x_477_, v_a_476_);
lean_dec_ref(v_a_476_);
v___x_479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
return v___x_479_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___boxed(lean_object* v_a_496_){
_start:
{
lean_object* v_res_497_; 
v_res_497_ = l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap();
return v_res_497_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(lean_object* v_url_498_){
_start:
{
uint32_t v___y_500_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_511_ = lean_unsigned_to_nat(0u);
v___x_512_ = lean_string_utf8_byte_size(v_url_498_);
lean_inc_ref(v_url_498_);
v___x_513_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_513_, 0, v_url_498_);
lean_ctor_set(v___x_513_, 1, v___x_511_);
lean_ctor_set(v___x_513_, 2, v___x_512_);
v___x_514_ = l_String_Slice_Pos_prev_x3f(v___x_513_, v___x_512_);
if (lean_obj_tag(v___x_514_) == 0)
{
lean_dec_ref_known(v___x_513_, 3);
goto v___jp_509_;
}
else
{
lean_object* v_val_515_; lean_object* v___x_516_; 
v_val_515_ = lean_ctor_get(v___x_514_, 0);
lean_inc(v_val_515_);
lean_dec_ref_known(v___x_514_, 1);
v___x_516_ = l_String_Slice_Pos_get_x3f(v___x_513_, v_val_515_);
lean_dec(v_val_515_);
lean_dec_ref_known(v___x_513_, 3);
if (lean_obj_tag(v___x_516_) == 0)
{
goto v___jp_509_;
}
else
{
lean_object* v_val_517_; uint32_t v___x_518_; 
v_val_517_ = lean_ctor_get(v___x_516_, 0);
lean_inc(v_val_517_);
lean_dec_ref_known(v___x_516_, 1);
v___x_518_ = lean_unbox_uint32(v_val_517_);
lean_dec(v_val_517_);
v___y_500_ = v___x_518_;
goto v___jp_499_;
}
}
v___jp_499_:
{
uint32_t v___x_501_; uint8_t v___x_502_; 
v___x_501_ = 47;
v___x_502_ = lean_uint32_dec_eq(v___y_500_, v___x_501_);
if (v___x_502_ == 0)
{
return v_url_498_;
}
else
{
lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; 
v___x_503_ = lean_unsigned_to_nat(1u);
v___x_504_ = lean_unsigned_to_nat(0u);
v___x_505_ = lean_string_utf8_byte_size(v_url_498_);
lean_inc_ref(v_url_498_);
v___x_506_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_506_, 0, v_url_498_);
lean_ctor_set(v___x_506_, 1, v___x_504_);
lean_ctor_set(v___x_506_, 2, v___x_505_);
v___x_507_ = l_String_Slice_Pos_prevn(v___x_506_, v___x_505_, v___x_503_);
lean_dec_ref_known(v___x_506_, 3);
v___x_508_ = lean_string_utf8_extract_fast(v_url_498_, v___x_504_, v___x_507_);
lean_dec(v___x_507_);
lean_dec_ref(v_url_498_);
return v___x_508_;
}
}
v___jp_509_:
{
uint32_t v___x_510_; 
v___x_510_ = 65;
v___y_500_ = v___x_510_;
goto v___jp_499_;
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lake_Env_compute_spec__0(lean_object* v_x_519_, lean_object* v_x_520_){
_start:
{
if (lean_obj_tag(v_x_519_) == 0)
{
if (lean_obj_tag(v_x_520_) == 0)
{
uint8_t v___x_521_; 
v___x_521_ = 1;
return v___x_521_;
}
else
{
uint8_t v___x_522_; 
v___x_522_ = 0;
return v___x_522_;
}
}
else
{
if (lean_obj_tag(v_x_520_) == 0)
{
uint8_t v___x_523_; 
v___x_523_ = 0;
return v___x_523_;
}
else
{
lean_object* v_val_524_; lean_object* v_val_525_; uint8_t v___x_526_; 
v_val_524_ = lean_ctor_get(v_x_519_, 0);
v_val_525_ = lean_ctor_get(v_x_520_, 0);
v___x_526_ = lean_string_dec_eq(v_val_524_, v_val_525_);
return v___x_526_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lake_Env_compute_spec__0___boxed(lean_object* v_x_527_, lean_object* v_x_528_){
_start:
{
uint8_t v_res_529_; lean_object* v_r_530_; 
v_res_529_ = l_instBEqOption_beq___at___00Lake_Env_compute_spec__0(v_x_527_, v_x_528_);
lean_dec(v_x_528_);
lean_dec(v_x_527_);
v_r_530_ = lean_box(v_res_529_);
return v_r_530_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_compute(lean_object* v_lake_555_, lean_object* v_lean_556_, lean_object* v_elan_x3f_557_, lean_object* v_noCache_558_){
_start:
{
lean_object* v___y_561_; lean_object* v___y_562_; lean_object* v___y_563_; lean_object* v___y_564_; uint8_t v___y_565_; uint8_t v___y_566_; uint8_t v___y_567_; lean_object* v___y_568_; lean_object* v___y_569_; lean_object* v___y_570_; lean_object* v___y_571_; lean_object* v___y_572_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_575_; lean_object* v___y_576_; uint8_t v___y_577_; lean_object* v___y_578_; lean_object* v___y_579_; lean_object* v___y_580_; lean_object* v___y_581_; lean_object* v___y_582_; lean_object* v___y_586_; lean_object* v___y_587_; lean_object* v___y_588_; lean_object* v___y_589_; uint8_t v___y_590_; uint8_t v___y_591_; uint8_t v___y_592_; lean_object* v___y_593_; lean_object* v___y_594_; lean_object* v___y_595_; lean_object* v___y_596_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v___y_599_; lean_object* v___y_600_; lean_object* v___y_601_; uint8_t v___y_602_; lean_object* v___y_603_; lean_object* v___y_604_; lean_object* v___y_605_; lean_object* v___y_606_; lean_object* v___y_607_; lean_object* v___y_626_; lean_object* v___y_627_; lean_object* v___y_628_; lean_object* v___y_629_; uint8_t v___y_630_; uint8_t v___y_631_; uint8_t v___y_632_; lean_object* v___y_633_; lean_object* v___y_634_; lean_object* v___y_635_; lean_object* v___y_636_; lean_object* v___y_637_; lean_object* v___y_638_; lean_object* v___y_639_; lean_object* v___y_640_; lean_object* v___y_641_; uint8_t v___y_642_; lean_object* v___y_643_; lean_object* v___y_644_; lean_object* v___y_645_; lean_object* v___y_646_; lean_object* v___y_647_; lean_object* v___y_658_; lean_object* v___y_659_; lean_object* v___y_660_; uint8_t v___y_661_; uint8_t v___y_662_; lean_object* v___y_663_; uint8_t v___y_664_; lean_object* v___y_665_; lean_object* v___y_666_; lean_object* v___y_667_; lean_object* v___y_668_; lean_object* v___y_669_; lean_object* v___y_670_; lean_object* v___y_671_; lean_object* v___y_672_; lean_object* v___y_673_; uint8_t v___y_674_; lean_object* v___y_675_; lean_object* v___y_676_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_690_; lean_object* v___y_691_; lean_object* v___y_692_; lean_object* v___y_693_; uint8_t v___y_694_; uint8_t v___y_695_; lean_object* v___y_696_; uint8_t v___y_697_; lean_object* v___y_698_; lean_object* v___y_699_; lean_object* v___y_700_; lean_object* v___y_701_; lean_object* v___y_702_; lean_object* v___y_703_; lean_object* v___y_704_; lean_object* v___y_705_; lean_object* v___y_706_; uint8_t v___y_707_; lean_object* v___y_708_; lean_object* v___y_709_; lean_object* v___y_710_; lean_object* v___y_711_; lean_object* v___y_732_; lean_object* v___y_733_; lean_object* v___y_734_; lean_object* v___y_735_; uint8_t v___y_736_; uint8_t v___y_737_; lean_object* v___y_738_; uint8_t v___y_739_; lean_object* v___y_740_; lean_object* v___y_741_; lean_object* v___y_742_; lean_object* v___y_743_; lean_object* v___y_744_; lean_object* v___y_745_; lean_object* v___y_746_; uint8_t v___y_747_; lean_object* v___y_748_; lean_object* v___y_749_; lean_object* v___y_750_; lean_object* v___y_751_; lean_object* v___y_752_; lean_object* v___y_753_; lean_object* v___y_771_; lean_object* v___y_772_; lean_object* v___y_773_; lean_object* v___y_774_; uint8_t v___y_775_; uint8_t v___y_776_; lean_object* v___y_777_; uint8_t v___y_778_; lean_object* v___y_779_; lean_object* v___y_780_; lean_object* v___y_781_; lean_object* v___y_782_; lean_object* v___y_783_; lean_object* v___y_784_; lean_object* v___y_785_; lean_object* v___y_786_; uint8_t v___y_787_; lean_object* v___y_788_; lean_object* v___y_789_; lean_object* v___y_790_; lean_object* v___y_791_; lean_object* v_val_792_; lean_object* v___y_795_; lean_object* v___y_796_; lean_object* v___y_797_; lean_object* v___y_798_; uint8_t v___y_799_; lean_object* v___y_800_; lean_object* v___y_801_; uint8_t v___y_802_; lean_object* v___y_803_; lean_object* v___y_804_; lean_object* v___y_805_; lean_object* v___y_806_; lean_object* v___y_807_; lean_object* v___y_808_; uint8_t v___y_809_; lean_object* v___y_810_; lean_object* v___y_811_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_824_; lean_object* v___y_825_; lean_object* v___y_826_; lean_object* v___y_827_; uint8_t v___y_828_; lean_object* v___y_829_; lean_object* v___y_830_; uint8_t v___y_831_; lean_object* v___y_832_; lean_object* v___y_833_; lean_object* v___y_834_; lean_object* v___y_835_; lean_object* v___y_836_; lean_object* v___y_837_; uint8_t v___y_838_; lean_object* v___y_839_; lean_object* v___y_840_; lean_object* v___y_841_; lean_object* v___y_842_; lean_object* v___y_843_; lean_object* v___y_848_; lean_object* v___y_849_; lean_object* v___y_850_; lean_object* v___y_851_; lean_object* v___y_852_; lean_object* v___y_853_; lean_object* v___y_854_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_859_; lean_object* v___y_860_; lean_object* v___y_861_; lean_object* v___y_862_; lean_object* v___y_863_; lean_object* v___y_864_; lean_object* v___y_865_; lean_object* v___y_866_; uint8_t v___y_867_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; lean_object* v___y_879_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v___y_884_; lean_object* v___y_885_; lean_object* v___y_886_; lean_object* v___y_887_; lean_object* v___y_888_; lean_object* v___y_889_; lean_object* v___y_890_; lean_object* v___y_891_; lean_object* v___y_892_; lean_object* v___y_893_; lean_object* v___y_896_; lean_object* v___y_897_; lean_object* v___y_898_; lean_object* v___y_899_; lean_object* v___y_900_; lean_object* v___y_901_; lean_object* v___y_902_; lean_object* v___y_903_; lean_object* v___y_904_; lean_object* v___y_905_; lean_object* v___y_906_; lean_object* v___y_907_; lean_object* v___y_908_; lean_object* v___y_909_; lean_object* v___y_910_; lean_object* v___y_911_; lean_object* v___y_912_; lean_object* v___y_913_; lean_object* v___y_914_; lean_object* v___y_915_; lean_object* v___y_923_; lean_object* v___y_924_; lean_object* v___y_925_; lean_object* v_a_926_; lean_object* v_a_962_; lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_981_ = ((lean_object*)(l_Lake_Env_compute___closed__21));
v___x_982_ = lean_io_getenv(v___x_981_);
if (lean_obj_tag(v___x_982_) == 1)
{
lean_object* v_val_983_; lean_object* v___x_984_; 
v_val_983_ = lean_ctor_get(v___x_982_, 0);
lean_inc(v_val_983_);
lean_dec_ref_known(v___x_982_, 1);
v___x_984_ = l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(v_val_983_);
v_a_962_ = v___x_984_;
goto v___jp_961_;
}
else
{
lean_object* v___x_985_; 
lean_dec(v___x_982_);
v___x_985_ = ((lean_object*)(l_Lake_Env_compute___closed__22));
v_a_962_ = v___x_985_;
goto v___jp_961_;
}
v___jp_560_:
{
lean_object* v___x_583_; lean_object* v___x_584_; 
lean_inc_ref(v___y_562_);
lean_inc_n(v___y_570_, 2);
lean_inc(v_elan_x3f_557_);
v___x_583_ = lean_alloc_ctor(0, 21, 4);
lean_ctor_set(v___x_583_, 0, v_lake_555_);
lean_ctor_set(v___x_583_, 1, v_lean_556_);
lean_ctor_set(v___x_583_, 2, v_elan_x3f_557_);
lean_ctor_set(v___x_583_, 3, v___y_564_);
lean_ctor_set(v___x_583_, 4, v___y_580_);
lean_ctor_set(v___x_583_, 5, v___y_576_);
lean_ctor_set(v___x_583_, 6, v___y_581_);
lean_ctor_set(v___x_583_, 7, v___y_569_);
lean_ctor_set(v___x_583_, 8, v___y_570_);
lean_ctor_set(v___x_583_, 9, v___y_570_);
lean_ctor_set(v___x_583_, 10, v___y_574_);
lean_ctor_set(v___x_583_, 11, v___y_578_);
lean_ctor_set(v___x_583_, 12, v___y_563_);
lean_ctor_set(v___x_583_, 13, v___y_572_);
lean_ctor_set(v___x_583_, 14, v___y_575_);
lean_ctor_set(v___x_583_, 15, v___y_582_);
lean_ctor_set(v___x_583_, 16, v___y_568_);
lean_ctor_set(v___x_583_, 17, v___y_579_);
lean_ctor_set(v___x_583_, 18, v___y_561_);
lean_ctor_set(v___x_583_, 19, v___y_571_);
lean_ctor_set(v___x_583_, 20, v___y_562_);
lean_ctor_set_uint8(v___x_583_, sizeof(void*)*21, v___y_577_);
lean_ctor_set_uint8(v___x_583_, sizeof(void*)*21 + 1, v___y_565_);
lean_ctor_set_uint8(v___x_583_, sizeof(void*)*21 + 2, v___y_567_);
lean_ctor_set_uint8(v___x_583_, sizeof(void*)*21 + 3, v___y_566_);
v___x_584_ = l___private_Lake_Config_Env_0__Lake_Env_compute_addCacheDirs(v_elan_x3f_557_, v___y_573_, v___y_562_, v___x_583_);
lean_dec_ref(v___y_562_);
return v___x_584_;
}
v___jp_585_:
{
if (lean_obj_tag(v___y_599_) == 0)
{
lean_object* v___x_608_; 
v___x_608_ = lean_box(0);
v___y_561_ = v___y_586_;
v___y_562_ = v___y_587_;
v___y_563_ = v___y_588_;
v___y_564_ = v___y_589_;
v___y_565_ = v___y_590_;
v___y_566_ = v___y_591_;
v___y_567_ = v___y_592_;
v___y_568_ = v___y_593_;
v___y_569_ = v___y_594_;
v___y_570_ = v___y_595_;
v___y_571_ = v___y_596_;
v___y_572_ = v___y_597_;
v___y_573_ = v___y_598_;
v___y_574_ = v___y_600_;
v___y_575_ = v___y_607_;
v___y_576_ = v___y_603_;
v___y_577_ = v___y_602_;
v___y_578_ = v___y_601_;
v___y_579_ = v___y_606_;
v___y_580_ = v___y_605_;
v___y_581_ = v___y_604_;
v___y_582_ = v___x_608_;
goto v___jp_560_;
}
else
{
lean_object* v_val_609_; lean_object* v___x_611_; uint8_t v_isShared_612_; uint8_t v_isSharedCheck_624_; 
v_val_609_ = lean_ctor_get(v___y_599_, 0);
v_isSharedCheck_624_ = !lean_is_exclusive(v___y_599_);
if (v_isSharedCheck_624_ == 0)
{
v___x_611_ = v___y_599_;
v_isShared_612_ = v_isSharedCheck_624_;
goto v_resetjp_610_;
}
else
{
lean_inc(v_val_609_);
lean_dec(v___y_599_);
v___x_611_ = lean_box(0);
v_isShared_612_ = v_isSharedCheck_624_;
goto v_resetjp_610_;
}
v_resetjp_610_:
{
lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v_str_617_; lean_object* v_startInclusive_618_; lean_object* v_endExclusive_619_; lean_object* v___x_620_; lean_object* v___x_622_; 
v___x_613_ = lean_unsigned_to_nat(0u);
v___x_614_ = lean_string_utf8_byte_size(v_val_609_);
v___x_615_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_615_, 0, v_val_609_);
lean_ctor_set(v___x_615_, 1, v___x_613_);
lean_ctor_set(v___x_615_, 2, v___x_614_);
v___x_616_ = l_String_Slice_trimAscii(v___x_615_);
v_str_617_ = lean_ctor_get(v___x_616_, 0);
lean_inc_ref(v_str_617_);
v_startInclusive_618_ = lean_ctor_get(v___x_616_, 1);
lean_inc(v_startInclusive_618_);
v_endExclusive_619_ = lean_ctor_get(v___x_616_, 2);
lean_inc(v_endExclusive_619_);
lean_dec_ref(v___x_616_);
v___x_620_ = lean_string_utf8_extract_fast(v_str_617_, v_startInclusive_618_, v_endExclusive_619_);
lean_dec(v_endExclusive_619_);
lean_dec(v_startInclusive_618_);
lean_dec_ref(v_str_617_);
if (v_isShared_612_ == 0)
{
lean_ctor_set(v___x_611_, 0, v___x_620_);
v___x_622_ = v___x_611_;
goto v_reusejp_621_;
}
else
{
lean_object* v_reuseFailAlloc_623_; 
v_reuseFailAlloc_623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_623_, 0, v___x_620_);
v___x_622_ = v_reuseFailAlloc_623_;
goto v_reusejp_621_;
}
v_reusejp_621_:
{
v___y_561_ = v___y_586_;
v___y_562_ = v___y_587_;
v___y_563_ = v___y_588_;
v___y_564_ = v___y_589_;
v___y_565_ = v___y_590_;
v___y_566_ = v___y_591_;
v___y_567_ = v___y_592_;
v___y_568_ = v___y_593_;
v___y_569_ = v___y_594_;
v___y_570_ = v___y_595_;
v___y_571_ = v___y_596_;
v___y_572_ = v___y_597_;
v___y_573_ = v___y_598_;
v___y_574_ = v___y_600_;
v___y_575_ = v___y_607_;
v___y_576_ = v___y_603_;
v___y_577_ = v___y_602_;
v___y_578_ = v___y_601_;
v___y_579_ = v___y_606_;
v___y_580_ = v___y_605_;
v___y_581_ = v___y_604_;
v___y_582_ = v___x_622_;
goto v___jp_560_;
}
}
}
}
v___jp_625_:
{
if (lean_obj_tag(v___y_637_) == 0)
{
v___y_586_ = v___y_626_;
v___y_587_ = v___y_627_;
v___y_588_ = v___y_628_;
v___y_589_ = v___y_629_;
v___y_590_ = v___y_630_;
v___y_591_ = v___y_631_;
v___y_592_ = v___y_632_;
v___y_593_ = v___y_633_;
v___y_594_ = v___y_634_;
v___y_595_ = v___y_635_;
v___y_596_ = v___y_636_;
v___y_597_ = v___y_647_;
v___y_598_ = v___y_638_;
v___y_599_ = v___y_640_;
v___y_600_ = v___y_639_;
v___y_601_ = v___y_643_;
v___y_602_ = v___y_642_;
v___y_603_ = v___y_641_;
v___y_604_ = v___y_646_;
v___y_605_ = v___y_645_;
v___y_606_ = v___y_644_;
v___y_607_ = v___y_637_;
goto v___jp_585_;
}
else
{
lean_object* v_val_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_656_; 
v_val_648_ = lean_ctor_get(v___y_637_, 0);
v_isSharedCheck_656_ = !lean_is_exclusive(v___y_637_);
if (v_isSharedCheck_656_ == 0)
{
v___x_650_ = v___y_637_;
v_isShared_651_ = v_isSharedCheck_656_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_val_648_);
lean_dec(v___y_637_);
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
v___y_586_ = v___y_626_;
v___y_587_ = v___y_627_;
v___y_588_ = v___y_628_;
v___y_589_ = v___y_629_;
v___y_590_ = v___y_630_;
v___y_591_ = v___y_631_;
v___y_592_ = v___y_632_;
v___y_593_ = v___y_633_;
v___y_594_ = v___y_634_;
v___y_595_ = v___y_635_;
v___y_596_ = v___y_636_;
v___y_597_ = v___y_647_;
v___y_598_ = v___y_638_;
v___y_599_ = v___y_640_;
v___y_600_ = v___y_639_;
v___y_601_ = v___y_643_;
v___y_602_ = v___y_642_;
v___y_603_ = v___y_641_;
v___y_604_ = v___y_646_;
v___y_605_ = v___y_645_;
v___y_606_ = v___y_644_;
v___y_607_ = v___x_654_;
goto v___jp_585_;
}
}
}
}
v___jp_657_:
{
if (lean_obj_tag(v___y_663_) == 0)
{
v___y_626_ = v___y_658_;
v___y_627_ = v___y_659_;
v___y_628_ = v___y_679_;
v___y_629_ = v___y_660_;
v___y_630_ = v___y_661_;
v___y_631_ = v___y_662_;
v___y_632_ = v___y_664_;
v___y_633_ = v___y_665_;
v___y_634_ = v___y_666_;
v___y_635_ = v___y_667_;
v___y_636_ = v___y_668_;
v___y_637_ = v___y_669_;
v___y_638_ = v___y_670_;
v___y_639_ = v___y_672_;
v___y_640_ = v___y_671_;
v___y_641_ = v___y_675_;
v___y_642_ = v___y_674_;
v___y_643_ = v___y_673_;
v___y_644_ = v___y_678_;
v___y_645_ = v___y_677_;
v___y_646_ = v___y_676_;
v___y_647_ = v___y_663_;
goto v___jp_625_;
}
else
{
lean_object* v_val_680_; lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_688_; 
v_val_680_ = lean_ctor_get(v___y_663_, 0);
v_isSharedCheck_688_ = !lean_is_exclusive(v___y_663_);
if (v_isSharedCheck_688_ == 0)
{
v___x_682_ = v___y_663_;
v_isShared_683_ = v_isSharedCheck_688_;
goto v_resetjp_681_;
}
else
{
lean_inc(v_val_680_);
lean_dec(v___y_663_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_688_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v___x_684_; lean_object* v___x_686_; 
v___x_684_ = l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(v_val_680_);
if (v_isShared_683_ == 0)
{
lean_ctor_set(v___x_682_, 0, v___x_684_);
v___x_686_ = v___x_682_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_687_; 
v_reuseFailAlloc_687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_687_, 0, v___x_684_);
v___x_686_ = v_reuseFailAlloc_687_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
v___y_626_ = v___y_658_;
v___y_627_ = v___y_659_;
v___y_628_ = v___y_679_;
v___y_629_ = v___y_660_;
v___y_630_ = v___y_661_;
v___y_631_ = v___y_662_;
v___y_632_ = v___y_664_;
v___y_633_ = v___y_665_;
v___y_634_ = v___y_666_;
v___y_635_ = v___y_667_;
v___y_636_ = v___y_668_;
v___y_637_ = v___y_669_;
v___y_638_ = v___y_670_;
v___y_639_ = v___y_672_;
v___y_640_ = v___y_671_;
v___y_641_ = v___y_675_;
v___y_642_ = v___y_674_;
v___y_643_ = v___y_673_;
v___y_644_ = v___y_678_;
v___y_645_ = v___y_677_;
v___y_646_ = v___y_676_;
v___y_647_ = v___x_686_;
goto v___jp_625_;
}
}
}
}
v___jp_689_:
{
if (lean_obj_tag(v___y_690_) == 0)
{
v___y_658_ = v___y_691_;
v___y_659_ = v___y_692_;
v___y_660_ = v___y_693_;
v___y_661_ = v___y_694_;
v___y_662_ = v___y_695_;
v___y_663_ = v___y_696_;
v___y_664_ = v___y_697_;
v___y_665_ = v___y_698_;
v___y_666_ = v___y_699_;
v___y_667_ = v___y_700_;
v___y_668_ = v___y_701_;
v___y_669_ = v___y_702_;
v___y_670_ = v___y_703_;
v___y_671_ = v___y_705_;
v___y_672_ = v___y_704_;
v___y_673_ = v___y_711_;
v___y_674_ = v___y_707_;
v___y_675_ = v___y_706_;
v___y_676_ = v___y_710_;
v___y_677_ = v___y_709_;
v___y_678_ = v___y_708_;
v___y_679_ = v___y_690_;
goto v___jp_657_;
}
else
{
lean_object* v_val_712_; lean_object* v___x_714_; uint8_t v_isShared_715_; uint8_t v_isSharedCheck_730_; 
v_val_712_ = lean_ctor_get(v___y_690_, 0);
v_isSharedCheck_730_ = !lean_is_exclusive(v___y_690_);
if (v_isSharedCheck_730_ == 0)
{
v___x_714_ = v___y_690_;
v_isShared_715_ = v_isSharedCheck_730_;
goto v_resetjp_713_;
}
else
{
lean_inc(v_val_712_);
lean_dec(v___y_690_);
v___x_714_ = lean_box(0);
v_isShared_715_ = v_isSharedCheck_730_;
goto v_resetjp_713_;
}
v_resetjp_713_:
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v_str_720_; lean_object* v_startInclusive_721_; lean_object* v_endExclusive_722_; lean_object* v___x_723_; lean_object* v___x_724_; uint8_t v___x_725_; 
v___x_716_ = lean_unsigned_to_nat(0u);
v___x_717_ = lean_string_utf8_byte_size(v_val_712_);
v___x_718_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_718_, 0, v_val_712_);
lean_ctor_set(v___x_718_, 1, v___x_716_);
lean_ctor_set(v___x_718_, 2, v___x_717_);
v___x_719_ = l_String_Slice_trimAscii(v___x_718_);
v_str_720_ = lean_ctor_get(v___x_719_, 0);
lean_inc_ref(v_str_720_);
v_startInclusive_721_ = lean_ctor_get(v___x_719_, 1);
lean_inc(v_startInclusive_721_);
v_endExclusive_722_ = lean_ctor_get(v___x_719_, 2);
lean_inc(v_endExclusive_722_);
lean_dec_ref(v___x_719_);
v___x_723_ = lean_string_utf8_extract_fast(v_str_720_, v_startInclusive_721_, v_endExclusive_722_);
lean_dec(v_endExclusive_722_);
lean_dec(v_startInclusive_721_);
lean_dec_ref(v_str_720_);
v___x_724_ = lean_string_utf8_byte_size(v___x_723_);
v___x_725_ = lean_nat_dec_eq(v___x_724_, v___x_716_);
if (v___x_725_ == 0)
{
lean_object* v___x_727_; 
if (v_isShared_715_ == 0)
{
lean_ctor_set(v___x_714_, 0, v___x_723_);
v___x_727_ = v___x_714_;
goto v_reusejp_726_;
}
else
{
lean_object* v_reuseFailAlloc_728_; 
v_reuseFailAlloc_728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_728_, 0, v___x_723_);
v___x_727_ = v_reuseFailAlloc_728_;
goto v_reusejp_726_;
}
v_reusejp_726_:
{
v___y_658_ = v___y_691_;
v___y_659_ = v___y_692_;
v___y_660_ = v___y_693_;
v___y_661_ = v___y_694_;
v___y_662_ = v___y_695_;
v___y_663_ = v___y_696_;
v___y_664_ = v___y_697_;
v___y_665_ = v___y_698_;
v___y_666_ = v___y_699_;
v___y_667_ = v___y_700_;
v___y_668_ = v___y_701_;
v___y_669_ = v___y_702_;
v___y_670_ = v___y_703_;
v___y_671_ = v___y_705_;
v___y_672_ = v___y_704_;
v___y_673_ = v___y_711_;
v___y_674_ = v___y_707_;
v___y_675_ = v___y_706_;
v___y_676_ = v___y_710_;
v___y_677_ = v___y_709_;
v___y_678_ = v___y_708_;
v___y_679_ = v___x_727_;
goto v___jp_657_;
}
}
else
{
lean_object* v___x_729_; 
lean_dec_ref(v___x_723_);
lean_del_object(v___x_714_);
v___x_729_ = lean_box(0);
v___y_658_ = v___y_691_;
v___y_659_ = v___y_692_;
v___y_660_ = v___y_693_;
v___y_661_ = v___y_694_;
v___y_662_ = v___y_695_;
v___y_663_ = v___y_696_;
v___y_664_ = v___y_697_;
v___y_665_ = v___y_698_;
v___y_666_ = v___y_699_;
v___y_667_ = v___y_700_;
v___y_668_ = v___y_701_;
v___y_669_ = v___y_702_;
v___y_670_ = v___y_703_;
v___y_671_ = v___y_705_;
v___y_672_ = v___y_704_;
v___y_673_ = v___y_711_;
v___y_674_ = v___y_707_;
v___y_675_ = v___y_706_;
v___y_676_ = v___y_710_;
v___y_677_ = v___y_709_;
v___y_678_ = v___y_708_;
v___y_679_ = v___x_729_;
goto v___jp_657_;
}
}
}
}
v___jp_731_:
{
if (lean_obj_tag(v___y_749_) == 0)
{
v___y_690_ = v___y_732_;
v___y_691_ = v___y_733_;
v___y_692_ = v___y_734_;
v___y_693_ = v___y_735_;
v___y_694_ = v___y_736_;
v___y_695_ = v___y_737_;
v___y_696_ = v___y_738_;
v___y_697_ = v___y_739_;
v___y_698_ = v___y_740_;
v___y_699_ = v___y_741_;
v___y_700_ = v___y_742_;
v___y_701_ = v___y_743_;
v___y_702_ = v___y_744_;
v___y_703_ = v___y_745_;
v___y_704_ = v___y_753_;
v___y_705_ = v___y_746_;
v___y_706_ = v___y_748_;
v___y_707_ = v___y_747_;
v___y_708_ = v___y_752_;
v___y_709_ = v___y_751_;
v___y_710_ = v___y_750_;
v___y_711_ = v___y_749_;
goto v___jp_689_;
}
else
{
lean_object* v_val_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_769_; 
v_val_754_ = lean_ctor_get(v___y_749_, 0);
v_isSharedCheck_769_ = !lean_is_exclusive(v___y_749_);
if (v_isSharedCheck_769_ == 0)
{
v___x_756_ = v___y_749_;
v_isShared_757_ = v_isSharedCheck_769_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_val_754_);
lean_dec(v___y_749_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_769_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v_str_762_; lean_object* v_startInclusive_763_; lean_object* v_endExclusive_764_; lean_object* v___x_765_; lean_object* v___x_767_; 
v___x_758_ = lean_unsigned_to_nat(0u);
v___x_759_ = lean_string_utf8_byte_size(v_val_754_);
v___x_760_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_760_, 0, v_val_754_);
lean_ctor_set(v___x_760_, 1, v___x_758_);
lean_ctor_set(v___x_760_, 2, v___x_759_);
v___x_761_ = l_String_Slice_trimAscii(v___x_760_);
v_str_762_ = lean_ctor_get(v___x_761_, 0);
lean_inc_ref(v_str_762_);
v_startInclusive_763_ = lean_ctor_get(v___x_761_, 1);
lean_inc(v_startInclusive_763_);
v_endExclusive_764_ = lean_ctor_get(v___x_761_, 2);
lean_inc(v_endExclusive_764_);
lean_dec_ref(v___x_761_);
v___x_765_ = lean_string_utf8_extract_fast(v_str_762_, v_startInclusive_763_, v_endExclusive_764_);
lean_dec(v_endExclusive_764_);
lean_dec(v_startInclusive_763_);
lean_dec_ref(v_str_762_);
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 0, v___x_765_);
v___x_767_ = v___x_756_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v___x_765_);
v___x_767_ = v_reuseFailAlloc_768_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
v___y_690_ = v___y_732_;
v___y_691_ = v___y_733_;
v___y_692_ = v___y_734_;
v___y_693_ = v___y_735_;
v___y_694_ = v___y_736_;
v___y_695_ = v___y_737_;
v___y_696_ = v___y_738_;
v___y_697_ = v___y_739_;
v___y_698_ = v___y_740_;
v___y_699_ = v___y_741_;
v___y_700_ = v___y_742_;
v___y_701_ = v___y_743_;
v___y_702_ = v___y_744_;
v___y_703_ = v___y_745_;
v___y_704_ = v___y_753_;
v___y_705_ = v___y_746_;
v___y_706_ = v___y_748_;
v___y_707_ = v___y_747_;
v___y_708_ = v___y_752_;
v___y_709_ = v___y_751_;
v___y_710_ = v___y_750_;
v___y_711_ = v___x_767_;
goto v___jp_689_;
}
}
}
}
v___jp_770_:
{
lean_object* v___x_793_; 
v___x_793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_793_, 0, v_val_792_);
v___y_732_ = v___y_771_;
v___y_733_ = v___y_772_;
v___y_734_ = v___y_773_;
v___y_735_ = v___y_774_;
v___y_736_ = v___y_775_;
v___y_737_ = v___y_776_;
v___y_738_ = v___y_777_;
v___y_739_ = v___y_778_;
v___y_740_ = v___y_779_;
v___y_741_ = v___y_780_;
v___y_742_ = v___y_781_;
v___y_743_ = v___y_782_;
v___y_744_ = v___y_783_;
v___y_745_ = v___y_784_;
v___y_746_ = v___y_785_;
v___y_747_ = v___y_787_;
v___y_748_ = v___y_786_;
v___y_749_ = v___y_788_;
v___y_750_ = v___y_791_;
v___y_751_ = v___y_790_;
v___y_752_ = v___y_789_;
v___y_753_ = v___x_793_;
goto v___jp_731_;
}
v___jp_794_:
{
uint8_t v___x_815_; lean_object* v___x_816_; 
v___x_815_ = 0;
v___x_816_ = lean_box(0);
if (lean_obj_tag(v___y_800_) == 0)
{
if (lean_obj_tag(v___y_806_) == 0)
{
v___y_732_ = v___y_795_;
v___y_733_ = v___y_796_;
v___y_734_ = v___y_797_;
v___y_735_ = v___y_798_;
v___y_736_ = v___y_799_;
v___y_737_ = v___x_815_;
v___y_738_ = v___y_801_;
v___y_739_ = v___y_802_;
v___y_740_ = v___y_803_;
v___y_741_ = v___y_814_;
v___y_742_ = v___x_816_;
v___y_743_ = v___y_804_;
v___y_744_ = v___y_805_;
v___y_745_ = v___y_806_;
v___y_746_ = v___y_807_;
v___y_747_ = v___y_809_;
v___y_748_ = v___y_808_;
v___y_749_ = v___y_810_;
v___y_750_ = v___y_813_;
v___y_751_ = v___y_812_;
v___y_752_ = v___y_811_;
v___y_753_ = v___y_806_;
goto v___jp_731_;
}
else
{
lean_object* v_val_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; 
v_val_817_ = lean_ctor_get(v___y_806_, 0);
v___x_818_ = ((lean_object*)(l_Lake_Env_compute___closed__0));
lean_inc(v_val_817_);
v___x_819_ = l_System_FilePath_join(v_val_817_, v___x_818_);
v___x_820_ = ((lean_object*)(l_Lake_Env_compute___closed__1));
v___x_821_ = l_System_FilePath_join(v___x_819_, v___x_820_);
v___y_771_ = v___y_795_;
v___y_772_ = v___y_796_;
v___y_773_ = v___y_797_;
v___y_774_ = v___y_798_;
v___y_775_ = v___y_799_;
v___y_776_ = v___x_815_;
v___y_777_ = v___y_801_;
v___y_778_ = v___y_802_;
v___y_779_ = v___y_803_;
v___y_780_ = v___y_814_;
v___y_781_ = v___x_816_;
v___y_782_ = v___y_804_;
v___y_783_ = v___y_805_;
v___y_784_ = v___y_806_;
v___y_785_ = v___y_807_;
v___y_786_ = v___y_808_;
v___y_787_ = v___y_809_;
v___y_788_ = v___y_810_;
v___y_789_ = v___y_811_;
v___y_790_ = v___y_812_;
v___y_791_ = v___y_813_;
v_val_792_ = v___x_821_;
goto v___jp_770_;
}
}
else
{
lean_object* v_val_822_; 
v_val_822_ = lean_ctor_get(v___y_800_, 0);
lean_inc(v_val_822_);
lean_dec_ref_known(v___y_800_, 1);
v___y_771_ = v___y_795_;
v___y_772_ = v___y_796_;
v___y_773_ = v___y_797_;
v___y_774_ = v___y_798_;
v___y_775_ = v___y_799_;
v___y_776_ = v___x_815_;
v___y_777_ = v___y_801_;
v___y_778_ = v___y_802_;
v___y_779_ = v___y_803_;
v___y_780_ = v___y_814_;
v___y_781_ = v___x_816_;
v___y_782_ = v___y_804_;
v___y_783_ = v___y_805_;
v___y_784_ = v___y_806_;
v___y_785_ = v___y_807_;
v___y_786_ = v___y_808_;
v___y_787_ = v___y_809_;
v___y_788_ = v___y_810_;
v___y_789_ = v___y_811_;
v___y_790_ = v___y_812_;
v___y_791_ = v___y_813_;
v_val_792_ = v_val_822_;
goto v___jp_770_;
}
}
v___jp_823_:
{
if (lean_obj_tag(v___y_835_) == 0)
{
lean_object* v___x_844_; 
v___x_844_ = lean_box(0);
v___y_795_ = v___y_824_;
v___y_796_ = v___y_825_;
v___y_797_ = v___y_826_;
v___y_798_ = v___y_827_;
v___y_799_ = v___y_828_;
v___y_800_ = v___y_829_;
v___y_801_ = v___y_830_;
v___y_802_ = v___y_831_;
v___y_803_ = v___y_832_;
v___y_804_ = v___y_833_;
v___y_805_ = v___y_834_;
v___y_806_ = v___y_836_;
v___y_807_ = v___y_837_;
v___y_808_ = v___y_839_;
v___y_809_ = v___y_838_;
v___y_810_ = v___y_840_;
v___y_811_ = v___y_842_;
v___y_812_ = v___y_841_;
v___y_813_ = v___y_843_;
v___y_814_ = v___x_844_;
goto v___jp_794_;
}
else
{
lean_object* v_val_845_; lean_object* v___x_846_; 
v_val_845_ = lean_ctor_get(v___y_835_, 0);
lean_inc(v_val_845_);
lean_dec_ref_known(v___y_835_, 1);
v___x_846_ = l_Lake_envToBool_x3f(v_val_845_);
v___y_795_ = v___y_824_;
v___y_796_ = v___y_825_;
v___y_797_ = v___y_826_;
v___y_798_ = v___y_827_;
v___y_799_ = v___y_828_;
v___y_800_ = v___y_829_;
v___y_801_ = v___y_830_;
v___y_802_ = v___y_831_;
v___y_803_ = v___y_832_;
v___y_804_ = v___y_833_;
v___y_805_ = v___y_834_;
v___y_806_ = v___y_836_;
v___y_807_ = v___y_837_;
v___y_808_ = v___y_839_;
v___y_809_ = v___y_838_;
v___y_810_ = v___y_840_;
v___y_811_ = v___y_842_;
v___y_812_ = v___y_841_;
v___y_813_ = v___y_843_;
v___y_814_ = v___x_846_;
goto v___jp_794_;
}
}
v___jp_847_:
{
lean_object* v___x_868_; uint8_t v___x_869_; uint8_t v___x_870_; 
v___x_868_ = ((lean_object*)(l_Lake_Env_compute___closed__3));
v___x_869_ = l_instBEqOption_beq___at___00Lake_Env_compute_spec__0(v___y_858_, v___x_868_);
lean_dec(v___y_858_);
v___x_870_ = l_instBEqOption_beq___at___00Lake_Env_compute_spec__0(v___y_851_, v___x_868_);
lean_dec(v___y_851_);
if (lean_obj_tag(v___y_853_) == 0)
{
lean_object* v___x_871_; 
v___x_871_ = lean_box(0);
v___y_824_ = v___y_848_;
v___y_825_ = v___y_849_;
v___y_826_ = v___y_850_;
v___y_827_ = v___y_852_;
v___y_828_ = v___x_869_;
v___y_829_ = v___y_854_;
v___y_830_ = v___y_855_;
v___y_831_ = v___x_870_;
v___y_832_ = v___y_856_;
v___y_833_ = v___y_857_;
v___y_834_ = v___y_859_;
v___y_835_ = v___y_860_;
v___y_836_ = v___y_861_;
v___y_837_ = v___y_862_;
v___y_838_ = v___y_867_;
v___y_839_ = v___y_863_;
v___y_840_ = v___y_864_;
v___y_841_ = v___y_866_;
v___y_842_ = v___y_865_;
v___y_843_ = v___x_871_;
goto v___jp_823_;
}
else
{
lean_object* v_val_872_; lean_object* v___x_873_; 
v_val_872_ = lean_ctor_get(v___y_853_, 0);
lean_inc(v_val_872_);
lean_dec_ref_known(v___y_853_, 1);
v___x_873_ = l_Lake_envToBool_x3f(v_val_872_);
v___y_824_ = v___y_848_;
v___y_825_ = v___y_849_;
v___y_826_ = v___y_850_;
v___y_827_ = v___y_852_;
v___y_828_ = v___x_869_;
v___y_829_ = v___y_854_;
v___y_830_ = v___y_855_;
v___y_831_ = v___x_870_;
v___y_832_ = v___y_856_;
v___y_833_ = v___y_857_;
v___y_834_ = v___y_859_;
v___y_835_ = v___y_860_;
v___y_836_ = v___y_861_;
v___y_837_ = v___y_862_;
v___y_838_ = v___y_867_;
v___y_839_ = v___y_863_;
v___y_840_ = v___y_864_;
v___y_841_ = v___y_866_;
v___y_842_ = v___y_865_;
v___y_843_ = v___x_873_;
goto v___jp_823_;
}
}
v___jp_874_:
{
uint8_t v___x_894_; 
v___x_894_ = 0;
v___y_848_ = v___y_875_;
v___y_849_ = v___y_876_;
v___y_850_ = v___y_877_;
v___y_851_ = v___y_878_;
v___y_852_ = v___y_879_;
v___y_853_ = v___y_880_;
v___y_854_ = v___y_881_;
v___y_855_ = v___y_882_;
v___y_856_ = v___y_883_;
v___y_857_ = v___y_884_;
v___y_858_ = v___y_885_;
v___y_859_ = v___y_886_;
v___y_860_ = v___y_887_;
v___y_861_ = v___y_888_;
v___y_862_ = v___y_889_;
v___y_863_ = v___y_890_;
v___y_864_ = v___y_891_;
v___y_865_ = v___y_893_;
v___y_866_ = v___y_892_;
v___y_867_ = v___x_894_;
goto v___jp_847_;
}
v___jp_895_:
{
if (lean_obj_tag(v_noCache_558_) == 0)
{
if (lean_obj_tag(v___y_906_) == 0)
{
v___y_875_ = v___y_896_;
v___y_876_ = v___y_897_;
v___y_877_ = v___y_898_;
v___y_878_ = v___y_899_;
v___y_879_ = v___y_900_;
v___y_880_ = v___y_901_;
v___y_881_ = v___y_902_;
v___y_882_ = v___y_903_;
v___y_883_ = v___y_904_;
v___y_884_ = v___y_905_;
v___y_885_ = v___y_907_;
v___y_886_ = v___y_908_;
v___y_887_ = v___y_909_;
v___y_888_ = v___y_910_;
v___y_889_ = v___y_911_;
v___y_890_ = v___y_912_;
v___y_891_ = v___y_913_;
v___y_892_ = v___y_915_;
v___y_893_ = v___y_914_;
goto v___jp_874_;
}
else
{
lean_object* v_val_916_; lean_object* v___x_917_; 
v_val_916_ = lean_ctor_get(v___y_906_, 0);
lean_inc(v_val_916_);
lean_dec_ref_known(v___y_906_, 1);
v___x_917_ = l_Lake_envToBool_x3f(v_val_916_);
if (lean_obj_tag(v___x_917_) == 0)
{
v___y_875_ = v___y_896_;
v___y_876_ = v___y_897_;
v___y_877_ = v___y_898_;
v___y_878_ = v___y_899_;
v___y_879_ = v___y_900_;
v___y_880_ = v___y_901_;
v___y_881_ = v___y_902_;
v___y_882_ = v___y_903_;
v___y_883_ = v___y_904_;
v___y_884_ = v___y_905_;
v___y_885_ = v___y_907_;
v___y_886_ = v___y_908_;
v___y_887_ = v___y_909_;
v___y_888_ = v___y_910_;
v___y_889_ = v___y_911_;
v___y_890_ = v___y_912_;
v___y_891_ = v___y_913_;
v___y_892_ = v___y_915_;
v___y_893_ = v___y_914_;
goto v___jp_874_;
}
else
{
lean_object* v_val_918_; uint8_t v___x_919_; 
v_val_918_ = lean_ctor_get(v___x_917_, 0);
lean_inc(v_val_918_);
lean_dec_ref_known(v___x_917_, 1);
v___x_919_ = lean_unbox(v_val_918_);
lean_dec(v_val_918_);
v___y_848_ = v___y_896_;
v___y_849_ = v___y_897_;
v___y_850_ = v___y_898_;
v___y_851_ = v___y_899_;
v___y_852_ = v___y_900_;
v___y_853_ = v___y_901_;
v___y_854_ = v___y_902_;
v___y_855_ = v___y_903_;
v___y_856_ = v___y_904_;
v___y_857_ = v___y_905_;
v___y_858_ = v___y_907_;
v___y_859_ = v___y_908_;
v___y_860_ = v___y_909_;
v___y_861_ = v___y_910_;
v___y_862_ = v___y_911_;
v___y_863_ = v___y_912_;
v___y_864_ = v___y_913_;
v___y_865_ = v___y_914_;
v___y_866_ = v___y_915_;
v___y_867_ = v___x_919_;
goto v___jp_847_;
}
}
}
else
{
lean_object* v_val_920_; uint8_t v___x_921_; 
lean_dec(v___y_906_);
v_val_920_ = lean_ctor_get(v_noCache_558_, 0);
v___x_921_ = lean_unbox(v_val_920_);
v___y_848_ = v___y_896_;
v___y_849_ = v___y_897_;
v___y_850_ = v___y_898_;
v___y_851_ = v___y_899_;
v___y_852_ = v___y_900_;
v___y_853_ = v___y_901_;
v___y_854_ = v___y_902_;
v___y_855_ = v___y_903_;
v___y_856_ = v___y_904_;
v___y_857_ = v___y_905_;
v___y_858_ = v___y_907_;
v___y_859_ = v___y_908_;
v___y_860_ = v___y_909_;
v___y_861_ = v___y_910_;
v___y_862_ = v___y_911_;
v___y_863_ = v___y_912_;
v___y_864_ = v___y_913_;
v___y_865_ = v___y_914_;
v___y_866_ = v___y_915_;
v___y_867_ = v___x_921_;
goto v___jp_847_;
}
}
v___jp_922_:
{
lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_927_ = ((lean_object*)(l_Lake_Env_compute___closed__4));
v___x_928_ = lean_io_getenv(v___x_927_);
v___x_929_ = ((lean_object*)(l_Lake_Env_compute___closed__5));
v___x_930_ = lean_io_getenv(v___x_929_);
v___x_931_ = ((lean_object*)(l_Lake_Env_compute___closed__6));
v___x_932_ = lean_io_getenv(v___x_931_);
v___x_933_ = ((lean_object*)(l_Lake_Env_compute___closed__7));
v___x_934_ = lean_io_getenv(v___x_933_);
v___x_935_ = ((lean_object*)(l_Lake_Env_compute___closed__8));
v___x_936_ = lean_io_getenv(v___x_935_);
v___x_937_ = ((lean_object*)(l_Lake_Env_compute___closed__9));
v___x_938_ = lean_io_getenv(v___x_937_);
v___x_939_ = ((lean_object*)(l_Lake_Env_compute___closed__10));
v___x_940_ = lean_io_getenv(v___x_939_);
v___x_941_ = ((lean_object*)(l_Lake_Env_compute___closed__11));
v___x_942_ = lean_io_getenv(v___x_941_);
v___x_943_ = ((lean_object*)(l_Lake_Env_compute___closed__12));
v___x_944_ = lean_io_getenv(v___x_943_);
v___x_945_ = ((lean_object*)(l_Lake_Env_compute___closed__13));
v___x_946_ = lean_io_getenv(v___x_945_);
v___x_947_ = ((lean_object*)(l_Lake_Env_compute___closed__14));
v___x_948_ = lean_io_getenv(v___x_947_);
v___x_949_ = ((lean_object*)(l_Lake_Env_compute___closed__15));
v___x_950_ = lean_io_getenv(v___x_949_);
v___x_951_ = ((lean_object*)(l_Lake_Env_compute___closed__16));
v___x_952_ = l_Lake_getSearchPath(v___x_951_);
v___x_953_ = ((lean_object*)(l_Lake_Env_compute___closed__17));
v___x_954_ = l_Lake_getSearchPath(v___x_953_);
v___x_955_ = l_Lake_sharedLibPathEnvVar;
v___x_956_ = l_Lake_getSearchPath(v___x_955_);
v___x_957_ = ((lean_object*)(l_Lake_Env_compute___closed__18));
v___x_958_ = l_Lake_getSearchPath(v___x_957_);
if (lean_obj_tag(v___x_950_) == 0)
{
lean_object* v___x_959_; 
v___x_959_ = ((lean_object*)(l_Lake_instInhabitedEnv_default___closed__0));
v___y_896_ = v___x_942_;
v___y_897_ = v___x_956_;
v___y_898_ = v___y_923_;
v___y_899_ = v___x_932_;
v___y_900_ = v_a_926_;
v___y_901_ = v___x_934_;
v___y_902_ = v___x_938_;
v___y_903_ = v___x_944_;
v___y_904_ = v___x_952_;
v___y_905_ = v___x_958_;
v___y_906_ = v___x_928_;
v___y_907_ = v___x_930_;
v___y_908_ = v___x_946_;
v___y_909_ = v___x_936_;
v___y_910_ = v___y_924_;
v___y_911_ = v___x_948_;
v___y_912_ = v___y_925_;
v___y_913_ = v___x_940_;
v___y_914_ = v___x_954_;
v___y_915_ = v___x_959_;
goto v___jp_895_;
}
else
{
lean_object* v_val_960_; 
v_val_960_ = lean_ctor_get(v___x_950_, 0);
lean_inc(v_val_960_);
lean_dec_ref_known(v___x_950_, 1);
v___y_896_ = v___x_942_;
v___y_897_ = v___x_956_;
v___y_898_ = v___y_923_;
v___y_899_ = v___x_932_;
v___y_900_ = v_a_926_;
v___y_901_ = v___x_934_;
v___y_902_ = v___x_938_;
v___y_903_ = v___x_944_;
v___y_904_ = v___x_952_;
v___y_905_ = v___x_958_;
v___y_906_ = v___x_928_;
v___y_907_ = v___x_930_;
v___y_908_ = v___x_946_;
v___y_909_ = v___x_936_;
v___y_910_ = v___y_924_;
v___y_911_ = v___x_948_;
v___y_912_ = v___y_925_;
v___y_913_ = v___x_940_;
v___y_914_ = v___x_954_;
v___y_915_ = v_val_960_;
goto v___jp_895_;
}
}
v___jp_961_:
{
lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; 
v___x_963_ = l_Lake_Env_computeToolchain();
v___x_964_ = l_Lake_getUserHome_x3f();
v___x_965_ = l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap();
if (lean_obj_tag(v___x_965_) == 0)
{
lean_object* v_a_966_; lean_object* v___x_967_; lean_object* v___x_968_; 
v_a_966_ = lean_ctor_get(v___x_965_, 0);
lean_inc(v_a_966_);
lean_dec_ref_known(v___x_965_, 1);
v___x_967_ = ((lean_object*)(l_Lake_Env_compute___closed__19));
v___x_968_ = lean_io_getenv(v___x_967_);
if (lean_obj_tag(v___x_968_) == 1)
{
lean_object* v_val_969_; lean_object* v___x_970_; 
lean_dec_ref(v_a_962_);
v_val_969_ = lean_ctor_get(v___x_968_, 0);
lean_inc(v_val_969_);
lean_dec_ref_known(v___x_968_, 1);
v___x_970_ = l___private_Lake_Config_Env_0__Lake_Env_compute_normalizeUrl(v_val_969_);
v___y_923_ = v___x_963_;
v___y_924_ = v___x_964_;
v___y_925_ = v_a_966_;
v_a_926_ = v___x_970_;
goto v___jp_922_;
}
else
{
lean_object* v___x_971_; lean_object* v___x_972_; 
lean_dec(v___x_968_);
v___x_971_ = ((lean_object*)(l_Lake_Env_compute___closed__20));
v___x_972_ = lean_string_append(v_a_962_, v___x_971_);
v___y_923_ = v___x_963_;
v___y_924_ = v___x_964_;
v___y_925_ = v_a_966_;
v_a_926_ = v___x_972_;
goto v___jp_922_;
}
}
else
{
lean_object* v_a_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_980_; 
lean_dec(v___x_964_);
lean_dec_ref(v___x_963_);
lean_dec_ref(v_a_962_);
lean_dec(v_elan_x3f_557_);
lean_dec_ref(v_lean_556_);
lean_dec_ref(v_lake_555_);
v_a_973_ = lean_ctor_get(v___x_965_, 0);
v_isSharedCheck_980_ = !lean_is_exclusive(v___x_965_);
if (v_isSharedCheck_980_ == 0)
{
v___x_975_ = v___x_965_;
v_isShared_976_ = v_isSharedCheck_980_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_a_973_);
lean_dec(v___x_965_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_980_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v___x_978_; 
if (v_isShared_976_ == 0)
{
v___x_978_ = v___x_975_;
goto v_reusejp_977_;
}
else
{
lean_object* v_reuseFailAlloc_979_; 
v_reuseFailAlloc_979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_979_, 0, v_a_973_);
v___x_978_ = v_reuseFailAlloc_979_;
goto v_reusejp_977_;
}
v_reusejp_977_:
{
return v___x_978_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_compute___boxed(lean_object* v_lake_986_, lean_object* v_lean_987_, lean_object* v_elan_x3f_988_, lean_object* v_noCache_989_, lean_object* v_a_990_){
_start:
{
lean_object* v_res_991_; 
v_res_991_ = l_Lake_Env_compute(v_lake_986_, v_lean_987_, v_elan_x3f_988_, v_noCache_989_);
lean_dec(v_noCache_989_);
return v_res_991_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_cacheToolchain(lean_object* v_env_992_){
_start:
{
lean_object* v_toolchain_993_; 
v_toolchain_993_ = lean_ctor_get(v_env_992_, 20);
lean_inc_ref(v_toolchain_993_);
return v_toolchain_993_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_cacheToolchain___boxed(lean_object* v_env_994_){
_start:
{
lean_object* v_res_995_; 
v_res_995_ = l_Lake_Env_cacheToolchain(v_env_994_);
lean_dec_ref(v_env_994_);
return v_res_995_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanGithash(lean_object* v_env_996_){
_start:
{
lean_object* v_lean_997_; lean_object* v_githashOverride_998_; lean_object* v___x_999_; lean_object* v___x_1000_; uint8_t v___x_1001_; 
v_lean_997_ = lean_ctor_get(v_env_996_, 1);
v_githashOverride_998_ = lean_ctor_get(v_env_996_, 4);
v___x_999_ = lean_string_utf8_byte_size(v_githashOverride_998_);
v___x_1000_ = lean_unsigned_to_nat(0u);
v___x_1001_ = lean_nat_dec_eq(v___x_999_, v___x_1000_);
if (v___x_1001_ == 0)
{
lean_inc_ref(v_githashOverride_998_);
return v_githashOverride_998_;
}
else
{
lean_object* v_githash_1002_; 
v_githash_1002_ = lean_ctor_get(v_lean_997_, 1);
lean_inc_ref(v_githash_1002_);
return v_githash_1002_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanGithash___boxed(lean_object* v_env_1003_){
_start:
{
lean_object* v_res_1004_; 
v_res_1004_ = l_Lake_Env_leanGithash(v_env_1003_);
lean_dec_ref(v_env_1003_);
return v_res_1004_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_path(lean_object* v_env_1005_){
_start:
{
lean_object* v_lake_1006_; lean_object* v_lean_1007_; lean_object* v_initPath_1008_; lean_object* v_binDir_1009_; lean_object* v_binDir_1010_; uint8_t v___x_1011_; 
v_lake_1006_ = lean_ctor_get(v_env_1005_, 0);
v_lean_1007_ = lean_ctor_get(v_env_1005_, 1);
v_initPath_1008_ = lean_ctor_get(v_env_1005_, 19);
v_binDir_1009_ = lean_ctor_get(v_lake_1006_, 2);
v_binDir_1010_ = lean_ctor_get(v_lean_1007_, 6);
v___x_1011_ = lean_string_dec_eq(v_binDir_1009_, v_binDir_1010_);
if (v___x_1011_ == 0)
{
lean_object* v___x_1012_; lean_object* v___x_1013_; 
lean_inc(v_initPath_1008_);
lean_inc_ref(v_binDir_1010_);
v___x_1012_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1012_, 0, v_binDir_1010_);
lean_ctor_set(v___x_1012_, 1, v_initPath_1008_);
lean_inc_ref(v_binDir_1009_);
v___x_1013_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1013_, 0, v_binDir_1009_);
lean_ctor_set(v___x_1013_, 1, v___x_1012_);
return v___x_1013_;
}
else
{
lean_object* v___x_1014_; 
lean_inc(v_initPath_1008_);
lean_inc_ref(v_binDir_1010_);
v___x_1014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1014_, 0, v_binDir_1010_);
lean_ctor_set(v___x_1014_, 1, v_initPath_1008_);
return v___x_1014_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_path___boxed(lean_object* v_env_1015_){
_start:
{
lean_object* v_res_1016_; 
v_res_1016_ = l_Lake_Env_path(v_env_1015_);
lean_dec_ref(v_env_1015_);
return v_res_1016_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanPath(lean_object* v_env_1017_){
_start:
{
lean_object* v_lake_1018_; lean_object* v_initLeanPath_1019_; lean_object* v_libDir_1020_; lean_object* v___x_1021_; 
v_lake_1018_ = lean_ctor_get(v_env_1017_, 0);
v_initLeanPath_1019_ = lean_ctor_get(v_env_1017_, 16);
v_libDir_1020_ = lean_ctor_get(v_lake_1018_, 3);
lean_inc(v_initLeanPath_1019_);
lean_inc_ref(v_libDir_1020_);
v___x_1021_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1021_, 0, v_libDir_1020_);
lean_ctor_set(v___x_1021_, 1, v_initLeanPath_1019_);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanPath___boxed(lean_object* v_env_1022_){
_start:
{
lean_object* v_res_1023_; 
v_res_1023_ = l_Lake_Env_leanPath(v_env_1022_);
lean_dec_ref(v_env_1022_);
return v_res_1023_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanSrcPath(lean_object* v_env_1024_){
_start:
{
lean_object* v_lake_1025_; lean_object* v_initLeanSrcPath_1026_; lean_object* v_srcDir_1027_; lean_object* v___x_1028_; 
v_lake_1025_ = lean_ctor_get(v_env_1024_, 0);
v_initLeanSrcPath_1026_ = lean_ctor_get(v_env_1024_, 17);
v_srcDir_1027_ = lean_ctor_get(v_lake_1025_, 1);
lean_inc(v_initLeanSrcPath_1026_);
lean_inc_ref(v_srcDir_1027_);
v___x_1028_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1028_, 0, v_srcDir_1027_);
lean_ctor_set(v___x_1028_, 1, v_initLeanSrcPath_1026_);
return v___x_1028_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanSrcPath___boxed(lean_object* v_env_1029_){
_start:
{
lean_object* v_res_1030_; 
v_res_1030_ = l_Lake_Env_leanSrcPath(v_env_1029_);
lean_dec_ref(v_env_1029_);
return v_res_1030_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_sharedLibPath(lean_object* v_env_1031_){
_start:
{
lean_object* v_lean_1032_; lean_object* v_initSharedLibPath_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; 
v_lean_1032_ = lean_ctor_get(v_env_1031_, 1);
lean_inc_ref(v_lean_1032_);
v_initSharedLibPath_1033_ = lean_ctor_get(v_env_1031_, 18);
lean_inc(v_initSharedLibPath_1033_);
lean_dec_ref(v_env_1031_);
v___x_1034_ = l_Lake_LeanInstall_sharedLibPath(v_lean_1032_);
lean_dec_ref(v_lean_1032_);
v___x_1035_ = l_List_appendTR___redArg(v___x_1034_, v_initSharedLibPath_1033_);
return v___x_1035_;
}
}
static lean_object* _init_l_Lake_Env_noToolchainVars___closed__14(void){
_start:
{
lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; 
v___x_1066_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__0));
v___x_1067_ = lean_unsigned_to_nat(9u);
v___x_1068_ = lean_mk_empty_array_with_capacity(v___x_1067_);
v___x_1069_ = lean_array_push(v___x_1068_, v___x_1066_);
return v___x_1069_;
}
}
static lean_object* _init_l_Lake_Env_noToolchainVars___closed__15(void){
_start:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1070_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__2));
v___x_1071_ = lean_obj_once(&l_Lake_Env_noToolchainVars___closed__14, &l_Lake_Env_noToolchainVars___closed__14_once, _init_l_Lake_Env_noToolchainVars___closed__14);
v___x_1072_ = lean_array_push(v___x_1071_, v___x_1070_);
return v___x_1072_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_noToolchainVars(lean_object* v_env_1075_){
_start:
{
uint8_t v_noSystemCache_1076_; lean_object* v_lakeSystemCache_x3f_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___y_1081_; 
v_noSystemCache_1076_ = lean_ctor_get_uint8(v_env_1075_, sizeof(void*)*21 + 3);
v_lakeSystemCache_x3f_1077_ = lean_ctor_get(v_env_1075_, 9);
lean_inc(v_lakeSystemCache_x3f_1077_);
lean_dec_ref(v_env_1075_);
v___x_1078_ = lean_box(0);
v___x_1079_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0));
if (v_noSystemCache_1076_ == 0)
{
if (lean_obj_tag(v_lakeSystemCache_x3f_1077_) == 0)
{
v___y_1081_ = v___x_1078_;
goto v___jp_1080_;
}
else
{
lean_object* v_val_1097_; lean_object* v___x_1099_; uint8_t v_isShared_1100_; uint8_t v_isSharedCheck_1104_; 
v_val_1097_ = lean_ctor_get(v_lakeSystemCache_x3f_1077_, 0);
v_isSharedCheck_1104_ = !lean_is_exclusive(v_lakeSystemCache_x3f_1077_);
if (v_isSharedCheck_1104_ == 0)
{
v___x_1099_ = v_lakeSystemCache_x3f_1077_;
v_isShared_1100_ = v_isSharedCheck_1104_;
goto v_resetjp_1098_;
}
else
{
lean_inc(v_val_1097_);
lean_dec(v_lakeSystemCache_x3f_1077_);
v___x_1099_ = lean_box(0);
v_isShared_1100_ = v_isSharedCheck_1104_;
goto v_resetjp_1098_;
}
v_resetjp_1098_:
{
lean_object* v___x_1102_; 
if (v_isShared_1100_ == 0)
{
v___x_1102_ = v___x_1099_;
goto v_reusejp_1101_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v_val_1097_);
v___x_1102_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1101_;
}
v_reusejp_1101_:
{
v___y_1081_ = v___x_1102_;
goto v___jp_1080_;
}
}
}
}
else
{
lean_object* v___x_1105_; 
lean_dec(v_lakeSystemCache_x3f_1077_);
v___x_1105_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__16));
v___y_1081_ = v___x_1105_;
goto v___jp_1080_;
}
v___jp_1080_:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; 
v___x_1082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1082_, 0, v___x_1079_);
lean_ctor_set(v___x_1082_, 1, v___y_1081_);
v___x_1083_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__4));
v___x_1084_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__6));
v___x_1085_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__8));
v___x_1086_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__9));
v___x_1087_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__11));
v___x_1088_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__13));
v___x_1089_ = lean_obj_once(&l_Lake_Env_noToolchainVars___closed__15, &l_Lake_Env_noToolchainVars___closed__15_once, _init_l_Lake_Env_noToolchainVars___closed__15);
v___x_1090_ = lean_array_push(v___x_1089_, v___x_1082_);
v___x_1091_ = lean_array_push(v___x_1090_, v___x_1083_);
v___x_1092_ = lean_array_push(v___x_1091_, v___x_1084_);
v___x_1093_ = lean_array_push(v___x_1092_, v___x_1085_);
v___x_1094_ = lean_array_push(v___x_1093_, v___x_1086_);
v___x_1095_ = lean_array_push(v___x_1094_, v___x_1087_);
v___x_1096_ = lean_array_push(v___x_1095_, v___x_1088_);
return v___x_1096_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_1106_){
_start:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; 
v___x_1107_ = lean_box(1);
v___x_1108_ = lean_panic_fn_borrowed(v___x_1107_, v_msg_1106_);
return v___x_1108_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; 
v___x_1112_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__2));
v___x_1113_ = lean_unsigned_to_nat(35u);
v___x_1114_ = lean_unsigned_to_nat(182u);
v___x_1115_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__1));
v___x_1116_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0));
v___x_1117_ = l_mkPanicMessageWithDecl(v___x_1116_, v___x_1115_, v___x_1114_, v___x_1113_, v___x_1112_);
return v___x_1117_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; 
v___x_1118_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__2));
v___x_1119_ = lean_unsigned_to_nat(21u);
v___x_1120_ = lean_unsigned_to_nat(183u);
v___x_1121_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__1));
v___x_1122_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0));
v___x_1123_ = l_mkPanicMessageWithDecl(v___x_1122_, v___x_1121_, v___x_1120_, v___x_1119_, v___x_1118_);
return v___x_1123_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1126_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__6));
v___x_1127_ = lean_unsigned_to_nat(35u);
v___x_1128_ = lean_unsigned_to_nat(276u);
v___x_1129_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__5));
v___x_1130_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0));
v___x_1131_ = l_mkPanicMessageWithDecl(v___x_1130_, v___x_1129_, v___x_1128_, v___x_1127_, v___x_1126_);
return v___x_1131_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; 
v___x_1132_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__6));
v___x_1133_ = lean_unsigned_to_nat(21u);
v___x_1134_ = lean_unsigned_to_nat(277u);
v___x_1135_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__5));
v___x_1136_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__0));
v___x_1137_ = l_mkPanicMessageWithDecl(v___x_1136_, v___x_1135_, v___x_1134_, v___x_1133_, v___x_1132_);
return v___x_1137_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(lean_object* v_k_1138_, lean_object* v_v_1139_, lean_object* v_t_1140_){
_start:
{
if (lean_obj_tag(v_t_1140_) == 0)
{
lean_object* v_size_1141_; lean_object* v_k_1142_; lean_object* v_v_1143_; lean_object* v_l_1144_; lean_object* v_r_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1501_; 
v_size_1141_ = lean_ctor_get(v_t_1140_, 0);
v_k_1142_ = lean_ctor_get(v_t_1140_, 1);
v_v_1143_ = lean_ctor_get(v_t_1140_, 2);
v_l_1144_ = lean_ctor_get(v_t_1140_, 3);
v_r_1145_ = lean_ctor_get(v_t_1140_, 4);
v_isSharedCheck_1501_ = !lean_is_exclusive(v_t_1140_);
if (v_isSharedCheck_1501_ == 0)
{
v___x_1147_ = v_t_1140_;
v_isShared_1148_ = v_isSharedCheck_1501_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_r_1145_);
lean_inc(v_l_1144_);
lean_inc(v_v_1143_);
lean_inc(v_k_1142_);
lean_inc(v_size_1141_);
lean_dec(v_t_1140_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1501_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
uint8_t v___x_1149_; 
v___x_1149_ = lean_string_compare(v_k_1138_, v_k_1142_);
switch(v___x_1149_)
{
case 0:
{
lean_object* v___x_1150_; 
lean_dec(v_size_1141_);
v___x_1150_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(v_k_1138_, v_v_1139_, v_l_1144_);
if (lean_obj_tag(v_r_1145_) == 0)
{
if (lean_obj_tag(v___x_1150_) == 0)
{
lean_object* v_size_1151_; lean_object* v_size_1152_; lean_object* v_k_1153_; lean_object* v_v_1154_; lean_object* v_l_1155_; lean_object* v_r_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; uint8_t v___x_1159_; 
v_size_1151_ = lean_ctor_get(v_r_1145_, 0);
v_size_1152_ = lean_ctor_get(v___x_1150_, 0);
v_k_1153_ = lean_ctor_get(v___x_1150_, 1);
v_v_1154_ = lean_ctor_get(v___x_1150_, 2);
v_l_1155_ = lean_ctor_get(v___x_1150_, 3);
v_r_1156_ = lean_ctor_get(v___x_1150_, 4);
lean_inc(v_r_1156_);
v___x_1157_ = lean_unsigned_to_nat(3u);
v___x_1158_ = lean_nat_mul(v___x_1157_, v_size_1151_);
v___x_1159_ = lean_nat_dec_lt(v___x_1158_, v_size_1152_);
lean_dec(v___x_1158_);
if (v___x_1159_ == 0)
{
lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1164_; 
lean_dec(v_r_1156_);
v___x_1160_ = lean_unsigned_to_nat(1u);
v___x_1161_ = lean_nat_add(v___x_1160_, v_size_1152_);
v___x_1162_ = lean_nat_add(v___x_1161_, v_size_1151_);
lean_dec(v___x_1161_);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 3, v___x_1150_);
lean_ctor_set(v___x_1147_, 0, v___x_1162_);
v___x_1164_ = v___x_1147_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1165_; 
v_reuseFailAlloc_1165_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1165_, 0, v___x_1162_);
lean_ctor_set(v_reuseFailAlloc_1165_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1165_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1165_, 3, v___x_1150_);
lean_ctor_set(v_reuseFailAlloc_1165_, 4, v_r_1145_);
v___x_1164_ = v_reuseFailAlloc_1165_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
return v___x_1164_;
}
}
else
{
lean_object* v___x_1167_; uint8_t v_isShared_1168_; uint8_t v_isSharedCheck_1237_; 
lean_inc(v_l_1155_);
lean_inc(v_v_1154_);
lean_inc(v_k_1153_);
lean_inc(v_size_1152_);
v_isSharedCheck_1237_ = !lean_is_exclusive(v___x_1150_);
if (v_isSharedCheck_1237_ == 0)
{
lean_object* v_unused_1238_; lean_object* v_unused_1239_; lean_object* v_unused_1240_; lean_object* v_unused_1241_; lean_object* v_unused_1242_; 
v_unused_1238_ = lean_ctor_get(v___x_1150_, 4);
lean_dec(v_unused_1238_);
v_unused_1239_ = lean_ctor_get(v___x_1150_, 3);
lean_dec(v_unused_1239_);
v_unused_1240_ = lean_ctor_get(v___x_1150_, 2);
lean_dec(v_unused_1240_);
v_unused_1241_ = lean_ctor_get(v___x_1150_, 1);
lean_dec(v_unused_1241_);
v_unused_1242_ = lean_ctor_get(v___x_1150_, 0);
lean_dec(v_unused_1242_);
v___x_1167_ = v___x_1150_;
v_isShared_1168_ = v_isSharedCheck_1237_;
goto v_resetjp_1166_;
}
else
{
lean_dec(v___x_1150_);
v___x_1167_ = lean_box(0);
v_isShared_1168_ = v_isSharedCheck_1237_;
goto v_resetjp_1166_;
}
v_resetjp_1166_:
{
if (lean_obj_tag(v_l_1155_) == 0)
{
if (lean_obj_tag(v_r_1156_) == 0)
{
lean_object* v_size_1169_; lean_object* v_size_1170_; lean_object* v_k_1171_; lean_object* v_v_1172_; lean_object* v_l_1173_; lean_object* v_r_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; uint8_t v___x_1177_; 
v_size_1169_ = lean_ctor_get(v_l_1155_, 0);
v_size_1170_ = lean_ctor_get(v_r_1156_, 0);
v_k_1171_ = lean_ctor_get(v_r_1156_, 1);
v_v_1172_ = lean_ctor_get(v_r_1156_, 2);
v_l_1173_ = lean_ctor_get(v_r_1156_, 3);
v_r_1174_ = lean_ctor_get(v_r_1156_, 4);
v___x_1175_ = lean_unsigned_to_nat(2u);
v___x_1176_ = lean_nat_mul(v___x_1175_, v_size_1169_);
v___x_1177_ = lean_nat_dec_lt(v_size_1170_, v___x_1176_);
lean_dec(v___x_1176_);
if (v___x_1177_ == 0)
{
lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1207_; 
lean_inc(v_r_1174_);
lean_inc(v_l_1173_);
lean_inc(v_v_1172_);
lean_inc(v_k_1171_);
v_isSharedCheck_1207_ = !lean_is_exclusive(v_r_1156_);
if (v_isSharedCheck_1207_ == 0)
{
lean_object* v_unused_1208_; lean_object* v_unused_1209_; lean_object* v_unused_1210_; lean_object* v_unused_1211_; lean_object* v_unused_1212_; 
v_unused_1208_ = lean_ctor_get(v_r_1156_, 4);
lean_dec(v_unused_1208_);
v_unused_1209_ = lean_ctor_get(v_r_1156_, 3);
lean_dec(v_unused_1209_);
v_unused_1210_ = lean_ctor_get(v_r_1156_, 2);
lean_dec(v_unused_1210_);
v_unused_1211_ = lean_ctor_get(v_r_1156_, 1);
lean_dec(v_unused_1211_);
v_unused_1212_ = lean_ctor_get(v_r_1156_, 0);
lean_dec(v_unused_1212_);
v___x_1179_ = v_r_1156_;
v_isShared_1180_ = v_isSharedCheck_1207_;
goto v_resetjp_1178_;
}
else
{
lean_dec(v_r_1156_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1207_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___y_1185_; lean_object* v___y_1186_; lean_object* v___y_1187_; lean_object* v___x_1195_; lean_object* v___y_1197_; 
v___x_1181_ = lean_unsigned_to_nat(1u);
v___x_1182_ = lean_nat_add(v___x_1181_, v_size_1152_);
lean_dec(v_size_1152_);
v___x_1183_ = lean_nat_add(v___x_1182_, v_size_1151_);
lean_dec(v___x_1182_);
v___x_1195_ = lean_nat_add(v___x_1181_, v_size_1169_);
if (lean_obj_tag(v_l_1173_) == 0)
{
lean_object* v_size_1205_; 
v_size_1205_ = lean_ctor_get(v_l_1173_, 0);
lean_inc(v_size_1205_);
v___y_1197_ = v_size_1205_;
goto v___jp_1196_;
}
else
{
lean_object* v___x_1206_; 
v___x_1206_ = lean_unsigned_to_nat(0u);
v___y_1197_ = v___x_1206_;
goto v___jp_1196_;
}
v___jp_1184_:
{
lean_object* v___x_1188_; lean_object* v___x_1190_; 
v___x_1188_ = lean_nat_add(v___y_1186_, v___y_1187_);
lean_dec(v___y_1187_);
lean_dec(v___y_1186_);
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 4, v_r_1145_);
lean_ctor_set(v___x_1179_, 3, v_r_1174_);
lean_ctor_set(v___x_1179_, 2, v_v_1143_);
lean_ctor_set(v___x_1179_, 1, v_k_1142_);
lean_ctor_set(v___x_1179_, 0, v___x_1188_);
v___x_1190_ = v___x_1179_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1194_; 
v_reuseFailAlloc_1194_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1194_, 0, v___x_1188_);
lean_ctor_set(v_reuseFailAlloc_1194_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1194_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1194_, 3, v_r_1174_);
lean_ctor_set(v_reuseFailAlloc_1194_, 4, v_r_1145_);
v___x_1190_ = v_reuseFailAlloc_1194_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
lean_object* v___x_1192_; 
if (v_isShared_1168_ == 0)
{
lean_ctor_set(v___x_1167_, 4, v___x_1190_);
lean_ctor_set(v___x_1167_, 3, v___y_1185_);
lean_ctor_set(v___x_1167_, 2, v_v_1172_);
lean_ctor_set(v___x_1167_, 1, v_k_1171_);
lean_ctor_set(v___x_1167_, 0, v___x_1183_);
v___x_1192_ = v___x_1167_;
goto v_reusejp_1191_;
}
else
{
lean_object* v_reuseFailAlloc_1193_; 
v_reuseFailAlloc_1193_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1193_, 0, v___x_1183_);
lean_ctor_set(v_reuseFailAlloc_1193_, 1, v_k_1171_);
lean_ctor_set(v_reuseFailAlloc_1193_, 2, v_v_1172_);
lean_ctor_set(v_reuseFailAlloc_1193_, 3, v___y_1185_);
lean_ctor_set(v_reuseFailAlloc_1193_, 4, v___x_1190_);
v___x_1192_ = v_reuseFailAlloc_1193_;
goto v_reusejp_1191_;
}
v_reusejp_1191_:
{
return v___x_1192_;
}
}
}
v___jp_1196_:
{
lean_object* v___x_1198_; lean_object* v___x_1200_; 
v___x_1198_ = lean_nat_add(v___x_1195_, v___y_1197_);
lean_dec(v___y_1197_);
lean_dec(v___x_1195_);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 4, v_l_1173_);
lean_ctor_set(v___x_1147_, 3, v_l_1155_);
lean_ctor_set(v___x_1147_, 2, v_v_1154_);
lean_ctor_set(v___x_1147_, 1, v_k_1153_);
lean_ctor_set(v___x_1147_, 0, v___x_1198_);
v___x_1200_ = v___x_1147_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v___x_1198_);
lean_ctor_set(v_reuseFailAlloc_1204_, 1, v_k_1153_);
lean_ctor_set(v_reuseFailAlloc_1204_, 2, v_v_1154_);
lean_ctor_set(v_reuseFailAlloc_1204_, 3, v_l_1155_);
lean_ctor_set(v_reuseFailAlloc_1204_, 4, v_l_1173_);
v___x_1200_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
lean_object* v___x_1201_; 
v___x_1201_ = lean_nat_add(v___x_1181_, v_size_1151_);
if (lean_obj_tag(v_r_1174_) == 0)
{
lean_object* v_size_1202_; 
v_size_1202_ = lean_ctor_get(v_r_1174_, 0);
lean_inc(v_size_1202_);
v___y_1185_ = v___x_1200_;
v___y_1186_ = v___x_1201_;
v___y_1187_ = v_size_1202_;
goto v___jp_1184_;
}
else
{
lean_object* v___x_1203_; 
v___x_1203_ = lean_unsigned_to_nat(0u);
v___y_1185_ = v___x_1200_;
v___y_1186_ = v___x_1201_;
v___y_1187_ = v___x_1203_;
goto v___jp_1184_;
}
}
}
}
}
else
{
lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1219_; 
lean_del_object(v___x_1147_);
v___x_1213_ = lean_unsigned_to_nat(1u);
v___x_1214_ = lean_nat_add(v___x_1213_, v_size_1152_);
lean_dec(v_size_1152_);
v___x_1215_ = lean_nat_add(v___x_1214_, v_size_1151_);
lean_dec(v___x_1214_);
v___x_1216_ = lean_nat_add(v___x_1213_, v_size_1151_);
v___x_1217_ = lean_nat_add(v___x_1216_, v_size_1170_);
lean_dec(v___x_1216_);
lean_inc_ref(v_r_1145_);
if (v_isShared_1168_ == 0)
{
lean_ctor_set(v___x_1167_, 4, v_r_1145_);
lean_ctor_set(v___x_1167_, 3, v_r_1156_);
lean_ctor_set(v___x_1167_, 2, v_v_1143_);
lean_ctor_set(v___x_1167_, 1, v_k_1142_);
lean_ctor_set(v___x_1167_, 0, v___x_1217_);
v___x_1219_ = v___x_1167_;
goto v_reusejp_1218_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v___x_1217_);
lean_ctor_set(v_reuseFailAlloc_1232_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1232_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1232_, 3, v_r_1156_);
lean_ctor_set(v_reuseFailAlloc_1232_, 4, v_r_1145_);
v___x_1219_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1218_;
}
v_reusejp_1218_:
{
lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1226_; 
v_isSharedCheck_1226_ = !lean_is_exclusive(v_r_1145_);
if (v_isSharedCheck_1226_ == 0)
{
lean_object* v_unused_1227_; lean_object* v_unused_1228_; lean_object* v_unused_1229_; lean_object* v_unused_1230_; lean_object* v_unused_1231_; 
v_unused_1227_ = lean_ctor_get(v_r_1145_, 4);
lean_dec(v_unused_1227_);
v_unused_1228_ = lean_ctor_get(v_r_1145_, 3);
lean_dec(v_unused_1228_);
v_unused_1229_ = lean_ctor_get(v_r_1145_, 2);
lean_dec(v_unused_1229_);
v_unused_1230_ = lean_ctor_get(v_r_1145_, 1);
lean_dec(v_unused_1230_);
v_unused_1231_ = lean_ctor_get(v_r_1145_, 0);
lean_dec(v_unused_1231_);
v___x_1221_ = v_r_1145_;
v_isShared_1222_ = v_isSharedCheck_1226_;
goto v_resetjp_1220_;
}
else
{
lean_dec(v_r_1145_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1226_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v___x_1224_; 
if (v_isShared_1222_ == 0)
{
lean_ctor_set(v___x_1221_, 4, v___x_1219_);
lean_ctor_set(v___x_1221_, 3, v_l_1155_);
lean_ctor_set(v___x_1221_, 2, v_v_1154_);
lean_ctor_set(v___x_1221_, 1, v_k_1153_);
lean_ctor_set(v___x_1221_, 0, v___x_1215_);
v___x_1224_ = v___x_1221_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v___x_1215_);
lean_ctor_set(v_reuseFailAlloc_1225_, 1, v_k_1153_);
lean_ctor_set(v_reuseFailAlloc_1225_, 2, v_v_1154_);
lean_ctor_set(v_reuseFailAlloc_1225_, 3, v_l_1155_);
lean_ctor_set(v_reuseFailAlloc_1225_, 4, v___x_1219_);
v___x_1224_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
return v___x_1224_;
}
}
}
}
}
else
{
lean_object* v___x_1233_; lean_object* v___x_1234_; 
lean_dec_ref_known(v_l_1155_, 5);
lean_del_object(v___x_1167_);
lean_dec(v_v_1154_);
lean_dec(v_k_1153_);
lean_dec(v_size_1152_);
lean_dec_ref_known(v_r_1145_, 5);
lean_del_object(v___x_1147_);
lean_dec(v_v_1143_);
lean_dec(v_k_1142_);
v___x_1233_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__3);
v___x_1234_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v___x_1233_);
return v___x_1234_;
}
}
else
{
lean_object* v___x_1235_; lean_object* v___x_1236_; 
lean_del_object(v___x_1167_);
lean_dec(v_r_1156_);
lean_dec(v_v_1154_);
lean_dec(v_k_1153_);
lean_dec(v_size_1152_);
lean_dec_ref_known(v_r_1145_, 5);
lean_del_object(v___x_1147_);
lean_dec(v_v_1143_);
lean_dec(v_k_1142_);
v___x_1235_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__4);
v___x_1236_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v___x_1235_);
return v___x_1236_;
}
}
}
}
else
{
lean_object* v_size_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1247_; 
v_size_1243_ = lean_ctor_get(v_r_1145_, 0);
v___x_1244_ = lean_unsigned_to_nat(1u);
v___x_1245_ = lean_nat_add(v___x_1244_, v_size_1243_);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 3, v___x_1150_);
lean_ctor_set(v___x_1147_, 0, v___x_1245_);
v___x_1247_ = v___x_1147_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v___x_1245_);
lean_ctor_set(v_reuseFailAlloc_1248_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1248_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1248_, 3, v___x_1150_);
lean_ctor_set(v_reuseFailAlloc_1248_, 4, v_r_1145_);
v___x_1247_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
return v___x_1247_;
}
}
}
else
{
if (lean_obj_tag(v___x_1150_) == 0)
{
lean_object* v_l_1249_; 
v_l_1249_ = lean_ctor_get(v___x_1150_, 3);
if (lean_obj_tag(v_l_1249_) == 0)
{
lean_object* v_r_1250_; 
lean_inc_ref(v_l_1249_);
v_r_1250_ = lean_ctor_get(v___x_1150_, 4);
lean_inc(v_r_1250_);
if (lean_obj_tag(v_r_1250_) == 0)
{
lean_object* v_size_1251_; lean_object* v_k_1252_; lean_object* v_v_1253_; lean_object* v___x_1255_; uint8_t v_isShared_1256_; uint8_t v_isSharedCheck_1267_; 
v_size_1251_ = lean_ctor_get(v___x_1150_, 0);
v_k_1252_ = lean_ctor_get(v___x_1150_, 1);
v_v_1253_ = lean_ctor_get(v___x_1150_, 2);
v_isSharedCheck_1267_ = !lean_is_exclusive(v___x_1150_);
if (v_isSharedCheck_1267_ == 0)
{
lean_object* v_unused_1268_; lean_object* v_unused_1269_; 
v_unused_1268_ = lean_ctor_get(v___x_1150_, 4);
lean_dec(v_unused_1268_);
v_unused_1269_ = lean_ctor_get(v___x_1150_, 3);
lean_dec(v_unused_1269_);
v___x_1255_ = v___x_1150_;
v_isShared_1256_ = v_isSharedCheck_1267_;
goto v_resetjp_1254_;
}
else
{
lean_inc(v_v_1253_);
lean_inc(v_k_1252_);
lean_inc(v_size_1251_);
lean_dec(v___x_1150_);
v___x_1255_ = lean_box(0);
v_isShared_1256_ = v_isSharedCheck_1267_;
goto v_resetjp_1254_;
}
v_resetjp_1254_:
{
lean_object* v_size_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1262_; 
v_size_1257_ = lean_ctor_get(v_r_1250_, 0);
v___x_1258_ = lean_unsigned_to_nat(1u);
v___x_1259_ = lean_nat_add(v___x_1258_, v_size_1251_);
lean_dec(v_size_1251_);
v___x_1260_ = lean_nat_add(v___x_1258_, v_size_1257_);
if (v_isShared_1256_ == 0)
{
lean_ctor_set(v___x_1255_, 4, v_r_1145_);
lean_ctor_set(v___x_1255_, 3, v_r_1250_);
lean_ctor_set(v___x_1255_, 2, v_v_1143_);
lean_ctor_set(v___x_1255_, 1, v_k_1142_);
lean_ctor_set(v___x_1255_, 0, v___x_1260_);
v___x_1262_ = v___x_1255_;
goto v_reusejp_1261_;
}
else
{
lean_object* v_reuseFailAlloc_1266_; 
v_reuseFailAlloc_1266_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1266_, 0, v___x_1260_);
lean_ctor_set(v_reuseFailAlloc_1266_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1266_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1266_, 3, v_r_1250_);
lean_ctor_set(v_reuseFailAlloc_1266_, 4, v_r_1145_);
v___x_1262_ = v_reuseFailAlloc_1266_;
goto v_reusejp_1261_;
}
v_reusejp_1261_:
{
lean_object* v___x_1264_; 
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 4, v___x_1262_);
lean_ctor_set(v___x_1147_, 3, v_l_1249_);
lean_ctor_set(v___x_1147_, 2, v_v_1253_);
lean_ctor_set(v___x_1147_, 1, v_k_1252_);
lean_ctor_set(v___x_1147_, 0, v___x_1259_);
v___x_1264_ = v___x_1147_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v___x_1259_);
lean_ctor_set(v_reuseFailAlloc_1265_, 1, v_k_1252_);
lean_ctor_set(v_reuseFailAlloc_1265_, 2, v_v_1253_);
lean_ctor_set(v_reuseFailAlloc_1265_, 3, v_l_1249_);
lean_ctor_set(v_reuseFailAlloc_1265_, 4, v___x_1262_);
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
lean_object* v_k_1270_; lean_object* v_v_1271_; lean_object* v___x_1273_; uint8_t v_isShared_1274_; uint8_t v_isSharedCheck_1283_; 
v_k_1270_ = lean_ctor_get(v___x_1150_, 1);
v_v_1271_ = lean_ctor_get(v___x_1150_, 2);
v_isSharedCheck_1283_ = !lean_is_exclusive(v___x_1150_);
if (v_isSharedCheck_1283_ == 0)
{
lean_object* v_unused_1284_; lean_object* v_unused_1285_; lean_object* v_unused_1286_; 
v_unused_1284_ = lean_ctor_get(v___x_1150_, 4);
lean_dec(v_unused_1284_);
v_unused_1285_ = lean_ctor_get(v___x_1150_, 3);
lean_dec(v_unused_1285_);
v_unused_1286_ = lean_ctor_get(v___x_1150_, 0);
lean_dec(v_unused_1286_);
v___x_1273_ = v___x_1150_;
v_isShared_1274_ = v_isSharedCheck_1283_;
goto v_resetjp_1272_;
}
else
{
lean_inc(v_v_1271_);
lean_inc(v_k_1270_);
lean_dec(v___x_1150_);
v___x_1273_ = lean_box(0);
v_isShared_1274_ = v_isSharedCheck_1283_;
goto v_resetjp_1272_;
}
v_resetjp_1272_:
{
lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1278_; 
v___x_1275_ = lean_unsigned_to_nat(3u);
v___x_1276_ = lean_unsigned_to_nat(1u);
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 3, v_r_1250_);
lean_ctor_set(v___x_1273_, 2, v_v_1143_);
lean_ctor_set(v___x_1273_, 1, v_k_1142_);
lean_ctor_set(v___x_1273_, 0, v___x_1276_);
v___x_1278_ = v___x_1273_;
goto v_reusejp_1277_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v___x_1276_);
lean_ctor_set(v_reuseFailAlloc_1282_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1282_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1282_, 3, v_r_1250_);
lean_ctor_set(v_reuseFailAlloc_1282_, 4, v_r_1250_);
v___x_1278_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1277_;
}
v_reusejp_1277_:
{
lean_object* v___x_1280_; 
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 4, v___x_1278_);
lean_ctor_set(v___x_1147_, 3, v_l_1249_);
lean_ctor_set(v___x_1147_, 2, v_v_1271_);
lean_ctor_set(v___x_1147_, 1, v_k_1270_);
lean_ctor_set(v___x_1147_, 0, v___x_1275_);
v___x_1280_ = v___x_1147_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1281_; 
v_reuseFailAlloc_1281_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1281_, 0, v___x_1275_);
lean_ctor_set(v_reuseFailAlloc_1281_, 1, v_k_1270_);
lean_ctor_set(v_reuseFailAlloc_1281_, 2, v_v_1271_);
lean_ctor_set(v_reuseFailAlloc_1281_, 3, v_l_1249_);
lean_ctor_set(v_reuseFailAlloc_1281_, 4, v___x_1278_);
v___x_1280_ = v_reuseFailAlloc_1281_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
return v___x_1280_;
}
}
}
}
}
else
{
lean_object* v_r_1287_; 
v_r_1287_ = lean_ctor_get(v___x_1150_, 4);
lean_inc(v_r_1287_);
if (lean_obj_tag(v_r_1287_) == 0)
{
lean_object* v_k_1288_; lean_object* v_v_1289_; lean_object* v___x_1291_; uint8_t v_isShared_1292_; uint8_t v_isSharedCheck_1313_; 
lean_inc(v_l_1249_);
v_k_1288_ = lean_ctor_get(v___x_1150_, 1);
v_v_1289_ = lean_ctor_get(v___x_1150_, 2);
v_isSharedCheck_1313_ = !lean_is_exclusive(v___x_1150_);
if (v_isSharedCheck_1313_ == 0)
{
lean_object* v_unused_1314_; lean_object* v_unused_1315_; lean_object* v_unused_1316_; 
v_unused_1314_ = lean_ctor_get(v___x_1150_, 4);
lean_dec(v_unused_1314_);
v_unused_1315_ = lean_ctor_get(v___x_1150_, 3);
lean_dec(v_unused_1315_);
v_unused_1316_ = lean_ctor_get(v___x_1150_, 0);
lean_dec(v_unused_1316_);
v___x_1291_ = v___x_1150_;
v_isShared_1292_ = v_isSharedCheck_1313_;
goto v_resetjp_1290_;
}
else
{
lean_inc(v_v_1289_);
lean_inc(v_k_1288_);
lean_dec(v___x_1150_);
v___x_1291_ = lean_box(0);
v_isShared_1292_ = v_isSharedCheck_1313_;
goto v_resetjp_1290_;
}
v_resetjp_1290_:
{
lean_object* v_k_1293_; lean_object* v_v_1294_; lean_object* v___x_1296_; uint8_t v_isShared_1297_; uint8_t v_isSharedCheck_1309_; 
v_k_1293_ = lean_ctor_get(v_r_1287_, 1);
v_v_1294_ = lean_ctor_get(v_r_1287_, 2);
v_isSharedCheck_1309_ = !lean_is_exclusive(v_r_1287_);
if (v_isSharedCheck_1309_ == 0)
{
lean_object* v_unused_1310_; lean_object* v_unused_1311_; lean_object* v_unused_1312_; 
v_unused_1310_ = lean_ctor_get(v_r_1287_, 4);
lean_dec(v_unused_1310_);
v_unused_1311_ = lean_ctor_get(v_r_1287_, 3);
lean_dec(v_unused_1311_);
v_unused_1312_ = lean_ctor_get(v_r_1287_, 0);
lean_dec(v_unused_1312_);
v___x_1296_ = v_r_1287_;
v_isShared_1297_ = v_isSharedCheck_1309_;
goto v_resetjp_1295_;
}
else
{
lean_inc(v_v_1294_);
lean_inc(v_k_1293_);
lean_dec(v_r_1287_);
v___x_1296_ = lean_box(0);
v_isShared_1297_ = v_isSharedCheck_1309_;
goto v_resetjp_1295_;
}
v_resetjp_1295_:
{
lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1301_; 
v___x_1298_ = lean_unsigned_to_nat(3u);
v___x_1299_ = lean_unsigned_to_nat(1u);
if (v_isShared_1297_ == 0)
{
lean_ctor_set(v___x_1296_, 4, v_l_1249_);
lean_ctor_set(v___x_1296_, 3, v_l_1249_);
lean_ctor_set(v___x_1296_, 2, v_v_1289_);
lean_ctor_set(v___x_1296_, 1, v_k_1288_);
lean_ctor_set(v___x_1296_, 0, v___x_1299_);
v___x_1301_ = v___x_1296_;
goto v_reusejp_1300_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v___x_1299_);
lean_ctor_set(v_reuseFailAlloc_1308_, 1, v_k_1288_);
lean_ctor_set(v_reuseFailAlloc_1308_, 2, v_v_1289_);
lean_ctor_set(v_reuseFailAlloc_1308_, 3, v_l_1249_);
lean_ctor_set(v_reuseFailAlloc_1308_, 4, v_l_1249_);
v___x_1301_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1300_;
}
v_reusejp_1300_:
{
lean_object* v___x_1303_; 
if (v_isShared_1292_ == 0)
{
lean_ctor_set(v___x_1291_, 4, v_l_1249_);
lean_ctor_set(v___x_1291_, 2, v_v_1143_);
lean_ctor_set(v___x_1291_, 1, v_k_1142_);
lean_ctor_set(v___x_1291_, 0, v___x_1299_);
v___x_1303_ = v___x_1291_;
goto v_reusejp_1302_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v___x_1299_);
lean_ctor_set(v_reuseFailAlloc_1307_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1307_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1307_, 3, v_l_1249_);
lean_ctor_set(v_reuseFailAlloc_1307_, 4, v_l_1249_);
v___x_1303_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1302_;
}
v_reusejp_1302_:
{
lean_object* v___x_1305_; 
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 4, v___x_1303_);
lean_ctor_set(v___x_1147_, 3, v___x_1301_);
lean_ctor_set(v___x_1147_, 2, v_v_1294_);
lean_ctor_set(v___x_1147_, 1, v_k_1293_);
lean_ctor_set(v___x_1147_, 0, v___x_1298_);
v___x_1305_ = v___x_1147_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1306_; 
v_reuseFailAlloc_1306_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1306_, 0, v___x_1298_);
lean_ctor_set(v_reuseFailAlloc_1306_, 1, v_k_1293_);
lean_ctor_set(v_reuseFailAlloc_1306_, 2, v_v_1294_);
lean_ctor_set(v_reuseFailAlloc_1306_, 3, v___x_1301_);
lean_ctor_set(v_reuseFailAlloc_1306_, 4, v___x_1303_);
v___x_1305_ = v_reuseFailAlloc_1306_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
return v___x_1305_;
}
}
}
}
}
}
else
{
lean_object* v___x_1317_; lean_object* v___x_1319_; 
v___x_1317_ = lean_unsigned_to_nat(2u);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 4, v_r_1287_);
lean_ctor_set(v___x_1147_, 3, v___x_1150_);
lean_ctor_set(v___x_1147_, 0, v___x_1317_);
v___x_1319_ = v___x_1147_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v___x_1317_);
lean_ctor_set(v_reuseFailAlloc_1320_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1320_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1320_, 3, v___x_1150_);
lean_ctor_set(v_reuseFailAlloc_1320_, 4, v_r_1287_);
v___x_1319_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
return v___x_1319_;
}
}
}
}
else
{
lean_object* v___x_1321_; lean_object* v___x_1323_; 
v___x_1321_ = lean_unsigned_to_nat(1u);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 4, v___x_1150_);
lean_ctor_set(v___x_1147_, 3, v___x_1150_);
lean_ctor_set(v___x_1147_, 0, v___x_1321_);
v___x_1323_ = v___x_1147_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v___x_1321_);
lean_ctor_set(v_reuseFailAlloc_1324_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1324_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1324_, 3, v___x_1150_);
lean_ctor_set(v_reuseFailAlloc_1324_, 4, v___x_1150_);
v___x_1323_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
return v___x_1323_;
}
}
}
}
case 1:
{
lean_object* v___x_1326_; 
lean_dec(v_v_1143_);
lean_dec(v_k_1142_);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 2, v_v_1139_);
lean_ctor_set(v___x_1147_, 1, v_k_1138_);
v___x_1326_ = v___x_1147_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1327_; 
v_reuseFailAlloc_1327_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1327_, 0, v_size_1141_);
lean_ctor_set(v_reuseFailAlloc_1327_, 1, v_k_1138_);
lean_ctor_set(v_reuseFailAlloc_1327_, 2, v_v_1139_);
lean_ctor_set(v_reuseFailAlloc_1327_, 3, v_l_1144_);
lean_ctor_set(v_reuseFailAlloc_1327_, 4, v_r_1145_);
v___x_1326_ = v_reuseFailAlloc_1327_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
return v___x_1326_;
}
}
default: 
{
lean_object* v___x_1328_; 
lean_dec(v_size_1141_);
v___x_1328_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(v_k_1138_, v_v_1139_, v_r_1145_);
if (lean_obj_tag(v_l_1144_) == 0)
{
if (lean_obj_tag(v___x_1328_) == 0)
{
lean_object* v_size_1329_; lean_object* v_size_1330_; lean_object* v_k_1331_; lean_object* v_v_1332_; lean_object* v_l_1333_; lean_object* v_r_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; uint8_t v___x_1337_; 
v_size_1329_ = lean_ctor_get(v_l_1144_, 0);
v_size_1330_ = lean_ctor_get(v___x_1328_, 0);
v_k_1331_ = lean_ctor_get(v___x_1328_, 1);
v_v_1332_ = lean_ctor_get(v___x_1328_, 2);
v_l_1333_ = lean_ctor_get(v___x_1328_, 3);
lean_inc(v_l_1333_);
v_r_1334_ = lean_ctor_get(v___x_1328_, 4);
v___x_1335_ = lean_unsigned_to_nat(3u);
v___x_1336_ = lean_nat_mul(v___x_1335_, v_size_1329_);
v___x_1337_ = lean_nat_dec_lt(v___x_1336_, v_size_1330_);
lean_dec(v___x_1336_);
if (v___x_1337_ == 0)
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1342_; 
lean_dec(v_l_1333_);
v___x_1338_ = lean_unsigned_to_nat(1u);
v___x_1339_ = lean_nat_add(v___x_1338_, v_size_1329_);
v___x_1340_ = lean_nat_add(v___x_1339_, v_size_1330_);
lean_dec(v___x_1339_);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 4, v___x_1328_);
lean_ctor_set(v___x_1147_, 0, v___x_1340_);
v___x_1342_ = v___x_1147_;
goto v_reusejp_1341_;
}
else
{
lean_object* v_reuseFailAlloc_1343_; 
v_reuseFailAlloc_1343_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1343_, 0, v___x_1340_);
lean_ctor_set(v_reuseFailAlloc_1343_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1343_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1343_, 3, v_l_1144_);
lean_ctor_set(v_reuseFailAlloc_1343_, 4, v___x_1328_);
v___x_1342_ = v_reuseFailAlloc_1343_;
goto v_reusejp_1341_;
}
v_reusejp_1341_:
{
return v___x_1342_;
}
}
else
{
lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1413_; 
lean_inc(v_r_1334_);
lean_inc(v_v_1332_);
lean_inc(v_k_1331_);
lean_inc(v_size_1330_);
v_isSharedCheck_1413_ = !lean_is_exclusive(v___x_1328_);
if (v_isSharedCheck_1413_ == 0)
{
lean_object* v_unused_1414_; lean_object* v_unused_1415_; lean_object* v_unused_1416_; lean_object* v_unused_1417_; lean_object* v_unused_1418_; 
v_unused_1414_ = lean_ctor_get(v___x_1328_, 4);
lean_dec(v_unused_1414_);
v_unused_1415_ = lean_ctor_get(v___x_1328_, 3);
lean_dec(v_unused_1415_);
v_unused_1416_ = lean_ctor_get(v___x_1328_, 2);
lean_dec(v_unused_1416_);
v_unused_1417_ = lean_ctor_get(v___x_1328_, 1);
lean_dec(v_unused_1417_);
v_unused_1418_ = lean_ctor_get(v___x_1328_, 0);
lean_dec(v_unused_1418_);
v___x_1345_ = v___x_1328_;
v_isShared_1346_ = v_isSharedCheck_1413_;
goto v_resetjp_1344_;
}
else
{
lean_dec(v___x_1328_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1413_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
if (lean_obj_tag(v_l_1333_) == 0)
{
if (lean_obj_tag(v_r_1334_) == 0)
{
lean_object* v_size_1347_; lean_object* v_k_1348_; lean_object* v_v_1349_; lean_object* v_l_1350_; lean_object* v_r_1351_; lean_object* v_size_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; uint8_t v___x_1355_; 
v_size_1347_ = lean_ctor_get(v_l_1333_, 0);
v_k_1348_ = lean_ctor_get(v_l_1333_, 1);
v_v_1349_ = lean_ctor_get(v_l_1333_, 2);
v_l_1350_ = lean_ctor_get(v_l_1333_, 3);
v_r_1351_ = lean_ctor_get(v_l_1333_, 4);
v_size_1352_ = lean_ctor_get(v_r_1334_, 0);
v___x_1353_ = lean_unsigned_to_nat(2u);
v___x_1354_ = lean_nat_mul(v___x_1353_, v_size_1352_);
v___x_1355_ = lean_nat_dec_lt(v_size_1347_, v___x_1354_);
lean_dec(v___x_1354_);
if (v___x_1355_ == 0)
{
lean_object* v___x_1357_; uint8_t v_isShared_1358_; uint8_t v_isSharedCheck_1384_; 
lean_inc(v_r_1351_);
lean_inc(v_l_1350_);
lean_inc(v_v_1349_);
lean_inc(v_k_1348_);
v_isSharedCheck_1384_ = !lean_is_exclusive(v_l_1333_);
if (v_isSharedCheck_1384_ == 0)
{
lean_object* v_unused_1385_; lean_object* v_unused_1386_; lean_object* v_unused_1387_; lean_object* v_unused_1388_; lean_object* v_unused_1389_; 
v_unused_1385_ = lean_ctor_get(v_l_1333_, 4);
lean_dec(v_unused_1385_);
v_unused_1386_ = lean_ctor_get(v_l_1333_, 3);
lean_dec(v_unused_1386_);
v_unused_1387_ = lean_ctor_get(v_l_1333_, 2);
lean_dec(v_unused_1387_);
v_unused_1388_ = lean_ctor_get(v_l_1333_, 1);
lean_dec(v_unused_1388_);
v_unused_1389_ = lean_ctor_get(v_l_1333_, 0);
lean_dec(v_unused_1389_);
v___x_1357_ = v_l_1333_;
v_isShared_1358_ = v_isSharedCheck_1384_;
goto v_resetjp_1356_;
}
else
{
lean_dec(v_l_1333_);
v___x_1357_ = lean_box(0);
v_isShared_1358_ = v_isSharedCheck_1384_;
goto v_resetjp_1356_;
}
v_resetjp_1356_:
{
lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___y_1363_; lean_object* v___y_1364_; lean_object* v___y_1365_; lean_object* v___y_1374_; 
v___x_1359_ = lean_unsigned_to_nat(1u);
v___x_1360_ = lean_nat_add(v___x_1359_, v_size_1329_);
v___x_1361_ = lean_nat_add(v___x_1360_, v_size_1330_);
lean_dec(v_size_1330_);
if (lean_obj_tag(v_l_1350_) == 0)
{
lean_object* v_size_1382_; 
v_size_1382_ = lean_ctor_get(v_l_1350_, 0);
lean_inc(v_size_1382_);
v___y_1374_ = v_size_1382_;
goto v___jp_1373_;
}
else
{
lean_object* v___x_1383_; 
v___x_1383_ = lean_unsigned_to_nat(0u);
v___y_1374_ = v___x_1383_;
goto v___jp_1373_;
}
v___jp_1362_:
{
lean_object* v___x_1366_; lean_object* v___x_1368_; 
v___x_1366_ = lean_nat_add(v___y_1364_, v___y_1365_);
lean_dec(v___y_1365_);
lean_dec(v___y_1364_);
if (v_isShared_1358_ == 0)
{
lean_ctor_set(v___x_1357_, 4, v_r_1334_);
lean_ctor_set(v___x_1357_, 3, v_r_1351_);
lean_ctor_set(v___x_1357_, 2, v_v_1332_);
lean_ctor_set(v___x_1357_, 1, v_k_1331_);
lean_ctor_set(v___x_1357_, 0, v___x_1366_);
v___x_1368_ = v___x_1357_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v___x_1366_);
lean_ctor_set(v_reuseFailAlloc_1372_, 1, v_k_1331_);
lean_ctor_set(v_reuseFailAlloc_1372_, 2, v_v_1332_);
lean_ctor_set(v_reuseFailAlloc_1372_, 3, v_r_1351_);
lean_ctor_set(v_reuseFailAlloc_1372_, 4, v_r_1334_);
v___x_1368_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
lean_object* v___x_1370_; 
if (v_isShared_1346_ == 0)
{
lean_ctor_set(v___x_1345_, 4, v___x_1368_);
lean_ctor_set(v___x_1345_, 3, v___y_1363_);
lean_ctor_set(v___x_1345_, 2, v_v_1349_);
lean_ctor_set(v___x_1345_, 1, v_k_1348_);
lean_ctor_set(v___x_1345_, 0, v___x_1361_);
v___x_1370_ = v___x_1345_;
goto v_reusejp_1369_;
}
else
{
lean_object* v_reuseFailAlloc_1371_; 
v_reuseFailAlloc_1371_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1371_, 0, v___x_1361_);
lean_ctor_set(v_reuseFailAlloc_1371_, 1, v_k_1348_);
lean_ctor_set(v_reuseFailAlloc_1371_, 2, v_v_1349_);
lean_ctor_set(v_reuseFailAlloc_1371_, 3, v___y_1363_);
lean_ctor_set(v_reuseFailAlloc_1371_, 4, v___x_1368_);
v___x_1370_ = v_reuseFailAlloc_1371_;
goto v_reusejp_1369_;
}
v_reusejp_1369_:
{
return v___x_1370_;
}
}
}
v___jp_1373_:
{
lean_object* v___x_1375_; lean_object* v___x_1377_; 
v___x_1375_ = lean_nat_add(v___x_1360_, v___y_1374_);
lean_dec(v___y_1374_);
lean_dec(v___x_1360_);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 4, v_l_1350_);
lean_ctor_set(v___x_1147_, 0, v___x_1375_);
v___x_1377_ = v___x_1147_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v___x_1375_);
lean_ctor_set(v_reuseFailAlloc_1381_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1381_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1381_, 3, v_l_1144_);
lean_ctor_set(v_reuseFailAlloc_1381_, 4, v_l_1350_);
v___x_1377_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
lean_object* v___x_1378_; 
v___x_1378_ = lean_nat_add(v___x_1359_, v_size_1352_);
if (lean_obj_tag(v_r_1351_) == 0)
{
lean_object* v_size_1379_; 
v_size_1379_ = lean_ctor_get(v_r_1351_, 0);
lean_inc(v_size_1379_);
v___y_1363_ = v___x_1377_;
v___y_1364_ = v___x_1378_;
v___y_1365_ = v_size_1379_;
goto v___jp_1362_;
}
else
{
lean_object* v___x_1380_; 
v___x_1380_ = lean_unsigned_to_nat(0u);
v___y_1363_ = v___x_1377_;
v___y_1364_ = v___x_1378_;
v___y_1365_ = v___x_1380_;
goto v___jp_1362_;
}
}
}
}
}
else
{
lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1395_; 
lean_del_object(v___x_1147_);
v___x_1390_ = lean_unsigned_to_nat(1u);
v___x_1391_ = lean_nat_add(v___x_1390_, v_size_1329_);
v___x_1392_ = lean_nat_add(v___x_1391_, v_size_1330_);
lean_dec(v_size_1330_);
v___x_1393_ = lean_nat_add(v___x_1391_, v_size_1347_);
lean_dec(v___x_1391_);
lean_inc_ref(v_l_1144_);
if (v_isShared_1346_ == 0)
{
lean_ctor_set(v___x_1345_, 4, v_l_1333_);
lean_ctor_set(v___x_1345_, 3, v_l_1144_);
lean_ctor_set(v___x_1345_, 2, v_v_1143_);
lean_ctor_set(v___x_1345_, 1, v_k_1142_);
lean_ctor_set(v___x_1345_, 0, v___x_1393_);
v___x_1395_ = v___x_1345_;
goto v_reusejp_1394_;
}
else
{
lean_object* v_reuseFailAlloc_1408_; 
v_reuseFailAlloc_1408_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1408_, 0, v___x_1393_);
lean_ctor_set(v_reuseFailAlloc_1408_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1408_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1408_, 3, v_l_1144_);
lean_ctor_set(v_reuseFailAlloc_1408_, 4, v_l_1333_);
v___x_1395_ = v_reuseFailAlloc_1408_;
goto v_reusejp_1394_;
}
v_reusejp_1394_:
{
lean_object* v___x_1397_; uint8_t v_isShared_1398_; uint8_t v_isSharedCheck_1402_; 
v_isSharedCheck_1402_ = !lean_is_exclusive(v_l_1144_);
if (v_isSharedCheck_1402_ == 0)
{
lean_object* v_unused_1403_; lean_object* v_unused_1404_; lean_object* v_unused_1405_; lean_object* v_unused_1406_; lean_object* v_unused_1407_; 
v_unused_1403_ = lean_ctor_get(v_l_1144_, 4);
lean_dec(v_unused_1403_);
v_unused_1404_ = lean_ctor_get(v_l_1144_, 3);
lean_dec(v_unused_1404_);
v_unused_1405_ = lean_ctor_get(v_l_1144_, 2);
lean_dec(v_unused_1405_);
v_unused_1406_ = lean_ctor_get(v_l_1144_, 1);
lean_dec(v_unused_1406_);
v_unused_1407_ = lean_ctor_get(v_l_1144_, 0);
lean_dec(v_unused_1407_);
v___x_1397_ = v_l_1144_;
v_isShared_1398_ = v_isSharedCheck_1402_;
goto v_resetjp_1396_;
}
else
{
lean_dec(v_l_1144_);
v___x_1397_ = lean_box(0);
v_isShared_1398_ = v_isSharedCheck_1402_;
goto v_resetjp_1396_;
}
v_resetjp_1396_:
{
lean_object* v___x_1400_; 
if (v_isShared_1398_ == 0)
{
lean_ctor_set(v___x_1397_, 4, v_r_1334_);
lean_ctor_set(v___x_1397_, 3, v___x_1395_);
lean_ctor_set(v___x_1397_, 2, v_v_1332_);
lean_ctor_set(v___x_1397_, 1, v_k_1331_);
lean_ctor_set(v___x_1397_, 0, v___x_1392_);
v___x_1400_ = v___x_1397_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v___x_1392_);
lean_ctor_set(v_reuseFailAlloc_1401_, 1, v_k_1331_);
lean_ctor_set(v_reuseFailAlloc_1401_, 2, v_v_1332_);
lean_ctor_set(v_reuseFailAlloc_1401_, 3, v___x_1395_);
lean_ctor_set(v_reuseFailAlloc_1401_, 4, v_r_1334_);
v___x_1400_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
return v___x_1400_;
}
}
}
}
}
else
{
lean_object* v___x_1409_; lean_object* v___x_1410_; 
lean_dec_ref_known(v_l_1333_, 5);
lean_del_object(v___x_1345_);
lean_dec(v_v_1332_);
lean_dec(v_k_1331_);
lean_dec(v_size_1330_);
lean_dec_ref_known(v_l_1144_, 5);
lean_del_object(v___x_1147_);
lean_dec(v_v_1143_);
lean_dec(v_k_1142_);
v___x_1409_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__7);
v___x_1410_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v___x_1409_);
return v___x_1410_;
}
}
else
{
lean_object* v___x_1411_; lean_object* v___x_1412_; 
lean_del_object(v___x_1345_);
lean_dec(v_r_1334_);
lean_dec(v_v_1332_);
lean_dec(v_k_1331_);
lean_dec(v_size_1330_);
lean_dec_ref_known(v_l_1144_, 5);
lean_del_object(v___x_1147_);
lean_dec(v_v_1143_);
lean_dec(v_k_1142_);
v___x_1411_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg___closed__8);
v___x_1412_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v___x_1411_);
return v___x_1412_;
}
}
}
}
else
{
lean_object* v_size_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1423_; 
v_size_1419_ = lean_ctor_get(v_l_1144_, 0);
v___x_1420_ = lean_unsigned_to_nat(1u);
v___x_1421_ = lean_nat_add(v___x_1420_, v_size_1419_);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 4, v___x_1328_);
lean_ctor_set(v___x_1147_, 0, v___x_1421_);
v___x_1423_ = v___x_1147_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v___x_1421_);
lean_ctor_set(v_reuseFailAlloc_1424_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1424_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1424_, 3, v_l_1144_);
lean_ctor_set(v_reuseFailAlloc_1424_, 4, v___x_1328_);
v___x_1423_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
return v___x_1423_;
}
}
}
else
{
if (lean_obj_tag(v___x_1328_) == 0)
{
lean_object* v_l_1425_; 
v_l_1425_ = lean_ctor_get(v___x_1328_, 3);
lean_inc(v_l_1425_);
if (lean_obj_tag(v_l_1425_) == 0)
{
lean_object* v_r_1426_; 
v_r_1426_ = lean_ctor_get(v___x_1328_, 4);
lean_inc(v_r_1426_);
if (lean_obj_tag(v_r_1426_) == 0)
{
lean_object* v_size_1427_; lean_object* v_k_1428_; lean_object* v_v_1429_; lean_object* v___x_1431_; uint8_t v_isShared_1432_; uint8_t v_isSharedCheck_1443_; 
v_size_1427_ = lean_ctor_get(v___x_1328_, 0);
v_k_1428_ = lean_ctor_get(v___x_1328_, 1);
v_v_1429_ = lean_ctor_get(v___x_1328_, 2);
v_isSharedCheck_1443_ = !lean_is_exclusive(v___x_1328_);
if (v_isSharedCheck_1443_ == 0)
{
lean_object* v_unused_1444_; lean_object* v_unused_1445_; 
v_unused_1444_ = lean_ctor_get(v___x_1328_, 4);
lean_dec(v_unused_1444_);
v_unused_1445_ = lean_ctor_get(v___x_1328_, 3);
lean_dec(v_unused_1445_);
v___x_1431_ = v___x_1328_;
v_isShared_1432_ = v_isSharedCheck_1443_;
goto v_resetjp_1430_;
}
else
{
lean_inc(v_v_1429_);
lean_inc(v_k_1428_);
lean_inc(v_size_1427_);
lean_dec(v___x_1328_);
v___x_1431_ = lean_box(0);
v_isShared_1432_ = v_isSharedCheck_1443_;
goto v_resetjp_1430_;
}
v_resetjp_1430_:
{
lean_object* v_size_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1438_; 
v_size_1433_ = lean_ctor_get(v_l_1425_, 0);
v___x_1434_ = lean_unsigned_to_nat(1u);
v___x_1435_ = lean_nat_add(v___x_1434_, v_size_1427_);
lean_dec(v_size_1427_);
v___x_1436_ = lean_nat_add(v___x_1434_, v_size_1433_);
if (v_isShared_1432_ == 0)
{
lean_ctor_set(v___x_1431_, 4, v_l_1425_);
lean_ctor_set(v___x_1431_, 3, v_l_1144_);
lean_ctor_set(v___x_1431_, 2, v_v_1143_);
lean_ctor_set(v___x_1431_, 1, v_k_1142_);
lean_ctor_set(v___x_1431_, 0, v___x_1436_);
v___x_1438_ = v___x_1431_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v___x_1436_);
lean_ctor_set(v_reuseFailAlloc_1442_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1442_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1442_, 3, v_l_1144_);
lean_ctor_set(v_reuseFailAlloc_1442_, 4, v_l_1425_);
v___x_1438_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
lean_object* v___x_1440_; 
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 4, v_r_1426_);
lean_ctor_set(v___x_1147_, 3, v___x_1438_);
lean_ctor_set(v___x_1147_, 2, v_v_1429_);
lean_ctor_set(v___x_1147_, 1, v_k_1428_);
lean_ctor_set(v___x_1147_, 0, v___x_1435_);
v___x_1440_ = v___x_1147_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v___x_1435_);
lean_ctor_set(v_reuseFailAlloc_1441_, 1, v_k_1428_);
lean_ctor_set(v_reuseFailAlloc_1441_, 2, v_v_1429_);
lean_ctor_set(v_reuseFailAlloc_1441_, 3, v___x_1438_);
lean_ctor_set(v_reuseFailAlloc_1441_, 4, v_r_1426_);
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
lean_object* v_k_1446_; lean_object* v_v_1447_; lean_object* v___x_1449_; uint8_t v_isShared_1450_; uint8_t v_isSharedCheck_1471_; 
v_k_1446_ = lean_ctor_get(v___x_1328_, 1);
v_v_1447_ = lean_ctor_get(v___x_1328_, 2);
v_isSharedCheck_1471_ = !lean_is_exclusive(v___x_1328_);
if (v_isSharedCheck_1471_ == 0)
{
lean_object* v_unused_1472_; lean_object* v_unused_1473_; lean_object* v_unused_1474_; 
v_unused_1472_ = lean_ctor_get(v___x_1328_, 4);
lean_dec(v_unused_1472_);
v_unused_1473_ = lean_ctor_get(v___x_1328_, 3);
lean_dec(v_unused_1473_);
v_unused_1474_ = lean_ctor_get(v___x_1328_, 0);
lean_dec(v_unused_1474_);
v___x_1449_ = v___x_1328_;
v_isShared_1450_ = v_isSharedCheck_1471_;
goto v_resetjp_1448_;
}
else
{
lean_inc(v_v_1447_);
lean_inc(v_k_1446_);
lean_dec(v___x_1328_);
v___x_1449_ = lean_box(0);
v_isShared_1450_ = v_isSharedCheck_1471_;
goto v_resetjp_1448_;
}
v_resetjp_1448_:
{
lean_object* v_k_1451_; lean_object* v_v_1452_; lean_object* v___x_1454_; uint8_t v_isShared_1455_; uint8_t v_isSharedCheck_1467_; 
v_k_1451_ = lean_ctor_get(v_l_1425_, 1);
v_v_1452_ = lean_ctor_get(v_l_1425_, 2);
v_isSharedCheck_1467_ = !lean_is_exclusive(v_l_1425_);
if (v_isSharedCheck_1467_ == 0)
{
lean_object* v_unused_1468_; lean_object* v_unused_1469_; lean_object* v_unused_1470_; 
v_unused_1468_ = lean_ctor_get(v_l_1425_, 4);
lean_dec(v_unused_1468_);
v_unused_1469_ = lean_ctor_get(v_l_1425_, 3);
lean_dec(v_unused_1469_);
v_unused_1470_ = lean_ctor_get(v_l_1425_, 0);
lean_dec(v_unused_1470_);
v___x_1454_ = v_l_1425_;
v_isShared_1455_ = v_isSharedCheck_1467_;
goto v_resetjp_1453_;
}
else
{
lean_inc(v_v_1452_);
lean_inc(v_k_1451_);
lean_dec(v_l_1425_);
v___x_1454_ = lean_box(0);
v_isShared_1455_ = v_isSharedCheck_1467_;
goto v_resetjp_1453_;
}
v_resetjp_1453_:
{
lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1459_; 
v___x_1456_ = lean_unsigned_to_nat(3u);
v___x_1457_ = lean_unsigned_to_nat(1u);
if (v_isShared_1455_ == 0)
{
lean_ctor_set(v___x_1454_, 4, v_r_1426_);
lean_ctor_set(v___x_1454_, 3, v_r_1426_);
lean_ctor_set(v___x_1454_, 2, v_v_1143_);
lean_ctor_set(v___x_1454_, 1, v_k_1142_);
lean_ctor_set(v___x_1454_, 0, v___x_1457_);
v___x_1459_ = v___x_1454_;
goto v_reusejp_1458_;
}
else
{
lean_object* v_reuseFailAlloc_1466_; 
v_reuseFailAlloc_1466_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1466_, 0, v___x_1457_);
lean_ctor_set(v_reuseFailAlloc_1466_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1466_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1466_, 3, v_r_1426_);
lean_ctor_set(v_reuseFailAlloc_1466_, 4, v_r_1426_);
v___x_1459_ = v_reuseFailAlloc_1466_;
goto v_reusejp_1458_;
}
v_reusejp_1458_:
{
lean_object* v___x_1461_; 
if (v_isShared_1450_ == 0)
{
lean_ctor_set(v___x_1449_, 3, v_r_1426_);
lean_ctor_set(v___x_1449_, 0, v___x_1457_);
v___x_1461_ = v___x_1449_;
goto v_reusejp_1460_;
}
else
{
lean_object* v_reuseFailAlloc_1465_; 
v_reuseFailAlloc_1465_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1465_, 0, v___x_1457_);
lean_ctor_set(v_reuseFailAlloc_1465_, 1, v_k_1446_);
lean_ctor_set(v_reuseFailAlloc_1465_, 2, v_v_1447_);
lean_ctor_set(v_reuseFailAlloc_1465_, 3, v_r_1426_);
lean_ctor_set(v_reuseFailAlloc_1465_, 4, v_r_1426_);
v___x_1461_ = v_reuseFailAlloc_1465_;
goto v_reusejp_1460_;
}
v_reusejp_1460_:
{
lean_object* v___x_1463_; 
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 4, v___x_1461_);
lean_ctor_set(v___x_1147_, 3, v___x_1459_);
lean_ctor_set(v___x_1147_, 2, v_v_1452_);
lean_ctor_set(v___x_1147_, 1, v_k_1451_);
lean_ctor_set(v___x_1147_, 0, v___x_1456_);
v___x_1463_ = v___x_1147_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v___x_1456_);
lean_ctor_set(v_reuseFailAlloc_1464_, 1, v_k_1451_);
lean_ctor_set(v_reuseFailAlloc_1464_, 2, v_v_1452_);
lean_ctor_set(v_reuseFailAlloc_1464_, 3, v___x_1459_);
lean_ctor_set(v_reuseFailAlloc_1464_, 4, v___x_1461_);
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
}
}
else
{
lean_object* v_r_1475_; 
v_r_1475_ = lean_ctor_get(v___x_1328_, 4);
lean_inc(v_r_1475_);
if (lean_obj_tag(v_r_1475_) == 0)
{
lean_object* v_k_1476_; lean_object* v_v_1477_; lean_object* v___x_1479_; uint8_t v_isShared_1480_; uint8_t v_isSharedCheck_1489_; 
v_k_1476_ = lean_ctor_get(v___x_1328_, 1);
v_v_1477_ = lean_ctor_get(v___x_1328_, 2);
v_isSharedCheck_1489_ = !lean_is_exclusive(v___x_1328_);
if (v_isSharedCheck_1489_ == 0)
{
lean_object* v_unused_1490_; lean_object* v_unused_1491_; lean_object* v_unused_1492_; 
v_unused_1490_ = lean_ctor_get(v___x_1328_, 4);
lean_dec(v_unused_1490_);
v_unused_1491_ = lean_ctor_get(v___x_1328_, 3);
lean_dec(v_unused_1491_);
v_unused_1492_ = lean_ctor_get(v___x_1328_, 0);
lean_dec(v_unused_1492_);
v___x_1479_ = v___x_1328_;
v_isShared_1480_ = v_isSharedCheck_1489_;
goto v_resetjp_1478_;
}
else
{
lean_inc(v_v_1477_);
lean_inc(v_k_1476_);
lean_dec(v___x_1328_);
v___x_1479_ = lean_box(0);
v_isShared_1480_ = v_isSharedCheck_1489_;
goto v_resetjp_1478_;
}
v_resetjp_1478_:
{
lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1484_; 
v___x_1481_ = lean_unsigned_to_nat(3u);
v___x_1482_ = lean_unsigned_to_nat(1u);
if (v_isShared_1480_ == 0)
{
lean_ctor_set(v___x_1479_, 4, v_l_1425_);
lean_ctor_set(v___x_1479_, 2, v_v_1143_);
lean_ctor_set(v___x_1479_, 1, v_k_1142_);
lean_ctor_set(v___x_1479_, 0, v___x_1482_);
v___x_1484_ = v___x_1479_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v___x_1482_);
lean_ctor_set(v_reuseFailAlloc_1488_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1488_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1488_, 3, v_l_1425_);
lean_ctor_set(v_reuseFailAlloc_1488_, 4, v_l_1425_);
v___x_1484_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
lean_object* v___x_1486_; 
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 4, v_r_1475_);
lean_ctor_set(v___x_1147_, 3, v___x_1484_);
lean_ctor_set(v___x_1147_, 2, v_v_1477_);
lean_ctor_set(v___x_1147_, 1, v_k_1476_);
lean_ctor_set(v___x_1147_, 0, v___x_1481_);
v___x_1486_ = v___x_1147_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v___x_1481_);
lean_ctor_set(v_reuseFailAlloc_1487_, 1, v_k_1476_);
lean_ctor_set(v_reuseFailAlloc_1487_, 2, v_v_1477_);
lean_ctor_set(v_reuseFailAlloc_1487_, 3, v___x_1484_);
lean_ctor_set(v_reuseFailAlloc_1487_, 4, v_r_1475_);
v___x_1486_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
return v___x_1486_;
}
}
}
}
else
{
lean_object* v___x_1493_; lean_object* v___x_1495_; 
v___x_1493_ = lean_unsigned_to_nat(2u);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 4, v___x_1328_);
lean_ctor_set(v___x_1147_, 3, v_r_1475_);
lean_ctor_set(v___x_1147_, 0, v___x_1493_);
v___x_1495_ = v___x_1147_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v___x_1493_);
lean_ctor_set(v_reuseFailAlloc_1496_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1496_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1496_, 3, v_r_1475_);
lean_ctor_set(v_reuseFailAlloc_1496_, 4, v___x_1328_);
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
else
{
lean_object* v___x_1497_; lean_object* v___x_1499_; 
v___x_1497_ = lean_unsigned_to_nat(1u);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 4, v___x_1328_);
lean_ctor_set(v___x_1147_, 3, v___x_1328_);
lean_ctor_set(v___x_1147_, 0, v___x_1497_);
v___x_1499_ = v___x_1147_;
goto v_reusejp_1498_;
}
else
{
lean_object* v_reuseFailAlloc_1500_; 
v_reuseFailAlloc_1500_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1500_, 0, v___x_1497_);
lean_ctor_set(v_reuseFailAlloc_1500_, 1, v_k_1142_);
lean_ctor_set(v_reuseFailAlloc_1500_, 2, v_v_1143_);
lean_ctor_set(v_reuseFailAlloc_1500_, 3, v___x_1328_);
lean_ctor_set(v_reuseFailAlloc_1500_, 4, v___x_1328_);
v___x_1499_ = v_reuseFailAlloc_1500_;
goto v_reusejp_1498_;
}
v_reusejp_1498_:
{
return v___x_1499_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1502_; lean_object* v___x_1503_; 
v___x_1502_ = lean_unsigned_to_nat(1u);
v___x_1503_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1503_, 0, v___x_1502_);
lean_ctor_set(v___x_1503_, 1, v_k_1138_);
lean_ctor_set(v___x_1503_, 2, v_v_1139_);
lean_ctor_set(v___x_1503_, 3, v_t_1140_);
lean_ctor_set(v___x_1503_, 4, v_t_1140_);
return v___x_1503_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1_spec__3(lean_object* v_init_1504_, lean_object* v_x_1505_){
_start:
{
if (lean_obj_tag(v_x_1505_) == 0)
{
lean_object* v_k_1506_; lean_object* v_v_1507_; lean_object* v_l_1508_; lean_object* v_r_1509_; lean_object* v___x_1510_; uint8_t v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; 
v_k_1506_ = lean_ctor_get(v_x_1505_, 1);
lean_inc(v_k_1506_);
v_v_1507_ = lean_ctor_get(v_x_1505_, 2);
lean_inc(v_v_1507_);
v_l_1508_ = lean_ctor_get(v_x_1505_, 3);
lean_inc(v_l_1508_);
v_r_1509_ = lean_ctor_get(v_x_1505_, 4);
lean_inc(v_r_1509_);
lean_dec_ref_known(v_x_1505_, 5);
v___x_1510_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1_spec__3(v_init_1504_, v_l_1508_);
v___x_1511_ = 1;
v___x_1512_ = l_Lean_Name_toString(v_k_1506_, v___x_1511_);
v___x_1513_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1513_, 0, v_v_1507_);
v___x_1514_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(v___x_1512_, v___x_1513_, v___x_1510_);
v_init_1504_ = v___x_1514_;
v_x_1505_ = v_r_1509_;
goto _start;
}
else
{
return v_init_1504_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0(lean_object* v_m_1516_){
_start:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; 
v___x_1517_ = lean_box(1);
v___x_1518_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1_spec__3(v___x_1517_, v_m_1516_);
v___x_1519_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1519_, 0, v___x_1518_);
return v___x_1519_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_baseVars(lean_object* v_env_1525_){
_start:
{
lean_object* v_lake_1526_; lean_object* v_lean_1527_; lean_object* v_elan_x3f_1528_; lean_object* v_pkgUrlMap_1529_; uint8_t v_noCache_1530_; uint8_t v_sandbox_1531_; uint8_t v_noSandbox_1532_; lean_object* v_lakeConfig_x3f_1533_; lean_object* v_cacheKey_x3f_1534_; lean_object* v_cacheSessionToken_x3f_1535_; lean_object* v_cacheArtifactEndpoint_x3f_1536_; lean_object* v_cacheRevisionEndpoint_x3f_1537_; lean_object* v_cacheService_x3f_1538_; lean_object* v_toolchain_1539_; lean_object* v___y_1541_; lean_object* v___y_1542_; lean_object* v___y_1543_; lean_object* v___y_1544_; lean_object* v___y_1545_; lean_object* v___y_1546_; lean_object* v___y_1547_; lean_object* v___y_1548_; lean_object* v___y_1549_; lean_object* v___y_1550_; lean_object* v___y_1551_; lean_object* v___y_1552_; lean_object* v___y_1553_; lean_object* v___y_1554_; lean_object* v___y_1555_; lean_object* v___y_1556_; lean_object* v___y_1595_; lean_object* v___y_1596_; lean_object* v___y_1597_; lean_object* v___y_1598_; lean_object* v___y_1599_; lean_object* v___y_1600_; lean_object* v___y_1601_; lean_object* v___y_1602_; lean_object* v___y_1603_; lean_object* v___y_1604_; lean_object* v___y_1605_; lean_object* v___y_1626_; lean_object* v___y_1627_; lean_object* v___y_1628_; lean_object* v___y_1629_; lean_object* v___y_1630_; lean_object* v___y_1631_; lean_object* v___y_1632_; lean_object* v___y_1633_; lean_object* v___y_1634_; lean_object* v___y_1635_; lean_object* v___y_1641_; lean_object* v___y_1642_; lean_object* v___y_1643_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v___y_1648_; lean_object* v___y_1649_; lean_object* v___y_1656_; lean_object* v___y_1657_; lean_object* v___y_1658_; lean_object* v___y_1659_; lean_object* v___y_1660_; lean_object* v___y_1661_; lean_object* v___y_1662_; lean_object* v___y_1673_; lean_object* v___y_1674_; lean_object* v___y_1675_; lean_object* v___y_1676_; lean_object* v___y_1697_; lean_object* v___y_1698_; lean_object* v___y_1699_; lean_object* v___x_1707_; lean_object* v___y_1709_; 
v_lake_1526_ = lean_ctor_get(v_env_1525_, 0);
lean_inc_ref(v_lake_1526_);
v_lean_1527_ = lean_ctor_get(v_env_1525_, 1);
lean_inc_ref(v_lean_1527_);
v_elan_x3f_1528_ = lean_ctor_get(v_env_1525_, 2);
lean_inc(v_elan_x3f_1528_);
v_pkgUrlMap_1529_ = lean_ctor_get(v_env_1525_, 5);
lean_inc(v_pkgUrlMap_1529_);
v_noCache_1530_ = lean_ctor_get_uint8(v_env_1525_, sizeof(void*)*21);
v_sandbox_1531_ = lean_ctor_get_uint8(v_env_1525_, sizeof(void*)*21 + 1);
v_noSandbox_1532_ = lean_ctor_get_uint8(v_env_1525_, sizeof(void*)*21 + 2);
v_lakeConfig_x3f_1533_ = lean_ctor_get(v_env_1525_, 10);
lean_inc(v_lakeConfig_x3f_1533_);
v_cacheKey_x3f_1534_ = lean_ctor_get(v_env_1525_, 11);
lean_inc(v_cacheKey_x3f_1534_);
v_cacheSessionToken_x3f_1535_ = lean_ctor_get(v_env_1525_, 12);
lean_inc(v_cacheSessionToken_x3f_1535_);
v_cacheArtifactEndpoint_x3f_1536_ = lean_ctor_get(v_env_1525_, 13);
lean_inc(v_cacheArtifactEndpoint_x3f_1536_);
v_cacheRevisionEndpoint_x3f_1537_ = lean_ctor_get(v_env_1525_, 14);
lean_inc(v_cacheRevisionEndpoint_x3f_1537_);
v_cacheService_x3f_1538_ = lean_ctor_get(v_env_1525_, 15);
lean_inc(v_cacheService_x3f_1538_);
v_toolchain_1539_ = lean_ctor_get(v_env_1525_, 20);
lean_inc_ref(v_toolchain_1539_);
lean_dec_ref(v_env_1525_);
v___x_1707_ = ((lean_object*)(l_Lake_Env_baseVars___closed__3));
if (lean_obj_tag(v_elan_x3f_1528_) == 0)
{
lean_object* v___x_1722_; 
v___x_1722_ = lean_box(0);
v___y_1709_ = v___x_1722_;
goto v___jp_1708_;
}
else
{
lean_object* v_val_1723_; lean_object* v_elan_1724_; lean_object* v___x_1725_; 
v_val_1723_ = lean_ctor_get(v_elan_x3f_1528_, 0);
v_elan_1724_ = lean_ctor_get(v_val_1723_, 1);
lean_inc_ref(v_elan_1724_);
v___x_1725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1725_, 0, v_elan_1724_);
v___y_1709_ = v___x_1725_;
goto v___jp_1708_;
}
v___jp_1540_:
{
lean_object* v_sysroot_1557_; lean_object* v_lean_1558_; lean_object* v_ar_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; 
v_sysroot_1557_ = lean_ctor_get(v_lean_1527_, 0);
v_lean_1558_ = lean_ctor_get(v_lean_1527_, 7);
v_ar_1559_ = lean_ctor_get(v_lean_1527_, 13);
lean_inc_ref(v___y_1548_);
v___x_1560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1560_, 0, v___y_1548_);
lean_ctor_set(v___x_1560_, 1, v___y_1556_);
v___x_1561_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__7));
lean_inc_ref(v_lean_1558_);
v___x_1562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1562_, 0, v_lean_1558_);
v___x_1563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1563_, 0, v___x_1561_);
lean_ctor_set(v___x_1563_, 1, v___x_1562_);
v___x_1564_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__10));
lean_inc_ref(v_sysroot_1557_);
v___x_1565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1565_, 0, v_sysroot_1557_);
v___x_1566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1566_, 0, v___x_1564_);
lean_ctor_set(v___x_1566_, 1, v___x_1565_);
v___x_1567_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__12));
lean_inc_ref(v_ar_1559_);
v___x_1568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1568_, 0, v_ar_1559_);
v___x_1569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1569_, 0, v___x_1567_);
lean_ctor_set(v___x_1569_, 1, v___x_1568_);
v___x_1570_ = ((lean_object*)(l_Lake_Env_baseVars___closed__0));
v___x_1571_ = l_Lake_LeanInstall_leanCc_x3f(v_lean_1527_);
lean_dec_ref(v_lean_1527_);
v___x_1572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1572_, 0, v___x_1570_);
lean_ctor_set(v___x_1572_, 1, v___x_1571_);
v___x_1573_ = lean_unsigned_to_nat(19u);
v___x_1574_ = lean_mk_empty_array_with_capacity(v___x_1573_);
v___x_1575_ = lean_array_push(v___x_1574_, v___y_1552_);
v___x_1576_ = lean_array_push(v___x_1575_, v___y_1545_);
v___x_1577_ = lean_array_push(v___x_1576_, v___y_1549_);
v___x_1578_ = lean_array_push(v___x_1577_, v___y_1551_);
v___x_1579_ = lean_array_push(v___x_1578_, v___y_1550_);
v___x_1580_ = lean_array_push(v___x_1579_, v___y_1553_);
v___x_1581_ = lean_array_push(v___x_1580_, v___y_1544_);
v___x_1582_ = lean_array_push(v___x_1581_, v___y_1554_);
v___x_1583_ = lean_array_push(v___x_1582_, v___y_1547_);
v___x_1584_ = lean_array_push(v___x_1583_, v___y_1555_);
v___x_1585_ = lean_array_push(v___x_1584_, v___y_1541_);
v___x_1586_ = lean_array_push(v___x_1585_, v___y_1542_);
v___x_1587_ = lean_array_push(v___x_1586_, v___y_1546_);
v___x_1588_ = lean_array_push(v___x_1587_, v___y_1543_);
v___x_1589_ = lean_array_push(v___x_1588_, v___x_1560_);
v___x_1590_ = lean_array_push(v___x_1589_, v___x_1563_);
v___x_1591_ = lean_array_push(v___x_1590_, v___x_1566_);
v___x_1592_ = lean_array_push(v___x_1591_, v___x_1569_);
v___x_1593_ = lean_array_push(v___x_1592_, v___x_1572_);
return v___x_1593_;
}
v___jp_1594_:
{
lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; 
lean_inc(v___y_1605_);
lean_inc_ref(v___y_1597_);
v___x_1606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___y_1597_);
lean_ctor_set(v___x_1606_, 1, v___y_1605_);
v___x_1607_ = ((lean_object*)(l_Lake_Env_compute___closed__10));
v___x_1608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1608_, 0, v___x_1607_);
lean_ctor_set(v___x_1608_, 1, v_cacheKey_x3f_1534_);
v___x_1609_ = ((lean_object*)(l_Lake_Env_compute___closed__11));
v___x_1610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1610_, 0, v___x_1609_);
lean_ctor_set(v___x_1610_, 1, v_cacheSessionToken_x3f_1535_);
v___x_1611_ = ((lean_object*)(l_Lake_Env_compute___closed__12));
v___x_1612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1612_, 0, v___x_1611_);
lean_ctor_set(v___x_1612_, 1, v_cacheArtifactEndpoint_x3f_1536_);
v___x_1613_ = ((lean_object*)(l_Lake_Env_compute___closed__13));
v___x_1614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1614_, 0, v___x_1613_);
lean_ctor_set(v___x_1614_, 1, v_cacheRevisionEndpoint_x3f_1537_);
v___x_1615_ = ((lean_object*)(l_Lake_Env_compute___closed__14));
if (lean_obj_tag(v_cacheService_x3f_1538_) == 0)
{
lean_object* v___x_1616_; 
v___x_1616_ = lean_box(0);
v___y_1541_ = v___x_1608_;
v___y_1542_ = v___x_1610_;
v___y_1543_ = v___x_1614_;
v___y_1544_ = v___y_1596_;
v___y_1545_ = v___y_1598_;
v___y_1546_ = v___x_1612_;
v___y_1547_ = v___y_1601_;
v___y_1548_ = v___x_1615_;
v___y_1549_ = v___y_1604_;
v___y_1550_ = v___y_1603_;
v___y_1551_ = v___y_1595_;
v___y_1552_ = v___y_1600_;
v___y_1553_ = v___y_1599_;
v___y_1554_ = v___y_1602_;
v___y_1555_ = v___x_1606_;
v___y_1556_ = v___x_1616_;
goto v___jp_1540_;
}
else
{
lean_object* v_val_1617_; lean_object* v___x_1619_; uint8_t v_isShared_1620_; uint8_t v_isSharedCheck_1624_; 
v_val_1617_ = lean_ctor_get(v_cacheService_x3f_1538_, 0);
v_isSharedCheck_1624_ = !lean_is_exclusive(v_cacheService_x3f_1538_);
if (v_isSharedCheck_1624_ == 0)
{
v___x_1619_ = v_cacheService_x3f_1538_;
v_isShared_1620_ = v_isSharedCheck_1624_;
goto v_resetjp_1618_;
}
else
{
lean_inc(v_val_1617_);
lean_dec(v_cacheService_x3f_1538_);
v___x_1619_ = lean_box(0);
v_isShared_1620_ = v_isSharedCheck_1624_;
goto v_resetjp_1618_;
}
v_resetjp_1618_:
{
lean_object* v___x_1622_; 
if (v_isShared_1620_ == 0)
{
v___x_1622_ = v___x_1619_;
goto v_reusejp_1621_;
}
else
{
lean_object* v_reuseFailAlloc_1623_; 
v_reuseFailAlloc_1623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1623_, 0, v_val_1617_);
v___x_1622_ = v_reuseFailAlloc_1623_;
goto v_reusejp_1621_;
}
v_reusejp_1621_:
{
v___y_1541_ = v___x_1608_;
v___y_1542_ = v___x_1610_;
v___y_1543_ = v___x_1614_;
v___y_1544_ = v___y_1596_;
v___y_1545_ = v___y_1598_;
v___y_1546_ = v___x_1612_;
v___y_1547_ = v___y_1601_;
v___y_1548_ = v___x_1615_;
v___y_1549_ = v___y_1604_;
v___y_1550_ = v___y_1603_;
v___y_1551_ = v___y_1595_;
v___y_1552_ = v___y_1600_;
v___y_1553_ = v___y_1599_;
v___y_1554_ = v___y_1602_;
v___y_1555_ = v___x_1606_;
v___y_1556_ = v___x_1622_;
goto v___jp_1540_;
}
}
}
}
v___jp_1625_:
{
lean_object* v___x_1636_; lean_object* v___x_1637_; 
lean_inc(v___y_1635_);
lean_inc_ref(v___y_1628_);
v___x_1636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1636_, 0, v___y_1628_);
lean_ctor_set(v___x_1636_, 1, v___y_1635_);
v___x_1637_ = ((lean_object*)(l_Lake_Env_compute___closed__6));
if (v_noSandbox_1532_ == 0)
{
lean_object* v___x_1638_; 
v___x_1638_ = lean_box(0);
v___y_1595_ = v___y_1626_;
v___y_1596_ = v___y_1627_;
v___y_1597_ = v___x_1637_;
v___y_1598_ = v___y_1629_;
v___y_1599_ = v___y_1631_;
v___y_1600_ = v___y_1630_;
v___y_1601_ = v___x_1636_;
v___y_1602_ = v___y_1632_;
v___y_1603_ = v___y_1634_;
v___y_1604_ = v___y_1633_;
v___y_1605_ = v___x_1638_;
goto v___jp_1594_;
}
else
{
lean_object* v___x_1639_; 
v___x_1639_ = ((lean_object*)(l_Lake_Env_compute___closed__3));
v___y_1595_ = v___y_1626_;
v___y_1596_ = v___y_1627_;
v___y_1597_ = v___x_1637_;
v___y_1598_ = v___y_1629_;
v___y_1599_ = v___y_1631_;
v___y_1600_ = v___y_1630_;
v___y_1601_ = v___x_1636_;
v___y_1602_ = v___y_1632_;
v___y_1603_ = v___y_1634_;
v___y_1604_ = v___y_1633_;
v___y_1605_ = v___x_1639_;
goto v___jp_1594_;
}
}
v___jp_1640_:
{
lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; 
lean_inc_ref(v___y_1649_);
v___x_1650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1650_, 0, v___y_1649_);
lean_inc_ref(v___y_1642_);
v___x_1651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1651_, 0, v___y_1642_);
lean_ctor_set(v___x_1651_, 1, v___x_1650_);
v___x_1652_ = ((lean_object*)(l_Lake_Env_compute___closed__5));
if (v_sandbox_1531_ == 0)
{
lean_object* v___x_1653_; 
v___x_1653_ = lean_box(0);
v___y_1626_ = v___y_1641_;
v___y_1627_ = v___y_1643_;
v___y_1628_ = v___x_1652_;
v___y_1629_ = v___y_1644_;
v___y_1630_ = v___y_1646_;
v___y_1631_ = v___y_1645_;
v___y_1632_ = v___x_1651_;
v___y_1633_ = v___y_1648_;
v___y_1634_ = v___y_1647_;
v___y_1635_ = v___x_1653_;
goto v___jp_1625_;
}
else
{
lean_object* v___x_1654_; 
v___x_1654_ = ((lean_object*)(l_Lake_Env_compute___closed__3));
v___y_1626_ = v___y_1641_;
v___y_1627_ = v___y_1643_;
v___y_1628_ = v___x_1652_;
v___y_1629_ = v___y_1644_;
v___y_1630_ = v___y_1646_;
v___y_1631_ = v___y_1645_;
v___y_1632_ = v___x_1651_;
v___y_1633_ = v___y_1648_;
v___y_1634_ = v___y_1647_;
v___y_1635_ = v___x_1654_;
goto v___jp_1625_;
}
}
v___jp_1655_:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; 
lean_inc_ref(v___y_1657_);
v___x_1663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1663_, 0, v___y_1657_);
lean_ctor_set(v___x_1663_, 1, v___y_1662_);
v___x_1664_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_compute_computePkgUrlMap___closed__0));
v___x_1665_ = l_Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0(v_pkgUrlMap_1529_);
v___x_1666_ = l_Lean_Json_compress(v___x_1665_);
v___x_1667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1666_);
v___x_1668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1664_);
lean_ctor_set(v___x_1668_, 1, v___x_1667_);
v___x_1669_ = ((lean_object*)(l_Lake_Env_compute___closed__4));
if (v_noCache_1530_ == 0)
{
lean_object* v___x_1670_; 
v___x_1670_ = ((lean_object*)(l_Lake_Env_baseVars___closed__1));
v___y_1641_ = v___y_1656_;
v___y_1642_ = v___x_1669_;
v___y_1643_ = v___x_1668_;
v___y_1644_ = v___y_1658_;
v___y_1645_ = v___x_1663_;
v___y_1646_ = v___y_1659_;
v___y_1647_ = v___y_1661_;
v___y_1648_ = v___y_1660_;
v___y_1649_ = v___x_1670_;
goto v___jp_1640_;
}
else
{
lean_object* v___x_1671_; 
v___x_1671_ = ((lean_object*)(l_Lake_Env_baseVars___closed__2));
v___y_1641_ = v___y_1656_;
v___y_1642_ = v___x_1669_;
v___y_1643_ = v___x_1668_;
v___y_1644_ = v___y_1658_;
v___y_1645_ = v___x_1663_;
v___y_1646_ = v___y_1659_;
v___y_1647_ = v___y_1661_;
v___y_1648_ = v___y_1660_;
v___y_1649_ = v___x_1671_;
goto v___jp_1640_;
}
}
v___jp_1672_:
{
lean_object* v_home_1677_; lean_object* v_lake_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; 
v_home_1677_ = lean_ctor_get(v_lake_1526_, 0);
lean_inc_ref(v_home_1677_);
v_lake_1678_ = lean_ctor_get(v_lake_1526_, 5);
lean_inc_ref(v_lake_1678_);
lean_dec_ref(v_lake_1526_);
lean_inc_ref(v___y_1675_);
v___x_1679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1679_, 0, v___y_1675_);
lean_ctor_set(v___x_1679_, 1, v___y_1676_);
v___x_1680_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__1));
v___x_1681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1681_, 0, v_lake_1678_);
v___x_1682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1682_, 0, v___x_1680_);
lean_ctor_set(v___x_1682_, 1, v___x_1681_);
v___x_1683_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__5));
v___x_1684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1684_, 0, v_home_1677_);
v___x_1685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1683_);
lean_ctor_set(v___x_1685_, 1, v___x_1684_);
v___x_1686_ = ((lean_object*)(l_Lake_Env_compute___closed__9));
if (lean_obj_tag(v_lakeConfig_x3f_1533_) == 1)
{
lean_object* v_val_1687_; lean_object* v___x_1689_; uint8_t v_isShared_1690_; uint8_t v_isSharedCheck_1694_; 
v_val_1687_ = lean_ctor_get(v_lakeConfig_x3f_1533_, 0);
v_isSharedCheck_1694_ = !lean_is_exclusive(v_lakeConfig_x3f_1533_);
if (v_isSharedCheck_1694_ == 0)
{
v___x_1689_ = v_lakeConfig_x3f_1533_;
v_isShared_1690_ = v_isSharedCheck_1694_;
goto v_resetjp_1688_;
}
else
{
lean_inc(v_val_1687_);
lean_dec(v_lakeConfig_x3f_1533_);
v___x_1689_ = lean_box(0);
v_isShared_1690_ = v_isSharedCheck_1694_;
goto v_resetjp_1688_;
}
v_resetjp_1688_:
{
lean_object* v___x_1692_; 
if (v_isShared_1690_ == 0)
{
v___x_1692_ = v___x_1689_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v_val_1687_);
v___x_1692_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
v___y_1656_ = v___x_1682_;
v___y_1657_ = v___x_1686_;
v___y_1658_ = v___y_1673_;
v___y_1659_ = v___y_1674_;
v___y_1660_ = v___x_1679_;
v___y_1661_ = v___x_1685_;
v___y_1662_ = v___x_1692_;
goto v___jp_1655_;
}
}
}
else
{
lean_object* v___x_1695_; 
lean_dec(v_lakeConfig_x3f_1533_);
v___x_1695_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__16));
v___y_1656_ = v___x_1682_;
v___y_1657_ = v___x_1686_;
v___y_1658_ = v___y_1673_;
v___y_1659_ = v___y_1674_;
v___y_1660_ = v___x_1679_;
v___y_1661_ = v___x_1685_;
v___y_1662_ = v___x_1695_;
goto v___jp_1655_;
}
}
v___jp_1696_:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; 
lean_inc_ref(v___y_1697_);
v___x_1700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1700_, 0, v___y_1697_);
lean_ctor_set(v___x_1700_, 1, v___y_1699_);
v___x_1701_ = ((lean_object*)(l_Lake_Env_computeToolchain___closed__0));
v___x_1702_ = lean_string_utf8_byte_size(v_toolchain_1539_);
v___x_1703_ = lean_unsigned_to_nat(0u);
v___x_1704_ = lean_nat_dec_eq(v___x_1702_, v___x_1703_);
if (v___x_1704_ == 0)
{
lean_object* v___x_1705_; 
v___x_1705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1705_, 0, v_toolchain_1539_);
v___y_1673_ = v___x_1700_;
v___y_1674_ = v___y_1698_;
v___y_1675_ = v___x_1701_;
v___y_1676_ = v___x_1705_;
goto v___jp_1672_;
}
else
{
lean_object* v___x_1706_; 
lean_dec_ref(v_toolchain_1539_);
v___x_1706_ = lean_box(0);
v___y_1673_ = v___x_1700_;
v___y_1674_ = v___y_1698_;
v___y_1675_ = v___x_1701_;
v___y_1676_ = v___x_1706_;
goto v___jp_1672_;
}
}
v___jp_1708_:
{
lean_object* v___x_1710_; lean_object* v___x_1711_; 
v___x_1710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1710_, 0, v___x_1707_);
lean_ctor_set(v___x_1710_, 1, v___y_1709_);
v___x_1711_ = ((lean_object*)(l_Lake_Env_baseVars___closed__4));
if (lean_obj_tag(v_elan_x3f_1528_) == 0)
{
lean_object* v___x_1712_; 
v___x_1712_ = lean_box(0);
v___y_1697_ = v___x_1711_;
v___y_1698_ = v___x_1710_;
v___y_1699_ = v___x_1712_;
goto v___jp_1696_;
}
else
{
lean_object* v_val_1713_; lean_object* v___x_1715_; uint8_t v_isShared_1716_; uint8_t v_isSharedCheck_1721_; 
v_val_1713_ = lean_ctor_get(v_elan_x3f_1528_, 0);
v_isSharedCheck_1721_ = !lean_is_exclusive(v_elan_x3f_1528_);
if (v_isSharedCheck_1721_ == 0)
{
v___x_1715_ = v_elan_x3f_1528_;
v_isShared_1716_ = v_isSharedCheck_1721_;
goto v_resetjp_1714_;
}
else
{
lean_inc(v_val_1713_);
lean_dec(v_elan_x3f_1528_);
v___x_1715_ = lean_box(0);
v_isShared_1716_ = v_isSharedCheck_1721_;
goto v_resetjp_1714_;
}
v_resetjp_1714_:
{
lean_object* v_home_1717_; lean_object* v___x_1719_; 
v_home_1717_ = lean_ctor_get(v_val_1713_, 0);
lean_inc_ref(v_home_1717_);
lean_dec(v_val_1713_);
if (v_isShared_1716_ == 0)
{
lean_ctor_set(v___x_1715_, 0, v_home_1717_);
v___x_1719_ = v___x_1715_;
goto v_reusejp_1718_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v_home_1717_);
v___x_1719_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1718_;
}
v_reusejp_1718_:
{
v___y_1697_ = v___x_1711_;
v___y_1698_ = v___x_1710_;
v___y_1699_ = v___x_1719_;
goto v___jp_1696_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1726_, lean_object* v_msg_1727_){
_start:
{
lean_object* v___x_1728_; 
v___x_1728_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0_spec__1___redArg(v_msg_1727_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0(lean_object* v_00_u03b2_1729_, lean_object* v_k_1730_, lean_object* v_v_1731_, lean_object* v_t_1732_){
_start:
{
lean_object* v___x_1733_; 
v___x_1733_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__0___redArg(v_k_1730_, v_v_1731_, v_t_1732_);
return v___x_1733_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1(lean_object* v_init_1734_, lean_object* v_t_1735_){
_start:
{
lean_object* v___x_1736_; 
v___x_1736_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lake_Env_baseVars_spec__0_spec__1_spec__3(v_init_1734_, v_t_1735_);
return v___x_1736_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__0(lean_object* v_x_1737_){
_start:
{
lean_object* v___x_1738_; 
v___x_1738_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__16));
return v___x_1738_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__0___boxed(lean_object* v_x_1739_){
_start:
{
lean_object* v_res_1740_; 
v_res_1740_ = l_Lake_Env_vars___lam__0(v_x_1739_);
lean_dec(v_x_1739_);
return v_res_1740_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__1(uint8_t v_b_1745_){
_start:
{
if (v_b_1745_ == 0)
{
lean_object* v___x_1746_; 
v___x_1746_ = ((lean_object*)(l_Lake_Env_vars___lam__1___closed__0));
return v___x_1746_;
}
else
{
lean_object* v___x_1747_; 
v___x_1747_ = ((lean_object*)(l_Lake_Env_vars___lam__1___closed__1));
return v___x_1747_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars___lam__1___boxed(lean_object* v_b_1748_){
_start:
{
uint8_t v_b_boxed_1749_; lean_object* v_res_1750_; 
v_b_boxed_1749_ = lean_unbox(v_b_1748_);
v_res_1750_ = l_Lake_Env_vars___lam__1(v_b_boxed_1749_);
return v_res_1750_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_vars(lean_object* v_env_1751_){
_start:
{
lean_object* v_enableArtifactCache_x3f_1752_; lean_object* v_restoreAllArtifacts_x3f_1753_; lean_object* v_lakeCache_x3f_1754_; lean_object* v___x_1755_; lean_object* v___y_1757_; lean_object* v___y_1758_; lean_object* v___y_1759_; lean_object* v___y_1760_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___y_1801_; lean_object* v___x_1808_; lean_object* v___y_1810_; 
v_enableArtifactCache_x3f_1752_ = lean_ctor_get(v_env_1751_, 6);
v_restoreAllArtifacts_x3f_1753_ = lean_ctor_get(v_env_1751_, 7);
v_lakeCache_x3f_1754_ = lean_ctor_get(v_env_1751_, 8);
lean_inc(v_lakeCache_x3f_1754_);
lean_inc_ref(v_env_1751_);
v___x_1755_ = l_Lake_Env_baseVars(v_env_1751_);
v___x_1808_ = ((lean_object*)(l___private_Lake_Config_Env_0__Lake_Env_computeEnvCache_x3f___closed__0));
if (lean_obj_tag(v_lakeCache_x3f_1754_) == 1)
{
lean_object* v_val_1817_; lean_object* v___x_1819_; uint8_t v_isShared_1820_; uint8_t v_isSharedCheck_1824_; 
v_val_1817_ = lean_ctor_get(v_lakeCache_x3f_1754_, 0);
v_isSharedCheck_1824_ = !lean_is_exclusive(v_lakeCache_x3f_1754_);
if (v_isSharedCheck_1824_ == 0)
{
v___x_1819_ = v_lakeCache_x3f_1754_;
v_isShared_1820_ = v_isSharedCheck_1824_;
goto v_resetjp_1818_;
}
else
{
lean_inc(v_val_1817_);
lean_dec(v_lakeCache_x3f_1754_);
v___x_1819_ = lean_box(0);
v_isShared_1820_ = v_isSharedCheck_1824_;
goto v_resetjp_1818_;
}
v_resetjp_1818_:
{
lean_object* v___x_1822_; 
if (v_isShared_1820_ == 0)
{
v___x_1822_ = v___x_1819_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1823_; 
v_reuseFailAlloc_1823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1823_, 0, v_val_1817_);
v___x_1822_ = v_reuseFailAlloc_1823_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
v___y_1810_ = v___x_1822_;
goto v___jp_1809_;
}
}
}
else
{
lean_object* v___x_1825_; 
lean_dec(v_lakeCache_x3f_1754_);
v___x_1825_ = ((lean_object*)(l_Lake_Env_noToolchainVars___closed__16));
v___y_1810_ = v___x_1825_;
goto v___jp_1809_;
}
v___jp_1756_:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v_vars_1790_; uint8_t v___x_1791_; 
lean_inc_ref(v___y_1759_);
v___x_1761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1761_, 0, v___y_1759_);
lean_ctor_set(v___x_1761_, 1, v___y_1760_);
v___x_1762_ = ((lean_object*)(l_Lake_Env_compute___closed__16));
v___x_1763_ = l_Lake_Env_leanPath(v_env_1751_);
v___x_1764_ = l_System_SearchPath_toString(v___x_1763_);
v___x_1765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1765_, 0, v___x_1764_);
v___x_1766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1766_, 0, v___x_1762_);
lean_ctor_set(v___x_1766_, 1, v___x_1765_);
v___x_1767_ = ((lean_object*)(l_Lake_Env_compute___closed__17));
v___x_1768_ = l_Lake_Env_leanSrcPath(v_env_1751_);
v___x_1769_ = l_System_SearchPath_toString(v___x_1768_);
v___x_1770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1770_, 0, v___x_1769_);
v___x_1771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1767_);
lean_ctor_set(v___x_1771_, 1, v___x_1770_);
v___x_1772_ = ((lean_object*)(l_Lake_Env_compute___closed__15));
v___x_1773_ = l_Lake_Env_leanGithash(v_env_1751_);
v___x_1774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1774_, 0, v___x_1773_);
v___x_1775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1775_, 0, v___x_1772_);
lean_ctor_set(v___x_1775_, 1, v___x_1774_);
v___x_1776_ = ((lean_object*)(l_Lake_Env_compute___closed__18));
v___x_1777_ = l_Lake_Env_path(v_env_1751_);
v___x_1778_ = l_System_SearchPath_toString(v___x_1777_);
v___x_1779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1779_, 0, v___x_1778_);
v___x_1780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1780_, 0, v___x_1776_);
lean_ctor_set(v___x_1780_, 1, v___x_1779_);
v___x_1781_ = lean_unsigned_to_nat(7u);
v___x_1782_ = lean_mk_empty_array_with_capacity(v___x_1781_);
v___x_1783_ = lean_array_push(v___x_1782_, v___y_1758_);
v___x_1784_ = lean_array_push(v___x_1783_, v___y_1757_);
v___x_1785_ = lean_array_push(v___x_1784_, v___x_1761_);
v___x_1786_ = lean_array_push(v___x_1785_, v___x_1766_);
v___x_1787_ = lean_array_push(v___x_1786_, v___x_1771_);
v___x_1788_ = lean_array_push(v___x_1787_, v___x_1775_);
v___x_1789_ = lean_array_push(v___x_1788_, v___x_1780_);
v_vars_1790_ = l_Array_append___redArg(v___x_1755_, v___x_1789_);
lean_dec_ref(v___x_1789_);
v___x_1791_ = l_System_Platform_isWindows;
if (v___x_1791_ == 0)
{
lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; 
v___x_1792_ = l_Lake_sharedLibPathEnvVar;
v___x_1793_ = l_Lake_Env_sharedLibPath(v_env_1751_);
v___x_1794_ = l_System_SearchPath_toString(v___x_1793_);
v___x_1795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1795_, 0, v___x_1794_);
v___x_1796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1796_, 0, v___x_1792_);
lean_ctor_set(v___x_1796_, 1, v___x_1795_);
v___x_1797_ = lean_array_push(v_vars_1790_, v___x_1796_);
return v___x_1797_;
}
else
{
lean_dec_ref(v_env_1751_);
return v_vars_1790_;
}
}
v___jp_1798_:
{
lean_object* v___x_1802_; lean_object* v___x_1803_; 
lean_inc_ref(v___y_1799_);
v___x_1802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1802_, 0, v___y_1799_);
lean_ctor_set(v___x_1802_, 1, v___y_1801_);
v___x_1803_ = ((lean_object*)(l_Lake_Env_compute___closed__8));
if (lean_obj_tag(v_restoreAllArtifacts_x3f_1753_) == 1)
{
lean_object* v_val_1804_; uint8_t v___x_1805_; lean_object* v___x_1806_; 
v_val_1804_ = lean_ctor_get(v_restoreAllArtifacts_x3f_1753_, 0);
v___x_1805_ = lean_unbox(v_val_1804_);
v___x_1806_ = l_Lake_Env_vars___lam__1(v___x_1805_);
v___y_1757_ = v___x_1802_;
v___y_1758_ = v___y_1800_;
v___y_1759_ = v___x_1803_;
v___y_1760_ = v___x_1806_;
goto v___jp_1756_;
}
else
{
lean_object* v___x_1807_; 
v___x_1807_ = l_Lake_Env_vars___lam__0(v_restoreAllArtifacts_x3f_1753_);
v___y_1757_ = v___x_1802_;
v___y_1758_ = v___y_1800_;
v___y_1759_ = v___x_1803_;
v___y_1760_ = v___x_1807_;
goto v___jp_1756_;
}
}
v___jp_1809_:
{
lean_object* v___x_1811_; lean_object* v___x_1812_; 
v___x_1811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1811_, 0, v___x_1808_);
lean_ctor_set(v___x_1811_, 1, v___y_1810_);
v___x_1812_ = ((lean_object*)(l_Lake_Env_compute___closed__7));
if (lean_obj_tag(v_enableArtifactCache_x3f_1752_) == 1)
{
lean_object* v_val_1813_; uint8_t v___x_1814_; lean_object* v___x_1815_; 
v_val_1813_ = lean_ctor_get(v_enableArtifactCache_x3f_1752_, 0);
v___x_1814_ = lean_unbox(v_val_1813_);
v___x_1815_ = l_Lake_Env_vars___lam__1(v___x_1814_);
v___y_1799_ = v___x_1812_;
v___y_1800_ = v___x_1811_;
v___y_1801_ = v___x_1815_;
goto v___jp_1798_;
}
else
{
lean_object* v___x_1816_; 
v___x_1816_ = l_Lake_Env_vars___lam__0(v_enableArtifactCache_x3f_1752_);
v___y_1799_ = v___x_1812_;
v___y_1800_ = v___x_1811_;
v___y_1801_ = v___x_1816_;
goto v___jp_1798_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanSearchPath(lean_object* v_env_1826_){
_start:
{
lean_object* v_lake_1827_; lean_object* v_lean_1828_; lean_object* v_libDir_1829_; lean_object* v_leanLibDir_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; 
v_lake_1827_ = lean_ctor_get(v_env_1826_, 0);
v_lean_1828_ = lean_ctor_get(v_env_1826_, 1);
v_libDir_1829_ = lean_ctor_get(v_lake_1827_, 3);
v_leanLibDir_1830_ = lean_ctor_get(v_lean_1828_, 3);
v___x_1831_ = l_Lake_Env_leanPath(v_env_1826_);
lean_inc_ref(v_leanLibDir_1830_);
v___x_1832_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1832_, 0, v_leanLibDir_1830_);
lean_ctor_set(v___x_1832_, 1, v___x_1831_);
lean_inc_ref(v_libDir_1829_);
v___x_1833_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1833_, 0, v_libDir_1829_);
lean_ctor_set(v___x_1833_, 1, v___x_1832_);
return v___x_1833_;
}
}
LEAN_EXPORT lean_object* l_Lake_Env_leanSearchPath___boxed(lean_object* v_env_1834_){
_start:
{
lean_object* v_res_1835_; 
v_res_1835_ = l_Lake_Env_leanSearchPath(v_env_1834_);
lean_dec_ref(v_env_1834_);
return v_res_1835_;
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
