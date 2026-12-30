// Lean compiler output
// Module: Lake.CLI.Sandbox
// Imports: public import Lake.CLI.Check public import Lake.Config.Env import Lake.Load.Resolve import Init.Data.String.Search import Init.Data.String.TakeDrop import Init.Data.ToString.Macro import Init.System.IO import Init.System.Platform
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t l_System_FilePath_pathExists(lean_object*);
uint8_t l_System_FilePath_isAbsolute(lean_object*);
lean_object* lean_io_realpath(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_FS_readFile(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_io_remove_file(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l___private_Lake_CLI_Check_0__Lake_Check_sandboxEnv(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l___private_Lake_CLI_Check_0__Lake_Check_buildSeatbeltArgs(lean_object*, lean_object*);
extern lean_object* l_Lake_Check_seatbeltExe;
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_io_getenv(lean_object*);
lean_object* l_String_decEq___boxed(lean_object*, lean_object*);
lean_object* lean_get_stderr();
lean_object* lean_io_process_spawn(lean_object*);
struct lean_results_1 l_IO_Process_Child_wait(lean_object*, lean_object*);
extern lean_object* l_Lake_Check_noSandboxEnvVar;
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_System_SearchPath_parse(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_List_eraseDupsBy___redArg(lean_object*, lean_object*);
lean_object* l_System_SearchPath_toString(lean_object*);
lean_object* l_System_FilePath_fileName(lean_object*);
lean_object* l_System_FilePath_withFileName(lean_object*, lean_object*);
struct lean_results_1 l_IO_FS_createDirAll(lean_object*);
struct lean_results_1 l_Lake_Check_whichExe(lean_object*);
extern uint8_t l_System_Platform_isOSX;
struct lean_results_1 l_IO_Process_output(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
extern uint8_t l_System_Platform_isLinux;
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_io_current_dir();
struct lean_results_1 l_Lake_Check_forbiddenPaths();
extern lean_object* l_Lake_toolchainFileName;
struct lean_results_1 l_IO_FS_writeFile(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_ToolchainVer_ofString(lean_object*);
extern uint32_t l_Lake_restartCode;
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* l_Lake_Env_noToolchainVars(lean_object*);
uint8_t l_Lake_ToolchainVer_blt(lean_object*, lean_object*);
struct lean_results_1 l___private_Lake_CLI_Check_0__Lake_Check_withSandboxInvocation_checkRoot();
lean_object* l___private_Lake_CLI_Check_0__Lake_Check_buildBwrapArgs(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_create_tempdir();
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
lean_object* lean_io_create_dir(lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "LAKE_CACHE_REVISION_ENDPOINT"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "LAKE_SANDBOX"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__1 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ELAN_HOME"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__2 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__2_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "ELAN_TOOLCHAIN"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__3 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__3_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "LAKE_PKG_URL_MAP"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__4 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__4_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "LAKE_OVERRIDE_LEAN"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__5 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__5_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "LAKE_CACHE_SERVICE"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__6 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__6_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "LAKE_CACHE_ARTIFACT_ENDPOINT"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__7 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__7_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "LAKE_HOME"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__8 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__8_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "LAKE_NO_CACHE"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__9 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__9_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "LAKE_ARTIFACT_CACHE"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__10 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__10_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "LAKE_RESTORE_ARTIFACTS"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__11 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__11_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "LEAN_NUM_THREADS"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__12 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__12_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "LEAN_ABORT_ON_PANIC"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__13 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__13_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "LEAN_BACKTRACE"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__14 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__14_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LAKE"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__15 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__15_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "LEAN_SYSROOT"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__16 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__16_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "LEAN_CC"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__17 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__17_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "LEAN_AR"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__18 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__18_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "LEAN_GITHASH"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__19 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__19_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "RESERVOIR_API_BASE_URL"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__20 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__20_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LEAN"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__21 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__21_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "LEAN_PATH"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__22 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__22_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "LEAN_SRC_PATH"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__23 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__23_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "HTTPS_PROXY"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__24 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__24_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "NO_PROXY"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__25 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__25_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ALL_PROXY"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__26 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__26_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "RESERVOIR_API_URL"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__27 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__27_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "https_proxy"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__28 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__28_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "no_proxy"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__29 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__29_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "all_proxy"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__30 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__30_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "HTTP_PROXY"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__31 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__31_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "SSL_CERT_DIR"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__32 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__32_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "CURL_CA_BUNDLE"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__33 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__33_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "GIT_SSL_CAINFO"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__34 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__34_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "http_proxy"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__35 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__35_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "NIX_LD"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__36 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__36_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "NIX_LD_LIBRARY_PATH"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__37 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__37_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "NIX_SSL_CERT_FILE"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__38 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__38_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "SSL_CERT_FILE"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__39 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__39_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "CPATH"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__40 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__40_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "C_INCLUDE_PATH"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__41 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__41_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "CC"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__42 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__42_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "CXX"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__43 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__43_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "LC_TIME"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__44 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__44_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "LD_LIBRARY_PATH"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__45 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__45_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "DYLD_LIBRARY_PATH"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__46 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__46_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "LIBRARY_PATH"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__47 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__47_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "LC_CTYPE"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__48 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__48_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "LC_MESSAGES"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__49 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__49_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "LC_MONETARY"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__50 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__50_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "LC_NUMERIC"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__51 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__51_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LANG"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__52 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__52_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "LANGUAGE"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__53 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__53_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "LC_ALL"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__54 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__54_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "LC_COLLATE"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__55 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__55_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "TZ"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__56 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__56_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "USER"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__57 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__57_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "LOGNAME"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__58 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__58_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "SHELL"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__59 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__59_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "PATH"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__60 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__60_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "TERM"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__61 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__61_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "COLORTERM"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__62 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__62_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "NO_COLOR"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__63 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__63_value;
static const lean_array_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*64, .m_other = 0, .m_tag = 246}, .m_size = 64, .m_capacity = 64, .m_data = {((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__60_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__61_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__62_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__63_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__56_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__57_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__58_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__59_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__52_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__53_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__54_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__55_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__48_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__49_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__50_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__51_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__44_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__45_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__46_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__47_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__40_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__41_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__42_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__43_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__36_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__37_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__38_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__39_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__32_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__33_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__34_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__35_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__28_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__29_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__30_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__31_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__24_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__25_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__26_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__27_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__20_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__21_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__22_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__23_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__16_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__17_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__18_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__19_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__12_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__13_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__14_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__15_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__8_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__9_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__10_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__11_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__4_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__5_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__6_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__7_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__0_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__1_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__2_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__3_value)}};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__64 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__64_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__64_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv();
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___boxed(lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "-sandbox"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f___boxed(lean_object*, lean_object*);
static const lean_closure_object l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1___closed__0 = (const lean_object*)&l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "LAKE_CACHE_DIR"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__1 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__2 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__2_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "ELAN"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__3 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__3_value;
static const lean_ctor_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__2_value)}};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__4 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__4_value;
static const lean_ctor_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__3_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__4_value)}};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__5 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__5_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "LAKE_CONFIG"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__6 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "\nUse `--inadvisably-no-sandbox` or set `"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "=1` to run without the sandbox."};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__1 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "env"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__0_value;
static const lean_ctor_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(2, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__1 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-i"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__2 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__2_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "--ro-bind"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__3 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__3_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "--unshare-all"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__4 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__4_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "--die-with-parent"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__5 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__5_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "--"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__6 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__6_value;
static lean_once_cell_t l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__7;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__8 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__8_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "` cannot create a sandbox here:\n"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__9 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__9_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "the sandbox needs `"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__10 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__10_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "` (bubblewrap), and it was not found"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__11 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__11_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "COMPARATOR_BWRAP"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__12 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__12_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "bwrap"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__13 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__13_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "there is no sandbox for this platform"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__14 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__14_value;
static lean_once_cell_t l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__15;
static lean_once_cell_t l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__16;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "`, and it was not found"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__17 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__17_value;
static lean_once_cell_t l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__18;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "the sandbox needs `env` on PATH"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__19 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__19_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox();
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "the sandboxed command changed '"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "' to something other than a newer release or nightly of Lean; the change was undone"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__1 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "info: restarting Lake via Elan"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__2 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__2_value;
static const lean_ctor_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__3 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__3_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "run"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__4 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__4_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "--install"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__5 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__5_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lake"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__6 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__6_value;
static lean_once_cell_t l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__7;
static lean_once_cell_t l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__8;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "info: no Elan detected; you will need to manually restart Lake"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__9 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ".lake"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__0_value;
static const lean_array_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__1 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "="};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__2_value)}};
static const lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1___closed__0 = (const lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "LAKE_INADVISABLY_NO_SANDBOX"};
static const lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__0 = (const lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__0_value;
static const lean_string_object l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "1"};
static const lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__1 = (const lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__1_value;
static const lean_ctor_object l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__1_value)}};
static const lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__2 = (const lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__2_value;
static const lean_ctor_object l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__0_value),((lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__2_value)}};
static const lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__3 = (const lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__3_value;
static lean_once_cell_t l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__4;
static const lean_string_object l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "home"};
static const lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__5 = (const lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__5_value;
static const lean_string_object l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "tmp"};
static const lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__6 = (const lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__6_value;
static const lean_string_object l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "/bin/rm"};
static const lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__7 = (const lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__7_value;
static const lean_string_object l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "-rf"};
static const lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__8 = (const lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__8_value;
static lean_once_cell_t l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__9;
static const lean_string_object l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HOME"};
static const lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__10 = (const lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__10_value;
static const lean_string_object l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "TMPDIR"};
static const lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__11 = (const lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__11_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = ".git"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolving(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolving___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "--log-level=error"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "resolve-deps"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__1 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__1_value;
static const lean_array_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__0_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__1_value)}};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__2 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Sandbox_run(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Sandbox_run___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0_spec__0(lean_object* v_as_196_, size_t v_i_197_, size_t v_stop_198_, lean_object* v_b_199_){
_start:
{
lean_object* v_a_202_; uint8_t v___x_207_; 
v___x_207_ = lean_usize_dec_eq(v_i_197_, v_stop_198_);
if (v___x_207_ == 0)
{
lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_208_ = lean_array_uget_borrowed(v_as_196_, v_i_197_);
v___x_209_ = lean_io_getenv(v___x_208_);
if (!lean_is_scalar(v___x_209_))
{
lean_object* v_val_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
v_val_210_ = lean_ctor_get(v___x_209_, 0);
lean_inc(v_val_210_);
lean_dec_ref_known(v___x_209_, 1);
lean_inc(v___x_208_);
v___x_211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_211_, 0, v___x_208_);
lean_ctor_set(v___x_211_, 1, v_val_210_);
v___x_212_ = lean_array_push(v_b_199_, v___x_211_);
v_a_202_ = v___x_212_;
goto v___jp_201_;
}
else
{
v_a_202_ = v_b_199_;
goto v___jp_201_;
}
}
else
{
uint8_t v_tag_213_; 
v_tag_213_ = 0;
struct lean_results_1 _res = {v_b_199_, v_tag_213_};
return _res;
}
v___jp_201_:
{
size_t v___x_203_; size_t v___x_204_; 
v___x_203_ = ((size_t)1ULL);
v___x_204_ = lean_usize_add(v_i_197_, v___x_203_);
v_i_197_ = v___x_204_;
v_b_199_ = v_a_202_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0_spec__0___boxed(lean_object* v_as_214_, lean_object* v_i_215_, lean_object* v_stop_216_, lean_object* v_b_217_, lean_object* v___y_218_){
_start:
{
size_t v_i_boxed_219_; size_t v_stop_boxed_220_; lean_object* v_res_221_; 
v_i_boxed_219_ = lean_unbox_usize(v_i_215_);
lean_dec(v_i_215_);
v_stop_boxed_220_ = lean_unbox_usize(v_stop_216_);
lean_dec(v_stop_216_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0_spec__0(v_as_214_, v_i_boxed_219_, v_stop_boxed_220_, v_b_217_);
v_res_221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_221_, 0, _res.v0);
}
lean_dec_ref(v_as_214_);
return v_res_221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0(lean_object* v_as_224_, lean_object* v_start_225_, lean_object* v_stop_226_){
_start:
{
lean_object* v___x_228_; uint8_t v___x_229_; 
v___x_228_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0___closed__0));
v___x_229_ = lean_nat_dec_lt(v_start_225_, v_stop_226_);
if (v___x_229_ == 0)
{
uint8_t v_tag_230_; 
v_tag_230_ = 0;
struct lean_results_1 _res = {v___x_228_, v_tag_230_};
return _res;
}
else
{
lean_object* v___x_231_; uint8_t v___x_232_; 
v___x_231_ = lean_array_get_size(v_as_224_);
v___x_232_ = lean_nat_dec_le(v_stop_226_, v___x_231_);
if (v___x_232_ == 0)
{
uint8_t v___x_233_; 
v___x_233_ = lean_nat_dec_lt(v_start_225_, v___x_231_);
if (v___x_233_ == 0)
{
uint8_t v_tag_234_; 
v_tag_234_ = 0;
struct lean_results_1 _res = {v___x_228_, v_tag_234_};
return _res;
}
else
{
size_t v___x_235_; size_t v___x_236_; 
v___x_235_ = lean_usize_of_nat(v_start_225_);
v___x_236_ = lean_usize_of_nat(v___x_231_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0_spec__0(v_as_224_, v___x_235_, v___x_236_, v___x_228_);
}
}
else
{
size_t v___x_239_; size_t v___x_240_; 
v___x_239_ = lean_usize_of_nat(v_start_225_);
v___x_240_ = lean_usize_of_nat(v_stop_226_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0_spec__0(v_as_224_, v___x_239_, v___x_240_, v___x_228_);
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0___boxed(lean_object* v_as_243_, lean_object* v_start_244_, lean_object* v_stop_245_, lean_object* v___y_246_){
_start:
{
lean_object* v_res_247_; 
{
struct lean_results_1 _res = l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0(v_as_243_, v_start_244_, v_stop_245_);
v_res_247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_247_, 0, _res.v0);
}
lean_dec(v_stop_245_);
lean_dec(v_start_244_);
lean_dec_ref(v_as_243_);
return v_res_247_;
}
}
static lean_object* _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___closed__0(void){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_248_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars));
v___x_249_ = lean_array_get_size(v___x_248_);
return v___x_249_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv(){
_start:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_251_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars));
v___x_252_ = lean_unsigned_to_nat(0u);
v___x_253_ = lean_obj_once(&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___closed__0, &l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___closed__0_once, _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___closed__0);
return l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0(v___x_251_, v___x_252_, v___x_253_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___boxed(lean_object* v_a_256_){
_start:
{
lean_object* v_res_257_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv();
v_res_257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_257_, 0, _res.v0);
}
return v_res_257_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder(lean_object* v_root_259_, lean_object* v_path_260_){
_start:
{
uint8_t v___x_261_; 
v___x_261_ = lean_string_dec_eq(v_path_260_, v_root_259_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; uint8_t v___x_266_; 
v___x_262_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder___closed__0));
v___x_263_ = lean_string_append(v_root_259_, v___x_262_);
v___x_264_ = lean_string_utf8_byte_size(v_path_260_);
v___x_265_ = lean_string_utf8_byte_size(v___x_263_);
v___x_266_ = lean_nat_dec_le(v___x_265_, v___x_264_);
if (v___x_266_ == 0)
{
lean_dec_ref(v___x_263_);
return v___x_266_;
}
else
{
lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_267_ = lean_unsigned_to_nat(0u);
v___x_268_ = lean_string_memcmp(v_path_260_, v___x_263_, v___x_267_, v___x_267_, v___x_265_);
lean_dec_ref(v___x_263_);
return v___x_268_;
}
}
else
{
lean_dec_ref(v_root_259_);
return v___x_261_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder___boxed(lean_object* v_root_269_, lean_object* v_path_270_){
_start:
{
uint8_t v_res_271_; lean_object* v_r_272_; 
v_res_271_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder(v_root_269_, v_path_270_);
lean_dec_ref(v_path_270_);
v_r_272_ = lean_box(v_res_271_);
return v_r_272_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden_spec__0(lean_object* v_path_273_, lean_object* v_as_274_, size_t v_i_275_, size_t v_stop_276_){
_start:
{
uint8_t v___x_277_; 
v___x_277_ = lean_usize_dec_eq(v_i_275_, v_stop_276_);
if (v___x_277_ == 0)
{
lean_object* v___x_278_; uint8_t v___x_279_; 
v___x_278_ = lean_array_uget_borrowed(v_as_274_, v_i_275_);
lean_inc(v___x_278_);
v___x_279_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder(v___x_278_, v_path_273_);
if (v___x_279_ == 0)
{
size_t v___x_280_; size_t v___x_281_; 
v___x_280_ = ((size_t)1ULL);
v___x_281_ = lean_usize_add(v_i_275_, v___x_280_);
v_i_275_ = v___x_281_;
goto _start;
}
else
{
return v___x_279_;
}
}
else
{
uint8_t v___x_283_; 
v___x_283_ = 0;
return v___x_283_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden_spec__0___boxed(lean_object* v_path_284_, lean_object* v_as_285_, lean_object* v_i_286_, lean_object* v_stop_287_){
_start:
{
size_t v_i_boxed_288_; size_t v_stop_boxed_289_; uint8_t v_res_290_; lean_object* v_r_291_; 
v_i_boxed_288_ = lean_unbox_usize(v_i_286_);
lean_dec(v_i_286_);
v_stop_boxed_289_ = lean_unbox_usize(v_stop_287_);
lean_dec(v_stop_287_);
v_res_290_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden_spec__0(v_path_284_, v_as_285_, v_i_boxed_288_, v_stop_boxed_289_);
lean_dec_ref(v_as_285_);
lean_dec_ref(v_path_284_);
v_r_291_ = lean_box(v_res_290_);
return v_r_291_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden(lean_object* v_forbidden_292_, lean_object* v_path_293_){
_start:
{
lean_object* v___x_295_; lean_object* v___x_296_; uint8_t v___x_297_; 
v___x_295_ = lean_unsigned_to_nat(0u);
v___x_296_ = lean_array_get_size(v_forbidden_292_);
v___x_297_ = lean_nat_dec_lt(v___x_295_, v___x_296_);
if (v___x_297_ == 0)
{
uint8_t v_tag_298_; 
v_tag_298_ = 0;
struct lean_results_1 _res = {v_path_293_, v_tag_298_};
return _res;
}
else
{
if (v___x_297_ == 0)
{
uint8_t v_tag_299_; 
v_tag_299_ = 0;
struct lean_results_1 _res = {v_path_293_, v_tag_299_};
return _res;
}
else
{
size_t v___x_300_; size_t v___x_301_; uint8_t v___x_302_; 
v___x_300_ = ((size_t)0ULL);
v___x_301_ = lean_usize_of_nat(v___x_296_);
v___x_302_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden_spec__0(v_path_293_, v_forbidden_292_, v___x_300_, v___x_301_);
if (v___x_302_ == 0)
{
uint8_t v_tag_303_; 
v_tag_303_ = 0;
struct lean_results_1 _res = {v_path_293_, v_tag_303_};
return _res;
}
else
{
lean_object* v___x_304_; 
lean_inc_ref(v_path_293_);
v___x_304_ = lean_io_realpath(v_path_293_);
if (lean_ptr_tag(v___x_304_) == 0)
{
lean_dec_ref(v_path_293_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_304_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_304_);
lean_dec_ref(v___x_304_);
return _res;
}
else
{
uint8_t v_tag_305_; 
lean_dec_ref_known(v___x_304_, 1);
v_tag_305_ = 0;
struct lean_results_1 _res = {v_path_293_, v_tag_305_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden___boxed(lean_object* v_forbidden_306_, lean_object* v_path_307_, lean_object* v_a_308_){
_start:
{
lean_object* v_res_309_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden(v_forbidden_306_, v_path_307_);
v_res_309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_309_, 0, _res.v0);
}
lean_dec_ref(v_forbidden_306_);
return v_res_309_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f(lean_object* v_lakeEnv_311_){
_start:
{
lean_object* v_lakeCache_x3f_316_; 
v_lakeCache_x3f_316_ = lean_ctor_get(v_lakeEnv_311_, 8);
lean_inc(v_lakeCache_x3f_316_);
lean_dec_ref(v_lakeEnv_311_);
if (lean_obj_tag(v_lakeCache_x3f_316_) == 1)
{
lean_object* v_val_317_; lean_object* v___x_318_; 
v_val_317_ = lean_ctor_get(v_lakeCache_x3f_316_, 0);
lean_inc_n(v_val_317_, 2);
lean_dec_ref_known(v_lakeCache_x3f_316_, 1);
v___x_318_ = l_System_FilePath_fileName(v_val_317_);
if (lean_obj_tag(v___x_318_) == 1)
{
lean_object* v_val_319_; lean_object* v___x_321_; uint8_t v_isShared_322_; uint8_t v_isSharedCheck_334_; 
v_val_319_ = lean_ctor_get(v___x_318_, 0);
v_isSharedCheck_334_ = !lean_is_exclusive(v___x_318_);
if (v_isSharedCheck_334_ == 0)
{
v___x_321_ = v___x_318_;
v_isShared_322_ = v_isSharedCheck_334_;
goto v_resetjp_320_;
}
else
{
lean_inc(v_val_319_);
lean_dec(v___x_318_);
v___x_321_ = lean_box(0);
v_isShared_322_ = v_isSharedCheck_334_;
goto v_resetjp_320_;
}
v_resetjp_320_:
{
lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v_dir_325_; lean_object* v___y_326_; uint8_t v___y_327_; 
v___x_323_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f___closed__0));
v___x_324_ = lean_string_append(v_val_319_, v___x_323_);
v_dir_325_ = l_System_FilePath_withFileName(v_val_317_, v___x_324_);
lean_inc_ref(v_dir_325_);
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v_dir_325_);
v___y_326_ = _res.v0;
v___y_327_ = _res.v1;
}
lean_dec(v___y_326_);
if (v___y_327_ == 0)
{
lean_object* v___x_328_; 
v___x_328_ = lean_io_realpath(v_dir_325_);
if (lean_ptr_tag(v___x_328_) == 0)
{
lean_object* v_a_329_; lean_object* v___x_331_; 
v_a_329_ = lean_ctor_get(v___x_328_, 0);
lean_inc(v_a_329_);
lean_dec_ref_known(v___x_328_, 1);
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 0, v_a_329_);
v___x_331_ = v___x_321_;
goto v_reusejp_330_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v_a_329_);
v___x_331_ = v_reuseFailAlloc_333_;
goto v_reusejp_330_;
}
v_reusejp_330_:
{
uint8_t v_tag_332_; 
v_tag_332_ = 0;
struct lean_results_1 _res = {v___x_331_, v_tag_332_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_328_, 1);
lean_del_object(v___x_321_);
goto v___jp_313_;
}
}
else
{
lean_dec_ref(v_dir_325_);
lean_del_object(v___x_321_);
goto v___jp_313_;
}
}
}
else
{
lean_object* v___x_335_; uint8_t v_tag_336_; 
lean_dec(v___x_318_);
lean_dec(v_val_317_);
v___x_335_ = lean_box(0);
v_tag_336_ = 0;
struct lean_results_1 _res = {v___x_335_, v_tag_336_};
return _res;
}
}
else
{
lean_object* v___x_337_; uint8_t v_tag_338_; 
lean_dec(v_lakeCache_x3f_316_);
v___x_337_ = lean_box(0);
v_tag_338_ = 0;
struct lean_results_1 _res = {v___x_337_, v_tag_338_};
return _res;
}
v___jp_313_:
{
lean_object* v___x_314_; uint8_t v_tag_315_; 
v___x_314_ = lean_box(0);
v_tag_315_ = 0;
struct lean_results_1 _res = {v___x_314_, v_tag_315_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f___boxed(lean_object* v_lakeEnv_339_, lean_object* v_a_340_){
_start:
{
lean_object* v_res_341_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f(v_lakeEnv_339_);
v_res_341_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_341_, 0, _res.v0);
}
return v_res_341_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1(lean_object* v_as_343_){
_start:
{
lean_object* v___f_344_; lean_object* v___x_345_; 
v___f_344_ = ((lean_object*)(l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1___closed__0));
v___x_345_ = l_List_eraseDupsBy___redArg(v___f_344_, v_as_343_);
return v___x_345_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__0(lean_object* v_a_346_, lean_object* v_x_347_, lean_object* v_x_348_){
_start:
{
if (!lean_is_scalar(v_x_347_))
{
lean_object* v_head_352_; lean_object* v_tail_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_365_; 
v_head_352_ = lean_ctor_get(v_x_347_, 0);
v_tail_353_ = lean_ctor_get(v_x_347_, 1);
v_isSharedCheck_365_ = !lean_is_exclusive(v_x_347_);
if (v_isSharedCheck_365_ == 0)
{
v___x_355_ = v_x_347_;
v_isShared_356_ = v_isSharedCheck_365_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_tail_353_);
lean_inc(v_head_352_);
lean_dec(v_x_347_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_365_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v___y_357_; uint8_t v___y_358_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden(v_a_346_, v_head_352_);
v___y_357_ = _res.v0;
v___y_358_ = _res.v1;
}
if (v___y_358_ == 0)
{
lean_object* v___x_360_; 
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 1, v_x_348_);
lean_ctor_set(v___x_355_, 0, v___y_357_);
v___x_360_ = v___x_355_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___y_357_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v_x_348_);
v___x_360_ = v_reuseFailAlloc_363_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
v_x_347_ = v_tail_353_;
v_x_348_ = v___x_360_;
goto _start;
}
}
else
{
uint8_t v_tag_364_; 
lean_del_object(v___x_355_);
lean_dec(v_tail_353_);
lean_dec(v_x_348_);
v_tag_364_ = 1;
struct lean_results_1 _res = {v___y_357_, v_tag_364_};
return _res;
}
}
}
else
{
lean_object* v___x_350_; uint8_t v_tag_351_; 
v___x_350_ = l_List_reverse___redArg(v_x_348_);
v_tag_351_ = 0;
struct lean_results_1 _res = {v___x_350_, v_tag_351_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__0___boxed(lean_object* v_a_366_, lean_object* v_x_367_, lean_object* v_x_368_, lean_object* v___y_369_){
_start:
{
lean_object* v_res_370_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__0(v_a_366_, v_x_367_, v_x_368_);
v_res_370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_370_, 0, _res.v0);
}
lean_dec_ref(v_a_366_);
return v_res_370_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__2(lean_object* v_a_371_, lean_object* v_req_372_, lean_object* v_as_373_, size_t v_sz_374_, size_t v_i_375_, lean_object* v_b_376_){
_start:
{
lean_object* v_a_379_; uint8_t v___x_384_; 
v___x_384_ = lean_usize_dec_lt(v_i_375_, v_sz_374_);
if (v___x_384_ == 0)
{
uint8_t v_tag_385_; 
v_tag_385_ = 0;
struct lean_results_1 _res = {v_b_376_, v_tag_385_};
return _res;
}
else
{
lean_object* v_a_386_; lean_object* v_fst_387_; lean_object* v_snd_388_; lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_429_; 
v_a_386_ = lean_array_uget(v_as_373_, v_i_375_);
v_fst_387_ = lean_ctor_get(v_a_386_, 0);
v_snd_388_ = lean_ctor_get(v_a_386_, 1);
v_isSharedCheck_429_ = !lean_is_exclusive(v_a_386_);
if (v_isSharedCheck_429_ == 0)
{
v___x_390_ = v_a_386_;
v_isShared_391_ = v_isSharedCheck_429_;
goto v_resetjp_389_;
}
else
{
lean_inc(v_snd_388_);
lean_inc(v_fst_387_);
lean_dec(v_a_386_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_429_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v___x_392_; uint8_t v___x_393_; 
v___x_392_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__60));
v___x_393_ = lean_string_dec_eq(v_fst_387_, v___x_392_);
if (v___x_393_ == 0)
{
lean_object* v___x_394_; uint8_t v___x_395_; 
v___x_394_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__17));
v___x_395_ = lean_string_dec_eq(v_fst_387_, v___x_394_);
if (v___x_395_ == 0)
{
lean_object* v___x_396_; lean_object* v___x_398_; 
v___x_396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_396_, 0, v_snd_388_);
if (v_isShared_391_ == 0)
{
lean_ctor_set(v___x_390_, 1, v___x_396_);
v___x_398_ = v___x_390_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_400_; 
v_reuseFailAlloc_400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_400_, 0, v_fst_387_);
lean_ctor_set(v_reuseFailAlloc_400_, 1, v___x_396_);
v___x_398_ = v_reuseFailAlloc_400_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
lean_object* v___x_399_; 
v___x_399_ = lean_array_push(v_b_376_, v___x_398_);
v_a_379_ = v___x_399_;
goto v___jp_378_;
}
}
else
{
lean_object* v___y_401_; uint8_t v___y_402_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden(v_a_371_, v_snd_388_);
v___y_401_ = _res.v0;
v___y_402_ = _res.v1;
}
if (v___y_402_ == 0)
{
lean_object* v___x_403_; lean_object* v___x_405_; 
v___x_403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_403_, 0, v___y_401_);
if (v_isShared_391_ == 0)
{
lean_ctor_set(v___x_390_, 1, v___x_403_);
v___x_405_ = v___x_390_;
goto v_reusejp_404_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v_fst_387_);
lean_ctor_set(v_reuseFailAlloc_407_, 1, v___x_403_);
v___x_405_ = v_reuseFailAlloc_407_;
goto v_reusejp_404_;
}
v_reusejp_404_:
{
lean_object* v___x_406_; 
v___x_406_ = lean_array_push(v_b_376_, v___x_405_);
v_a_379_ = v___x_406_;
goto v___jp_378_;
}
}
else
{
uint8_t v_tag_408_; 
lean_del_object(v___x_390_);
lean_dec(v_fst_387_);
lean_dec_ref(v_b_376_);
v_tag_408_ = 1;
struct lean_results_1 _res = {v___y_401_, v_tag_408_};
return _res;
}
}
}
else
{
lean_object* v_lakeEnv_409_; lean_object* v_lake_410_; lean_object* v_lean_411_; lean_object* v_binDir_412_; lean_object* v_binDir_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___y_418_; uint8_t v___y_419_; 
v_lakeEnv_409_ = lean_ctor_get(v_req_372_, 4);
v_lake_410_ = lean_ctor_get(v_lakeEnv_409_, 0);
v_lean_411_ = lean_ctor_get(v_lakeEnv_409_, 1);
v_binDir_412_ = lean_ctor_get(v_lake_410_, 2);
v_binDir_413_ = lean_ctor_get(v_lean_411_, 6);
v___x_414_ = lean_box(0);
lean_inc_ref(v_binDir_413_);
v___x_415_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_415_, 0, v_binDir_413_);
lean_ctor_set(v___x_415_, 1, v___x_414_);
lean_inc_ref(v_binDir_412_);
v___x_416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_416_, 0, v_binDir_412_);
lean_ctor_set(v___x_416_, 1, v___x_415_);
v___x_417_ = l_System_SearchPath_parse(v_snd_388_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__0(v_a_371_, v___x_417_, v___x_414_);
v___y_418_ = _res.v0;
v___y_419_ = _res.v1;
}
if (v___y_419_ == 0)
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_425_; 
v___x_420_ = l_List_appendTR___redArg(v___x_416_, v___y_418_);
v___x_421_ = l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1(v___x_420_);
v___x_422_ = l_System_SearchPath_toString(v___x_421_);
v___x_423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_423_, 0, v___x_422_);
if (v_isShared_391_ == 0)
{
lean_ctor_set(v___x_390_, 1, v___x_423_);
v___x_425_ = v___x_390_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_427_; 
v_reuseFailAlloc_427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_427_, 0, v_fst_387_);
lean_ctor_set(v_reuseFailAlloc_427_, 1, v___x_423_);
v___x_425_ = v_reuseFailAlloc_427_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
lean_object* v___x_426_; 
v___x_426_ = lean_array_push(v_b_376_, v___x_425_);
v_a_379_ = v___x_426_;
goto v___jp_378_;
}
}
else
{
uint8_t v_tag_428_; 
lean_dec_ref_known(v___x_416_, 2);
lean_del_object(v___x_390_);
lean_dec(v_fst_387_);
lean_dec_ref(v_b_376_);
v_tag_428_ = 1;
struct lean_results_1 _res = {v___y_418_, v_tag_428_};
return _res;
}
}
}
}
v___jp_378_:
{
size_t v___x_380_; size_t v___x_381_; 
v___x_380_ = ((size_t)1ULL);
v___x_381_ = lean_usize_add(v_i_375_, v___x_380_);
v_i_375_ = v___x_381_;
v_b_376_ = v_a_379_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__2___boxed(lean_object* v_a_430_, lean_object* v_req_431_, lean_object* v_as_432_, lean_object* v_sz_433_, lean_object* v_i_434_, lean_object* v_b_435_, lean_object* v___y_436_){
_start:
{
size_t v_sz_boxed_437_; size_t v_i_boxed_438_; lean_object* v_res_439_; 
v_sz_boxed_437_ = lean_unbox_usize(v_sz_433_);
lean_dec(v_sz_433_);
v_i_boxed_438_ = lean_unbox_usize(v_i_434_);
lean_dec(v_i_434_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__2(v_a_430_, v_req_431_, v_as_432_, v_sz_boxed_437_, v_i_boxed_438_, v_b_435_);
v_res_439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_439_, 0, _res.v0);
}
lean_dec_ref(v_as_432_);
lean_dec_ref(v_req_431_);
lean_dec_ref(v_a_430_);
return v_res_439_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv(lean_object* v_req_451_, lean_object* v_cache_x3f_452_, lean_object* v_config_x3f_453_){
_start:
{
lean_object* v___y_455_; uint8_t v___y_456_; 
{
struct lean_results_1 _res = l_Lake_Check_forbiddenPaths();
v___y_455_ = _res.v0;
v___y_456_ = _res.v1;
}
if (v___y_456_ == 0)
{
lean_object* v___x_457_; lean_object* v___y_458_; uint8_t v___y_459_; 
v___x_457_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__0));
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv();
v___y_458_ = _res.v0;
v___y_459_ = _res.v1;
}
if (v___y_459_ == 0)
{
size_t v_sz_460_; size_t v___x_461_; lean_object* v___y_462_; uint8_t v___y_463_; 
v_sz_460_ = lean_array_size(v___y_458_);
v___x_461_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__2(v___y_455_, v_req_451_, v___y_458_, v_sz_460_, v___x_461_, v___x_457_);
v___y_462_ = _res.v0;
v___y_463_ = _res.v1;
}
lean_dec(v___y_458_);
lean_dec(v___y_455_);
if (v___y_463_ == 0)
{
lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___y_467_; lean_object* v___y_468_; lean_object* v___y_469_; lean_object* v___y_481_; 
v___x_464_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__1));
v___x_465_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__2));
if (!lean_is_scalar(v_cache_x3f_452_))
{
lean_object* v_val_486_; 
v_val_486_ = lean_ctor_get(v_cache_x3f_452_, 0);
lean_inc(v_val_486_);
lean_dec_ref_known(v_cache_x3f_452_, 1);
v___y_481_ = v_val_486_;
goto v___jp_480_;
}
else
{
v___y_481_ = v___x_465_;
goto v___jp_480_;
}
v___jp_466_:
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; uint8_t v_tag_479_; 
v___x_470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_470_, 0, v___y_469_);
lean_inc_ref(v___y_468_);
v___x_471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_471_, 0, v___y_468_);
lean_ctor_set(v___x_471_, 1, v___x_470_);
v___x_472_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__5));
v___x_473_ = lean_unsigned_to_nat(3u);
v___x_474_ = lean_mk_empty_array_with_capacity(v___x_473_);
v___x_475_ = lean_array_push(v___x_474_, v___y_467_);
v___x_476_ = lean_array_push(v___x_475_, v___x_471_);
v___x_477_ = lean_array_push(v___x_476_, v___x_472_);
v___x_478_ = l_Array_append___redArg(v___y_462_, v___x_477_);
lean_dec_ref(v___x_477_);
v_tag_479_ = 0;
struct lean_results_1 _res = {v___x_478_, v_tag_479_};
return _res;
}
v___jp_480_:
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_482_, 0, v___y_481_);
v___x_483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_483_, 0, v___x_464_);
lean_ctor_set(v___x_483_, 1, v___x_482_);
v___x_484_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__6));
if (!lean_is_scalar(v_config_x3f_453_))
{
lean_object* v_val_485_; 
v_val_485_ = lean_ctor_get(v_config_x3f_453_, 0);
lean_inc(v_val_485_);
lean_dec_ref_known(v_config_x3f_453_, 1);
v___y_467_ = v___x_483_;
v___y_468_ = v___x_484_;
v___y_469_ = v_val_485_;
goto v___jp_466_;
}
else
{
v___y_467_ = v___x_483_;
v___y_468_ = v___x_484_;
v___y_469_ = v___x_465_;
goto v___jp_466_;
}
}
}
else
{
lean_dec(v_config_x3f_453_);
lean_dec(v_cache_x3f_452_);
struct lean_results_1 _res = {v___y_462_, v___y_463_};
return _res;
}
}
else
{
uint8_t v_tag_487_; 
lean_dec(v___y_455_);
lean_dec(v_config_x3f_453_);
lean_dec(v_cache_x3f_452_);
v_tag_487_ = 1;
struct lean_results_1 _res = {v___y_458_, v_tag_487_};
return _res;
}
}
else
{
uint8_t v_tag_488_; 
lean_dec(v_config_x3f_453_);
lean_dec(v_cache_x3f_452_);
v_tag_488_ = 1;
struct lean_results_1 _res = {v___y_455_, v_tag_488_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___boxed(lean_object* v_req_489_, lean_object* v_cache_x3f_490_, lean_object* v_config_x3f_491_, lean_object* v_a_492_){
_start:
{
lean_object* v_res_493_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv(v_req_489_, v_cache_x3f_490_, v_config_x3f_491_);
v_res_493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_493_, 0, _res.v0);
}
lean_dec_ref(v_req_489_);
return v_res_493_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(lean_object* v_reason_496_){
_start:
{
lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; uint8_t v_tag_505_; 
v___x_498_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__0));
v___x_499_ = lean_string_append(v_reason_496_, v___x_498_);
v___x_500_ = l_Lake_Check_noSandboxEnvVar;
v___x_501_ = lean_string_append(v___x_499_, v___x_500_);
v___x_502_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__1));
v___x_503_ = lean_string_append(v___x_501_, v___x_502_);
v___x_504_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_504_, 0, v___x_503_);
v_tag_505_ = 1;
struct lean_results_1 _res = {v___x_504_, v_tag_505_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___boxed(lean_object* v_reason_506_, lean_object* v_a_507_){
_start:
{
lean_object* v_res_508_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(v_reason_506_);
v_res_508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_508_, 0, _res.v0);
}
return v_res_508_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable(lean_object* v_00_u03b1_509_, lean_object* v_reason_510_){
_start:
{
return l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(v_reason_510_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___boxed(lean_object* v_00_u03b1_514_, lean_object* v_reason_515_, lean_object* v_a_516_){
_start:
{
lean_object* v_res_517_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable(v_00_u03b1_514_, v_reason_515_);
v_res_517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_517_, 0, _res.v0);
}
return v_res_517_;
}
}
static lean_object* _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__7(void){
_start:
{
lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; 
v___x_527_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__2));
v___x_528_ = lean_unsigned_to_nat(9u);
v___x_529_ = lean_mk_empty_array_with_capacity(v___x_528_);
v___x_530_ = lean_array_push(v___x_529_, v___x_527_);
return v___x_530_;
}
}
static lean_object* _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__15(void){
_start:
{
lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_538_ = l_Lake_Check_seatbeltExe;
v___x_539_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_539_, 0, v___x_538_);
return v___x_539_;
}
}
static lean_object* _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__16(void){
_start:
{
lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; 
v___x_540_ = l_Lake_Check_seatbeltExe;
v___x_541_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__10));
v___x_542_ = lean_string_append(v___x_541_, v___x_540_);
return v___x_542_;
}
}
static lean_object* _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__18(void){
_start:
{
lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_544_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__17));
v___x_545_ = lean_obj_once(&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__16, &l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__16_once, _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__16);
v___x_546_ = lean_string_append(v___x_545_, v___x_544_);
return v___x_546_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox(){
_start:
{
lean_object* v___x_549_; lean_object* v___y_550_; uint8_t v___y_551_; 
v___x_549_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__0));
{
struct lean_results_1 _res = l_Lake_Check_whichExe(v___x_549_);
v___y_550_ = _res.v0;
v___y_551_ = _res.v1;
}
if (v___y_551_ == 0)
{
if (lean_obj_tag(v___y_550_) == 1)
{
lean_object* v_val_552_; lean_object* v___x_554_; uint8_t v_isShared_555_; uint8_t v_isSharedCheck_635_; 
v_val_552_ = lean_ctor_get(v___y_550_, 0);
v_isSharedCheck_635_ = !lean_is_exclusive(v___y_550_);
if (v_isSharedCheck_635_ == 0)
{
v___x_554_ = v___y_550_;
v_isShared_555_ = v_isSharedCheck_635_;
goto v_resetjp_553_;
}
else
{
lean_inc(v_val_552_);
lean_dec(v___y_550_);
v___x_554_ = lean_box(0);
v_isShared_555_ = v_isSharedCheck_635_;
goto v_resetjp_553_;
}
v_resetjp_553_:
{
lean_object* v___y_557_; uint8_t v___x_563_; 
v___x_563_ = l_System_Platform_isOSX;
if (v___x_563_ == 0)
{
uint8_t v___x_564_; lean_object* v___y_566_; uint8_t v___x_620_; 
v___x_564_ = 1;
v___x_620_ = l_System_Platform_isLinux;
if (v___x_620_ == 0)
{
lean_object* v___x_621_; lean_object* v___y_622_; uint8_t v___y_623_; uint8_t v_tag_624_; 
lean_del_object(v___x_554_);
lean_dec(v_val_552_);
v___x_621_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__14));
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(v___x_621_);
v___y_622_ = _res.v0;
v___y_623_ = _res.v1;
}
v_tag_624_ = 1;
struct lean_results_1 _res = {v___y_622_, v_tag_624_};
return _res;
}
else
{
goto v___jp_615_;
}
v___jp_565_:
{
lean_object* v___y_567_; uint8_t v___y_568_; 
lean_inc_ref(v___y_566_);
{
struct lean_results_1 _res = l_Lake_Check_whichExe(v___y_566_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
if (v___y_568_ == 0)
{
if (lean_obj_tag(v___y_567_) == 1)
{
lean_object* v_val_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___y_589_; uint8_t v___y_590_; 
v_val_569_ = lean_ctor_get(v___y_567_, 0);
lean_inc_n(v_val_569_, 2);
lean_dec_ref_known(v___y_567_, 1);
v___x_570_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__1));
v___x_571_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__3));
v___x_572_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder___closed__0));
v___x_573_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__4));
v___x_574_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__5));
v___x_575_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__6));
v___x_576_ = lean_obj_once(&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__7, &l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__7_once, _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__7);
v___x_577_ = lean_array_push(v___x_576_, v_val_569_);
v___x_578_ = lean_array_push(v___x_577_, v___x_571_);
v___x_579_ = lean_array_push(v___x_578_, v___x_572_);
v___x_580_ = lean_array_push(v___x_579_, v___x_572_);
v___x_581_ = lean_array_push(v___x_580_, v___x_573_);
v___x_582_ = lean_array_push(v___x_581_, v___x_574_);
v___x_583_ = lean_array_push(v___x_582_, v___x_575_);
lean_inc_n(v_val_552_, 2);
v___x_584_ = lean_array_push(v___x_583_, v_val_552_);
v___x_585_ = lean_box(0);
v___x_586_ = lean_unsigned_to_nat(0u);
v___x_587_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__0));
v___x_588_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_588_, 0, v___x_570_);
lean_ctor_set(v___x_588_, 1, v_val_552_);
lean_ctor_set(v___x_588_, 2, v___x_584_);
lean_ctor_set(v___x_588_, 3, v___x_585_);
lean_ctor_set(v___x_588_, 4, v___x_587_);
lean_ctor_set_uint8(v___x_588_, sizeof(void*)*5, v___x_564_);
lean_ctor_set_uint8(v___x_588_, sizeof(void*)*5 + 1, v___x_563_);
{
struct lean_results_1 _res = l_IO_Process_output(v___x_588_, v___x_585_);
v___y_589_ = _res.v0;
v___y_590_ = _res.v1;
}
if (v___y_590_ == 0)
{
uint32_t v_exitCode_591_; lean_object* v_stderr_592_; uint32_t v___x_593_; uint8_t v___x_594_; 
v_exitCode_591_ = lean_ctor_get_uint32(v___y_589_, sizeof(void*)*2);
v_stderr_592_ = lean_ctor_get(v___y_589_, 1);
lean_inc_ref(v_stderr_592_);
lean_dec(v___y_589_);
v___x_593_ = 0;
v___x_594_ = lean_uint32_dec_eq(v_exitCode_591_, v___x_593_);
if (v___x_594_ == 0)
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___y_604_; uint8_t v___y_605_; uint8_t v_tag_606_; 
lean_dec(v_val_569_);
lean_del_object(v___x_554_);
lean_dec(v_val_552_);
v___x_595_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__8));
v___x_596_ = lean_string_append(v___x_595_, v___y_566_);
lean_dec_ref(v___y_566_);
v___x_597_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__9));
v___x_598_ = lean_string_append(v___x_596_, v___x_597_);
v___x_599_ = lean_string_utf8_byte_size(v_stderr_592_);
v___x_600_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_600_, 0, v_stderr_592_);
lean_ctor_set(v___x_600_, 1, v___x_586_);
lean_ctor_set(v___x_600_, 2, v___x_599_);
v___x_601_ = l_String_Slice_trimAscii(v___x_600_);
v___x_602_ = l_String_Slice_toString(v___x_601_);
lean_dec_ref(v___x_601_);
v___x_603_ = lean_string_append(v___x_598_, v___x_602_);
lean_dec_ref(v___x_602_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(v___x_603_);
v___y_604_ = _res.v0;
v___y_605_ = _res.v1;
}
v_tag_606_ = 1;
struct lean_results_1 _res = {v___y_604_, v_tag_606_};
return _res;
}
else
{
lean_dec_ref(v_stderr_592_);
lean_dec_ref(v___y_566_);
v___y_557_ = v_val_569_;
goto v___jp_556_;
}
}
else
{
uint8_t v_tag_607_; 
lean_dec(v_val_569_);
lean_dec_ref(v___y_566_);
lean_del_object(v___x_554_);
lean_dec(v_val_552_);
v_tag_607_ = 1;
struct lean_results_1 _res = {v___y_589_, v_tag_607_};
return _res;
}
}
else
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
lean_dec(v___y_567_);
lean_del_object(v___x_554_);
lean_dec(v_val_552_);
v___x_608_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__10));
v___x_609_ = lean_string_append(v___x_608_, v___y_566_);
lean_dec_ref(v___y_566_);
v___x_610_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__11));
v___x_611_ = lean_string_append(v___x_609_, v___x_610_);
return l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(v___x_611_);
}
}
else
{
uint8_t v_tag_614_; 
lean_dec_ref(v___y_566_);
lean_del_object(v___x_554_);
lean_dec(v_val_552_);
v_tag_614_ = 1;
struct lean_results_1 _res = {v___y_567_, v_tag_614_};
return _res;
}
}
v___jp_615_:
{
lean_object* v___x_616_; lean_object* v___x_617_; 
v___x_616_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__12));
v___x_617_ = lean_io_getenv(v___x_616_);
if (!lean_is_scalar(v___x_617_))
{
lean_object* v_val_619_; 
v_val_619_ = lean_ctor_get(v___x_617_, 0);
lean_inc(v_val_619_);
lean_dec_ref_known(v___x_617_, 1);
v___y_566_ = v_val_619_;
goto v___jp_565_;
}
else
{
lean_object* v___x_618_; 
v___x_618_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__13));
v___y_566_ = v___x_618_;
goto v___jp_565_;
}
}
}
else
{
lean_object* v___x_625_; uint8_t v___x_630_; 
lean_del_object(v___x_554_);
v___x_625_ = l_Lake_Check_seatbeltExe;
v___x_630_ = l_System_FilePath_pathExists(v___x_625_);
if (v___x_630_ == 0)
{
lean_object* v___x_631_; lean_object* v___y_632_; uint8_t v___y_633_; uint8_t v_tag_634_; 
lean_dec(v_val_552_);
v___x_631_ = lean_obj_once(&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__18, &l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__18_once, _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__18);
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(v___x_631_);
v___y_632_ = _res.v0;
v___y_633_ = _res.v1;
}
v_tag_634_ = 1;
struct lean_results_1 _res = {v___y_632_, v_tag_634_};
return _res;
}
else
{
goto v___jp_626_;
}
v___jp_626_:
{
lean_object* v___x_627_; lean_object* v___x_628_; uint8_t v_tag_629_; 
v___x_627_ = lean_obj_once(&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__15, &l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__15_once, _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__15);
v___x_628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_628_, 0, v___x_627_);
lean_ctor_set(v___x_628_, 1, v_val_552_);
v_tag_629_ = 0;
struct lean_results_1 _res = {v___x_628_, v_tag_629_};
return _res;
}
}
v___jp_556_:
{
lean_object* v___x_559_; 
if (v_isShared_555_ == 0)
{
lean_ctor_set(v___x_554_, 0, v___y_557_);
v___x_559_ = v___x_554_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v___y_557_);
v___x_559_ = v_reuseFailAlloc_562_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
lean_object* v___x_560_; uint8_t v_tag_561_; 
v___x_560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
lean_ctor_set(v___x_560_, 1, v_val_552_);
v_tag_561_ = 0;
struct lean_results_1 _res = {v___x_560_, v_tag_561_};
return _res;
}
}
}
}
else
{
lean_object* v___x_636_; 
lean_dec(v___y_550_);
v___x_636_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__19));
return l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(v___x_636_);
}
}
else
{
uint8_t v_tag_639_; 
v_tag_639_ = 1;
struct lean_results_1 _res = {v___y_550_, v_tag_639_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___boxed(lean_object* v_a_640_){
_start:
{
lean_object* v_res_641_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox();
v_res_641_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_641_, 0, _res.v0);
}
return v_res_641_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___lam__0(lean_object* v_manifest_642_, lean_object* v_x_643_){
_start:
{
lean_object* v___y_645_; uint8_t v___y_646_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_manifest_642_);
v___y_645_ = _res.v0;
v___y_646_ = _res.v1;
}
if (v___y_646_ == 0)
{
lean_object* v___x_647_; lean_object* v___x_648_; uint8_t v___x_649_; 
v___x_647_ = lean_string_utf8_byte_size(v___y_645_);
lean_dec(v___y_645_);
v___x_648_ = lean_unsigned_to_nat(0u);
v___x_649_ = lean_nat_dec_eq(v___x_647_, v___x_648_);
if (v___x_649_ == 0)
{
lean_object* v___x_650_; uint8_t v_tag_651_; 
v___x_650_ = lean_box(0);
v_tag_651_ = 0;
struct lean_results_1 _res = {v___x_650_, v_tag_651_};
return _res;
}
else
{
lean_object* v___x_652_; 
v___x_652_ = lean_io_remove_file(v_manifest_642_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_652_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_652_);
lean_dec_ref(v___x_652_);
return _res;
}
}
else
{
uint8_t v_tag_653_; 
v_tag_653_ = 1;
struct lean_results_1 _res = {v___y_645_, v_tag_653_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___lam__0___boxed(lean_object* v_manifest_654_, lean_object* v_x_655_, lean_object* v___y_656_){
_start:
{
lean_object* v_res_657_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___lam__0(v_manifest_654_, v_x_655_);
v_res_657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_657_, 0, _res.v0);
}
lean_dec(v_x_655_);
lean_dec_ref(v_manifest_654_);
return v_res_657_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg(lean_object* v_manifest_658_, lean_object* v_x_659_){
_start:
{
uint8_t v___x_661_; 
v___x_661_ = l_System_FilePath_pathExists(v_manifest_658_);
if (v___x_661_ == 0)
{
lean_object* v___x_662_; lean_object* v___y_663_; uint8_t v___y_664_; 
v___x_662_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__2));
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_manifest_658_, v___x_662_);
v___y_663_ = _res.v0;
v___y_664_ = _res.v1;
}
if (v___y_664_ == 0)
{
lean_object* v_r_665_; 
lean_dec(v___y_663_);
v_r_665_ = lean_apply_1(v_x_659_, lean_box(0));
if (lean_ptr_tag(v_r_665_) == 0)
{
lean_object* v_a_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_677_; 
v_a_666_ = lean_ctor_get(v_r_665_, 0);
v_isSharedCheck_677_ = !lean_is_exclusive(v_r_665_);
if (v_isSharedCheck_677_ == 0)
{
v___x_668_ = v_r_665_;
v_isShared_669_ = v_isSharedCheck_677_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_a_666_);
lean_dec(v_r_665_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_677_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_671_; 
lean_inc(v_a_666_);
if (v_isShared_669_ == 0)
{
lean_ctor_set_tag(v___x_668_, 1);
v___x_671_ = v___x_668_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v_a_666_);
v___x_671_ = v_reuseFailAlloc_676_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
lean_object* v___y_672_; uint8_t v___y_673_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___lam__0(v_manifest_658_, v___x_671_);
v___y_672_ = _res.v0;
v___y_673_ = _res.v1;
}
lean_dec_ref(v___x_671_);
if (v___y_673_ == 0)
{
uint8_t v_tag_674_; 
lean_dec(v___y_672_);
v_tag_674_ = 0;
struct lean_results_1 _res = {v_a_666_, v_tag_674_};
return _res;
}
else
{
uint8_t v_tag_675_; 
lean_dec(v_a_666_);
v_tag_675_ = 1;
struct lean_results_1 _res = {v___y_672_, v_tag_675_};
return _res;
}
}
}
}
else
{
lean_object* v_a_678_; lean_object* v___x_679_; lean_object* v___y_680_; uint8_t v___y_681_; 
v_a_678_ = lean_ctor_get(v_r_665_, 0);
lean_inc(v_a_678_);
lean_dec_ref_known(v_r_665_, 1);
v___x_679_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___lam__0(v_manifest_658_, v___x_679_);
v___y_680_ = _res.v0;
v___y_681_ = _res.v1;
}
if (v___y_681_ == 0)
{
uint8_t v_tag_682_; 
lean_dec(v___y_680_);
v_tag_682_ = 1;
struct lean_results_1 _res = {v_a_678_, v_tag_682_};
return _res;
}
else
{
uint8_t v_tag_683_; 
lean_dec(v_a_678_);
v_tag_683_ = 1;
struct lean_results_1 _res = {v___y_680_, v_tag_683_};
return _res;
}
}
}
else
{
uint8_t v_tag_684_; 
lean_dec_ref(v_x_659_);
v_tag_684_ = 1;
struct lean_results_1 _res = {v___y_663_, v_tag_684_};
return _res;
}
}
else
{
lean_object* v___x_685_; 
v___x_685_ = lean_apply_1(v_x_659_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_685_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_685_);
lean_dec_ref(v___x_685_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___boxed(lean_object* v_manifest_686_, lean_object* v_x_687_, lean_object* v_a_688_){
_start:
{
lean_object* v_res_689_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg(v_manifest_686_, v_x_687_);
v_res_689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_689_, 0, _res.v0);
}
lean_dec_ref(v_manifest_686_);
return v_res_689_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest(lean_object* v_00_u03b1_690_, lean_object* v_manifest_691_, lean_object* v_x_692_){
_start:
{
return l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg(v_manifest_691_, v_x_692_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___boxed(lean_object* v_00_u03b1_696_, lean_object* v_manifest_697_, lean_object* v_x_698_, lean_object* v_a_699_){
_start:
{
lean_object* v_res_700_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest(v_00_u03b1_696_, v_manifest_697_, v_x_698_);
v_res_700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_700_, 0, _res.v0);
}
lean_dec_ref(v_manifest_697_);
return v_res_700_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0_spec__0(lean_object* v_s_701_){
_start:
{
lean_object* v___x_703_; lean_object* v_putStr_704_; lean_object* v___x_705_; 
v___x_703_ = lean_get_stderr();
v_putStr_704_ = lean_ctor_get(v___x_703_, 4);
lean_inc_ref(v_putStr_704_);
lean_dec_ref(v___x_703_);
v___x_705_ = lean_apply_2(v_putStr_704_, v_s_701_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_705_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_705_);
lean_dec_ref(v___x_705_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0_spec__0___boxed(lean_object* v_s_706_, lean_object* v_a_707_){
_start:
{
lean_object* v_res_708_; 
{
struct lean_results_1 _res = l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0_spec__0(v_s_706_);
v_res_708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_708_, 0, _res.v0);
}
return v_res_708_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0(lean_object* v_s_709_){
_start:
{
uint32_t v___x_711_; lean_object* v___x_712_; 
v___x_711_ = 10;
v___x_712_ = lean_string_push(v_s_709_, v___x_711_);
return l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0_spec__0(v___x_712_);
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0___boxed(lean_object* v_s_715_, lean_object* v_a_716_){
_start:
{
lean_object* v_res_717_; 
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0(v_s_715_);
v_res_717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_717_, 0, _res.v0);
}
return v_res_717_;
}
}
static lean_object* _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__7(void){
_start:
{
lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; 
v___x_726_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__4));
v___x_727_ = lean_unsigned_to_nat(4u);
v___x_728_ = lean_mk_empty_array_with_capacity(v___x_727_);
v___x_729_ = lean_array_push(v___x_728_, v___x_726_);
return v___x_729_;
}
}
static lean_object* _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__8(void){
_start:
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; 
v___x_730_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__5));
v___x_731_ = lean_obj_once(&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__7, &l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__7_once, _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__7);
v___x_732_ = lean_array_push(v___x_731_, v___x_730_);
return v___x_732_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain(lean_object* v_req_734_, lean_object* v_toolchainFile_735_, lean_object* v_x_736_){
_start:
{
uint8_t v___x_738_; 
v___x_738_ = l_System_FilePath_pathExists(v_toolchainFile_735_);
if (v___x_738_ == 0)
{
lean_object* v___x_739_; 
lean_dec_ref(v_req_734_);
v___x_739_ = lean_apply_1(v_x_736_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_739_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_739_);
lean_dec_ref(v___x_739_);
return _res;
}
else
{
lean_object* v___y_740_; uint8_t v___y_741_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_toolchainFile_735_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
if (v___y_741_ == 0)
{
lean_object* v___x_742_; 
v___x_742_ = lean_apply_1(v_x_736_, lean_box(0));
if (lean_ptr_tag(v___x_742_) == 0)
{
lean_object* v_a_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_825_; 
v_a_743_ = lean_ctor_get(v___x_742_, 0);
v_isSharedCheck_825_ = !lean_is_exclusive(v___x_742_);
if (v_isSharedCheck_825_ == 0)
{
v___x_745_ = v___x_742_;
v_isShared_746_ = v_isSharedCheck_825_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_a_743_);
lean_dec(v___x_742_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_825_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v___y_747_; uint8_t v___y_748_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_toolchainFile_735_);
v___y_747_ = _res.v0;
v___y_748_ = _res.v1;
}
if (v___y_748_ == 0)
{
uint8_t v___x_761_; 
v___x_761_ = lean_string_dec_eq(v___y_747_, v___y_740_);
if (v___x_761_ == 0)
{
lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v_str_766_; lean_object* v_startInclusive_767_; lean_object* v_endExclusive_768_; lean_object* v___x_770_; uint8_t v_isShared_771_; uint8_t v_isSharedCheck_822_; 
v___x_762_ = lean_unsigned_to_nat(0u);
v___x_763_ = lean_string_utf8_byte_size(v___y_740_);
lean_inc(v___y_740_);
v___x_764_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_764_, 0, v___y_740_);
lean_ctor_set(v___x_764_, 1, v___x_762_);
lean_ctor_set(v___x_764_, 2, v___x_763_);
v___x_765_ = l_String_Slice_trimAscii(v___x_764_);
v_str_766_ = lean_ctor_get(v___x_765_, 0);
v_startInclusive_767_ = lean_ctor_get(v___x_765_, 1);
v_endExclusive_768_ = lean_ctor_get(v___x_765_, 2);
v_isSharedCheck_822_ = !lean_is_exclusive(v___x_765_);
if (v_isSharedCheck_822_ == 0)
{
v___x_770_ = v___x_765_;
v_isShared_771_ = v_isSharedCheck_822_;
goto v_resetjp_769_;
}
else
{
lean_inc(v_endExclusive_768_);
lean_inc(v_startInclusive_767_);
lean_inc(v_str_766_);
lean_dec(v___x_765_);
v___x_770_ = lean_box(0);
v_isShared_771_ = v_isSharedCheck_822_;
goto v_resetjp_769_;
}
v_resetjp_769_:
{
lean_object* v___x_772_; lean_object* v___x_774_; 
v___x_772_ = lean_string_utf8_byte_size(v___y_747_);
if (v_isShared_771_ == 0)
{
lean_ctor_set(v___x_770_, 2, v___x_772_);
lean_ctor_set(v___x_770_, 1, v___x_762_);
lean_ctor_set(v___x_770_, 0, v___y_747_);
v___x_774_ = v___x_770_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v___y_747_);
lean_ctor_set(v_reuseFailAlloc_821_, 1, v___x_762_);
lean_ctor_set(v_reuseFailAlloc_821_, 2, v___x_772_);
v___x_774_ = v_reuseFailAlloc_821_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
lean_object* v___x_775_; lean_object* v_str_776_; lean_object* v_startInclusive_777_; lean_object* v_endExclusive_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___y_783_; lean_object* v___x_818_; uint8_t v___x_819_; 
v___x_775_ = l_String_Slice_trimAscii(v___x_774_);
v_str_776_ = lean_ctor_get(v___x_775_, 0);
lean_inc_ref(v_str_776_);
v_startInclusive_777_ = lean_ctor_get(v___x_775_, 1);
lean_inc(v_startInclusive_777_);
v_endExclusive_778_ = lean_ctor_get(v___x_775_, 2);
lean_inc(v_endExclusive_778_);
lean_dec_ref(v___x_775_);
v___x_779_ = lean_string_utf8_extract_fast(v_str_766_, v_startInclusive_767_, v_endExclusive_768_);
lean_dec(v_endExclusive_768_);
lean_dec(v_startInclusive_767_);
lean_dec_ref(v_str_766_);
v___x_780_ = l_Lake_ToolchainVer_ofString(v___x_779_);
v___x_781_ = lean_string_utf8_extract_fast(v_str_776_, v_startInclusive_777_, v_endExclusive_778_);
lean_dec(v_endExclusive_778_);
lean_dec(v_startInclusive_777_);
lean_dec_ref(v_str_776_);
lean_inc_ref(v___x_781_);
v___x_818_ = l_Lake_ToolchainVer_ofString(v___x_781_);
v___x_819_ = l_Lake_ToolchainVer_blt(v___x_780_, v___x_818_);
lean_dec_ref(v___x_780_);
if (v___x_819_ == 0)
{
lean_dec_ref(v___x_818_);
lean_dec_ref(v___x_781_);
lean_dec(v_a_743_);
lean_dec_ref(v_req_734_);
goto v___jp_749_;
}
else
{
lean_object* v_toString_820_; 
v_toString_820_ = lean_ctor_get(v___x_818_, 0);
lean_inc_ref(v_toString_820_);
lean_dec_ref(v___x_818_);
v___y_783_ = v_toString_820_;
goto v___jp_782_;
}
v___jp_782_:
{
uint8_t v___x_784_; 
v___x_784_ = lean_string_dec_eq(v___y_783_, v___x_781_);
lean_dec_ref(v___x_781_);
if (v___x_784_ == 0)
{
lean_dec_ref(v___y_783_);
lean_dec(v_a_743_);
lean_dec_ref(v_req_734_);
goto v___jp_749_;
}
else
{
uint32_t v___x_785_; uint32_t v___x_786_; uint8_t v___x_787_; 
lean_del_object(v___x_745_);
lean_dec(v___y_740_);
v___x_785_ = l_Lake_restartCode;
v___x_786_ = lean_unbox_uint32(v_a_743_);
v___x_787_ = lean_uint32_dec_eq(v___x_786_, v___x_785_);
if (v___x_787_ == 0)
{
uint8_t v_tag_788_; 
lean_dec_ref(v___y_783_);
lean_dec_ref(v_req_734_);
v_tag_788_ = 0;
struct lean_results_1 _res = {v_a_743_, v_tag_788_};
return _res;
}
else
{
lean_object* v_lakeEnv_789_; lean_object* v_elan_x3f_790_; 
v_lakeEnv_789_ = lean_ctor_get(v_req_734_, 4);
lean_inc_ref(v_lakeEnv_789_);
v_elan_x3f_790_ = lean_ctor_get(v_lakeEnv_789_, 2);
if (lean_obj_tag(v_elan_x3f_790_) == 1)
{
lean_object* v_args_791_; lean_object* v_val_792_; lean_object* v___x_793_; lean_object* v___y_794_; uint8_t v___y_795_; 
lean_dec(v_a_743_);
v_args_791_ = lean_ctor_get(v_req_734_, 0);
lean_inc_ref(v_args_791_);
lean_dec_ref(v_req_734_);
v_val_792_ = lean_ctor_get(v_elan_x3f_790_, 0);
v___x_793_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__2));
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0(v___x_793_);
v___y_794_ = _res.v0;
v___y_795_ = _res.v1;
}
if (v___y_795_ == 0)
{
lean_object* v___x_796_; lean_object* v_elan_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
lean_dec(v___y_794_);
v___x_796_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__3));
v_elan_797_ = lean_ctor_get(v_val_792_, 1);
lean_inc_ref(v_elan_797_);
v___x_798_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__6));
v___x_799_ = lean_obj_once(&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__8, &l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__8_once, _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__8);
v___x_800_ = lean_array_push(v___x_799_, v___y_783_);
v___x_801_ = lean_array_push(v___x_800_, v___x_798_);
v___x_802_ = l_Array_append___redArg(v___x_801_, v_args_791_);
lean_dec_ref(v_args_791_);
v___x_803_ = lean_box(0);
v___x_804_ = l_Lake_Env_noToolchainVars(v_lakeEnv_789_);
v___x_805_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_805_, 0, v___x_796_);
lean_ctor_set(v___x_805_, 1, v_elan_797_);
lean_ctor_set(v___x_805_, 2, v___x_802_);
lean_ctor_set(v___x_805_, 3, v___x_803_);
lean_ctor_set(v___x_805_, 4, v___x_804_);
lean_ctor_set_uint8(v___x_805_, sizeof(void*)*5, v___x_738_);
lean_ctor_set_uint8(v___x_805_, sizeof(void*)*5 + 1, v___x_761_);
v___x_806_ = lean_io_process_spawn(v___x_805_);
if (lean_ptr_tag(v___x_806_) == 0)
{
lean_object* v_a_807_; lean_object* v___y_808_; uint8_t v___y_809_; 
v_a_807_ = lean_ctor_get(v___x_806_, 0);
lean_inc(v_a_807_);
lean_dec_ref_known(v___x_806_, 1);
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v___x_796_, v_a_807_);
v___y_808_ = _res.v0;
v___y_809_ = _res.v1;
}
lean_dec(v_a_807_);
struct lean_results_1 _res = {v___y_808_, v___y_809_};
return _res;
}
else
{
lean_object* v_a_810_; uint8_t v_tag_811_; 
v_a_810_ = lean_ctor_get(v___x_806_, 0);
lean_inc(v_a_810_);
lean_dec_ref_known(v___x_806_, 1);
v_tag_811_ = 1;
struct lean_results_1 _res = {v_a_810_, v_tag_811_};
return _res;
}
}
else
{
uint8_t v_tag_812_; 
lean_dec_ref(v_args_791_);
lean_dec_ref(v_lakeEnv_789_);
lean_dec_ref(v___y_783_);
v_tag_812_ = 1;
struct lean_results_1 _res = {v___y_794_, v_tag_812_};
return _res;
}
}
else
{
lean_object* v___x_813_; lean_object* v___y_814_; uint8_t v___y_815_; 
lean_dec_ref(v_lakeEnv_789_);
lean_dec_ref(v___y_783_);
lean_dec_ref(v_req_734_);
v___x_813_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__9));
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0(v___x_813_);
v___y_814_ = _res.v0;
v___y_815_ = _res.v1;
}
if (v___y_815_ == 0)
{
uint8_t v_tag_816_; 
lean_dec(v___y_814_);
v_tag_816_ = 0;
struct lean_results_1 _res = {v_a_743_, v_tag_816_};
return _res;
}
else
{
uint8_t v_tag_817_; 
lean_dec(v_a_743_);
v_tag_817_ = 1;
struct lean_results_1 _res = {v___y_814_, v_tag_817_};
return _res;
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
uint8_t v_tag_823_; 
lean_dec(v___y_747_);
lean_del_object(v___x_745_);
lean_dec(v___y_740_);
lean_dec_ref(v_req_734_);
v_tag_823_ = 0;
struct lean_results_1 _res = {v_a_743_, v_tag_823_};
return _res;
}
v___jp_749_:
{
lean_object* v___y_750_; uint8_t v___y_751_; 
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_toolchainFile_735_, v___y_740_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
lean_dec(v___y_740_);
if (v___y_751_ == 0)
{
lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_757_; 
lean_dec(v___y_750_);
v___x_752_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__0));
v___x_753_ = lean_string_append(v___x_752_, v_toolchainFile_735_);
v___x_754_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__1));
v___x_755_ = lean_string_append(v___x_753_, v___x_754_);
if (v_isShared_746_ == 0)
{
lean_ctor_set_tag(v___x_745_, 18);
lean_ctor_set(v___x_745_, 0, v___x_755_);
v___x_757_ = v___x_745_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v___x_755_);
v___x_757_ = v_reuseFailAlloc_759_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
uint8_t v_tag_758_; 
v_tag_758_ = 1;
struct lean_results_1 _res = {v___x_757_, v_tag_758_};
return _res;
}
}
else
{
uint8_t v_tag_760_; 
lean_del_object(v___x_745_);
v_tag_760_ = 1;
struct lean_results_1 _res = {v___y_750_, v_tag_760_};
return _res;
}
}
}
else
{
uint8_t v_tag_824_; 
lean_del_object(v___x_745_);
lean_dec(v_a_743_);
lean_dec(v___y_740_);
lean_dec_ref(v_req_734_);
v_tag_824_ = 1;
struct lean_results_1 _res = {v___y_747_, v_tag_824_};
return _res;
}
}
}
else
{
lean_dec(v___y_740_);
lean_dec_ref(v_req_734_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_742_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_742_);
lean_dec_ref(v___x_742_);
return _res;
}
}
else
{
uint8_t v_tag_826_; 
lean_dec_ref(v_x_736_);
lean_dec_ref(v_req_734_);
v_tag_826_ = 1;
struct lean_results_1 _res = {v___y_740_, v_tag_826_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___boxed(lean_object* v_req_827_, lean_object* v_toolchainFile_828_, lean_object* v_x_829_, lean_object* v_a_830_){
_start:
{
lean_object* v_res_831_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain(v_req_827_, v_toolchainFile_828_, v_x_829_);
v_res_831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_831_, 0, _res.v0);
}
lean_dec_ref(v_toolchainFile_828_);
return v_res_831_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest(lean_object* v_req_835_){
_start:
{
lean_object* v___y_837_; uint8_t v___y_838_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox();
v___y_837_ = _res.v0;
v___y_838_ = _res.v1;
}
if (v___y_838_ == 0)
{
lean_object* v_fst_839_; lean_object* v_snd_840_; lean_object* v_wsDir_841_; lean_object* v_relManifestFile_842_; lean_object* v_lakeEnv_843_; lean_object* v___x_844_; 
v_fst_839_ = lean_ctor_get(v___y_837_, 0);
lean_inc(v_fst_839_);
v_snd_840_ = lean_ctor_get(v___y_837_, 1);
lean_inc(v_snd_840_);
lean_dec(v___y_837_);
v_wsDir_841_ = lean_ctor_get(v_req_835_, 2);
v_relManifestFile_842_ = lean_ctor_get(v_req_835_, 3);
lean_inc_ref(v_relManifestFile_842_);
v_lakeEnv_843_ = lean_ctor_get(v_req_835_, 4);
lean_inc_ref(v_wsDir_841_);
v___x_844_ = lean_io_realpath(v_wsDir_841_);
if (lean_ptr_tag(v___x_844_) == 0)
{
lean_object* v_a_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___y_848_; uint8_t v___y_849_; 
v_a_845_ = lean_ctor_get(v___x_844_, 0);
lean_inc_n(v_a_845_, 2);
lean_dec_ref_known(v___x_844_, 1);
v___x_846_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__0));
v___x_847_ = l_Lake_joinRelative(v_a_845_, v___x_846_);
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v___x_847_);
v___y_848_ = _res.v0;
v___y_849_ = _res.v1;
}
if (v___y_849_ == 0)
{
lean_object* v___y_850_; uint8_t v___y_851_; lean_object* v___y_853_; lean_object* v___y_854_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_859_; lean_object* v_lake_866_; lean_object* v_lean_867_; lean_object* v_lakeConfig_x3f_868_; lean_object* v_a_870_; 
lean_dec(v___y_848_);
lean_inc_ref(v_lakeEnv_843_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f(v_lakeEnv_843_);
v___y_850_ = _res.v0;
v___y_851_ = _res.v1;
}
v_lake_866_ = lean_ctor_get(v_lakeEnv_843_, 0);
lean_inc_ref(v_lake_866_);
v_lean_867_ = lean_ctor_get(v_lakeEnv_843_, 1);
lean_inc_ref(v_lean_867_);
v_lakeConfig_x3f_868_ = lean_ctor_get(v_lakeEnv_843_, 10);
lean_inc(v_lakeConfig_x3f_868_);
if (lean_obj_tag(v_lakeConfig_x3f_868_) == 1)
{
lean_object* v_val_896_; lean_object* v___x_898_; uint8_t v_isShared_899_; uint8_t v_isSharedCheck_909_; 
v_val_896_ = lean_ctor_get(v_lakeConfig_x3f_868_, 0);
v_isSharedCheck_909_ = !lean_is_exclusive(v_lakeConfig_x3f_868_);
if (v_isSharedCheck_909_ == 0)
{
v___x_898_ = v_lakeConfig_x3f_868_;
v_isShared_899_ = v_isSharedCheck_909_;
goto v_resetjp_897_;
}
else
{
lean_inc(v_val_896_);
lean_dec(v_lakeConfig_x3f_868_);
v___x_898_ = lean_box(0);
v_isShared_899_ = v_isSharedCheck_909_;
goto v_resetjp_897_;
}
v_resetjp_897_:
{
uint8_t v___x_900_; 
v___x_900_ = l_System_FilePath_pathExists(v_val_896_);
if (v___x_900_ == 0)
{
lean_object* v___x_901_; 
lean_del_object(v___x_898_);
lean_dec(v_val_896_);
v___x_901_ = lean_box(0);
v_a_870_ = v___x_901_;
goto v___jp_869_;
}
else
{
lean_object* v___x_902_; 
v___x_902_ = lean_io_realpath(v_val_896_);
if (lean_ptr_tag(v___x_902_) == 0)
{
lean_object* v_a_903_; lean_object* v___x_905_; 
v_a_903_ = lean_ctor_get(v___x_902_, 0);
lean_inc(v_a_903_);
lean_dec_ref_known(v___x_902_, 1);
if (v_isShared_899_ == 0)
{
lean_ctor_set(v___x_898_, 0, v_a_903_);
v___x_905_ = v___x_898_;
goto v_reusejp_904_;
}
else
{
lean_object* v_reuseFailAlloc_906_; 
v_reuseFailAlloc_906_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_906_, 0, v_a_903_);
v___x_905_ = v_reuseFailAlloc_906_;
goto v_reusejp_904_;
}
v_reusejp_904_:
{
v_a_870_ = v___x_905_;
goto v___jp_869_;
}
}
else
{
lean_object* v_a_907_; uint8_t v_tag_908_; 
lean_del_object(v___x_898_);
lean_dec_ref(v_lean_867_);
lean_dec_ref(v_lake_866_);
lean_dec(v___y_850_);
lean_dec(v_a_845_);
lean_dec_ref(v_relManifestFile_842_);
lean_dec(v_snd_840_);
lean_dec(v_fst_839_);
lean_dec_ref(v_req_835_);
v_a_907_ = lean_ctor_get(v___x_902_, 0);
lean_inc(v_a_907_);
lean_dec_ref_known(v___x_902_, 1);
v_tag_908_ = 1;
struct lean_results_1 _res = {v_a_907_, v_tag_908_};
return _res;
}
}
}
}
else
{
lean_object* v___x_910_; 
lean_dec(v_lakeConfig_x3f_868_);
v___x_910_ = lean_box(0);
v_a_870_ = v___x_910_;
goto v___jp_869_;
}
v___jp_852_:
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; uint8_t v_tag_865_; 
v___x_860_ = l_Array_append___redArg(v___y_853_, v___y_859_);
lean_dec_ref(v___y_859_);
v___x_861_ = lean_array_to_list(v___x_860_);
v___x_862_ = l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1(v___x_861_);
v___x_863_ = lean_array_mk(v___x_862_);
v___x_864_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_864_, 0, v_fst_839_);
lean_ctor_set(v___x_864_, 1, v_snd_840_);
lean_ctor_set(v___x_864_, 2, v_a_845_);
lean_ctor_set(v___x_864_, 3, v___y_854_);
lean_ctor_set(v___x_864_, 4, v___y_858_);
lean_ctor_set(v___x_864_, 5, v___y_857_);
lean_ctor_set(v___x_864_, 6, v___y_856_);
lean_ctor_set(v___x_864_, 7, v___x_863_);
lean_ctor_set(v___x_864_, 8, v___y_850_);
lean_ctor_set(v___x_864_, 9, v___y_855_);
v_tag_865_ = 0;
struct lean_results_1 _res = {v___x_864_, v_tag_865_};
return _res;
}
v___jp_869_:
{
lean_object* v___x_871_; 
v___x_871_ = lean_io_current_dir();
if (lean_ptr_tag(v___x_871_) == 0)
{
lean_object* v_a_872_; lean_object* v___y_873_; uint8_t v___y_874_; 
v_a_872_ = lean_ctor_get(v___x_871_, 0);
lean_inc(v_a_872_);
lean_dec_ref_known(v___x_871_, 1);
lean_inc(v_a_870_);
lean_inc(v___y_850_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv(v_req_835_, v___y_850_, v_a_870_);
v___y_873_ = _res.v0;
v___y_874_ = _res.v1;
}
lean_dec_ref(v_req_835_);
if (v___y_874_ == 0)
{
lean_object* v___y_875_; uint8_t v___y_876_; 
{
struct lean_results_1 _res = l_Lake_Check_forbiddenPaths();
v___y_875_ = _res.v0;
v___y_876_ = _res.v1;
}
if (v___y_876_ == 0)
{
lean_object* v_sysroot_877_; lean_object* v_home_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; 
v_sysroot_877_ = lean_ctor_get(v_lean_867_, 0);
lean_inc_ref(v_sysroot_877_);
lean_dec_ref(v_lean_867_);
v_home_878_ = lean_ctor_get(v_lake_866_, 0);
lean_inc_ref(v_home_878_);
lean_dec_ref(v_lake_866_);
lean_inc_n(v_a_845_, 3);
v___x_879_ = l_Lake_joinRelative(v_a_845_, v_relManifestFile_842_);
v___x_880_ = l_Lake_toolchainFileName;
v___x_881_ = l_Lake_joinRelative(v_a_845_, v___x_880_);
v___x_882_ = lean_unsigned_to_nat(3u);
v___x_883_ = lean_mk_empty_array_with_capacity(v___x_882_);
v___x_884_ = lean_array_push(v___x_883_, v_a_845_);
v___x_885_ = lean_array_push(v___x_884_, v_sysroot_877_);
v___x_886_ = lean_array_push(v___x_885_, v_home_878_);
if (!lean_is_scalar(v_a_870_))
{
lean_object* v_val_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
v_val_888_ = lean_ctor_get(v_a_870_, 0);
lean_inc(v_val_888_);
lean_dec_ref_known(v_a_870_, 1);
v___x_889_ = lean_unsigned_to_nat(1u);
v___x_890_ = lean_mk_empty_array_with_capacity(v___x_889_);
v___x_891_ = lean_array_push(v___x_890_, v_val_888_);
v___y_853_ = v___x_886_;
v___y_854_ = v___x_879_;
v___y_855_ = v___y_875_;
v___y_856_ = v___y_873_;
v___y_857_ = v_a_872_;
v___y_858_ = v___x_881_;
v___y_859_ = v___x_891_;
goto v___jp_852_;
}
else
{
lean_object* v___x_887_; 
v___x_887_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__1));
v___y_853_ = v___x_886_;
v___y_854_ = v___x_879_;
v___y_855_ = v___y_875_;
v___y_856_ = v___y_873_;
v___y_857_ = v_a_872_;
v___y_858_ = v___x_881_;
v___y_859_ = v___x_887_;
goto v___jp_852_;
}
}
else
{
uint8_t v_tag_892_; 
lean_dec(v___y_873_);
lean_dec(v_a_872_);
lean_dec(v_a_870_);
lean_dec_ref(v_lean_867_);
lean_dec_ref(v_lake_866_);
lean_dec(v___y_850_);
lean_dec(v_a_845_);
lean_dec_ref(v_relManifestFile_842_);
lean_dec(v_snd_840_);
lean_dec(v_fst_839_);
v_tag_892_ = 1;
struct lean_results_1 _res = {v___y_875_, v_tag_892_};
return _res;
}
}
else
{
uint8_t v_tag_893_; 
lean_dec(v_a_872_);
lean_dec(v_a_870_);
lean_dec_ref(v_lean_867_);
lean_dec_ref(v_lake_866_);
lean_dec(v___y_850_);
lean_dec(v_a_845_);
lean_dec_ref(v_relManifestFile_842_);
lean_dec(v_snd_840_);
lean_dec(v_fst_839_);
v_tag_893_ = 1;
struct lean_results_1 _res = {v___y_873_, v_tag_893_};
return _res;
}
}
else
{
lean_object* v_a_894_; uint8_t v_tag_895_; 
lean_dec(v_a_870_);
lean_dec_ref(v_lean_867_);
lean_dec_ref(v_lake_866_);
lean_dec(v___y_850_);
lean_dec(v_a_845_);
lean_dec_ref(v_relManifestFile_842_);
lean_dec(v_snd_840_);
lean_dec(v_fst_839_);
lean_dec_ref(v_req_835_);
v_a_894_ = lean_ctor_get(v___x_871_, 0);
lean_inc(v_a_894_);
lean_dec_ref_known(v___x_871_, 1);
v_tag_895_ = 1;
struct lean_results_1 _res = {v_a_894_, v_tag_895_};
return _res;
}
}
}
else
{
uint8_t v_tag_911_; 
lean_dec(v_a_845_);
lean_dec_ref(v_relManifestFile_842_);
lean_dec(v_snd_840_);
lean_dec(v_fst_839_);
lean_dec_ref(v_req_835_);
v_tag_911_ = 1;
struct lean_results_1 _res = {v___y_848_, v_tag_911_};
return _res;
}
}
else
{
lean_object* v_a_912_; uint8_t v_tag_913_; 
lean_dec_ref(v_relManifestFile_842_);
lean_dec(v_snd_840_);
lean_dec(v_fst_839_);
lean_dec_ref(v_req_835_);
v_a_912_ = lean_ctor_get(v___x_844_, 0);
lean_inc(v_a_912_);
lean_dec_ref_known(v___x_844_, 1);
v_tag_913_ = 1;
struct lean_results_1 _res = {v_a_912_, v_tag_913_};
return _res;
}
}
else
{
uint8_t v_tag_914_; 
lean_dec_ref(v_req_835_);
v_tag_914_ = 1;
struct lean_results_1 _res = {v___y_837_, v_tag_914_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___boxed(lean_object* v_req_915_, lean_object* v_a_916_){
_start:
{
lean_object* v_res_917_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest(v_req_915_);
v_res_917_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_917_, 0, _res.v0);
}
return v_res_917_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___lam__0(uint8_t v_stdout_918_, lean_object* v_spawnArgs_919_){
_start:
{
lean_object* v_toStdioConfig_921_; lean_object* v_cmd_922_; lean_object* v_args_923_; lean_object* v_cwd_924_; lean_object* v_env_925_; uint8_t v_inheritEnv_926_; uint8_t v_setsid_927_; lean_object* v___x_929_; uint8_t v_isShared_930_; uint8_t v_isSharedCheck_949_; 
v_toStdioConfig_921_ = lean_ctor_get(v_spawnArgs_919_, 0);
v_cmd_922_ = lean_ctor_get(v_spawnArgs_919_, 1);
v_args_923_ = lean_ctor_get(v_spawnArgs_919_, 2);
v_cwd_924_ = lean_ctor_get(v_spawnArgs_919_, 3);
v_env_925_ = lean_ctor_get(v_spawnArgs_919_, 4);
v_inheritEnv_926_ = lean_ctor_get_uint8(v_spawnArgs_919_, sizeof(void*)*5);
v_setsid_927_ = lean_ctor_get_uint8(v_spawnArgs_919_, sizeof(void*)*5 + 1);
v_isSharedCheck_949_ = !lean_is_exclusive(v_spawnArgs_919_);
if (v_isSharedCheck_949_ == 0)
{
v___x_929_ = v_spawnArgs_919_;
v_isShared_930_ = v_isSharedCheck_949_;
goto v_resetjp_928_;
}
else
{
lean_inc(v_env_925_);
lean_inc(v_cwd_924_);
lean_inc(v_args_923_);
lean_inc(v_cmd_922_);
lean_inc(v_toStdioConfig_921_);
lean_dec(v_spawnArgs_919_);
v___x_929_ = lean_box(0);
v_isShared_930_ = v_isSharedCheck_949_;
goto v_resetjp_928_;
}
v_resetjp_928_:
{
uint8_t v_stdin_931_; uint8_t v_stderr_932_; lean_object* v___x_934_; uint8_t v_isShared_935_; uint8_t v_isSharedCheck_948_; 
v_stdin_931_ = lean_ctor_get_uint8(v_toStdioConfig_921_, 0);
v_stderr_932_ = lean_ctor_get_uint8(v_toStdioConfig_921_, 2);
v_isSharedCheck_948_ = !lean_is_exclusive(v_toStdioConfig_921_);
if (v_isSharedCheck_948_ == 0)
{
v___x_934_ = v_toStdioConfig_921_;
v_isShared_935_ = v_isSharedCheck_948_;
goto v_resetjp_933_;
}
else
{
lean_dec(v_toStdioConfig_921_);
v___x_934_ = lean_box(0);
v_isShared_935_ = v_isSharedCheck_948_;
goto v_resetjp_933_;
}
v_resetjp_933_:
{
lean_object* v___x_937_; 
if (v_isShared_935_ == 0)
{
v___x_937_ = v___x_934_;
goto v_reusejp_936_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_947_, 0, v_stdin_931_);
lean_ctor_set_uint8(v_reuseFailAlloc_947_, 2, v_stderr_932_);
v___x_937_ = v_reuseFailAlloc_947_;
goto v_reusejp_936_;
}
v_reusejp_936_:
{
lean_object* v___x_939_; 
lean_ctor_set_uint8(v___x_937_, 1, v_stdout_918_);
lean_inc_ref(v___x_937_);
if (v_isShared_930_ == 0)
{
lean_ctor_set(v___x_929_, 0, v___x_937_);
v___x_939_ = v___x_929_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_946_; 
v_reuseFailAlloc_946_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v_reuseFailAlloc_946_, 0, v___x_937_);
lean_ctor_set(v_reuseFailAlloc_946_, 1, v_cmd_922_);
lean_ctor_set(v_reuseFailAlloc_946_, 2, v_args_923_);
lean_ctor_set(v_reuseFailAlloc_946_, 3, v_cwd_924_);
lean_ctor_set(v_reuseFailAlloc_946_, 4, v_env_925_);
lean_ctor_set_uint8(v_reuseFailAlloc_946_, sizeof(void*)*5, v_inheritEnv_926_);
lean_ctor_set_uint8(v_reuseFailAlloc_946_, sizeof(void*)*5 + 1, v_setsid_927_);
v___x_939_ = v_reuseFailAlloc_946_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
lean_object* v___x_940_; 
v___x_940_ = lean_io_process_spawn(v___x_939_);
if (lean_ptr_tag(v___x_940_) == 0)
{
lean_object* v_a_941_; lean_object* v___y_942_; uint8_t v___y_943_; 
v_a_941_ = lean_ctor_get(v___x_940_, 0);
lean_inc(v_a_941_);
lean_dec_ref_known(v___x_940_, 1);
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v___x_937_, v_a_941_);
v___y_942_ = _res.v0;
v___y_943_ = _res.v1;
}
lean_dec(v_a_941_);
lean_dec_ref(v___x_937_);
struct lean_results_1 _res = {v___y_942_, v___y_943_};
return _res;
}
else
{
lean_object* v_a_944_; uint8_t v_tag_945_; 
lean_dec_ref(v___x_937_);
v_a_944_ = lean_ctor_get(v___x_940_, 0);
lean_inc(v_a_944_);
lean_dec_ref_known(v___x_940_, 1);
v_tag_945_ = 1;
struct lean_results_1 _res = {v_a_944_, v_tag_945_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___lam__0___boxed(lean_object* v_stdout_950_, lean_object* v_spawnArgs_951_, lean_object* v___y_952_){
_start:
{
uint8_t v_stdout_boxed_953_; lean_object* v_res_954_; 
v_stdout_boxed_953_ = lean_unbox(v_stdout_950_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___lam__0(v_stdout_boxed_953_, v_spawnArgs_951_);
v_res_954_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_954_, 0, _res.v0);
}
return v_res_954_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__2(lean_object* v_invocation_955_, lean_object* v___x_956_, lean_object* v_x_957_){
_start:
{
lean_object* v___x_959_; 
v___x_959_ = lean_apply_2(v_invocation_955_, v___x_956_, lean_box(0));
if (lean_ptr_tag(v___x_959_) == 0)
{
lean_object* v_a_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___y_963_; uint8_t v___y_964_; uint8_t v_tag_965_; 
v_a_960_ = lean_ctor_get(v___x_959_, 0);
lean_inc(v_a_960_);
lean_dec_ref_known(v___x_959_, 1);
v___x_961_ = lean_box(0);
v___x_962_ = lean_box(0);
{
struct lean_results_1 _res = l_IO_Process_output(v_a_960_, v___x_961_);
v___y_963_ = _res.v0;
v___y_964_ = _res.v1;
}
lean_dec(v___y_963_);
v_tag_965_ = 0;
struct lean_results_1 _res = {v___x_962_, v_tag_965_};
return _res;
}
else
{
lean_object* v_a_966_; uint8_t v_tag_967_; 
v_a_966_ = lean_ctor_get(v___x_959_, 0);
lean_inc(v_a_966_);
lean_dec_ref_known(v___x_959_, 1);
v_tag_967_ = 1;
struct lean_results_1 _res = {v_a_966_, v_tag_967_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__2___boxed(lean_object* v_invocation_968_, lean_object* v___x_969_, lean_object* v_x_970_, lean_object* v___y_971_){
_start:
{
lean_object* v_res_972_; 
{
struct lean_results_1 _res = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__2(v_invocation_968_, v___x_969_, v_x_970_);
v_res_972_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_972_, 0, _res.v0);
}
lean_dec(v_x_970_);
return v_res_972_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__0(lean_object* v_path_973_){
_start:
{
uint8_t v___x_975_; uint8_t v___x_976_; 
v___x_975_ = l_System_FilePath_pathExists(v_path_973_);
lean_inc_ref(v_path_973_);
v___x_976_ = l_System_FilePath_isAbsolute(v_path_973_);
if (v___x_976_ == 0)
{
uint8_t v_tag_977_; 
v_tag_977_ = 0;
struct lean_results_1 _res = {v_path_973_, v_tag_977_};
return _res;
}
else
{
if (v___x_975_ == 0)
{
uint8_t v_tag_978_; 
v_tag_978_ = 0;
struct lean_results_1 _res = {v_path_973_, v_tag_978_};
return _res;
}
else
{
lean_object* v___x_979_; 
v___x_979_ = lean_io_realpath(v_path_973_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_979_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_979_);
lean_dec_ref(v___x_979_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__0___boxed(lean_object* v_path_980_, lean_object* v___y_981_){
_start:
{
lean_object* v_res_982_; 
{
struct lean_results_1 _res = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__0(v_path_980_);
v_res_982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_982_, 0, _res.v0);
}
return v_res_982_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0(size_t v_sz_984_, size_t v_i_985_, lean_object* v_bs_986_){
_start:
{
uint8_t v___x_987_; 
v___x_987_ = lean_usize_dec_lt(v_i_985_, v_sz_984_);
if (v___x_987_ == 0)
{
return v_bs_986_;
}
else
{
lean_object* v_v_988_; lean_object* v_fst_989_; lean_object* v_snd_990_; lean_object* v___x_991_; lean_object* v_bs_x27_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; size_t v___x_996_; size_t v___x_997_; lean_object* v___x_998_; 
v_v_988_ = lean_array_uget_borrowed(v_bs_986_, v_i_985_);
v_fst_989_ = lean_ctor_get(v_v_988_, 0);
lean_inc(v_fst_989_);
v_snd_990_ = lean_ctor_get(v_v_988_, 1);
lean_inc(v_snd_990_);
v___x_991_ = lean_unsigned_to_nat(0u);
v_bs_x27_992_ = lean_array_uset(v_bs_986_, v_i_985_, v___x_991_);
v___x_993_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0___closed__0));
v___x_994_ = lean_string_append(v_fst_989_, v___x_993_);
v___x_995_ = lean_string_append(v___x_994_, v_snd_990_);
lean_dec(v_snd_990_);
v___x_996_ = ((size_t)1ULL);
v___x_997_ = lean_usize_add(v_i_985_, v___x_996_);
v___x_998_ = lean_array_uset(v_bs_x27_992_, v_i_985_, v___x_995_);
v_i_985_ = v___x_997_;
v_bs_986_ = v___x_998_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0___boxed(lean_object* v_sz_1000_, lean_object* v_i_1001_, lean_object* v_bs_1002_){
_start:
{
size_t v_sz_boxed_1003_; size_t v_i_boxed_1004_; lean_object* v_res_1005_; 
v_sz_boxed_1003_ = lean_unbox_usize(v_sz_1000_);
lean_dec(v_sz_1000_);
v_i_boxed_1004_ = lean_unbox_usize(v_i_1001_);
lean_dec(v_i_1001_);
v_res_1005_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0(v_sz_boxed_1003_, v_i_boxed_1004_, v_bs_1002_);
return v_res_1005_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1(lean_object* v_path_1010_, lean_object* v_a_1011_, lean_object* v_envBin_1012_, lean_object* v_spawnArgs_1013_){
_start:
{
lean_object* v___y_1015_; uint8_t v___y_1016_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Check_0__Lake_Check_sandboxEnv(v_spawnArgs_1013_);
v___y_1015_ = _res.v0;
v___y_1016_ = _res.v1;
}
if (v___y_1016_ == 0)
{
lean_object* v___x_1017_; lean_object* v_cwd_1018_; size_t v_sz_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; size_t v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; uint8_t v___x_1031_; uint8_t v___x_1032_; lean_object* v___x_1033_; uint8_t v_tag_1034_; 
v___x_1017_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__3));
v_cwd_1018_ = lean_ctor_get(v_spawnArgs_1013_, 8);
lean_inc(v_cwd_1018_);
v_sz_1019_ = lean_array_size(v___y_1015_);
v___x_1020_ = lean_unsigned_to_nat(1u);
v___x_1021_ = lean_mk_empty_array_with_capacity(v___x_1020_);
v___x_1022_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1___closed__0));
v___x_1023_ = ((size_t)0ULL);
v___x_1024_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0(v_sz_1019_, v___x_1023_, v___y_1015_);
v___x_1025_ = l_Array_append___redArg(v___x_1022_, v___x_1024_);
lean_dec_ref(v___x_1024_);
v___x_1026_ = lean_array_push(v___x_1021_, v_path_1010_);
v___x_1027_ = l_Array_append___redArg(v___x_1025_, v___x_1026_);
lean_dec_ref(v___x_1026_);
v___x_1028_ = l___private_Lake_CLI_Check_0__Lake_Check_buildSeatbeltArgs(v_spawnArgs_1013_, v_a_1011_);
v___x_1029_ = l_Array_append___redArg(v___x_1027_, v___x_1028_);
lean_dec_ref(v___x_1028_);
v___x_1030_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__0));
v___x_1031_ = 1;
v___x_1032_ = 0;
v___x_1033_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1033_, 0, v___x_1017_);
lean_ctor_set(v___x_1033_, 1, v_envBin_1012_);
lean_ctor_set(v___x_1033_, 2, v___x_1029_);
lean_ctor_set(v___x_1033_, 3, v_cwd_1018_);
lean_ctor_set(v___x_1033_, 4, v___x_1030_);
lean_ctor_set_uint8(v___x_1033_, sizeof(void*)*5, v___x_1031_);
lean_ctor_set_uint8(v___x_1033_, sizeof(void*)*5 + 1, v___x_1032_);
v_tag_1034_ = 0;
struct lean_results_1 _res = {v___x_1033_, v_tag_1034_};
return _res;
}
else
{
uint8_t v_tag_1035_; 
lean_dec_ref(v_spawnArgs_1013_);
lean_dec_ref(v_envBin_1012_);
lean_dec_ref(v_a_1011_);
lean_dec_ref(v_path_1010_);
v_tag_1035_ = 1;
struct lean_results_1 _res = {v___y_1015_, v_tag_1035_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1___boxed(lean_object* v_path_1036_, lean_object* v_a_1037_, lean_object* v_envBin_1038_, lean_object* v_spawnArgs_1039_, lean_object* v___y_1040_){
_start:
{
lean_object* v_res_1041_; 
{
struct lean_results_1 _res = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1(v_path_1036_, v_a_1037_, v_envBin_1038_, v_spawnArgs_1039_);
v_res_1041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1041_, 0, _res.v0);
}
return v_res_1041_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1(size_t v_sz_1042_, size_t v_i_1043_, lean_object* v_bs_1044_){
_start:
{
uint8_t v___x_1046_; 
v___x_1046_ = lean_usize_dec_lt(v_i_1043_, v_sz_1042_);
if (v___x_1046_ == 0)
{
uint8_t v_tag_1047_; 
v_tag_1047_ = 0;
struct lean_results_1 _res = {v_bs_1044_, v_tag_1047_};
return _res;
}
else
{
lean_object* v_v_1048_; lean_object* v___x_1049_; lean_object* v_bs_x27_1050_; lean_object* v_a_1052_; uint8_t v___x_1058_; uint8_t v___x_1059_; 
v_v_1048_ = lean_array_uget(v_bs_1044_, v_i_1043_);
v___x_1049_ = lean_unsigned_to_nat(0u);
v_bs_x27_1050_ = lean_array_uset(v_bs_1044_, v_i_1043_, v___x_1049_);
v___x_1058_ = l_System_FilePath_pathExists(v_v_1048_);
lean_inc(v_v_1048_);
v___x_1059_ = l_System_FilePath_isAbsolute(v_v_1048_);
if (v___x_1059_ == 0)
{
v_a_1052_ = v_v_1048_;
goto v___jp_1051_;
}
else
{
if (v___x_1058_ == 0)
{
v_a_1052_ = v_v_1048_;
goto v___jp_1051_;
}
else
{
lean_object* v___x_1060_; 
v___x_1060_ = lean_io_realpath(v_v_1048_);
if (lean_ptr_tag(v___x_1060_) == 0)
{
lean_object* v_a_1061_; 
v_a_1061_ = lean_ctor_get(v___x_1060_, 0);
lean_inc(v_a_1061_);
lean_dec_ref_known(v___x_1060_, 1);
v_a_1052_ = v_a_1061_;
goto v___jp_1051_;
}
else
{
lean_object* v_a_1062_; uint8_t v_tag_1063_; 
lean_dec_ref(v_bs_x27_1050_);
v_a_1062_ = lean_ctor_get(v___x_1060_, 0);
lean_inc(v_a_1062_);
lean_dec_ref_known(v___x_1060_, 1);
v_tag_1063_ = 1;
struct lean_results_1 _res = {v_a_1062_, v_tag_1063_};
return _res;
}
}
}
v___jp_1051_:
{
size_t v___x_1053_; size_t v___x_1054_; lean_object* v___x_1055_; 
v___x_1053_ = ((size_t)1ULL);
v___x_1054_ = lean_usize_add(v_i_1043_, v___x_1053_);
v___x_1055_ = lean_array_uset(v_bs_x27_1050_, v_i_1043_, v_a_1052_);
v_i_1043_ = v___x_1054_;
v_bs_1044_ = v___x_1055_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1___boxed(lean_object* v_sz_1064_, lean_object* v_i_1065_, lean_object* v_bs_1066_, lean_object* v___y_1067_){
_start:
{
size_t v_sz_boxed_1068_; size_t v_i_boxed_1069_; lean_object* v_res_1070_; 
v_sz_boxed_1068_ = lean_unbox_usize(v_sz_1064_);
lean_dec(v_sz_1064_);
v_i_boxed_1069_ = lean_unbox_usize(v_i_1065_);
lean_dec(v_i_1065_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1(v_sz_boxed_1068_, v_i_boxed_1069_, v_bs_1066_);
v_res_1070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1070_, 0, _res.v0);
}
return v_res_1070_;
}
}
static lean_object* _init_l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; 
v___x_1078_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__2));
v___x_1079_ = lean_unsigned_to_nat(2u);
v___x_1080_ = lean_mk_empty_array_with_capacity(v___x_1079_);
v___x_1081_ = lean_array_push(v___x_1080_, v___x_1078_);
return v___x_1081_;
}
}
static lean_object* _init_l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__9(void){
_start:
{
lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1086_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__8));
v___x_1087_ = lean_unsigned_to_nat(2u);
v___x_1088_ = lean_mk_empty_array_with_capacity(v___x_1087_);
v___x_1089_ = lean_array_push(v___x_1088_, v___x_1086_);
return v___x_1089_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg(lean_object* v_sandbox_1092_, lean_object* v_envBin_1093_, lean_object* v_projectDir_1094_, lean_object* v_spawnArgs_1095_, lean_object* v_k_1096_){
_start:
{
lean_object* v___y_1098_; uint8_t v___y_1099_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Check_0__Lake_Check_withSandboxInvocation_checkRoot();
v___y_1098_ = _res.v0;
v___y_1099_ = _res.v1;
}
if (v___y_1099_ == 0)
{
lean_dec(v___y_1098_);
switch(lean_obj_tag(v_sandbox_1092_))
{
case 0:
{
lean_object* v___x_1100_; lean_object* v_cmd_1101_; lean_object* v_args_1102_; lean_object* v_envOverride_1103_; lean_object* v_cwd_1104_; lean_object* v___y_1106_; 
lean_dec_ref(v_envBin_1093_);
v___x_1100_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__3));
v_cmd_1101_ = lean_ctor_get(v_spawnArgs_1095_, 0);
lean_inc_ref(v_cmd_1101_);
v_args_1102_ = lean_ctor_get(v_spawnArgs_1095_, 1);
lean_inc_ref(v_args_1102_);
v_envOverride_1103_ = lean_ctor_get(v_spawnArgs_1095_, 3);
lean_inc_ref(v_envOverride_1103_);
v_cwd_1104_ = lean_ctor_get(v_spawnArgs_1095_, 8);
lean_inc(v_cwd_1104_);
lean_dec_ref(v_spawnArgs_1095_);
if (!lean_is_scalar(v_cwd_1104_))
{
lean_object* v_val_1114_; 
lean_dec_ref(v_projectDir_1094_);
v_val_1114_ = lean_ctor_get(v_cwd_1104_, 0);
lean_inc(v_val_1114_);
lean_dec_ref_known(v_cwd_1104_, 1);
v___y_1106_ = v_val_1114_;
goto v___jp_1105_;
}
else
{
v___y_1106_ = v_projectDir_1094_;
goto v___jp_1105_;
}
v___jp_1105_:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; uint8_t v___x_1110_; uint8_t v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v___x_1107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1107_, 0, v___y_1106_);
v___x_1108_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__3));
v___x_1109_ = lean_array_push(v_envOverride_1103_, v___x_1108_);
v___x_1110_ = 1;
v___x_1111_ = 0;
v___x_1112_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1112_, 0, v___x_1100_);
lean_ctor_set(v___x_1112_, 1, v_cmd_1101_);
lean_ctor_set(v___x_1112_, 2, v_args_1102_);
lean_ctor_set(v___x_1112_, 3, v___x_1107_);
lean_ctor_set(v___x_1112_, 4, v___x_1109_);
lean_ctor_set_uint8(v___x_1112_, sizeof(void*)*5, v___x_1110_);
lean_ctor_set_uint8(v___x_1112_, sizeof(void*)*5 + 1, v___x_1111_);
v___x_1113_ = lean_apply_2(v_k_1096_, v___x_1112_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1113_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1113_);
lean_dec_ref(v___x_1113_);
return _res;
}
}
case 1:
{
lean_object* v_path_1115_; lean_object* v___x_1117_; uint8_t v_isShared_1118_; uint8_t v_isSharedCheck_1135_; 
v_path_1115_ = lean_ctor_get(v_sandbox_1092_, 0);
v_isSharedCheck_1135_ = !lean_is_exclusive(v_sandbox_1092_);
if (v_isSharedCheck_1135_ == 0)
{
v___x_1117_ = v_sandbox_1092_;
v_isShared_1118_ = v_isSharedCheck_1135_;
goto v_resetjp_1116_;
}
else
{
lean_inc(v_path_1115_);
lean_dec(v_sandbox_1092_);
v___x_1117_ = lean_box(0);
v_isShared_1118_ = v_isSharedCheck_1135_;
goto v_resetjp_1116_;
}
v_resetjp_1116_:
{
lean_object* v___y_1119_; uint8_t v___y_1120_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Check_0__Lake_Check_sandboxEnv(v_spawnArgs_1095_);
v___y_1119_ = _res.v0;
v___y_1120_ = _res.v1;
}
if (v___y_1120_ == 0)
{
lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1127_; 
v___x_1121_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__3));
v___x_1122_ = lean_obj_once(&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__4, &l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__4_once, _init_l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__4);
v___x_1123_ = lean_array_push(v___x_1122_, v_path_1115_);
lean_inc_ref(v_projectDir_1094_);
v___x_1124_ = l___private_Lake_CLI_Check_0__Lake_Check_buildBwrapArgs(v_spawnArgs_1095_, v___y_1119_, v_projectDir_1094_);
lean_dec(v___y_1119_);
v___x_1125_ = l_Array_append___redArg(v___x_1123_, v___x_1124_);
lean_dec_ref(v___x_1124_);
if (v_isShared_1118_ == 0)
{
lean_ctor_set(v___x_1117_, 0, v_projectDir_1094_);
v___x_1127_ = v___x_1117_;
goto v_reusejp_1126_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v_projectDir_1094_);
v___x_1127_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1126_;
}
v_reusejp_1126_:
{
lean_object* v___x_1128_; uint8_t v___x_1129_; uint8_t v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; 
v___x_1128_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__0));
v___x_1129_ = 1;
v___x_1130_ = 0;
v___x_1131_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1131_, 0, v___x_1121_);
lean_ctor_set(v___x_1131_, 1, v_envBin_1093_);
lean_ctor_set(v___x_1131_, 2, v___x_1125_);
lean_ctor_set(v___x_1131_, 3, v___x_1127_);
lean_ctor_set(v___x_1131_, 4, v___x_1128_);
lean_ctor_set_uint8(v___x_1131_, sizeof(void*)*5, v___x_1129_);
lean_ctor_set_uint8(v___x_1131_, sizeof(void*)*5 + 1, v___x_1130_);
v___x_1132_ = lean_apply_2(v_k_1096_, v___x_1131_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1132_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1132_);
lean_dec_ref(v___x_1132_);
return _res;
}
}
else
{
uint8_t v_tag_1134_; 
lean_del_object(v___x_1117_);
lean_dec_ref(v_path_1115_);
lean_dec_ref(v_k_1096_);
lean_dec_ref(v_spawnArgs_1095_);
lean_dec_ref(v_projectDir_1094_);
lean_dec_ref(v_envBin_1093_);
v_tag_1134_ = 1;
struct lean_results_1 _res = {v___y_1119_, v_tag_1134_};
return _res;
}
}
}
case 2:
{
lean_object* v_path_1136_; lean_object* v___x_1137_; 
v_path_1136_ = lean_ctor_get(v_sandbox_1092_, 0);
lean_inc_ref(v_path_1136_);
lean_dec_ref_known(v_sandbox_1092_, 1);
v___x_1137_ = lean_io_create_tempdir();
if (lean_ptr_tag(v___x_1137_) == 0)
{
lean_object* v_a_1138_; lean_object* v___x_1139_; 
v_a_1138_ = lean_ctor_get(v___x_1137_, 0);
lean_inc(v_a_1138_);
lean_dec_ref_known(v___x_1137_, 1);
v___x_1139_ = lean_io_realpath(v_a_1138_);
if (lean_ptr_tag(v___x_1139_) == 0)
{
lean_object* v_a_1140_; lean_object* v___x_1142_; uint8_t v_isShared_1143_; uint8_t v_isSharedCheck_1247_; 
v_a_1140_ = lean_ctor_get(v___x_1139_, 0);
v_isSharedCheck_1247_ = !lean_is_exclusive(v___x_1139_);
if (v_isSharedCheck_1247_ == 0)
{
v___x_1142_ = v___x_1139_;
v_isShared_1143_ = v_isSharedCheck_1247_;
goto v_resetjp_1141_;
}
else
{
lean_inc(v_a_1140_);
lean_dec(v___x_1139_);
v___x_1142_ = lean_box(0);
v_isShared_1143_ = v_isSharedCheck_1247_;
goto v_resetjp_1141_;
}
v_resetjp_1141_:
{
lean_object* v_invocation_1144_; lean_object* v___x_1145_; lean_object* v_home_1146_; lean_object* v___x_1147_; lean_object* v_tmp_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; uint8_t v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v_a_1159_; lean_object* v___x_1164_; 
lean_inc_ref(v_envBin_1093_);
lean_inc_n(v_a_1140_, 4);
lean_inc_ref(v_path_1136_);
v_invocation_1144_ = lean_alloc_closure((void*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v_invocation_1144_, 0, v_path_1136_);
lean_closure_set(v_invocation_1144_, 1, v_a_1140_);
lean_closure_set(v_invocation_1144_, 2, v_envBin_1093_);
v___x_1145_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__5));
v_home_1146_ = l_System_FilePath_join(v_a_1140_, v___x_1145_);
v___x_1147_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__6));
v_tmp_1148_ = l_System_FilePath_join(v_a_1140_, v___x_1147_);
v___x_1149_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__7));
v___x_1150_ = lean_unsigned_to_nat(2u);
v___x_1151_ = lean_mk_empty_array_with_capacity(v___x_1150_);
v___x_1152_ = lean_obj_once(&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__9, &l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__9_once, _init_l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__9);
v___x_1153_ = lean_array_push(v___x_1152_, v_a_1140_);
v___x_1154_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__1));
v___x_1155_ = 0;
v___x_1156_ = lean_box(0);
v___x_1157_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v___x_1157_, 0, v___x_1149_);
lean_ctor_set(v___x_1157_, 1, v___x_1153_);
lean_ctor_set(v___x_1157_, 2, v___x_1154_);
lean_ctor_set(v___x_1157_, 3, v___x_1154_);
lean_ctor_set(v___x_1157_, 4, v___x_1154_);
lean_ctor_set(v___x_1157_, 5, v___x_1154_);
lean_ctor_set(v___x_1157_, 6, v___x_1154_);
lean_ctor_set(v___x_1157_, 7, v___x_1154_);
lean_ctor_set(v___x_1157_, 8, v___x_1156_);
lean_ctor_set_uint8(v___x_1157_, sizeof(void*)*9, v___x_1155_);
v___x_1164_ = lean_io_create_dir(v_home_1146_);
if (lean_ptr_tag(v___x_1164_) == 0)
{
lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1244_; 
v_isSharedCheck_1244_ = !lean_is_exclusive(v___x_1164_);
if (v_isSharedCheck_1244_ == 0)
{
lean_object* v_unused_1245_; 
v_unused_1245_ = lean_ctor_get(v___x_1164_, 0);
lean_dec(v_unused_1245_);
v___x_1166_ = v___x_1164_;
v_isShared_1167_ = v_isSharedCheck_1244_;
goto v_resetjp_1165_;
}
else
{
lean_dec(v___x_1164_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1244_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v___x_1168_; 
v___x_1168_ = lean_io_create_dir(v_tmp_1148_);
if (lean_ptr_tag(v___x_1168_) == 0)
{
lean_object* v___x_1170_; uint8_t v_isShared_1171_; uint8_t v_isSharedCheck_1241_; 
v_isSharedCheck_1241_ = !lean_is_exclusive(v___x_1168_);
if (v_isSharedCheck_1241_ == 0)
{
lean_object* v_unused_1242_; 
v_unused_1242_ = lean_ctor_get(v___x_1168_, 0);
lean_dec(v_unused_1242_);
v___x_1170_ = v___x_1168_;
v_isShared_1171_ = v_isSharedCheck_1241_;
goto v_resetjp_1169_;
}
else
{
lean_dec(v___x_1168_);
v___x_1170_ = lean_box(0);
v_isShared_1171_ = v_isSharedCheck_1241_;
goto v_resetjp_1169_;
}
v_resetjp_1169_:
{
lean_object* v_cmd_1172_; lean_object* v_args_1173_; lean_object* v_envPass_1174_; lean_object* v_envOverride_1175_; lean_object* v_readablePaths_1176_; lean_object* v_writablePaths_1177_; lean_object* v_protectedPaths_1178_; lean_object* v_tmpfsPaths_1179_; uint8_t v_network_1180_; lean_object* v_cwd_1181_; lean_object* v___x_1183_; uint8_t v_isShared_1184_; uint8_t v_isSharedCheck_1240_; 
v_cmd_1172_ = lean_ctor_get(v_spawnArgs_1095_, 0);
v_args_1173_ = lean_ctor_get(v_spawnArgs_1095_, 1);
v_envPass_1174_ = lean_ctor_get(v_spawnArgs_1095_, 2);
v_envOverride_1175_ = lean_ctor_get(v_spawnArgs_1095_, 3);
v_readablePaths_1176_ = lean_ctor_get(v_spawnArgs_1095_, 4);
v_writablePaths_1177_ = lean_ctor_get(v_spawnArgs_1095_, 5);
v_protectedPaths_1178_ = lean_ctor_get(v_spawnArgs_1095_, 6);
v_tmpfsPaths_1179_ = lean_ctor_get(v_spawnArgs_1095_, 7);
v_network_1180_ = lean_ctor_get_uint8(v_spawnArgs_1095_, sizeof(void*)*9);
v_cwd_1181_ = lean_ctor_get(v_spawnArgs_1095_, 8);
v_isSharedCheck_1240_ = !lean_is_exclusive(v_spawnArgs_1095_);
if (v_isSharedCheck_1240_ == 0)
{
v___x_1183_ = v_spawnArgs_1095_;
v_isShared_1184_ = v_isSharedCheck_1240_;
goto v_resetjp_1182_;
}
else
{
lean_inc(v_cwd_1181_);
lean_inc(v_tmpfsPaths_1179_);
lean_inc(v_protectedPaths_1178_);
lean_inc(v_writablePaths_1177_);
lean_inc(v_readablePaths_1176_);
lean_inc(v_envOverride_1175_);
lean_inc(v_envPass_1174_);
lean_inc(v_args_1173_);
lean_inc(v_cmd_1172_);
lean_dec(v_spawnArgs_1095_);
v___x_1183_ = lean_box(0);
v_isShared_1184_ = v_isSharedCheck_1240_;
goto v_resetjp_1182_;
}
v_resetjp_1182_:
{
lean_object* v___y_1185_; uint8_t v___y_1186_; 
{
struct lean_results_1 _res = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__0(v_cmd_1172_);
v___y_1185_ = _res.v0;
v___y_1186_ = _res.v1;
}
if (v___y_1186_ == 0)
{
size_t v_sz_1187_; size_t v___x_1188_; lean_object* v___y_1189_; uint8_t v___y_1190_; 
v_sz_1187_ = lean_array_size(v_readablePaths_1176_);
v___x_1188_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1(v_sz_1187_, v___x_1188_, v_readablePaths_1176_);
v___y_1189_ = _res.v0;
v___y_1190_ = _res.v1;
}
if (v___y_1190_ == 0)
{
size_t v_sz_1191_; lean_object* v___y_1192_; uint8_t v___y_1193_; 
v_sz_1191_ = lean_array_size(v_writablePaths_1177_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1(v_sz_1191_, v___x_1188_, v_writablePaths_1177_);
v___y_1192_ = _res.v0;
v___y_1193_ = _res.v1;
}
if (v___y_1193_ == 0)
{
size_t v_sz_1194_; lean_object* v___y_1195_; uint8_t v___y_1196_; 
v_sz_1194_ = lean_array_size(v_protectedPaths_1178_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1(v_sz_1194_, v___x_1188_, v_protectedPaths_1178_);
v___y_1195_ = _res.v0;
v___y_1196_ = _res.v1;
}
if (v___y_1196_ == 0)
{
size_t v_sz_1197_; lean_object* v___y_1198_; uint8_t v___y_1199_; 
v_sz_1197_ = lean_array_size(v_tmpfsPaths_1179_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1(v_sz_1197_, v___x_1188_, v_tmpfsPaths_1179_);
v___y_1198_ = _res.v0;
v___y_1199_ = _res.v1;
}
if (v___y_1199_ == 0)
{
lean_object* v___y_1201_; 
if (!lean_is_scalar(v_cwd_1181_))
{
lean_object* v_val_1239_; 
lean_dec_ref(v_projectDir_1094_);
v_val_1239_ = lean_ctor_get(v_cwd_1181_, 0);
lean_inc(v_val_1239_);
lean_dec_ref_known(v_cwd_1181_, 1);
v___y_1201_ = v_val_1239_;
goto v___jp_1200_;
}
else
{
v___y_1201_ = v_projectDir_1094_;
goto v___jp_1200_;
}
v___jp_1200_:
{
lean_object* v___y_1202_; uint8_t v___y_1203_; 
{
struct lean_results_1 _res = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__0(v___y_1201_);
v___y_1202_ = _res.v0;
v___y_1203_ = _res.v1;
}
if (v___y_1203_ == 0)
{
lean_object* v___x_1204_; lean_object* v___x_1206_; 
v___x_1204_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__10));
if (v_isShared_1171_ == 0)
{
lean_ctor_set_tag(v___x_1170_, 1);
lean_ctor_set(v___x_1170_, 0, v_home_1146_);
v___x_1206_ = v___x_1170_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1238_; 
v_reuseFailAlloc_1238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1238_, 0, v_home_1146_);
v___x_1206_ = v_reuseFailAlloc_1238_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1210_; 
v___x_1207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1207_, 0, v___x_1204_);
lean_ctor_set(v___x_1207_, 1, v___x_1206_);
v___x_1208_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__11));
if (v_isShared_1167_ == 0)
{
lean_ctor_set_tag(v___x_1166_, 1);
lean_ctor_set(v___x_1166_, 0, v_tmp_1148_);
v___x_1210_ = v___x_1166_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v_tmp_1148_);
v___x_1210_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1216_; 
v___x_1211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1211_, 0, v___x_1208_);
lean_ctor_set(v___x_1211_, 1, v___x_1210_);
v___x_1212_ = lean_array_push(v___x_1151_, v___x_1207_);
v___x_1213_ = lean_array_push(v___x_1212_, v___x_1211_);
v___x_1214_ = l_Array_append___redArg(v_envOverride_1175_, v___x_1213_);
lean_dec_ref(v___x_1213_);
if (v_isShared_1143_ == 0)
{
lean_ctor_set_tag(v___x_1142_, 1);
lean_ctor_set(v___x_1142_, 0, v___y_1202_);
v___x_1216_ = v___x_1142_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v___y_1202_);
v___x_1216_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
lean_object* v___x_1218_; 
if (v_isShared_1184_ == 0)
{
lean_ctor_set(v___x_1183_, 8, v___x_1216_);
lean_ctor_set(v___x_1183_, 7, v___y_1198_);
lean_ctor_set(v___x_1183_, 6, v___y_1195_);
lean_ctor_set(v___x_1183_, 5, v___y_1192_);
lean_ctor_set(v___x_1183_, 4, v___y_1189_);
lean_ctor_set(v___x_1183_, 3, v___x_1214_);
lean_ctor_set(v___x_1183_, 0, v___y_1185_);
v___x_1218_ = v___x_1183_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v___y_1185_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v_args_1173_);
lean_ctor_set(v_reuseFailAlloc_1235_, 2, v_envPass_1174_);
lean_ctor_set(v_reuseFailAlloc_1235_, 3, v___x_1214_);
lean_ctor_set(v_reuseFailAlloc_1235_, 4, v___y_1189_);
lean_ctor_set(v_reuseFailAlloc_1235_, 5, v___y_1192_);
lean_ctor_set(v_reuseFailAlloc_1235_, 6, v___y_1195_);
lean_ctor_set(v_reuseFailAlloc_1235_, 7, v___y_1198_);
lean_ctor_set(v_reuseFailAlloc_1235_, 8, v___x_1216_);
lean_ctor_set_uint8(v_reuseFailAlloc_1235_, sizeof(void*)*9, v_network_1180_);
v___x_1218_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
lean_object* v___y_1219_; uint8_t v___y_1220_; 
{
struct lean_results_1 _res = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1(v_path_1136_, v_a_1140_, v_envBin_1093_, v___x_1218_);
v___y_1219_ = _res.v0;
v___y_1220_ = _res.v1;
}
if (v___y_1220_ == 0)
{
lean_object* v___x_1221_; 
v___x_1221_ = lean_apply_2(v_k_1096_, v___y_1219_, lean_box(0));
if (lean_ptr_tag(v___x_1221_) == 0)
{
lean_object* v_a_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1233_; 
v_a_1222_ = lean_ctor_get(v___x_1221_, 0);
v_isSharedCheck_1233_ = !lean_is_exclusive(v___x_1221_);
if (v_isSharedCheck_1233_ == 0)
{
v___x_1224_ = v___x_1221_;
v_isShared_1225_ = v_isSharedCheck_1233_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_a_1222_);
lean_dec(v___x_1221_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1233_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v___x_1227_; 
lean_inc(v_a_1222_);
if (v_isShared_1225_ == 0)
{
lean_ctor_set_tag(v___x_1224_, 1);
v___x_1227_ = v___x_1224_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v_a_1222_);
v___x_1227_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
lean_object* v___y_1228_; uint8_t v___y_1229_; 
{
struct lean_results_1 _res = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__2(v_invocation_1144_, v___x_1157_, v___x_1227_);
v___y_1228_ = _res.v0;
v___y_1229_ = _res.v1;
}
lean_dec_ref(v___x_1227_);
if (v___y_1229_ == 0)
{
uint8_t v_tag_1230_; 
lean_dec(v___y_1228_);
v_tag_1230_ = 0;
struct lean_results_1 _res = {v_a_1222_, v_tag_1230_};
return _res;
}
else
{
uint8_t v_tag_1231_; 
lean_dec(v_a_1222_);
v_tag_1231_ = 1;
struct lean_results_1 _res = {v___y_1228_, v_tag_1231_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1234_; 
v_a_1234_ = lean_ctor_get(v___x_1221_, 0);
lean_inc(v_a_1234_);
lean_dec_ref_known(v___x_1221_, 1);
v_a_1159_ = v_a_1234_;
goto v___jp_1158_;
}
}
else
{
lean_dec_ref(v_k_1096_);
v_a_1159_ = v___y_1219_;
goto v___jp_1158_;
}
}
}
}
}
}
else
{
lean_dec(v___y_1198_);
lean_dec(v___y_1195_);
lean_dec(v___y_1192_);
lean_dec(v___y_1189_);
lean_dec(v___y_1185_);
lean_del_object(v___x_1183_);
lean_dec_ref(v_envOverride_1175_);
lean_dec_ref(v_envPass_1174_);
lean_dec_ref(v_args_1173_);
lean_del_object(v___x_1170_);
lean_del_object(v___x_1166_);
lean_dec_ref(v___x_1151_);
lean_dec_ref(v_tmp_1148_);
lean_dec_ref(v_home_1146_);
lean_del_object(v___x_1142_);
lean_dec(v_a_1140_);
lean_dec_ref(v_path_1136_);
lean_dec_ref(v_k_1096_);
lean_dec_ref(v_envBin_1093_);
v_a_1159_ = v___y_1202_;
goto v___jp_1158_;
}
}
}
else
{
lean_dec(v___y_1195_);
lean_dec(v___y_1192_);
lean_dec(v___y_1189_);
lean_dec(v___y_1185_);
lean_del_object(v___x_1183_);
lean_dec(v_cwd_1181_);
lean_dec_ref(v_envOverride_1175_);
lean_dec_ref(v_envPass_1174_);
lean_dec_ref(v_args_1173_);
lean_del_object(v___x_1170_);
lean_del_object(v___x_1166_);
lean_dec_ref(v___x_1151_);
lean_dec_ref(v_tmp_1148_);
lean_dec_ref(v_home_1146_);
lean_del_object(v___x_1142_);
lean_dec(v_a_1140_);
lean_dec_ref(v_path_1136_);
lean_dec_ref(v_k_1096_);
lean_dec_ref(v_projectDir_1094_);
lean_dec_ref(v_envBin_1093_);
v_a_1159_ = v___y_1198_;
goto v___jp_1158_;
}
}
else
{
lean_dec(v___y_1192_);
lean_dec(v___y_1189_);
lean_dec(v___y_1185_);
lean_del_object(v___x_1183_);
lean_dec(v_cwd_1181_);
lean_dec_ref(v_tmpfsPaths_1179_);
lean_dec_ref(v_envOverride_1175_);
lean_dec_ref(v_envPass_1174_);
lean_dec_ref(v_args_1173_);
lean_del_object(v___x_1170_);
lean_del_object(v___x_1166_);
lean_dec_ref(v___x_1151_);
lean_dec_ref(v_tmp_1148_);
lean_dec_ref(v_home_1146_);
lean_del_object(v___x_1142_);
lean_dec(v_a_1140_);
lean_dec_ref(v_path_1136_);
lean_dec_ref(v_k_1096_);
lean_dec_ref(v_projectDir_1094_);
lean_dec_ref(v_envBin_1093_);
v_a_1159_ = v___y_1195_;
goto v___jp_1158_;
}
}
else
{
lean_dec(v___y_1189_);
lean_dec(v___y_1185_);
lean_del_object(v___x_1183_);
lean_dec(v_cwd_1181_);
lean_dec_ref(v_tmpfsPaths_1179_);
lean_dec_ref(v_protectedPaths_1178_);
lean_dec_ref(v_envOverride_1175_);
lean_dec_ref(v_envPass_1174_);
lean_dec_ref(v_args_1173_);
lean_del_object(v___x_1170_);
lean_del_object(v___x_1166_);
lean_dec_ref(v___x_1151_);
lean_dec_ref(v_tmp_1148_);
lean_dec_ref(v_home_1146_);
lean_del_object(v___x_1142_);
lean_dec(v_a_1140_);
lean_dec_ref(v_path_1136_);
lean_dec_ref(v_k_1096_);
lean_dec_ref(v_projectDir_1094_);
lean_dec_ref(v_envBin_1093_);
v_a_1159_ = v___y_1192_;
goto v___jp_1158_;
}
}
else
{
lean_dec(v___y_1185_);
lean_del_object(v___x_1183_);
lean_dec(v_cwd_1181_);
lean_dec_ref(v_tmpfsPaths_1179_);
lean_dec_ref(v_protectedPaths_1178_);
lean_dec_ref(v_writablePaths_1177_);
lean_dec_ref(v_envOverride_1175_);
lean_dec_ref(v_envPass_1174_);
lean_dec_ref(v_args_1173_);
lean_del_object(v___x_1170_);
lean_del_object(v___x_1166_);
lean_dec_ref(v___x_1151_);
lean_dec_ref(v_tmp_1148_);
lean_dec_ref(v_home_1146_);
lean_del_object(v___x_1142_);
lean_dec(v_a_1140_);
lean_dec_ref(v_path_1136_);
lean_dec_ref(v_k_1096_);
lean_dec_ref(v_projectDir_1094_);
lean_dec_ref(v_envBin_1093_);
v_a_1159_ = v___y_1189_;
goto v___jp_1158_;
}
}
else
{
lean_del_object(v___x_1183_);
lean_dec(v_cwd_1181_);
lean_dec_ref(v_tmpfsPaths_1179_);
lean_dec_ref(v_protectedPaths_1178_);
lean_dec_ref(v_writablePaths_1177_);
lean_dec_ref(v_readablePaths_1176_);
lean_dec_ref(v_envOverride_1175_);
lean_dec_ref(v_envPass_1174_);
lean_dec_ref(v_args_1173_);
lean_del_object(v___x_1170_);
lean_del_object(v___x_1166_);
lean_dec_ref(v___x_1151_);
lean_dec_ref(v_tmp_1148_);
lean_dec_ref(v_home_1146_);
lean_del_object(v___x_1142_);
lean_dec(v_a_1140_);
lean_dec_ref(v_path_1136_);
lean_dec_ref(v_k_1096_);
lean_dec_ref(v_projectDir_1094_);
lean_dec_ref(v_envBin_1093_);
v_a_1159_ = v___y_1185_;
goto v___jp_1158_;
}
}
}
}
else
{
lean_object* v_a_1243_; 
lean_del_object(v___x_1166_);
lean_dec_ref(v___x_1151_);
lean_dec_ref(v_tmp_1148_);
lean_dec_ref(v_home_1146_);
lean_del_object(v___x_1142_);
lean_dec(v_a_1140_);
lean_dec_ref(v_path_1136_);
lean_dec_ref(v_k_1096_);
lean_dec_ref(v_spawnArgs_1095_);
lean_dec_ref(v_projectDir_1094_);
lean_dec_ref(v_envBin_1093_);
v_a_1243_ = lean_ctor_get(v___x_1168_, 0);
lean_inc(v_a_1243_);
lean_dec_ref_known(v___x_1168_, 1);
v_a_1159_ = v_a_1243_;
goto v___jp_1158_;
}
}
}
else
{
lean_object* v_a_1246_; 
lean_dec_ref(v___x_1151_);
lean_dec_ref(v_tmp_1148_);
lean_dec_ref(v_home_1146_);
lean_del_object(v___x_1142_);
lean_dec(v_a_1140_);
lean_dec_ref(v_path_1136_);
lean_dec_ref(v_k_1096_);
lean_dec_ref(v_spawnArgs_1095_);
lean_dec_ref(v_projectDir_1094_);
lean_dec_ref(v_envBin_1093_);
v_a_1246_ = lean_ctor_get(v___x_1164_, 0);
lean_inc(v_a_1246_);
lean_dec_ref_known(v___x_1164_, 1);
v_a_1159_ = v_a_1246_;
goto v___jp_1158_;
}
v___jp_1158_:
{
lean_object* v___y_1160_; uint8_t v___y_1161_; 
{
struct lean_results_1 _res = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__2(v_invocation_1144_, v___x_1157_, v___x_1156_);
v___y_1160_ = _res.v0;
v___y_1161_ = _res.v1;
}
if (v___y_1161_ == 0)
{
uint8_t v_tag_1162_; 
lean_dec(v___y_1160_);
v_tag_1162_ = 1;
struct lean_results_1 _res = {v_a_1159_, v_tag_1162_};
return _res;
}
else
{
uint8_t v_tag_1163_; 
lean_dec(v_a_1159_);
v_tag_1163_ = 1;
struct lean_results_1 _res = {v___y_1160_, v_tag_1163_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1248_; uint8_t v_tag_1249_; 
lean_dec_ref(v_path_1136_);
lean_dec_ref(v_k_1096_);
lean_dec_ref(v_spawnArgs_1095_);
lean_dec_ref(v_projectDir_1094_);
lean_dec_ref(v_envBin_1093_);
v_a_1248_ = lean_ctor_get(v___x_1139_, 0);
lean_inc(v_a_1248_);
lean_dec_ref_known(v___x_1139_, 1);
v_tag_1249_ = 1;
struct lean_results_1 _res = {v_a_1248_, v_tag_1249_};
return _res;
}
}
else
{
lean_object* v_a_1250_; uint8_t v_tag_1251_; 
lean_dec_ref(v_path_1136_);
lean_dec_ref(v_k_1096_);
lean_dec_ref(v_spawnArgs_1095_);
lean_dec_ref(v_projectDir_1094_);
lean_dec_ref(v_envBin_1093_);
v_a_1250_ = lean_ctor_get(v___x_1137_, 0);
lean_inc(v_a_1250_);
lean_dec_ref_known(v___x_1137_, 1);
v_tag_1251_ = 1;
struct lean_results_1 _res = {v_a_1250_, v_tag_1251_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_1252_; 
lean_dec_ref(v_k_1096_);
lean_dec_ref(v_spawnArgs_1095_);
lean_dec_ref(v_projectDir_1094_);
lean_dec_ref(v_envBin_1093_);
lean_dec(v_sandbox_1092_);
v_tag_1252_ = 1;
struct lean_results_1 _res = {v___y_1098_, v_tag_1252_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___boxed(lean_object* v_sandbox_1253_, lean_object* v_envBin_1254_, lean_object* v_projectDir_1255_, lean_object* v_spawnArgs_1256_, lean_object* v_k_1257_, lean_object* v___y_1258_){
_start:
{
lean_object* v_res_1259_; 
{
struct lean_results_1 _res = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg(v_sandbox_1253_, v_envBin_1254_, v_projectDir_1255_, v_spawnArgs_1256_, v_k_1257_);
v_res_1259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1259_, 0, _res.v0);
}
return v_res_1259_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn(lean_object* v_s_1261_, lean_object* v_req_1262_, lean_object* v_args_1263_, uint8_t v_resolves_1264_, uint8_t v_writesProject_1265_, uint8_t v_stdout_1266_){
_start:
{
lean_object* v_sandbox_1268_; lean_object* v_envBin_1269_; lean_object* v_projectDir_1270_; lean_object* v_manifest_1271_; lean_object* v_toolchainFile_1272_; lean_object* v_cwd_1273_; lean_object* v_env_1274_; lean_object* v_readablePaths_1275_; lean_object* v_cache_x3f_1276_; lean_object* v_forbidden_1277_; lean_object* v___x_1278_; lean_object* v___f_1279_; lean_object* v___y_1281_; lean_object* v___y_1282_; lean_object* v___y_1283_; lean_object* v___y_1284_; lean_object* v___y_1285_; lean_object* v___y_1291_; lean_object* v___y_1292_; lean_object* v___y_1293_; lean_object* v___y_1294_; lean_object* v___y_1295_; lean_object* v___y_1298_; lean_object* v___y_1299_; lean_object* v___y_1300_; lean_object* v___y_1301_; lean_object* v___x_1303_; lean_object* v_gitDir_1304_; lean_object* v___y_1306_; lean_object* v___y_1307_; uint8_t v___y_1308_; lean_object* v___y_1309_; lean_object* v___y_1310_; lean_object* v___y_1311_; lean_object* v___y_1317_; lean_object* v___y_1318_; lean_object* v___y_1319_; uint8_t v___y_1320_; lean_object* v___y_1321_; lean_object* v___y_1322_; lean_object* v___y_1323_; lean_object* v___y_1331_; lean_object* v___y_1332_; uint8_t v___y_1333_; lean_object* v___y_1334_; lean_object* v___y_1335_; lean_object* v___y_1336_; uint8_t v___x_1342_; lean_object* v___y_1344_; 
v_sandbox_1268_ = lean_ctor_get(v_s_1261_, 0);
lean_inc(v_sandbox_1268_);
v_envBin_1269_ = lean_ctor_get(v_s_1261_, 1);
lean_inc_ref(v_envBin_1269_);
v_projectDir_1270_ = lean_ctor_get(v_s_1261_, 2);
lean_inc_ref_n(v_projectDir_1270_, 2);
v_manifest_1271_ = lean_ctor_get(v_s_1261_, 3);
lean_inc_ref(v_manifest_1271_);
v_toolchainFile_1272_ = lean_ctor_get(v_s_1261_, 4);
lean_inc_ref(v_toolchainFile_1272_);
v_cwd_1273_ = lean_ctor_get(v_s_1261_, 5);
lean_inc_ref(v_cwd_1273_);
v_env_1274_ = lean_ctor_get(v_s_1261_, 6);
lean_inc_ref(v_env_1274_);
v_readablePaths_1275_ = lean_ctor_get(v_s_1261_, 7);
lean_inc_ref(v_readablePaths_1275_);
v_cache_x3f_1276_ = lean_ctor_get(v_s_1261_, 8);
lean_inc(v_cache_x3f_1276_);
v_forbidden_1277_ = lean_ctor_get(v_s_1261_, 9);
lean_inc_ref(v_forbidden_1277_);
lean_dec_ref(v_s_1261_);
v___x_1278_ = lean_box(v_stdout_1266_);
v___f_1279_ = lean_alloc_closure((void*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1279_, 0, v___x_1278_);
v___x_1303_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___closed__0));
v_gitDir_1304_ = l_Lake_joinRelative(v_projectDir_1270_, v___x_1303_);
v___x_1342_ = l_System_FilePath_pathExists(v_toolchainFile_1272_);
if (v_resolves_1264_ == 0)
{
lean_dec_ref(v_toolchainFile_1272_);
goto v___jp_1359_;
}
else
{
if (v___x_1342_ == 0)
{
lean_dec_ref(v_toolchainFile_1272_);
goto v___jp_1359_;
}
else
{
lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; 
v___x_1361_ = lean_unsigned_to_nat(1u);
v___x_1362_ = lean_mk_empty_array_with_capacity(v___x_1361_);
v___x_1363_ = lean_array_push(v___x_1362_, v_toolchainFile_1272_);
v___y_1344_ = v___x_1363_;
goto v___jp_1343_;
}
}
v___jp_1280_:
{
lean_object* v___x_1286_; lean_object* v___x_1287_; 
v___x_1286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1286_, 0, v_cwd_1273_);
lean_inc_ref(v___y_1281_);
v___x_1287_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v___x_1287_, 0, v___y_1284_);
lean_ctor_set(v___x_1287_, 1, v_args_1263_);
lean_ctor_set(v___x_1287_, 2, v___y_1281_);
lean_ctor_set(v___x_1287_, 3, v_env_1274_);
lean_ctor_set(v___x_1287_, 4, v_readablePaths_1275_);
lean_ctor_set(v___x_1287_, 5, v___y_1283_);
lean_ctor_set(v___x_1287_, 6, v___y_1282_);
lean_ctor_set(v___x_1287_, 7, v___y_1285_);
lean_ctor_set(v___x_1287_, 8, v___x_1286_);
lean_ctor_set_uint8(v___x_1287_, sizeof(void*)*9, v_resolves_1264_);
return l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg(v_sandbox_1268_, v_envBin_1269_, v_projectDir_1270_, v___x_1287_, v___f_1279_);
}
v___jp_1290_:
{
if (v_resolves_1264_ == 0)
{
v___y_1281_ = v___y_1291_;
v___y_1282_ = v___y_1295_;
v___y_1283_ = v___y_1292_;
v___y_1284_ = v___y_1294_;
v___y_1285_ = v_forbidden_1277_;
goto v___jp_1280_;
}
else
{
lean_object* v___x_1296_; 
lean_dec_ref(v_forbidden_1277_);
v___x_1296_ = lean_mk_empty_array_with_capacity(v___y_1293_);
v___y_1281_ = v___y_1291_;
v___y_1282_ = v___y_1295_;
v___y_1283_ = v___y_1292_;
v___y_1284_ = v___y_1294_;
v___y_1285_ = v___x_1296_;
goto v___jp_1280_;
}
}
v___jp_1297_:
{
lean_object* v___x_1302_; 
v___x_1302_ = lean_mk_empty_array_with_capacity(v___y_1301_);
v___y_1291_ = v___y_1298_;
v___y_1292_ = v___y_1299_;
v___y_1293_ = v___y_1301_;
v___y_1294_ = v___y_1300_;
v___y_1295_ = v___x_1302_;
goto v___jp_1290_;
}
v___jp_1305_:
{
lean_object* v___x_1312_; 
v___x_1312_ = l_Array_append___redArg(v___y_1306_, v___y_1311_);
lean_dec_ref(v___y_1311_);
if (v_writesProject_1265_ == 0)
{
lean_dec_ref(v_gitDir_1304_);
v___y_1298_ = v___y_1307_;
v___y_1299_ = v___x_1312_;
v___y_1300_ = v___y_1309_;
v___y_1301_ = v___y_1310_;
goto v___jp_1297_;
}
else
{
if (v___y_1308_ == 0)
{
lean_dec_ref(v_gitDir_1304_);
v___y_1298_ = v___y_1307_;
v___y_1299_ = v___x_1312_;
v___y_1300_ = v___y_1309_;
v___y_1301_ = v___y_1310_;
goto v___jp_1297_;
}
else
{
lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; 
v___x_1313_ = lean_unsigned_to_nat(1u);
v___x_1314_ = lean_mk_empty_array_with_capacity(v___x_1313_);
v___x_1315_ = lean_array_push(v___x_1314_, v_gitDir_1304_);
v___y_1291_ = v___y_1307_;
v___y_1292_ = v___x_1312_;
v___y_1293_ = v___y_1310_;
v___y_1294_ = v___y_1309_;
v___y_1295_ = v___x_1315_;
goto v___jp_1290_;
}
}
}
v___jp_1316_:
{
lean_object* v___x_1324_; 
v___x_1324_ = l_Array_append___redArg(v___y_1317_, v___y_1323_);
lean_dec_ref(v___y_1323_);
if (v_resolves_1264_ == 0)
{
lean_object* v___x_1325_; 
lean_dec_ref(v___y_1319_);
lean_dec_ref(v_manifest_1271_);
v___x_1325_ = lean_mk_empty_array_with_capacity(v___y_1321_);
v___y_1306_ = v___x_1324_;
v___y_1307_ = v___y_1318_;
v___y_1308_ = v___y_1320_;
v___y_1309_ = v___y_1322_;
v___y_1310_ = v___y_1321_;
v___y_1311_ = v___x_1325_;
goto v___jp_1305_;
}
else
{
lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1326_ = lean_unsigned_to_nat(1u);
v___x_1327_ = lean_mk_empty_array_with_capacity(v___x_1326_);
v___x_1328_ = lean_array_push(v___x_1327_, v_manifest_1271_);
v___x_1329_ = l_Array_append___redArg(v___x_1328_, v___y_1319_);
lean_dec_ref(v___y_1319_);
v___y_1306_ = v___x_1324_;
v___y_1307_ = v___y_1318_;
v___y_1308_ = v___y_1320_;
v___y_1309_ = v___y_1322_;
v___y_1310_ = v___y_1321_;
v___y_1311_ = v___x_1329_;
goto v___jp_1305_;
}
}
v___jp_1330_:
{
if (!lean_is_scalar(v_cache_x3f_1276_))
{
lean_object* v_val_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v_val_1338_ = lean_ctor_get(v_cache_x3f_1276_, 0);
lean_inc(v_val_1338_);
lean_dec_ref_known(v_cache_x3f_1276_, 1);
v___x_1339_ = lean_unsigned_to_nat(1u);
v___x_1340_ = lean_mk_empty_array_with_capacity(v___x_1339_);
v___x_1341_ = lean_array_push(v___x_1340_, v_val_1338_);
v___y_1317_ = v___y_1336_;
v___y_1318_ = v___y_1331_;
v___y_1319_ = v___y_1332_;
v___y_1320_ = v___y_1333_;
v___y_1321_ = v___y_1335_;
v___y_1322_ = v___y_1334_;
v___y_1323_ = v___x_1341_;
goto v___jp_1316_;
}
else
{
lean_object* v___x_1337_; 
v___x_1337_ = lean_mk_empty_array_with_capacity(v___y_1335_);
v___y_1317_ = v___y_1336_;
v___y_1318_ = v___y_1331_;
v___y_1319_ = v___y_1332_;
v___y_1320_ = v___y_1333_;
v___y_1321_ = v___y_1335_;
v___y_1322_ = v___y_1334_;
v___y_1323_ = v___x_1337_;
goto v___jp_1316_;
}
}
v___jp_1343_:
{
uint8_t v___x_1345_; lean_object* v_lakeEnv_1346_; lean_object* v_lake_1347_; lean_object* v_lake_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
v___x_1345_ = l_System_FilePath_pathExists(v_gitDir_1304_);
v_lakeEnv_1346_ = lean_ctor_get(v_req_1262_, 4);
lean_inc_ref(v_lakeEnv_1346_);
lean_dec_ref(v_req_1262_);
v_lake_1347_ = lean_ctor_get(v_lakeEnv_1346_, 0);
lean_inc_ref(v_lake_1347_);
lean_dec_ref(v_lakeEnv_1346_);
v_lake_1348_ = lean_ctor_get(v_lake_1347_, 5);
lean_inc_ref(v_lake_1348_);
lean_dec_ref(v_lake_1347_);
v___x_1349_ = lean_unsigned_to_nat(0u);
v___x_1350_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__1));
if (v_writesProject_1265_ == 0)
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; 
v___x_1351_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__0));
lean_inc_ref(v_projectDir_1270_);
v___x_1352_ = l_Lake_joinRelative(v_projectDir_1270_, v___x_1351_);
v___x_1353_ = lean_unsigned_to_nat(1u);
v___x_1354_ = lean_mk_empty_array_with_capacity(v___x_1353_);
v___x_1355_ = lean_array_push(v___x_1354_, v___x_1352_);
v___y_1331_ = v___x_1350_;
v___y_1332_ = v___y_1344_;
v___y_1333_ = v___x_1345_;
v___y_1334_ = v_lake_1348_;
v___y_1335_ = v___x_1349_;
v___y_1336_ = v___x_1355_;
goto v___jp_1330_;
}
else
{
lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; 
v___x_1356_ = lean_unsigned_to_nat(1u);
v___x_1357_ = lean_mk_empty_array_with_capacity(v___x_1356_);
lean_inc_ref(v_projectDir_1270_);
v___x_1358_ = lean_array_push(v___x_1357_, v_projectDir_1270_);
v___y_1331_ = v___x_1350_;
v___y_1332_ = v___y_1344_;
v___y_1333_ = v___x_1345_;
v___y_1334_ = v_lake_1348_;
v___y_1335_ = v___x_1349_;
v___y_1336_ = v___x_1358_;
goto v___jp_1330_;
}
}
v___jp_1359_:
{
lean_object* v___x_1360_; 
v___x_1360_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__1));
v___y_1344_ = v___x_1360_;
goto v___jp_1343_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___boxed(lean_object* v_s_1364_, lean_object* v_req_1365_, lean_object* v_args_1366_, lean_object* v_resolves_1367_, lean_object* v_writesProject_1368_, lean_object* v_stdout_1369_, lean_object* v_a_1370_){
_start:
{
uint8_t v_resolves_boxed_1371_; uint8_t v_writesProject_boxed_1372_; uint8_t v_stdout_boxed_1373_; lean_object* v_res_1374_; 
v_resolves_boxed_1371_ = lean_unbox(v_resolves_1367_);
v_writesProject_boxed_1372_ = lean_unbox(v_writesProject_1368_);
v_stdout_boxed_1373_ = lean_unbox(v_stdout_1369_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn(v_s_1364_, v_req_1365_, v_args_1366_, v_resolves_boxed_1371_, v_writesProject_boxed_1372_, v_stdout_boxed_1373_);
v_res_1374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1374_, 0, _res.v0);
}
return v_res_1374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0(lean_object* v_00_u03b1_1375_, lean_object* v_sandbox_1376_, lean_object* v_envBin_1377_, lean_object* v_projectDir_1378_, lean_object* v_spawnArgs_1379_, lean_object* v_k_1380_){
_start:
{
return l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg(v_sandbox_1376_, v_envBin_1377_, v_projectDir_1378_, v_spawnArgs_1379_, v_k_1380_);
}
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___boxed(lean_object* v_00_u03b1_1384_, lean_object* v_sandbox_1385_, lean_object* v_envBin_1386_, lean_object* v_projectDir_1387_, lean_object* v_spawnArgs_1388_, lean_object* v_k_1389_, lean_object* v___y_1390_){
_start:
{
lean_object* v_res_1391_; 
{
struct lean_results_1 _res = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0(v_00_u03b1_1384_, v_sandbox_1385_, v_envBin_1386_, v_projectDir_1387_, v_spawnArgs_1388_, v_k_1389_);
v_res_1391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1391_, 0, _res.v0);
}
return v_res_1391_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolving(lean_object* v_s_1392_, lean_object* v_req_1393_, lean_object* v_x_1394_){
_start:
{
lean_object* v_manifest_1396_; lean_object* v_toolchainFile_1397_; lean_object* v___x_1398_; lean_object* v___y_1399_; uint8_t v___y_1400_; 
v_manifest_1396_ = lean_ctor_get(v_s_1392_, 3);
lean_inc_ref(v_manifest_1396_);
v_toolchainFile_1397_ = lean_ctor_get(v_s_1392_, 4);
lean_inc_ref(v_toolchainFile_1397_);
lean_dec_ref(v_s_1392_);
v___x_1398_ = lean_alloc_closure((void*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___boxed), 4, 3);
lean_closure_set(v___x_1398_, 0, lean_box(0));
lean_closure_set(v___x_1398_, 1, v_manifest_1396_);
lean_closure_set(v___x_1398_, 2, v_x_1394_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain(v_req_1393_, v_toolchainFile_1397_, v___x_1398_);
v___y_1399_ = _res.v0;
v___y_1400_ = _res.v1;
}
lean_dec_ref(v_toolchainFile_1397_);
struct lean_results_1 _res = {v___y_1399_, v___y_1400_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolving___boxed(lean_object* v_s_1401_, lean_object* v_req_1402_, lean_object* v_x_1403_, lean_object* v_a_1404_){
_start:
{
lean_object* v_res_1405_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolving(v_s_1401_, v_req_1402_, v_x_1403_);
v_res_1405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1405_, 0, _res.v0);
}
return v_res_1405_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve(lean_object* v_s_1414_, lean_object* v_req_1415_){
_start:
{
lean_object* v_loadArgs_1417_; lean_object* v___x_1418_; lean_object* v_args_1419_; uint8_t v___x_1420_; uint8_t v___x_1421_; uint8_t v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; 
v_loadArgs_1417_ = lean_ctor_get(v_req_1415_, 1);
v___x_1418_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__2));
lean_inc_ref(v_loadArgs_1417_);
v_args_1419_ = l_Array_append___redArg(v_loadArgs_1417_, v___x_1418_);
v___x_1420_ = 1;
v___x_1421_ = 0;
v___x_1422_ = 2;
v___x_1423_ = lean_box(v___x_1420_);
v___x_1424_ = lean_box(v___x_1421_);
v___x_1425_ = lean_box(v___x_1422_);
lean_inc_ref(v_req_1415_);
lean_inc_ref(v_s_1414_);
v___x_1426_ = lean_alloc_closure((void*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___boxed), 7, 6);
lean_closure_set(v___x_1426_, 0, v_s_1414_);
lean_closure_set(v___x_1426_, 1, v_req_1415_);
lean_closure_set(v___x_1426_, 2, v_args_1419_);
lean_closure_set(v___x_1426_, 3, v___x_1423_);
lean_closure_set(v___x_1426_, 4, v___x_1424_);
lean_closure_set(v___x_1426_, 5, v___x_1425_);
return l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolving(v_s_1414_, v_req_1415_, v___x_1426_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___boxed(lean_object* v_s_1429_, lean_object* v_req_1430_, lean_object* v_a_1431_){
_start:
{
lean_object* v_res_1432_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve(v_s_1429_, v_req_1430_);
v_res_1432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1432_, 0, _res.v0);
}
return v_res_1432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Sandbox_run(lean_object* v_req_1433_){
_start:
{
lean_object* v___y_1435_; uint8_t v___y_1436_; 
lean_inc_ref(v_req_1433_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest(v_req_1433_);
v___y_1435_ = _res.v0;
v___y_1436_ = _res.v1;
}
if (v___y_1436_ == 0)
{
lean_object* v_policy_1437_; uint8_t v_resolves_1438_; 
v_policy_1437_ = lean_ctor_get(v_req_1433_, 5);
v_resolves_1438_ = lean_ctor_get_uint8(v_policy_1437_, 0);
if (v_resolves_1438_ == 0)
{
lean_object* v_args_1439_; uint8_t v_writesProject_1440_; uint8_t v_toleratesUnresolved_1441_; lean_object* v___y_1442_; uint8_t v___y_1443_; 
v_args_1439_ = lean_ctor_get(v_req_1433_, 0);
lean_inc_ref(v_args_1439_);
v_writesProject_1440_ = lean_ctor_get_uint8(v_policy_1437_, 1);
v_toleratesUnresolved_1441_ = lean_ctor_get_uint8(v_policy_1437_, 2);
lean_inc_ref(v_req_1433_);
lean_inc(v___y_1435_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve(v___y_1435_, v_req_1433_);
v___y_1442_ = _res.v0;
v___y_1443_ = _res.v1;
}
if (v___y_1443_ == 0)
{
uint8_t v___y_1445_; uint32_t v___x_1449_; uint32_t v___x_1450_; uint8_t v___x_1451_; 
v___x_1449_ = 0;
v___x_1450_ = lean_unbox_uint32(v___y_1442_);
v___x_1451_ = lean_uint32_dec_eq(v___x_1450_, v___x_1449_);
if (v___x_1451_ == 0)
{
if (v_toleratesUnresolved_1441_ == 0)
{
lean_dec_ref(v_args_1439_);
lean_dec(v___y_1435_);
lean_dec_ref(v_req_1433_);
struct lean_results_1 _res = {v___y_1442_, v___y_1443_};
return _res;
}
else
{
lean_dec(v___y_1442_);
v___y_1445_ = v_resolves_1438_;
goto v___jp_1444_;
}
}
else
{
lean_dec(v___y_1442_);
v___y_1445_ = v_resolves_1438_;
goto v___jp_1444_;
}
v___jp_1444_:
{
uint8_t v___x_1446_; 
v___x_1446_ = 1;
return l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn(v___y_1435_, v_req_1433_, v_args_1439_, v___y_1445_, v_writesProject_1440_, v___x_1446_);
}
}
else
{
lean_dec_ref(v_args_1439_);
lean_dec(v___y_1435_);
lean_dec_ref(v_req_1433_);
struct lean_results_1 _res = {v___y_1442_, v___y_1443_};
return _res;
}
}
else
{
lean_object* v_args_1452_; uint8_t v_writesProject_1453_; uint8_t v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; 
v_args_1452_ = lean_ctor_get(v_req_1433_, 0);
v_writesProject_1453_ = lean_ctor_get_uint8(v_policy_1437_, 1);
v___x_1454_ = 1;
v___x_1455_ = lean_box(v_resolves_1438_);
v___x_1456_ = lean_box(v_writesProject_1453_);
v___x_1457_ = lean_box(v___x_1454_);
lean_inc_ref(v_args_1452_);
lean_inc_ref(v_req_1433_);
lean_inc(v___y_1435_);
v___x_1458_ = lean_alloc_closure((void*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___boxed), 7, 6);
lean_closure_set(v___x_1458_, 0, v___y_1435_);
lean_closure_set(v___x_1458_, 1, v_req_1433_);
lean_closure_set(v___x_1458_, 2, v_args_1452_);
lean_closure_set(v___x_1458_, 3, v___x_1455_);
lean_closure_set(v___x_1458_, 4, v___x_1456_);
lean_closure_set(v___x_1458_, 5, v___x_1457_);
return l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolving(v___y_1435_, v_req_1433_, v___x_1458_);
}
}
else
{
uint8_t v_tag_1461_; 
lean_dec_ref(v_req_1433_);
v_tag_1461_ = 1;
struct lean_results_1 _res = {v___y_1435_, v_tag_1461_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Sandbox_run___boxed(lean_object* v_req_1462_, lean_object* v_a_1463_){
_start:
{
lean_object* v_res_1464_; 
{
struct lean_results_1 _res = l_Lake_Sandbox_run(v_req_1462_);
v_res_1464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1464_, 0, _res.v0);
}
return v_res_1464_;
}
}
lean_object* runtime_initialize_Lake_CLI_Check(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Env(uint8_t builtin);
lean_object* runtime_initialize_Lake_Load_Resolve(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
lean_object* runtime_initialize_Init_System_Platform(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_CLI_Sandbox(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_CLI_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Env(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Resolve(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_CLI_Sandbox(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_CLI_Check(uint8_t builtin);
lean_object* initialize_Lake_Config_Env(uint8_t builtin);
lean_object* initialize_Lake_Load_Resolve(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* initialize_Init_System_IO(uint8_t builtin);
lean_object* initialize_Init_System_Platform(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_CLI_Sandbox(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_CLI_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Env(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Load_Resolve(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_CLI_Sandbox(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_CLI_Sandbox(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_CLI_Sandbox(builtin);
}
#ifdef __cplusplus
}
#endif
