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
lean_object* l_IO_FS_readFile(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_io_remove_file(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l___private_Lake_CLI_Check_0__Lake_Check_sandboxEnv(lean_object*);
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
lean_object* lean_io_process_child_wait(lean_object*, lean_object*);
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
lean_object* l_IO_FS_createDirAll(lean_object*);
lean_object* l_Lake_Check_whichExe(lean_object*);
extern uint8_t l_System_Platform_isOSX;
lean_object* l_IO_Process_output(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
extern uint8_t l_System_Platform_isLinux;
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_io_current_dir();
lean_object* l_Lake_Check_forbiddenPaths();
extern lean_object* l_Lake_toolchainFileName;
lean_object* l_IO_FS_writeFile(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_ToolchainVer_ofString(lean_object*);
extern uint32_t l_Lake_restartCode;
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* l_Lake_Env_noToolchainVars(lean_object*);
uint8_t l_Lake_ToolchainVer_blt(lean_object*, lean_object*);
lean_object* l___private_Lake_CLI_Check_0__Lake_Check_withSandboxInvocation_checkRoot();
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___closed__0;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv();
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___boxed(lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "-sandbox"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f___boxed(lean_object*, lean_object*);
static const lean_closure_object l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1___closed__0 = (const lean_object*)&l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "\nUse `--inadvisably-no-sandbox` or set `"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "=1` to run without the sandbox."};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__1 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox();
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ".lake"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__0_value;
static const lean_array_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__1 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "="};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__2_value)}};
static const lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1___closed__0 = (const lean_object*)&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1(size_t, size_t, lean_object*);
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
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = ".git"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolving(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolving___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "--log-level=error"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__0 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "resolve-deps"};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__1 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__1_value;
static const lean_array_object l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__0_value),((lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__1_value)}};
static const lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__2 = (const lean_object*)&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Sandbox_run(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Sandbox_run___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0_spec__0(lean_object* v_as_196_, size_t v_i_197_, size_t v_stop_198_, lean_object* v_b_199_){
_start:
{
lean_object* v_a_202_; uint8_t v___x_206_; 
v___x_206_ = lean_usize_dec_eq(v_i_197_, v_stop_198_);
if (v___x_206_ == 0)
{
lean_object* v___x_207_; lean_object* v___x_208_; 
v___x_207_ = lean_array_uget_borrowed(v_as_196_, v_i_197_);
v___x_208_ = lean_io_getenv(v___x_207_);
if (lean_obj_tag(v___x_208_) == 0)
{
v_a_202_ = v_b_199_;
goto v___jp_201_;
}
else
{
lean_object* v_val_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v_val_209_ = lean_ctor_get(v___x_208_, 0);
lean_inc(v_val_209_);
lean_dec_ref_known(v___x_208_, 1);
lean_inc(v___x_207_);
v___x_210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_210_, 0, v___x_207_);
lean_ctor_set(v___x_210_, 1, v_val_209_);
v___x_211_ = lean_array_push(v_b_199_, v___x_210_);
v_a_202_ = v___x_211_;
goto v___jp_201_;
}
}
else
{
lean_object* v___x_212_; 
v___x_212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_212_, 0, v_b_199_);
return v___x_212_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0_spec__0___boxed(lean_object* v_as_213_, lean_object* v_i_214_, lean_object* v_stop_215_, lean_object* v_b_216_, lean_object* v___y_217_){
_start:
{
size_t v_i_boxed_218_; size_t v_stop_boxed_219_; lean_object* v_res_220_; 
v_i_boxed_218_ = lean_unbox_usize(v_i_214_);
lean_dec(v_i_214_);
v_stop_boxed_219_ = lean_unbox_usize(v_stop_215_);
lean_dec(v_stop_215_);
v_res_220_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0_spec__0(v_as_213_, v_i_boxed_218_, v_stop_boxed_219_, v_b_216_);
lean_dec_ref(v_as_213_);
return v_res_220_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0(lean_object* v_as_223_, lean_object* v_start_224_, lean_object* v_stop_225_){
_start:
{
lean_object* v___x_227_; uint8_t v___x_228_; 
v___x_227_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0___closed__0));
v___x_228_ = lean_nat_dec_lt(v_start_224_, v_stop_225_);
if (v___x_228_ == 0)
{
lean_object* v___x_229_; 
v___x_229_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_229_, 0, v___x_227_);
return v___x_229_;
}
else
{
lean_object* v___x_230_; uint8_t v___x_231_; 
v___x_230_ = lean_array_get_size(v_as_223_);
v___x_231_ = lean_nat_dec_le(v_stop_225_, v___x_230_);
if (v___x_231_ == 0)
{
uint8_t v___x_232_; 
v___x_232_ = lean_nat_dec_lt(v_start_224_, v___x_230_);
if (v___x_232_ == 0)
{
lean_object* v___x_233_; 
v___x_233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_233_, 0, v___x_227_);
return v___x_233_;
}
else
{
size_t v___x_234_; size_t v___x_235_; lean_object* v___x_236_; 
v___x_234_ = lean_usize_of_nat(v_start_224_);
v___x_235_ = lean_usize_of_nat(v___x_230_);
v___x_236_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0_spec__0(v_as_223_, v___x_234_, v___x_235_, v___x_227_);
return v___x_236_;
}
}
else
{
size_t v___x_237_; size_t v___x_238_; lean_object* v___x_239_; 
v___x_237_ = lean_usize_of_nat(v_start_224_);
v___x_238_ = lean_usize_of_nat(v_stop_225_);
v___x_239_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0_spec__0(v_as_223_, v___x_237_, v___x_238_, v___x_227_);
return v___x_239_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0___boxed(lean_object* v_as_240_, lean_object* v_start_241_, lean_object* v_stop_242_, lean_object* v___y_243_){
_start:
{
lean_object* v_res_244_; 
v_res_244_ = l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0(v_as_240_, v_start_241_, v_stop_242_);
lean_dec(v_stop_242_);
lean_dec(v_start_241_);
lean_dec_ref(v_as_240_);
return v_res_244_;
}
}
static lean_object* _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___closed__0(void){
_start:
{
lean_object* v___x_245_; lean_object* v___x_246_; 
v___x_245_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars));
v___x_246_ = lean_array_get_size(v___x_245_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv(){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; 
v___x_248_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars));
v___x_249_ = lean_unsigned_to_nat(0u);
v___x_250_ = lean_obj_once(&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___closed__0, &l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___closed__0_once, _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___closed__0);
v___x_251_ = l_Array_filterMapM___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv_spec__0(v___x_248_, v___x_249_, v___x_250_);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv___boxed(lean_object* v_a_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv();
return v_res_253_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder(lean_object* v_root_255_, lean_object* v_path_256_){
_start:
{
uint8_t v___x_257_; 
v___x_257_ = lean_string_dec_eq(v_path_256_, v_root_255_);
if (v___x_257_ == 0)
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; uint8_t v___x_262_; 
v___x_258_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder___closed__0));
v___x_259_ = lean_string_append(v_root_255_, v___x_258_);
v___x_260_ = lean_string_utf8_byte_size(v_path_256_);
v___x_261_ = lean_string_utf8_byte_size(v___x_259_);
v___x_262_ = lean_nat_dec_le(v___x_261_, v___x_260_);
if (v___x_262_ == 0)
{
lean_dec_ref(v___x_259_);
return v___x_262_;
}
else
{
lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_263_ = lean_unsigned_to_nat(0u);
v___x_264_ = lean_string_memcmp(v_path_256_, v___x_259_, v___x_263_, v___x_263_, v___x_261_);
lean_dec_ref(v___x_259_);
return v___x_264_;
}
}
else
{
lean_dec_ref(v_root_255_);
return v___x_257_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder___boxed(lean_object* v_root_265_, lean_object* v_path_266_){
_start:
{
uint8_t v_res_267_; lean_object* v_r_268_; 
v_res_267_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder(v_root_265_, v_path_266_);
lean_dec_ref(v_path_266_);
v_r_268_ = lean_box(v_res_267_);
return v_r_268_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden_spec__0(lean_object* v_path_269_, lean_object* v_as_270_, size_t v_i_271_, size_t v_stop_272_){
_start:
{
uint8_t v___x_273_; 
v___x_273_ = lean_usize_dec_eq(v_i_271_, v_stop_272_);
if (v___x_273_ == 0)
{
lean_object* v___x_274_; uint8_t v___x_275_; 
v___x_274_ = lean_array_uget_borrowed(v_as_270_, v_i_271_);
lean_inc(v___x_274_);
v___x_275_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder(v___x_274_, v_path_269_);
if (v___x_275_ == 0)
{
size_t v___x_276_; size_t v___x_277_; 
v___x_276_ = ((size_t)1ULL);
v___x_277_ = lean_usize_add(v_i_271_, v___x_276_);
v_i_271_ = v___x_277_;
goto _start;
}
else
{
return v___x_275_;
}
}
else
{
uint8_t v___x_279_; 
v___x_279_ = 0;
return v___x_279_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden_spec__0___boxed(lean_object* v_path_280_, lean_object* v_as_281_, lean_object* v_i_282_, lean_object* v_stop_283_){
_start:
{
size_t v_i_boxed_284_; size_t v_stop_boxed_285_; uint8_t v_res_286_; lean_object* v_r_287_; 
v_i_boxed_284_ = lean_unbox_usize(v_i_282_);
lean_dec(v_i_282_);
v_stop_boxed_285_ = lean_unbox_usize(v_stop_283_);
lean_dec(v_stop_283_);
v_res_286_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden_spec__0(v_path_280_, v_as_281_, v_i_boxed_284_, v_stop_boxed_285_);
lean_dec_ref(v_as_281_);
lean_dec_ref(v_path_280_);
v_r_287_ = lean_box(v_res_286_);
return v_r_287_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden(lean_object* v_forbidden_288_, lean_object* v_path_289_){
_start:
{
lean_object* v___x_291_; lean_object* v___x_292_; uint8_t v___x_293_; 
v___x_291_ = lean_unsigned_to_nat(0u);
v___x_292_ = lean_array_get_size(v_forbidden_288_);
v___x_293_ = lean_nat_dec_lt(v___x_291_, v___x_292_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; 
v___x_294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_294_, 0, v_path_289_);
return v___x_294_;
}
else
{
if (v___x_293_ == 0)
{
lean_object* v___x_295_; 
v___x_295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_295_, 0, v_path_289_);
return v___x_295_;
}
else
{
size_t v___x_296_; size_t v___x_297_; uint8_t v___x_298_; 
v___x_296_ = ((size_t)0ULL);
v___x_297_ = lean_usize_of_nat(v___x_292_);
v___x_298_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden_spec__0(v_path_289_, v_forbidden_288_, v___x_296_, v___x_297_);
if (v___x_298_ == 0)
{
lean_object* v___x_299_; 
v___x_299_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_299_, 0, v_path_289_);
return v___x_299_;
}
else
{
lean_object* v___x_300_; 
lean_inc_ref(v_path_289_);
v___x_300_ = lean_io_realpath(v_path_289_);
if (lean_obj_tag(v___x_300_) == 0)
{
lean_dec_ref(v_path_289_);
return v___x_300_;
}
else
{
lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_307_; 
v_isSharedCheck_307_ = !lean_is_exclusive(v___x_300_);
if (v_isSharedCheck_307_ == 0)
{
lean_object* v_unused_308_; 
v_unused_308_ = lean_ctor_get(v___x_300_, 0);
lean_dec(v_unused_308_);
v___x_302_ = v___x_300_;
v_isShared_303_ = v_isSharedCheck_307_;
goto v_resetjp_301_;
}
else
{
lean_dec(v___x_300_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_307_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
lean_object* v___x_305_; 
if (v_isShared_303_ == 0)
{
lean_ctor_set_tag(v___x_302_, 0);
lean_ctor_set(v___x_302_, 0, v_path_289_);
v___x_305_ = v___x_302_;
goto v_reusejp_304_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v_path_289_);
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
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden___boxed(lean_object* v_forbidden_309_, lean_object* v_path_310_, lean_object* v_a_311_){
_start:
{
lean_object* v_res_312_; 
v_res_312_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden(v_forbidden_309_, v_path_310_);
lean_dec_ref(v_forbidden_309_);
return v_res_312_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f(lean_object* v_lakeEnv_314_){
_start:
{
lean_object* v_lakeCache_x3f_319_; 
v_lakeCache_x3f_319_ = lean_ctor_get(v_lakeEnv_314_, 8);
lean_inc(v_lakeCache_x3f_319_);
lean_dec_ref(v_lakeEnv_314_);
if (lean_obj_tag(v_lakeCache_x3f_319_) == 1)
{
lean_object* v_val_320_; lean_object* v___x_322_; uint8_t v_isShared_323_; uint8_t v_isSharedCheck_350_; 
v_val_320_ = lean_ctor_get(v_lakeCache_x3f_319_, 0);
v_isSharedCheck_350_ = !lean_is_exclusive(v_lakeCache_x3f_319_);
if (v_isSharedCheck_350_ == 0)
{
v___x_322_ = v_lakeCache_x3f_319_;
v_isShared_323_ = v_isSharedCheck_350_;
goto v_resetjp_321_;
}
else
{
lean_inc(v_val_320_);
lean_dec(v_lakeCache_x3f_319_);
v___x_322_ = lean_box(0);
v_isShared_323_ = v_isSharedCheck_350_;
goto v_resetjp_321_;
}
v_resetjp_321_:
{
lean_object* v___x_324_; 
lean_inc(v_val_320_);
v___x_324_ = l_System_FilePath_fileName(v_val_320_);
if (lean_obj_tag(v___x_324_) == 1)
{
lean_object* v_val_325_; lean_object* v___x_327_; uint8_t v_isShared_328_; uint8_t v_isSharedCheck_345_; 
lean_del_object(v___x_322_);
v_val_325_ = lean_ctor_get(v___x_324_, 0);
v_isSharedCheck_345_ = !lean_is_exclusive(v___x_324_);
if (v_isSharedCheck_345_ == 0)
{
v___x_327_ = v___x_324_;
v_isShared_328_ = v_isSharedCheck_345_;
goto v_resetjp_326_;
}
else
{
lean_inc(v_val_325_);
lean_dec(v___x_324_);
v___x_327_ = lean_box(0);
v_isShared_328_ = v_isSharedCheck_345_;
goto v_resetjp_326_;
}
v_resetjp_326_:
{
lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v_dir_331_; lean_object* v___x_332_; 
v___x_329_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f___closed__0));
v___x_330_ = lean_string_append(v_val_325_, v___x_329_);
v_dir_331_ = l_System_FilePath_withFileName(v_val_320_, v___x_330_);
lean_inc_ref(v_dir_331_);
v___x_332_ = l_IO_FS_createDirAll(v_dir_331_);
if (lean_obj_tag(v___x_332_) == 0)
{
lean_object* v___x_333_; 
lean_dec_ref_known(v___x_332_, 1);
v___x_333_ = lean_io_realpath(v_dir_331_);
if (lean_obj_tag(v___x_333_) == 0)
{
lean_object* v_a_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_344_; 
v_a_334_ = lean_ctor_get(v___x_333_, 0);
v_isSharedCheck_344_ = !lean_is_exclusive(v___x_333_);
if (v_isSharedCheck_344_ == 0)
{
v___x_336_ = v___x_333_;
v_isShared_337_ = v_isSharedCheck_344_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_a_334_);
lean_dec(v___x_333_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_344_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v___x_339_; 
if (v_isShared_328_ == 0)
{
lean_ctor_set(v___x_327_, 0, v_a_334_);
v___x_339_ = v___x_327_;
goto v_reusejp_338_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v_a_334_);
v___x_339_ = v_reuseFailAlloc_343_;
goto v_reusejp_338_;
}
v_reusejp_338_:
{
lean_object* v___x_341_; 
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 0, v___x_339_);
v___x_341_ = v___x_336_;
goto v_reusejp_340_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v___x_339_);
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
lean_dec_ref_known(v___x_333_, 1);
lean_del_object(v___x_327_);
goto v___jp_316_;
}
}
else
{
lean_dec_ref_known(v___x_332_, 1);
lean_dec_ref(v_dir_331_);
lean_del_object(v___x_327_);
goto v___jp_316_;
}
}
}
else
{
lean_object* v___x_346_; lean_object* v___x_348_; 
lean_dec(v___x_324_);
lean_dec(v_val_320_);
v___x_346_ = lean_box(0);
if (v_isShared_323_ == 0)
{
lean_ctor_set_tag(v___x_322_, 0);
lean_ctor_set(v___x_322_, 0, v___x_346_);
v___x_348_ = v___x_322_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v___x_346_);
v___x_348_ = v_reuseFailAlloc_349_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
return v___x_348_;
}
}
}
}
else
{
lean_object* v___x_351_; lean_object* v___x_352_; 
lean_dec(v_lakeCache_x3f_319_);
v___x_351_ = lean_box(0);
v___x_352_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_352_, 0, v___x_351_);
return v___x_352_;
}
v___jp_316_:
{
lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_317_ = lean_box(0);
v___x_318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
return v___x_318_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f___boxed(lean_object* v_lakeEnv_353_, lean_object* v_a_354_){
_start:
{
lean_object* v_res_355_; 
v_res_355_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f(v_lakeEnv_353_);
return v_res_355_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1(lean_object* v_as_357_){
_start:
{
lean_object* v___f_358_; lean_object* v___x_359_; 
v___f_358_ = ((lean_object*)(l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1___closed__0));
v___x_359_ = l_List_eraseDupsBy___redArg(v___f_358_, v_as_357_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__0(lean_object* v_a_360_, lean_object* v_x_361_, lean_object* v_x_362_){
_start:
{
if (lean_obj_tag(v_x_361_) == 0)
{
lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_364_ = l_List_reverse___redArg(v_x_362_);
v___x_365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_365_, 0, v___x_364_);
return v___x_365_;
}
else
{
lean_object* v_head_366_; lean_object* v_tail_367_; lean_object* v___x_369_; uint8_t v_isShared_370_; uint8_t v_isSharedCheck_385_; 
v_head_366_ = lean_ctor_get(v_x_361_, 0);
v_tail_367_ = lean_ctor_get(v_x_361_, 1);
v_isSharedCheck_385_ = !lean_is_exclusive(v_x_361_);
if (v_isSharedCheck_385_ == 0)
{
v___x_369_ = v_x_361_;
v_isShared_370_ = v_isSharedCheck_385_;
goto v_resetjp_368_;
}
else
{
lean_inc(v_tail_367_);
lean_inc(v_head_366_);
lean_dec(v_x_361_);
v___x_369_ = lean_box(0);
v_isShared_370_ = v_isSharedCheck_385_;
goto v_resetjp_368_;
}
v_resetjp_368_:
{
lean_object* v___x_371_; 
v___x_371_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden(v_a_360_, v_head_366_);
if (lean_obj_tag(v___x_371_) == 0)
{
lean_object* v_a_372_; lean_object* v___x_374_; 
v_a_372_ = lean_ctor_get(v___x_371_, 0);
lean_inc(v_a_372_);
lean_dec_ref_known(v___x_371_, 1);
if (v_isShared_370_ == 0)
{
lean_ctor_set(v___x_369_, 1, v_x_362_);
lean_ctor_set(v___x_369_, 0, v_a_372_);
v___x_374_ = v___x_369_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_376_; 
v_reuseFailAlloc_376_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_376_, 0, v_a_372_);
lean_ctor_set(v_reuseFailAlloc_376_, 1, v_x_362_);
v___x_374_ = v_reuseFailAlloc_376_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
v_x_361_ = v_tail_367_;
v_x_362_ = v___x_374_;
goto _start;
}
}
else
{
lean_object* v_a_377_; lean_object* v___x_379_; uint8_t v_isShared_380_; uint8_t v_isSharedCheck_384_; 
lean_del_object(v___x_369_);
lean_dec(v_tail_367_);
lean_dec(v_x_362_);
v_a_377_ = lean_ctor_get(v___x_371_, 0);
v_isSharedCheck_384_ = !lean_is_exclusive(v___x_371_);
if (v_isSharedCheck_384_ == 0)
{
v___x_379_ = v___x_371_;
v_isShared_380_ = v_isSharedCheck_384_;
goto v_resetjp_378_;
}
else
{
lean_inc(v_a_377_);
lean_dec(v___x_371_);
v___x_379_ = lean_box(0);
v_isShared_380_ = v_isSharedCheck_384_;
goto v_resetjp_378_;
}
v_resetjp_378_:
{
lean_object* v___x_382_; 
if (v_isShared_380_ == 0)
{
v___x_382_ = v___x_379_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v_a_377_);
v___x_382_ = v_reuseFailAlloc_383_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
return v___x_382_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__0___boxed(lean_object* v_a_386_, lean_object* v_x_387_, lean_object* v_x_388_, lean_object* v___y_389_){
_start:
{
lean_object* v_res_390_; 
v_res_390_ = l_List_mapM_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__0(v_a_386_, v_x_387_, v_x_388_);
lean_dec_ref(v_a_386_);
return v_res_390_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__2(lean_object* v_a_391_, lean_object* v_req_392_, lean_object* v_as_393_, size_t v_sz_394_, size_t v_i_395_, lean_object* v_b_396_){
_start:
{
lean_object* v_a_399_; uint8_t v___x_403_; 
v___x_403_ = lean_usize_dec_lt(v_i_395_, v_sz_394_);
if (v___x_403_ == 0)
{
lean_object* v___x_404_; 
v___x_404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_404_, 0, v_b_396_);
return v___x_404_;
}
else
{
lean_object* v_a_405_; lean_object* v_fst_406_; lean_object* v_snd_407_; lean_object* v___x_409_; uint8_t v_isShared_410_; uint8_t v_isSharedCheck_462_; 
v_a_405_ = lean_array_uget(v_as_393_, v_i_395_);
v_fst_406_ = lean_ctor_get(v_a_405_, 0);
v_snd_407_ = lean_ctor_get(v_a_405_, 1);
v_isSharedCheck_462_ = !lean_is_exclusive(v_a_405_);
if (v_isSharedCheck_462_ == 0)
{
v___x_409_ = v_a_405_;
v_isShared_410_ = v_isSharedCheck_462_;
goto v_resetjp_408_;
}
else
{
lean_inc(v_snd_407_);
lean_inc(v_fst_406_);
lean_dec(v_a_405_);
v___x_409_ = lean_box(0);
v_isShared_410_ = v_isSharedCheck_462_;
goto v_resetjp_408_;
}
v_resetjp_408_:
{
lean_object* v___x_411_; uint8_t v___x_412_; 
v___x_411_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__60));
v___x_412_ = lean_string_dec_eq(v_fst_406_, v___x_411_);
if (v___x_412_ == 0)
{
lean_object* v___x_413_; uint8_t v___x_414_; 
v___x_413_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedVars___closed__17));
v___x_414_ = lean_string_dec_eq(v_fst_406_, v___x_413_);
if (v___x_414_ == 0)
{
lean_object* v___x_415_; lean_object* v___x_417_; 
v___x_415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_415_, 0, v_snd_407_);
if (v_isShared_410_ == 0)
{
lean_ctor_set(v___x_409_, 1, v___x_415_);
v___x_417_ = v___x_409_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v_fst_406_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v___x_415_);
v___x_417_ = v_reuseFailAlloc_419_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
lean_object* v___x_418_; 
v___x_418_ = lean_array_push(v_b_396_, v___x_417_);
v_a_399_ = v___x_418_;
goto v___jp_398_;
}
}
else
{
lean_object* v___x_420_; 
v___x_420_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_resolveForbidden(v_a_391_, v_snd_407_);
if (lean_obj_tag(v___x_420_) == 0)
{
lean_object* v_a_421_; lean_object* v___x_422_; lean_object* v___x_424_; 
v_a_421_ = lean_ctor_get(v___x_420_, 0);
lean_inc(v_a_421_);
lean_dec_ref_known(v___x_420_, 1);
v___x_422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_422_, 0, v_a_421_);
if (v_isShared_410_ == 0)
{
lean_ctor_set(v___x_409_, 1, v___x_422_);
v___x_424_ = v___x_409_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v_fst_406_);
lean_ctor_set(v_reuseFailAlloc_426_, 1, v___x_422_);
v___x_424_ = v_reuseFailAlloc_426_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
lean_object* v___x_425_; 
v___x_425_ = lean_array_push(v_b_396_, v___x_424_);
v_a_399_ = v___x_425_;
goto v___jp_398_;
}
}
else
{
lean_object* v_a_427_; lean_object* v___x_429_; uint8_t v_isShared_430_; uint8_t v_isSharedCheck_434_; 
lean_del_object(v___x_409_);
lean_dec(v_fst_406_);
lean_dec_ref(v_b_396_);
v_a_427_ = lean_ctor_get(v___x_420_, 0);
v_isSharedCheck_434_ = !lean_is_exclusive(v___x_420_);
if (v_isSharedCheck_434_ == 0)
{
v___x_429_ = v___x_420_;
v_isShared_430_ = v_isSharedCheck_434_;
goto v_resetjp_428_;
}
else
{
lean_inc(v_a_427_);
lean_dec(v___x_420_);
v___x_429_ = lean_box(0);
v_isShared_430_ = v_isSharedCheck_434_;
goto v_resetjp_428_;
}
v_resetjp_428_:
{
lean_object* v___x_432_; 
if (v_isShared_430_ == 0)
{
v___x_432_ = v___x_429_;
goto v_reusejp_431_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v_a_427_);
v___x_432_ = v_reuseFailAlloc_433_;
goto v_reusejp_431_;
}
v_reusejp_431_:
{
return v___x_432_;
}
}
}
}
}
else
{
lean_object* v_lakeEnv_435_; lean_object* v_lake_436_; lean_object* v_lean_437_; lean_object* v_binDir_438_; lean_object* v_binDir_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; 
v_lakeEnv_435_ = lean_ctor_get(v_req_392_, 4);
v_lake_436_ = lean_ctor_get(v_lakeEnv_435_, 0);
v_lean_437_ = lean_ctor_get(v_lakeEnv_435_, 1);
v_binDir_438_ = lean_ctor_get(v_lake_436_, 2);
v_binDir_439_ = lean_ctor_get(v_lean_437_, 6);
v___x_440_ = lean_box(0);
lean_inc_ref(v_binDir_439_);
v___x_441_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_441_, 0, v_binDir_439_);
lean_ctor_set(v___x_441_, 1, v___x_440_);
lean_inc_ref(v_binDir_438_);
v___x_442_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_442_, 0, v_binDir_438_);
lean_ctor_set(v___x_442_, 1, v___x_441_);
v___x_443_ = l_System_SearchPath_parse(v_snd_407_);
v___x_444_ = l_List_mapM_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__0(v_a_391_, v___x_443_, v___x_440_);
if (lean_obj_tag(v___x_444_) == 0)
{
lean_object* v_a_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_451_; 
v_a_445_ = lean_ctor_get(v___x_444_, 0);
lean_inc(v_a_445_);
lean_dec_ref_known(v___x_444_, 1);
v___x_446_ = l_List_appendTR___redArg(v___x_442_, v_a_445_);
v___x_447_ = l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1(v___x_446_);
v___x_448_ = l_System_SearchPath_toString(v___x_447_);
v___x_449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_449_, 0, v___x_448_);
if (v_isShared_410_ == 0)
{
lean_ctor_set(v___x_409_, 1, v___x_449_);
v___x_451_ = v___x_409_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v_fst_406_);
lean_ctor_set(v_reuseFailAlloc_453_, 1, v___x_449_);
v___x_451_ = v_reuseFailAlloc_453_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
lean_object* v___x_452_; 
v___x_452_ = lean_array_push(v_b_396_, v___x_451_);
v_a_399_ = v___x_452_;
goto v___jp_398_;
}
}
else
{
lean_object* v_a_454_; lean_object* v___x_456_; uint8_t v_isShared_457_; uint8_t v_isSharedCheck_461_; 
lean_dec_ref_known(v___x_442_, 2);
lean_del_object(v___x_409_);
lean_dec(v_fst_406_);
lean_dec_ref(v_b_396_);
v_a_454_ = lean_ctor_get(v___x_444_, 0);
v_isSharedCheck_461_ = !lean_is_exclusive(v___x_444_);
if (v_isSharedCheck_461_ == 0)
{
v___x_456_ = v___x_444_;
v_isShared_457_ = v_isSharedCheck_461_;
goto v_resetjp_455_;
}
else
{
lean_inc(v_a_454_);
lean_dec(v___x_444_);
v___x_456_ = lean_box(0);
v_isShared_457_ = v_isSharedCheck_461_;
goto v_resetjp_455_;
}
v_resetjp_455_:
{
lean_object* v___x_459_; 
if (v_isShared_457_ == 0)
{
v___x_459_ = v___x_456_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_460_; 
v_reuseFailAlloc_460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_460_, 0, v_a_454_);
v___x_459_ = v_reuseFailAlloc_460_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
return v___x_459_;
}
}
}
}
}
}
v___jp_398_:
{
size_t v___x_400_; size_t v___x_401_; 
v___x_400_ = ((size_t)1ULL);
v___x_401_ = lean_usize_add(v_i_395_, v___x_400_);
v_i_395_ = v___x_401_;
v_b_396_ = v_a_399_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__2___boxed(lean_object* v_a_463_, lean_object* v_req_464_, lean_object* v_as_465_, lean_object* v_sz_466_, lean_object* v_i_467_, lean_object* v_b_468_, lean_object* v___y_469_){
_start:
{
size_t v_sz_boxed_470_; size_t v_i_boxed_471_; lean_object* v_res_472_; 
v_sz_boxed_470_ = lean_unbox_usize(v_sz_466_);
lean_dec(v_sz_466_);
v_i_boxed_471_ = lean_unbox_usize(v_i_467_);
lean_dec(v_i_467_);
v_res_472_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__2(v_a_463_, v_req_464_, v_as_465_, v_sz_boxed_470_, v_i_boxed_471_, v_b_468_);
lean_dec_ref(v_as_465_);
lean_dec_ref(v_req_464_);
lean_dec_ref(v_a_463_);
return v_res_472_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv(lean_object* v_req_484_, lean_object* v_cache_x3f_485_, lean_object* v_config_x3f_486_){
_start:
{
lean_object* v___x_488_; 
v___x_488_ = l_Lake_Check_forbiddenPaths();
if (lean_obj_tag(v___x_488_) == 0)
{
lean_object* v_a_489_; lean_object* v___x_490_; lean_object* v___x_491_; 
v_a_489_ = lean_ctor_get(v___x_488_, 0);
lean_inc(v_a_489_);
lean_dec_ref_known(v___x_488_, 1);
v___x_490_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__0));
v___x_491_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_inheritedEnv();
if (lean_obj_tag(v___x_491_) == 0)
{
lean_object* v_a_492_; size_t v_sz_493_; size_t v___x_494_; lean_object* v___x_495_; 
v_a_492_ = lean_ctor_get(v___x_491_, 0);
lean_inc(v_a_492_);
lean_dec_ref_known(v___x_491_, 1);
v_sz_493_ = lean_array_size(v_a_492_);
v___x_494_ = ((size_t)0ULL);
v___x_495_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__2(v_a_489_, v_req_484_, v_a_492_, v_sz_493_, v___x_494_, v___x_490_);
lean_dec(v_a_492_);
lean_dec(v_a_489_);
if (lean_obj_tag(v___x_495_) == 0)
{
lean_object* v_a_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_525_; 
v_a_496_ = lean_ctor_get(v___x_495_, 0);
v_isSharedCheck_525_ = !lean_is_exclusive(v___x_495_);
if (v_isSharedCheck_525_ == 0)
{
v___x_498_ = v___x_495_;
v_isShared_499_ = v_isSharedCheck_525_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_a_496_);
lean_dec(v___x_495_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_525_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___y_503_; lean_object* v___y_504_; lean_object* v___y_505_; lean_object* v___y_519_; 
v___x_500_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__1));
v___x_501_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__2));
if (lean_obj_tag(v_cache_x3f_485_) == 0)
{
v___y_519_ = v___x_501_;
goto v___jp_518_;
}
else
{
lean_object* v_val_524_; 
v_val_524_ = lean_ctor_get(v_cache_x3f_485_, 0);
lean_inc(v_val_524_);
lean_dec_ref_known(v_cache_x3f_485_, 1);
v___y_519_ = v_val_524_;
goto v___jp_518_;
}
v___jp_502_:
{
lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_516_; 
v___x_506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_506_, 0, v___y_505_);
lean_inc_ref(v___y_504_);
v___x_507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_507_, 0, v___y_504_);
lean_ctor_set(v___x_507_, 1, v___x_506_);
v___x_508_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__5));
v___x_509_ = lean_unsigned_to_nat(3u);
v___x_510_ = lean_mk_empty_array_with_capacity(v___x_509_);
v___x_511_ = lean_array_push(v___x_510_, v___y_503_);
v___x_512_ = lean_array_push(v___x_511_, v___x_507_);
v___x_513_ = lean_array_push(v___x_512_, v___x_508_);
v___x_514_ = l_Array_append___redArg(v_a_496_, v___x_513_);
lean_dec_ref(v___x_513_);
if (v_isShared_499_ == 0)
{
lean_ctor_set(v___x_498_, 0, v___x_514_);
v___x_516_ = v___x_498_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_514_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
return v___x_516_;
}
}
v___jp_518_:
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; 
v___x_520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_520_, 0, v___y_519_);
v___x_521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_521_, 0, v___x_500_);
lean_ctor_set(v___x_521_, 1, v___x_520_);
v___x_522_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__6));
if (lean_obj_tag(v_config_x3f_486_) == 0)
{
v___y_503_ = v___x_521_;
v___y_504_ = v___x_522_;
v___y_505_ = v___x_501_;
goto v___jp_502_;
}
else
{
lean_object* v_val_523_; 
v_val_523_ = lean_ctor_get(v_config_x3f_486_, 0);
lean_inc(v_val_523_);
lean_dec_ref_known(v_config_x3f_486_, 1);
v___y_503_ = v___x_521_;
v___y_504_ = v___x_522_;
v___y_505_ = v_val_523_;
goto v___jp_502_;
}
}
}
}
else
{
lean_dec(v_config_x3f_486_);
lean_dec(v_cache_x3f_485_);
return v___x_495_;
}
}
else
{
lean_object* v_a_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_533_; 
lean_dec(v_a_489_);
lean_dec(v_config_x3f_486_);
lean_dec(v_cache_x3f_485_);
v_a_526_ = lean_ctor_get(v___x_491_, 0);
v_isSharedCheck_533_ = !lean_is_exclusive(v___x_491_);
if (v_isSharedCheck_533_ == 0)
{
v___x_528_ = v___x_491_;
v_isShared_529_ = v_isSharedCheck_533_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_a_526_);
lean_dec(v___x_491_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_533_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v___x_531_; 
if (v_isShared_529_ == 0)
{
v___x_531_ = v___x_528_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v_a_526_);
v___x_531_ = v_reuseFailAlloc_532_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
return v___x_531_;
}
}
}
}
else
{
lean_object* v_a_534_; lean_object* v___x_536_; uint8_t v_isShared_537_; uint8_t v_isSharedCheck_541_; 
lean_dec(v_config_x3f_486_);
lean_dec(v_cache_x3f_485_);
v_a_534_ = lean_ctor_get(v___x_488_, 0);
v_isSharedCheck_541_ = !lean_is_exclusive(v___x_488_);
if (v_isSharedCheck_541_ == 0)
{
v___x_536_ = v___x_488_;
v_isShared_537_ = v_isSharedCheck_541_;
goto v_resetjp_535_;
}
else
{
lean_inc(v_a_534_);
lean_dec(v___x_488_);
v___x_536_ = lean_box(0);
v_isShared_537_ = v_isSharedCheck_541_;
goto v_resetjp_535_;
}
v_resetjp_535_:
{
lean_object* v___x_539_; 
if (v_isShared_537_ == 0)
{
v___x_539_ = v___x_536_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v_a_534_);
v___x_539_ = v_reuseFailAlloc_540_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
return v___x_539_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___boxed(lean_object* v_req_542_, lean_object* v_cache_x3f_543_, lean_object* v_config_x3f_544_, lean_object* v_a_545_){
_start:
{
lean_object* v_res_546_; 
v_res_546_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv(v_req_542_, v_cache_x3f_543_, v_config_x3f_544_);
lean_dec_ref(v_req_542_);
return v_res_546_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(lean_object* v_reason_549_){
_start:
{
lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_551_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__0));
v___x_552_ = lean_string_append(v_reason_549_, v___x_551_);
v___x_553_ = l_Lake_Check_noSandboxEnvVar;
v___x_554_ = lean_string_append(v___x_552_, v___x_553_);
v___x_555_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___closed__1));
v___x_556_ = lean_string_append(v___x_554_, v___x_555_);
v___x_557_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_557_, 0, v___x_556_);
v___x_558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_558_, 0, v___x_557_);
return v___x_558_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg___boxed(lean_object* v_reason_559_, lean_object* v_a_560_){
_start:
{
lean_object* v_res_561_; 
v_res_561_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(v_reason_559_);
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable(lean_object* v_00_u03b1_562_, lean_object* v_reason_563_){
_start:
{
lean_object* v___x_565_; 
v___x_565_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(v_reason_563_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___boxed(lean_object* v_00_u03b1_566_, lean_object* v_reason_567_, lean_object* v_a_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable(v_00_u03b1_566_, v_reason_567_);
return v_res_569_;
}
}
static lean_object* _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__7(void){
_start:
{
lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v___x_579_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__2));
v___x_580_ = lean_unsigned_to_nat(9u);
v___x_581_ = lean_mk_empty_array_with_capacity(v___x_580_);
v___x_582_ = lean_array_push(v___x_581_, v___x_579_);
return v___x_582_;
}
}
static lean_object* _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__15(void){
_start:
{
lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_590_ = l_Lake_Check_seatbeltExe;
v___x_591_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
return v___x_591_;
}
}
static lean_object* _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__16(void){
_start:
{
lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; 
v___x_592_ = l_Lake_Check_seatbeltExe;
v___x_593_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__10));
v___x_594_ = lean_string_append(v___x_593_, v___x_592_);
return v___x_594_;
}
}
static lean_object* _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__18(void){
_start:
{
lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_596_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__17));
v___x_597_ = lean_obj_once(&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__16, &l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__16_once, _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__16);
v___x_598_ = lean_string_append(v___x_597_, v___x_596_);
return v___x_598_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox(){
_start:
{
lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_601_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__0));
v___x_602_ = l_Lake_Check_whichExe(v___x_601_);
if (lean_obj_tag(v___x_602_) == 0)
{
lean_object* v_a_603_; lean_object* v___x_605_; uint8_t v_isShared_606_; uint8_t v_isSharedCheck_726_; 
v_a_603_ = lean_ctor_get(v___x_602_, 0);
v_isSharedCheck_726_ = !lean_is_exclusive(v___x_602_);
if (v_isSharedCheck_726_ == 0)
{
v___x_605_ = v___x_602_;
v_isShared_606_ = v_isSharedCheck_726_;
goto v_resetjp_604_;
}
else
{
lean_inc(v_a_603_);
lean_dec(v___x_602_);
v___x_605_ = lean_box(0);
v_isShared_606_ = v_isSharedCheck_726_;
goto v_resetjp_604_;
}
v_resetjp_604_:
{
if (lean_obj_tag(v_a_603_) == 1)
{
lean_object* v_val_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_723_; 
v_val_607_ = lean_ctor_get(v_a_603_, 0);
v_isSharedCheck_723_ = !lean_is_exclusive(v_a_603_);
if (v_isSharedCheck_723_ == 0)
{
v___x_609_ = v_a_603_;
v_isShared_610_ = v_isSharedCheck_723_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_val_607_);
lean_dec(v_a_603_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_723_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v___y_612_; uint8_t v___x_620_; 
v___x_620_ = l_System_Platform_isOSX;
if (v___x_620_ == 0)
{
uint8_t v___x_621_; lean_object* v___y_623_; uint8_t v___x_696_; 
v___x_621_ = 1;
v___x_696_ = l_System_Platform_isLinux;
if (v___x_696_ == 0)
{
lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v_a_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_706_; 
lean_del_object(v___x_609_);
lean_dec(v_val_607_);
lean_del_object(v___x_605_);
v___x_697_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__14));
v___x_698_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(v___x_697_);
v_a_699_ = lean_ctor_get(v___x_698_, 0);
v_isSharedCheck_706_ = !lean_is_exclusive(v___x_698_);
if (v_isSharedCheck_706_ == 0)
{
v___x_701_ = v___x_698_;
v_isShared_702_ = v_isSharedCheck_706_;
goto v_resetjp_700_;
}
else
{
lean_inc(v_a_699_);
lean_dec(v___x_698_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_706_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v___x_704_; 
if (v_isShared_702_ == 0)
{
v___x_704_ = v___x_701_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v_a_699_);
v___x_704_ = v_reuseFailAlloc_705_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
return v___x_704_;
}
}
}
else
{
goto v___jp_691_;
}
v___jp_622_:
{
lean_object* v___x_624_; 
lean_inc_ref(v___y_623_);
v___x_624_ = l_Lake_Check_whichExe(v___y_623_);
if (lean_obj_tag(v___x_624_) == 0)
{
lean_object* v_a_625_; 
v_a_625_ = lean_ctor_get(v___x_624_, 0);
lean_inc(v_a_625_);
lean_dec_ref_known(v___x_624_, 1);
if (lean_obj_tag(v_a_625_) == 1)
{
lean_object* v_val_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; 
v_val_626_ = lean_ctor_get(v_a_625_, 0);
lean_inc_n(v_val_626_, 2);
lean_dec_ref_known(v_a_625_, 1);
v___x_627_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__1));
v___x_628_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__3));
v___x_629_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_isUnder___closed__0));
v___x_630_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__4));
v___x_631_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__5));
v___x_632_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__6));
v___x_633_ = lean_obj_once(&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__7, &l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__7_once, _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__7);
v___x_634_ = lean_array_push(v___x_633_, v_val_626_);
v___x_635_ = lean_array_push(v___x_634_, v___x_628_);
v___x_636_ = lean_array_push(v___x_635_, v___x_629_);
v___x_637_ = lean_array_push(v___x_636_, v___x_629_);
v___x_638_ = lean_array_push(v___x_637_, v___x_630_);
v___x_639_ = lean_array_push(v___x_638_, v___x_631_);
v___x_640_ = lean_array_push(v___x_639_, v___x_632_);
lean_inc_n(v_val_607_, 2);
v___x_641_ = lean_array_push(v___x_640_, v_val_607_);
v___x_642_ = lean_box(0);
v___x_643_ = lean_unsigned_to_nat(0u);
v___x_644_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__0));
v___x_645_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_645_, 0, v___x_627_);
lean_ctor_set(v___x_645_, 1, v_val_607_);
lean_ctor_set(v___x_645_, 2, v___x_641_);
lean_ctor_set(v___x_645_, 3, v___x_642_);
lean_ctor_set(v___x_645_, 4, v___x_644_);
lean_ctor_set_uint8(v___x_645_, sizeof(void*)*5, v___x_621_);
lean_ctor_set_uint8(v___x_645_, sizeof(void*)*5 + 1, v___x_620_);
v___x_646_ = l_IO_Process_output(v___x_645_, v___x_642_);
if (lean_obj_tag(v___x_646_) == 0)
{
lean_object* v_a_647_; uint32_t v_exitCode_648_; lean_object* v_stderr_649_; uint32_t v___x_650_; uint8_t v___x_651_; 
v_a_647_ = lean_ctor_get(v___x_646_, 0);
lean_inc(v_a_647_);
lean_dec_ref_known(v___x_646_, 1);
v_exitCode_648_ = lean_ctor_get_uint32(v_a_647_, sizeof(void*)*2);
v_stderr_649_ = lean_ctor_get(v_a_647_, 1);
lean_inc_ref(v_stderr_649_);
lean_dec(v_a_647_);
v___x_650_ = 0;
v___x_651_ = lean_uint32_dec_eq(v_exitCode_648_, v___x_650_);
if (v___x_651_ == 0)
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v_a_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_669_; 
lean_dec(v_val_626_);
lean_del_object(v___x_609_);
lean_dec(v_val_607_);
lean_del_object(v___x_605_);
v___x_652_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__8));
v___x_653_ = lean_string_append(v___x_652_, v___y_623_);
lean_dec_ref(v___y_623_);
v___x_654_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__9));
v___x_655_ = lean_string_append(v___x_653_, v___x_654_);
v___x_656_ = lean_string_utf8_byte_size(v_stderr_649_);
v___x_657_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_657_, 0, v_stderr_649_);
lean_ctor_set(v___x_657_, 1, v___x_643_);
lean_ctor_set(v___x_657_, 2, v___x_656_);
v___x_658_ = l_String_Slice_trimAscii(v___x_657_);
v___x_659_ = l_String_Slice_toString(v___x_658_);
lean_dec_ref(v___x_658_);
v___x_660_ = lean_string_append(v___x_655_, v___x_659_);
lean_dec_ref(v___x_659_);
v___x_661_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(v___x_660_);
v_a_662_ = lean_ctor_get(v___x_661_, 0);
v_isSharedCheck_669_ = !lean_is_exclusive(v___x_661_);
if (v_isSharedCheck_669_ == 0)
{
v___x_664_ = v___x_661_;
v_isShared_665_ = v_isSharedCheck_669_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_a_662_);
lean_dec(v___x_661_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_669_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_667_; 
if (v_isShared_665_ == 0)
{
v___x_667_ = v___x_664_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v_a_662_);
v___x_667_ = v_reuseFailAlloc_668_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
return v___x_667_;
}
}
}
else
{
lean_dec_ref(v_stderr_649_);
lean_dec_ref(v___y_623_);
v___y_612_ = v_val_626_;
goto v___jp_611_;
}
}
else
{
lean_object* v_a_670_; lean_object* v___x_672_; uint8_t v_isShared_673_; uint8_t v_isSharedCheck_677_; 
lean_dec(v_val_626_);
lean_dec_ref(v___y_623_);
lean_del_object(v___x_609_);
lean_dec(v_val_607_);
lean_del_object(v___x_605_);
v_a_670_ = lean_ctor_get(v___x_646_, 0);
v_isSharedCheck_677_ = !lean_is_exclusive(v___x_646_);
if (v_isSharedCheck_677_ == 0)
{
v___x_672_ = v___x_646_;
v_isShared_673_ = v_isSharedCheck_677_;
goto v_resetjp_671_;
}
else
{
lean_inc(v_a_670_);
lean_dec(v___x_646_);
v___x_672_ = lean_box(0);
v_isShared_673_ = v_isSharedCheck_677_;
goto v_resetjp_671_;
}
v_resetjp_671_:
{
lean_object* v___x_675_; 
if (v_isShared_673_ == 0)
{
v___x_675_ = v___x_672_;
goto v_reusejp_674_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v_a_670_);
v___x_675_ = v_reuseFailAlloc_676_;
goto v_reusejp_674_;
}
v_reusejp_674_:
{
return v___x_675_;
}
}
}
}
else
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; 
lean_dec(v_a_625_);
lean_del_object(v___x_609_);
lean_dec(v_val_607_);
lean_del_object(v___x_605_);
v___x_678_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__10));
v___x_679_ = lean_string_append(v___x_678_, v___y_623_);
lean_dec_ref(v___y_623_);
v___x_680_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__11));
v___x_681_ = lean_string_append(v___x_679_, v___x_680_);
v___x_682_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(v___x_681_);
return v___x_682_;
}
}
else
{
lean_object* v_a_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_690_; 
lean_dec_ref(v___y_623_);
lean_del_object(v___x_609_);
lean_dec(v_val_607_);
lean_del_object(v___x_605_);
v_a_683_ = lean_ctor_get(v___x_624_, 0);
v_isSharedCheck_690_ = !lean_is_exclusive(v___x_624_);
if (v_isSharedCheck_690_ == 0)
{
v___x_685_ = v___x_624_;
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_a_683_);
lean_dec(v___x_624_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v___x_688_; 
if (v_isShared_686_ == 0)
{
v___x_688_ = v___x_685_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_a_683_);
v___x_688_ = v_reuseFailAlloc_689_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
return v___x_688_;
}
}
}
}
v___jp_691_:
{
lean_object* v___x_692_; lean_object* v___x_693_; 
v___x_692_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__12));
v___x_693_ = lean_io_getenv(v___x_692_);
if (lean_obj_tag(v___x_693_) == 0)
{
lean_object* v___x_694_; 
v___x_694_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__13));
v___y_623_ = v___x_694_;
goto v___jp_622_;
}
else
{
lean_object* v_val_695_; 
v_val_695_ = lean_ctor_get(v___x_693_, 0);
lean_inc(v_val_695_);
lean_dec_ref_known(v___x_693_, 1);
v___y_623_ = v_val_695_;
goto v___jp_622_;
}
}
}
else
{
lean_object* v___x_707_; uint8_t v___x_712_; 
lean_del_object(v___x_609_);
lean_del_object(v___x_605_);
v___x_707_ = l_Lake_Check_seatbeltExe;
v___x_712_ = l_System_FilePath_pathExists(v___x_707_);
if (v___x_712_ == 0)
{
lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v_a_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_722_; 
lean_dec(v_val_607_);
v___x_713_ = lean_obj_once(&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__18, &l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__18_once, _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__18);
v___x_714_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(v___x_713_);
v_a_715_ = lean_ctor_get(v___x_714_, 0);
v_isSharedCheck_722_ = !lean_is_exclusive(v___x_714_);
if (v_isSharedCheck_722_ == 0)
{
v___x_717_ = v___x_714_;
v_isShared_718_ = v_isSharedCheck_722_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_a_715_);
lean_dec(v___x_714_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_722_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v___x_720_; 
if (v_isShared_718_ == 0)
{
v___x_720_ = v___x_717_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_721_; 
v_reuseFailAlloc_721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_721_, 0, v_a_715_);
v___x_720_ = v_reuseFailAlloc_721_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
return v___x_720_;
}
}
}
else
{
goto v___jp_708_;
}
v___jp_708_:
{
lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
v___x_709_ = lean_obj_once(&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__15, &l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__15_once, _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__15);
v___x_710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_710_, 0, v___x_709_);
lean_ctor_set(v___x_710_, 1, v_val_607_);
v___x_711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_711_, 0, v___x_710_);
return v___x_711_;
}
}
v___jp_611_:
{
lean_object* v___x_614_; 
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 0, v___y_612_);
v___x_614_ = v___x_609_;
goto v_reusejp_613_;
}
else
{
lean_object* v_reuseFailAlloc_619_; 
v_reuseFailAlloc_619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_619_, 0, v___y_612_);
v___x_614_ = v_reuseFailAlloc_619_;
goto v_reusejp_613_;
}
v_reusejp_613_:
{
lean_object* v___x_615_; lean_object* v___x_617_; 
v___x_615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_615_, 0, v___x_614_);
lean_ctor_set(v___x_615_, 1, v_val_607_);
if (v_isShared_606_ == 0)
{
lean_ctor_set(v___x_605_, 0, v___x_615_);
v___x_617_ = v___x_605_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v___x_615_);
v___x_617_ = v_reuseFailAlloc_618_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
return v___x_617_;
}
}
}
}
}
else
{
lean_object* v___x_724_; lean_object* v___x_725_; 
lean_del_object(v___x_605_);
lean_dec(v_a_603_);
v___x_724_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__19));
v___x_725_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_unavailable___redArg(v___x_724_);
return v___x_725_;
}
}
}
else
{
lean_object* v_a_727_; lean_object* v___x_729_; uint8_t v_isShared_730_; uint8_t v_isSharedCheck_734_; 
v_a_727_ = lean_ctor_get(v___x_602_, 0);
v_isSharedCheck_734_ = !lean_is_exclusive(v___x_602_);
if (v_isSharedCheck_734_ == 0)
{
v___x_729_ = v___x_602_;
v_isShared_730_ = v_isSharedCheck_734_;
goto v_resetjp_728_;
}
else
{
lean_inc(v_a_727_);
lean_dec(v___x_602_);
v___x_729_ = lean_box(0);
v_isShared_730_ = v_isSharedCheck_734_;
goto v_resetjp_728_;
}
v_resetjp_728_:
{
lean_object* v___x_732_; 
if (v_isShared_730_ == 0)
{
v___x_732_ = v___x_729_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v_a_727_);
v___x_732_ = v_reuseFailAlloc_733_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
return v___x_732_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___boxed(lean_object* v_a_735_){
_start:
{
lean_object* v_res_736_; 
v_res_736_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox();
return v_res_736_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___lam__0(lean_object* v_manifest_737_, lean_object* v_x_738_){
_start:
{
lean_object* v___x_740_; 
v___x_740_ = l_IO_FS_readFile(v_manifest_737_);
if (lean_obj_tag(v___x_740_) == 0)
{
lean_object* v_a_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_753_; 
v_a_741_ = lean_ctor_get(v___x_740_, 0);
v_isSharedCheck_753_ = !lean_is_exclusive(v___x_740_);
if (v_isSharedCheck_753_ == 0)
{
v___x_743_ = v___x_740_;
v_isShared_744_ = v_isSharedCheck_753_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_a_741_);
lean_dec(v___x_740_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_753_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v___x_747_; 
v___x_745_ = lean_string_utf8_byte_size(v_a_741_);
lean_dec(v_a_741_);
v___x_746_ = lean_unsigned_to_nat(0u);
v___x_747_ = lean_nat_dec_eq(v___x_745_, v___x_746_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; lean_object* v___x_750_; 
v___x_748_ = lean_box(0);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 0, v___x_748_);
v___x_750_ = v___x_743_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v___x_748_);
v___x_750_ = v_reuseFailAlloc_751_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
return v___x_750_;
}
}
else
{
lean_object* v___x_752_; 
lean_del_object(v___x_743_);
v___x_752_ = lean_io_remove_file(v_manifest_737_);
return v___x_752_;
}
}
}
else
{
lean_object* v_a_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_761_; 
v_a_754_ = lean_ctor_get(v___x_740_, 0);
v_isSharedCheck_761_ = !lean_is_exclusive(v___x_740_);
if (v_isSharedCheck_761_ == 0)
{
v___x_756_ = v___x_740_;
v_isShared_757_ = v_isSharedCheck_761_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_a_754_);
lean_dec(v___x_740_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_761_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___x_759_; 
if (v_isShared_757_ == 0)
{
v___x_759_ = v___x_756_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v_a_754_);
v___x_759_ = v_reuseFailAlloc_760_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
return v___x_759_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___lam__0___boxed(lean_object* v_manifest_762_, lean_object* v_x_763_, lean_object* v___y_764_){
_start:
{
lean_object* v_res_765_; 
v_res_765_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___lam__0(v_manifest_762_, v_x_763_);
lean_dec(v_x_763_);
lean_dec_ref(v_manifest_762_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg(lean_object* v_manifest_766_, lean_object* v_x_767_){
_start:
{
uint8_t v___x_769_; 
v___x_769_ = l_System_FilePath_pathExists(v_manifest_766_);
if (v___x_769_ == 0)
{
lean_object* v___x_770_; lean_object* v___x_771_; 
v___x_770_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__2));
v___x_771_ = l_IO_FS_writeFile(v_manifest_766_, v___x_770_);
if (lean_obj_tag(v___x_771_) == 0)
{
lean_object* v_r_772_; 
lean_dec_ref_known(v___x_771_, 1);
v_r_772_ = lean_apply_1(v_x_767_, lean_box(0));
if (lean_obj_tag(v_r_772_) == 0)
{
lean_object* v_a_773_; lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_797_; 
v_a_773_ = lean_ctor_get(v_r_772_, 0);
v_isSharedCheck_797_ = !lean_is_exclusive(v_r_772_);
if (v_isSharedCheck_797_ == 0)
{
v___x_775_ = v_r_772_;
v_isShared_776_ = v_isSharedCheck_797_;
goto v_resetjp_774_;
}
else
{
lean_inc(v_a_773_);
lean_dec(v_r_772_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_797_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v___x_778_; 
lean_inc(v_a_773_);
if (v_isShared_776_ == 0)
{
lean_ctor_set_tag(v___x_775_, 1);
v___x_778_ = v___x_775_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_a_773_);
v___x_778_ = v_reuseFailAlloc_796_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
lean_object* v___x_779_; 
v___x_779_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___lam__0(v_manifest_766_, v___x_778_);
lean_dec_ref(v___x_778_);
if (lean_obj_tag(v___x_779_) == 0)
{
lean_object* v___x_781_; uint8_t v_isShared_782_; uint8_t v_isSharedCheck_786_; 
v_isSharedCheck_786_ = !lean_is_exclusive(v___x_779_);
if (v_isSharedCheck_786_ == 0)
{
lean_object* v_unused_787_; 
v_unused_787_ = lean_ctor_get(v___x_779_, 0);
lean_dec(v_unused_787_);
v___x_781_ = v___x_779_;
v_isShared_782_ = v_isSharedCheck_786_;
goto v_resetjp_780_;
}
else
{
lean_dec(v___x_779_);
v___x_781_ = lean_box(0);
v_isShared_782_ = v_isSharedCheck_786_;
goto v_resetjp_780_;
}
v_resetjp_780_:
{
lean_object* v___x_784_; 
if (v_isShared_782_ == 0)
{
lean_ctor_set(v___x_781_, 0, v_a_773_);
v___x_784_ = v___x_781_;
goto v_reusejp_783_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v_a_773_);
v___x_784_ = v_reuseFailAlloc_785_;
goto v_reusejp_783_;
}
v_reusejp_783_:
{
return v___x_784_;
}
}
}
else
{
lean_object* v_a_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_795_; 
lean_dec(v_a_773_);
v_a_788_ = lean_ctor_get(v___x_779_, 0);
v_isSharedCheck_795_ = !lean_is_exclusive(v___x_779_);
if (v_isSharedCheck_795_ == 0)
{
v___x_790_ = v___x_779_;
v_isShared_791_ = v_isSharedCheck_795_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_a_788_);
lean_dec(v___x_779_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_795_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_793_; 
if (v_isShared_791_ == 0)
{
v___x_793_ = v___x_790_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v_a_788_);
v___x_793_ = v_reuseFailAlloc_794_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
return v___x_793_;
}
}
}
}
}
}
else
{
lean_object* v_a_798_; lean_object* v___x_799_; lean_object* v___x_800_; 
v_a_798_ = lean_ctor_get(v_r_772_, 0);
lean_inc(v_a_798_);
lean_dec_ref_known(v_r_772_, 1);
v___x_799_ = lean_box(0);
v___x_800_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___lam__0(v_manifest_766_, v___x_799_);
if (lean_obj_tag(v___x_800_) == 0)
{
lean_object* v___x_802_; uint8_t v_isShared_803_; uint8_t v_isSharedCheck_807_; 
v_isSharedCheck_807_ = !lean_is_exclusive(v___x_800_);
if (v_isSharedCheck_807_ == 0)
{
lean_object* v_unused_808_; 
v_unused_808_ = lean_ctor_get(v___x_800_, 0);
lean_dec(v_unused_808_);
v___x_802_ = v___x_800_;
v_isShared_803_ = v_isSharedCheck_807_;
goto v_resetjp_801_;
}
else
{
lean_dec(v___x_800_);
v___x_802_ = lean_box(0);
v_isShared_803_ = v_isSharedCheck_807_;
goto v_resetjp_801_;
}
v_resetjp_801_:
{
lean_object* v___x_805_; 
if (v_isShared_803_ == 0)
{
lean_ctor_set_tag(v___x_802_, 1);
lean_ctor_set(v___x_802_, 0, v_a_798_);
v___x_805_ = v___x_802_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v_a_798_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
return v___x_805_;
}
}
}
else
{
lean_object* v_a_809_; lean_object* v___x_811_; uint8_t v_isShared_812_; uint8_t v_isSharedCheck_816_; 
lean_dec(v_a_798_);
v_a_809_ = lean_ctor_get(v___x_800_, 0);
v_isSharedCheck_816_ = !lean_is_exclusive(v___x_800_);
if (v_isSharedCheck_816_ == 0)
{
v___x_811_ = v___x_800_;
v_isShared_812_ = v_isSharedCheck_816_;
goto v_resetjp_810_;
}
else
{
lean_inc(v_a_809_);
lean_dec(v___x_800_);
v___x_811_ = lean_box(0);
v_isShared_812_ = v_isSharedCheck_816_;
goto v_resetjp_810_;
}
v_resetjp_810_:
{
lean_object* v___x_814_; 
if (v_isShared_812_ == 0)
{
v___x_814_ = v___x_811_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v_a_809_);
v___x_814_ = v_reuseFailAlloc_815_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
return v___x_814_;
}
}
}
}
}
else
{
lean_object* v_a_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_824_; 
lean_dec_ref(v_x_767_);
v_a_817_ = lean_ctor_get(v___x_771_, 0);
v_isSharedCheck_824_ = !lean_is_exclusive(v___x_771_);
if (v_isSharedCheck_824_ == 0)
{
v___x_819_ = v___x_771_;
v_isShared_820_ = v_isSharedCheck_824_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_a_817_);
lean_dec(v___x_771_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_824_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___x_822_; 
if (v_isShared_820_ == 0)
{
v___x_822_ = v___x_819_;
goto v_reusejp_821_;
}
else
{
lean_object* v_reuseFailAlloc_823_; 
v_reuseFailAlloc_823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_823_, 0, v_a_817_);
v___x_822_ = v_reuseFailAlloc_823_;
goto v_reusejp_821_;
}
v_reusejp_821_:
{
return v___x_822_;
}
}
}
}
else
{
lean_object* v___x_825_; 
v___x_825_ = lean_apply_1(v_x_767_, lean_box(0));
return v___x_825_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg___boxed(lean_object* v_manifest_826_, lean_object* v_x_827_, lean_object* v_a_828_){
_start:
{
lean_object* v_res_829_; 
v_res_829_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg(v_manifest_826_, v_x_827_);
lean_dec_ref(v_manifest_826_);
return v_res_829_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest(lean_object* v_00_u03b1_830_, lean_object* v_manifest_831_, lean_object* v_x_832_){
_start:
{
lean_object* v___x_834_; 
v___x_834_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___redArg(v_manifest_831_, v_x_832_);
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___boxed(lean_object* v_00_u03b1_835_, lean_object* v_manifest_836_, lean_object* v_x_837_, lean_object* v_a_838_){
_start:
{
lean_object* v_res_839_; 
v_res_839_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest(v_00_u03b1_835_, v_manifest_836_, v_x_837_);
lean_dec_ref(v_manifest_836_);
return v_res_839_;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0_spec__0(lean_object* v_s_840_){
_start:
{
lean_object* v___x_842_; lean_object* v_putStr_843_; lean_object* v___x_844_; 
v___x_842_ = lean_get_stderr();
v_putStr_843_ = lean_ctor_get(v___x_842_, 4);
lean_inc_ref(v_putStr_843_);
lean_dec_ref(v___x_842_);
v___x_844_ = lean_apply_2(v_putStr_843_, v_s_840_, lean_box(0));
return v___x_844_;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0_spec__0___boxed(lean_object* v_s_845_, lean_object* v_a_846_){
_start:
{
lean_object* v_res_847_; 
v_res_847_ = l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0_spec__0(v_s_845_);
return v_res_847_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0(lean_object* v_s_848_){
_start:
{
uint32_t v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
v___x_850_ = 10;
v___x_851_ = lean_string_push(v_s_848_, v___x_850_);
v___x_852_ = l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0_spec__0(v___x_851_);
return v___x_852_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0___boxed(lean_object* v_s_853_, lean_object* v_a_854_){
_start:
{
lean_object* v_res_855_; 
v_res_855_ = l_IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0(v_s_853_);
return v_res_855_;
}
}
static lean_object* _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__7(void){
_start:
{
lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_864_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__4));
v___x_865_ = lean_unsigned_to_nat(4u);
v___x_866_ = lean_mk_empty_array_with_capacity(v___x_865_);
v___x_867_ = lean_array_push(v___x_866_, v___x_864_);
return v___x_867_;
}
}
static lean_object* _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__8(void){
_start:
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_868_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__5));
v___x_869_ = lean_obj_once(&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__7, &l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__7_once, _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__7);
v___x_870_ = lean_array_push(v___x_869_, v___x_868_);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain(lean_object* v_req_872_, lean_object* v_toolchainFile_873_, lean_object* v_x_874_){
_start:
{
uint8_t v___x_876_; 
v___x_876_ = l_System_FilePath_pathExists(v_toolchainFile_873_);
if (v___x_876_ == 0)
{
lean_object* v___x_877_; 
lean_dec_ref(v_req_872_);
v___x_877_ = lean_apply_1(v_x_874_, lean_box(0));
return v___x_877_;
}
else
{
lean_object* v___x_878_; 
v___x_878_ = l_IO_FS_readFile(v_toolchainFile_873_);
if (lean_obj_tag(v___x_878_) == 0)
{
lean_object* v_a_879_; lean_object* v___x_880_; 
v_a_879_ = lean_ctor_get(v___x_878_, 0);
lean_inc(v_a_879_);
lean_dec_ref_known(v___x_878_, 1);
v___x_880_ = lean_apply_1(v_x_874_, lean_box(0));
if (lean_obj_tag(v___x_880_) == 0)
{
lean_object* v_a_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_1015_; 
v_a_881_ = lean_ctor_get(v___x_880_, 0);
v_isSharedCheck_1015_ = !lean_is_exclusive(v___x_880_);
if (v_isSharedCheck_1015_ == 0)
{
v___x_883_ = v___x_880_;
v_isShared_884_ = v_isSharedCheck_1015_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_a_881_);
lean_dec(v___x_880_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_1015_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
lean_object* v___x_885_; 
v___x_885_ = l_IO_FS_readFile(v_toolchainFile_873_);
if (lean_obj_tag(v___x_885_) == 0)
{
lean_object* v_a_886_; lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_1006_; 
v_a_886_ = lean_ctor_get(v___x_885_, 0);
v_isSharedCheck_1006_ = !lean_is_exclusive(v___x_885_);
if (v_isSharedCheck_1006_ == 0)
{
v___x_888_ = v___x_885_;
v_isShared_889_ = v_isSharedCheck_1006_;
goto v_resetjp_887_;
}
else
{
lean_inc(v_a_886_);
lean_dec(v___x_885_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_1006_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
uint8_t v___x_915_; 
v___x_915_ = lean_string_dec_eq(v_a_886_, v_a_879_);
if (v___x_915_ == 0)
{
lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v_str_920_; lean_object* v_startInclusive_921_; lean_object* v_endExclusive_922_; lean_object* v___x_924_; uint8_t v_isShared_925_; uint8_t v_isSharedCheck_1002_; 
v___x_916_ = lean_unsigned_to_nat(0u);
v___x_917_ = lean_string_utf8_byte_size(v_a_879_);
lean_inc(v_a_879_);
v___x_918_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_918_, 0, v_a_879_);
lean_ctor_set(v___x_918_, 1, v___x_916_);
lean_ctor_set(v___x_918_, 2, v___x_917_);
v___x_919_ = l_String_Slice_trimAscii(v___x_918_);
v_str_920_ = lean_ctor_get(v___x_919_, 0);
v_startInclusive_921_ = lean_ctor_get(v___x_919_, 1);
v_endExclusive_922_ = lean_ctor_get(v___x_919_, 2);
v_isSharedCheck_1002_ = !lean_is_exclusive(v___x_919_);
if (v_isSharedCheck_1002_ == 0)
{
v___x_924_ = v___x_919_;
v_isShared_925_ = v_isSharedCheck_1002_;
goto v_resetjp_923_;
}
else
{
lean_inc(v_endExclusive_922_);
lean_inc(v_startInclusive_921_);
lean_inc(v_str_920_);
lean_dec(v___x_919_);
v___x_924_ = lean_box(0);
v_isShared_925_ = v_isSharedCheck_1002_;
goto v_resetjp_923_;
}
v_resetjp_923_:
{
lean_object* v___x_926_; lean_object* v___x_928_; 
v___x_926_ = lean_string_utf8_byte_size(v_a_886_);
if (v_isShared_925_ == 0)
{
lean_ctor_set(v___x_924_, 2, v___x_926_);
lean_ctor_set(v___x_924_, 1, v___x_916_);
lean_ctor_set(v___x_924_, 0, v_a_886_);
v___x_928_ = v___x_924_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v_a_886_);
lean_ctor_set(v_reuseFailAlloc_1001_, 1, v___x_916_);
lean_ctor_set(v_reuseFailAlloc_1001_, 2, v___x_926_);
v___x_928_ = v_reuseFailAlloc_1001_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
lean_object* v___x_929_; lean_object* v_str_930_; lean_object* v_startInclusive_931_; lean_object* v_endExclusive_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___y_937_; lean_object* v___x_998_; uint8_t v___x_999_; 
v___x_929_ = l_String_Slice_trimAscii(v___x_928_);
v_str_930_ = lean_ctor_get(v___x_929_, 0);
lean_inc_ref(v_str_930_);
v_startInclusive_931_ = lean_ctor_get(v___x_929_, 1);
lean_inc(v_startInclusive_931_);
v_endExclusive_932_ = lean_ctor_get(v___x_929_, 2);
lean_inc(v_endExclusive_932_);
lean_dec_ref(v___x_929_);
v___x_933_ = lean_string_utf8_extract_fast(v_str_920_, v_startInclusive_921_, v_endExclusive_922_);
lean_dec(v_endExclusive_922_);
lean_dec(v_startInclusive_921_);
lean_dec_ref(v_str_920_);
v___x_934_ = l_Lake_ToolchainVer_ofString(v___x_933_);
v___x_935_ = lean_string_utf8_extract_fast(v_str_930_, v_startInclusive_931_, v_endExclusive_932_);
lean_dec(v_endExclusive_932_);
lean_dec(v_startInclusive_931_);
lean_dec_ref(v_str_930_);
lean_inc_ref(v___x_935_);
v___x_998_ = l_Lake_ToolchainVer_ofString(v___x_935_);
v___x_999_ = l_Lake_ToolchainVer_blt(v___x_934_, v___x_998_);
lean_dec_ref(v___x_934_);
if (v___x_999_ == 0)
{
lean_dec_ref(v___x_998_);
lean_dec_ref(v___x_935_);
lean_del_object(v___x_888_);
lean_dec(v_a_881_);
lean_dec_ref(v_req_872_);
goto v___jp_890_;
}
else
{
lean_object* v_toString_1000_; 
v_toString_1000_ = lean_ctor_get(v___x_998_, 0);
lean_inc_ref(v_toString_1000_);
lean_dec_ref(v___x_998_);
v___y_937_ = v_toString_1000_;
goto v___jp_936_;
}
v___jp_936_:
{
uint8_t v___x_938_; 
v___x_938_ = lean_string_dec_eq(v___y_937_, v___x_935_);
lean_dec_ref(v___x_935_);
if (v___x_938_ == 0)
{
lean_dec_ref(v___y_937_);
lean_del_object(v___x_888_);
lean_dec(v_a_881_);
lean_dec_ref(v_req_872_);
goto v___jp_890_;
}
else
{
uint32_t v___x_939_; uint32_t v___x_940_; uint8_t v___x_941_; 
lean_del_object(v___x_883_);
lean_dec(v_a_879_);
v___x_939_ = l_Lake_restartCode;
v___x_940_ = lean_unbox_uint32(v_a_881_);
v___x_941_ = lean_uint32_dec_eq(v___x_940_, v___x_939_);
if (v___x_941_ == 0)
{
lean_object* v___x_943_; 
lean_dec_ref(v___y_937_);
lean_dec_ref(v_req_872_);
if (v_isShared_889_ == 0)
{
lean_ctor_set(v___x_888_, 0, v_a_881_);
v___x_943_ = v___x_888_;
goto v_reusejp_942_;
}
else
{
lean_object* v_reuseFailAlloc_944_; 
v_reuseFailAlloc_944_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_944_, 0, v_a_881_);
v___x_943_ = v_reuseFailAlloc_944_;
goto v_reusejp_942_;
}
v_reusejp_942_:
{
return v___x_943_;
}
}
else
{
lean_object* v_lakeEnv_945_; lean_object* v_elan_x3f_946_; 
lean_del_object(v___x_888_);
v_lakeEnv_945_ = lean_ctor_get(v_req_872_, 4);
lean_inc_ref(v_lakeEnv_945_);
v_elan_x3f_946_ = lean_ctor_get(v_lakeEnv_945_, 2);
if (lean_obj_tag(v_elan_x3f_946_) == 1)
{
lean_object* v_args_947_; lean_object* v_val_948_; lean_object* v___x_949_; lean_object* v___x_950_; 
lean_dec(v_a_881_);
v_args_947_ = lean_ctor_get(v_req_872_, 0);
lean_inc_ref(v_args_947_);
lean_dec_ref(v_req_872_);
v_val_948_ = lean_ctor_get(v_elan_x3f_946_, 0);
v___x_949_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__2));
v___x_950_ = l_IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0(v___x_949_);
if (lean_obj_tag(v___x_950_) == 0)
{
lean_object* v___x_951_; lean_object* v_elan_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
lean_dec_ref_known(v___x_950_, 1);
v___x_951_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__3));
v_elan_952_ = lean_ctor_get(v_val_948_, 1);
lean_inc_ref(v_elan_952_);
v___x_953_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__6));
v___x_954_ = lean_obj_once(&l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__8, &l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__8_once, _init_l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__8);
v___x_955_ = lean_array_push(v___x_954_, v___y_937_);
v___x_956_ = lean_array_push(v___x_955_, v___x_953_);
v___x_957_ = l_Array_append___redArg(v___x_956_, v_args_947_);
lean_dec_ref(v_args_947_);
v___x_958_ = lean_box(0);
v___x_959_ = l_Lake_Env_noToolchainVars(v_lakeEnv_945_);
v___x_960_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_960_, 0, v___x_951_);
lean_ctor_set(v___x_960_, 1, v_elan_952_);
lean_ctor_set(v___x_960_, 2, v___x_957_);
lean_ctor_set(v___x_960_, 3, v___x_958_);
lean_ctor_set(v___x_960_, 4, v___x_959_);
lean_ctor_set_uint8(v___x_960_, sizeof(void*)*5, v___x_876_);
lean_ctor_set_uint8(v___x_960_, sizeof(void*)*5 + 1, v___x_915_);
v___x_961_ = lean_io_process_spawn(v___x_960_);
if (lean_obj_tag(v___x_961_) == 0)
{
lean_object* v_a_962_; lean_object* v___x_963_; 
v_a_962_ = lean_ctor_get(v___x_961_, 0);
lean_inc(v_a_962_);
lean_dec_ref_known(v___x_961_, 1);
v___x_963_ = lean_io_process_child_wait(v___x_951_, v_a_962_);
lean_dec(v_a_962_);
return v___x_963_;
}
else
{
lean_object* v_a_964_; lean_object* v___x_966_; uint8_t v_isShared_967_; uint8_t v_isSharedCheck_971_; 
v_a_964_ = lean_ctor_get(v___x_961_, 0);
v_isSharedCheck_971_ = !lean_is_exclusive(v___x_961_);
if (v_isSharedCheck_971_ == 0)
{
v___x_966_ = v___x_961_;
v_isShared_967_ = v_isSharedCheck_971_;
goto v_resetjp_965_;
}
else
{
lean_inc(v_a_964_);
lean_dec(v___x_961_);
v___x_966_ = lean_box(0);
v_isShared_967_ = v_isSharedCheck_971_;
goto v_resetjp_965_;
}
v_resetjp_965_:
{
lean_object* v___x_969_; 
if (v_isShared_967_ == 0)
{
v___x_969_ = v___x_966_;
goto v_reusejp_968_;
}
else
{
lean_object* v_reuseFailAlloc_970_; 
v_reuseFailAlloc_970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_970_, 0, v_a_964_);
v___x_969_ = v_reuseFailAlloc_970_;
goto v_reusejp_968_;
}
v_reusejp_968_:
{
return v___x_969_;
}
}
}
}
else
{
lean_object* v_a_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_979_; 
lean_dec_ref(v_args_947_);
lean_dec_ref(v_lakeEnv_945_);
lean_dec_ref(v___y_937_);
v_a_972_ = lean_ctor_get(v___x_950_, 0);
v_isSharedCheck_979_ = !lean_is_exclusive(v___x_950_);
if (v_isSharedCheck_979_ == 0)
{
v___x_974_ = v___x_950_;
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_a_972_);
lean_dec(v___x_950_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
lean_object* v___x_977_; 
if (v_isShared_975_ == 0)
{
v___x_977_ = v___x_974_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_a_972_);
v___x_977_ = v_reuseFailAlloc_978_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
return v___x_977_;
}
}
}
}
else
{
lean_object* v___x_980_; lean_object* v___x_981_; 
lean_dec_ref(v_lakeEnv_945_);
lean_dec_ref(v___y_937_);
lean_dec_ref(v_req_872_);
v___x_980_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__9));
v___x_981_ = l_IO_eprintln___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain_spec__0(v___x_980_);
if (lean_obj_tag(v___x_981_) == 0)
{
lean_object* v___x_983_; uint8_t v_isShared_984_; uint8_t v_isSharedCheck_988_; 
v_isSharedCheck_988_ = !lean_is_exclusive(v___x_981_);
if (v_isSharedCheck_988_ == 0)
{
lean_object* v_unused_989_; 
v_unused_989_ = lean_ctor_get(v___x_981_, 0);
lean_dec(v_unused_989_);
v___x_983_ = v___x_981_;
v_isShared_984_ = v_isSharedCheck_988_;
goto v_resetjp_982_;
}
else
{
lean_dec(v___x_981_);
v___x_983_ = lean_box(0);
v_isShared_984_ = v_isSharedCheck_988_;
goto v_resetjp_982_;
}
v_resetjp_982_:
{
lean_object* v___x_986_; 
if (v_isShared_984_ == 0)
{
lean_ctor_set(v___x_983_, 0, v_a_881_);
v___x_986_ = v___x_983_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_987_; 
v_reuseFailAlloc_987_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_987_, 0, v_a_881_);
v___x_986_ = v_reuseFailAlloc_987_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
return v___x_986_;
}
}
}
else
{
lean_object* v_a_990_; lean_object* v___x_992_; uint8_t v_isShared_993_; uint8_t v_isSharedCheck_997_; 
lean_dec(v_a_881_);
v_a_990_ = lean_ctor_get(v___x_981_, 0);
v_isSharedCheck_997_ = !lean_is_exclusive(v___x_981_);
if (v_isSharedCheck_997_ == 0)
{
v___x_992_ = v___x_981_;
v_isShared_993_ = v_isSharedCheck_997_;
goto v_resetjp_991_;
}
else
{
lean_inc(v_a_990_);
lean_dec(v___x_981_);
v___x_992_ = lean_box(0);
v_isShared_993_ = v_isSharedCheck_997_;
goto v_resetjp_991_;
}
v_resetjp_991_:
{
lean_object* v___x_995_; 
if (v_isShared_993_ == 0)
{
v___x_995_ = v___x_992_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v_a_990_);
v___x_995_ = v_reuseFailAlloc_996_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
return v___x_995_;
}
}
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
lean_object* v___x_1004_; 
lean_dec(v_a_886_);
lean_del_object(v___x_883_);
lean_dec(v_a_879_);
lean_dec_ref(v_req_872_);
if (v_isShared_889_ == 0)
{
lean_ctor_set(v___x_888_, 0, v_a_881_);
v___x_1004_ = v___x_888_;
goto v_reusejp_1003_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v_a_881_);
v___x_1004_ = v_reuseFailAlloc_1005_;
goto v_reusejp_1003_;
}
v_reusejp_1003_:
{
return v___x_1004_;
}
}
v___jp_890_:
{
lean_object* v___x_891_; 
v___x_891_ = l_IO_FS_writeFile(v_toolchainFile_873_, v_a_879_);
lean_dec(v_a_879_);
if (lean_obj_tag(v___x_891_) == 0)
{
lean_object* v___x_893_; uint8_t v_isShared_894_; uint8_t v_isSharedCheck_905_; 
v_isSharedCheck_905_ = !lean_is_exclusive(v___x_891_);
if (v_isSharedCheck_905_ == 0)
{
lean_object* v_unused_906_; 
v_unused_906_ = lean_ctor_get(v___x_891_, 0);
lean_dec(v_unused_906_);
v___x_893_ = v___x_891_;
v_isShared_894_ = v_isSharedCheck_905_;
goto v_resetjp_892_;
}
else
{
lean_dec(v___x_891_);
v___x_893_ = lean_box(0);
v_isShared_894_ = v_isSharedCheck_905_;
goto v_resetjp_892_;
}
v_resetjp_892_:
{
lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_900_; 
v___x_895_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__0));
v___x_896_ = lean_string_append(v___x_895_, v_toolchainFile_873_);
v___x_897_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__1));
v___x_898_ = lean_string_append(v___x_896_, v___x_897_);
if (v_isShared_884_ == 0)
{
lean_ctor_set_tag(v___x_883_, 18);
lean_ctor_set(v___x_883_, 0, v___x_898_);
v___x_900_ = v___x_883_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v___x_898_);
v___x_900_ = v_reuseFailAlloc_904_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
lean_object* v___x_902_; 
if (v_isShared_894_ == 0)
{
lean_ctor_set_tag(v___x_893_, 1);
lean_ctor_set(v___x_893_, 0, v___x_900_);
v___x_902_ = v___x_893_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v___x_900_);
v___x_902_ = v_reuseFailAlloc_903_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
return v___x_902_;
}
}
}
}
else
{
lean_object* v_a_907_; lean_object* v___x_909_; uint8_t v_isShared_910_; uint8_t v_isSharedCheck_914_; 
lean_del_object(v___x_883_);
v_a_907_ = lean_ctor_get(v___x_891_, 0);
v_isSharedCheck_914_ = !lean_is_exclusive(v___x_891_);
if (v_isSharedCheck_914_ == 0)
{
v___x_909_ = v___x_891_;
v_isShared_910_ = v_isSharedCheck_914_;
goto v_resetjp_908_;
}
else
{
lean_inc(v_a_907_);
lean_dec(v___x_891_);
v___x_909_ = lean_box(0);
v_isShared_910_ = v_isSharedCheck_914_;
goto v_resetjp_908_;
}
v_resetjp_908_:
{
lean_object* v___x_912_; 
if (v_isShared_910_ == 0)
{
v___x_912_ = v___x_909_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v_a_907_);
v___x_912_ = v_reuseFailAlloc_913_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
return v___x_912_;
}
}
}
}
}
}
else
{
lean_object* v_a_1007_; lean_object* v___x_1009_; uint8_t v_isShared_1010_; uint8_t v_isSharedCheck_1014_; 
lean_del_object(v___x_883_);
lean_dec(v_a_881_);
lean_dec(v_a_879_);
lean_dec_ref(v_req_872_);
v_a_1007_ = lean_ctor_get(v___x_885_, 0);
v_isSharedCheck_1014_ = !lean_is_exclusive(v___x_885_);
if (v_isSharedCheck_1014_ == 0)
{
v___x_1009_ = v___x_885_;
v_isShared_1010_ = v_isSharedCheck_1014_;
goto v_resetjp_1008_;
}
else
{
lean_inc(v_a_1007_);
lean_dec(v___x_885_);
v___x_1009_ = lean_box(0);
v_isShared_1010_ = v_isSharedCheck_1014_;
goto v_resetjp_1008_;
}
v_resetjp_1008_:
{
lean_object* v___x_1012_; 
if (v_isShared_1010_ == 0)
{
v___x_1012_ = v___x_1009_;
goto v_reusejp_1011_;
}
else
{
lean_object* v_reuseFailAlloc_1013_; 
v_reuseFailAlloc_1013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1013_, 0, v_a_1007_);
v___x_1012_ = v_reuseFailAlloc_1013_;
goto v_reusejp_1011_;
}
v_reusejp_1011_:
{
return v___x_1012_;
}
}
}
}
}
else
{
lean_dec(v_a_879_);
lean_dec_ref(v_req_872_);
return v___x_880_;
}
}
else
{
lean_object* v_a_1016_; lean_object* v___x_1018_; uint8_t v_isShared_1019_; uint8_t v_isSharedCheck_1023_; 
lean_dec_ref(v_x_874_);
lean_dec_ref(v_req_872_);
v_a_1016_ = lean_ctor_get(v___x_878_, 0);
v_isSharedCheck_1023_ = !lean_is_exclusive(v___x_878_);
if (v_isSharedCheck_1023_ == 0)
{
v___x_1018_ = v___x_878_;
v_isShared_1019_ = v_isSharedCheck_1023_;
goto v_resetjp_1017_;
}
else
{
lean_inc(v_a_1016_);
lean_dec(v___x_878_);
v___x_1018_ = lean_box(0);
v_isShared_1019_ = v_isSharedCheck_1023_;
goto v_resetjp_1017_;
}
v_resetjp_1017_:
{
lean_object* v___x_1021_; 
if (v_isShared_1019_ == 0)
{
v___x_1021_ = v___x_1018_;
goto v_reusejp_1020_;
}
else
{
lean_object* v_reuseFailAlloc_1022_; 
v_reuseFailAlloc_1022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1022_, 0, v_a_1016_);
v___x_1021_ = v_reuseFailAlloc_1022_;
goto v_reusejp_1020_;
}
v_reusejp_1020_:
{
return v___x_1021_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___boxed(lean_object* v_req_1024_, lean_object* v_toolchainFile_1025_, lean_object* v_x_1026_, lean_object* v_a_1027_){
_start:
{
lean_object* v_res_1028_; 
v_res_1028_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain(v_req_1024_, v_toolchainFile_1025_, v_x_1026_);
lean_dec_ref(v_toolchainFile_1025_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest(lean_object* v_req_1032_){
_start:
{
lean_object* v___x_1034_; 
v___x_1034_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox();
if (lean_obj_tag(v___x_1034_) == 0)
{
lean_object* v_a_1035_; lean_object* v_fst_1036_; lean_object* v_snd_1037_; lean_object* v_wsDir_1038_; lean_object* v_relManifestFile_1039_; lean_object* v_lakeEnv_1040_; lean_object* v___x_1041_; 
v_a_1035_ = lean_ctor_get(v___x_1034_, 0);
lean_inc(v_a_1035_);
lean_dec_ref_known(v___x_1034_, 1);
v_fst_1036_ = lean_ctor_get(v_a_1035_, 0);
lean_inc(v_fst_1036_);
v_snd_1037_ = lean_ctor_get(v_a_1035_, 1);
lean_inc(v_snd_1037_);
lean_dec(v_a_1035_);
v_wsDir_1038_ = lean_ctor_get(v_req_1032_, 2);
v_relManifestFile_1039_ = lean_ctor_get(v_req_1032_, 3);
lean_inc_ref(v_relManifestFile_1039_);
v_lakeEnv_1040_ = lean_ctor_get(v_req_1032_, 4);
lean_inc_ref(v_wsDir_1038_);
v___x_1041_ = lean_io_realpath(v_wsDir_1038_);
if (lean_obj_tag(v___x_1041_) == 0)
{
lean_object* v_a_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; 
v_a_1042_ = lean_ctor_get(v___x_1041_, 0);
lean_inc_n(v_a_1042_, 2);
lean_dec_ref_known(v___x_1041_, 1);
v___x_1043_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__0));
v___x_1044_ = l_Lake_joinRelative(v_a_1042_, v___x_1043_);
v___x_1045_ = l_IO_FS_createDirAll(v___x_1044_);
if (lean_obj_tag(v___x_1045_) == 0)
{
lean_object* v___x_1046_; lean_object* v_a_1047_; lean_object* v___x_1049_; uint8_t v_isShared_1050_; uint8_t v_isSharedCheck_1138_; 
lean_dec_ref_known(v___x_1045_, 1);
lean_inc_ref(v_lakeEnv_1040_);
v___x_1046_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxCache_x3f(v_lakeEnv_1040_);
v_a_1047_ = lean_ctor_get(v___x_1046_, 0);
v_isSharedCheck_1138_ = !lean_is_exclusive(v___x_1046_);
if (v_isSharedCheck_1138_ == 0)
{
v___x_1049_ = v___x_1046_;
v_isShared_1050_ = v_isSharedCheck_1138_;
goto v_resetjp_1048_;
}
else
{
lean_inc(v_a_1047_);
lean_dec(v___x_1046_);
v___x_1049_ = lean_box(0);
v_isShared_1050_ = v_isSharedCheck_1138_;
goto v_resetjp_1048_;
}
v_resetjp_1048_:
{
lean_object* v___y_1052_; lean_object* v___y_1053_; lean_object* v___y_1054_; lean_object* v___y_1055_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v___y_1058_; lean_object* v_lake_1067_; lean_object* v_lean_1068_; lean_object* v_lakeConfig_x3f_1069_; lean_object* v_a_1071_; 
v_lake_1067_ = lean_ctor_get(v_lakeEnv_1040_, 0);
lean_inc_ref(v_lake_1067_);
v_lean_1068_ = lean_ctor_get(v_lakeEnv_1040_, 1);
lean_inc_ref(v_lean_1068_);
v_lakeConfig_x3f_1069_ = lean_ctor_get(v_lakeEnv_1040_, 10);
lean_inc(v_lakeConfig_x3f_1069_);
if (lean_obj_tag(v_lakeConfig_x3f_1069_) == 1)
{
lean_object* v_val_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1136_; 
v_val_1117_ = lean_ctor_get(v_lakeConfig_x3f_1069_, 0);
v_isSharedCheck_1136_ = !lean_is_exclusive(v_lakeConfig_x3f_1069_);
if (v_isSharedCheck_1136_ == 0)
{
v___x_1119_ = v_lakeConfig_x3f_1069_;
v_isShared_1120_ = v_isSharedCheck_1136_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_val_1117_);
lean_dec(v_lakeConfig_x3f_1069_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1136_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
uint8_t v___x_1121_; 
v___x_1121_ = l_System_FilePath_pathExists(v_val_1117_);
if (v___x_1121_ == 0)
{
lean_object* v___x_1122_; 
lean_del_object(v___x_1119_);
lean_dec(v_val_1117_);
v___x_1122_ = lean_box(0);
v_a_1071_ = v___x_1122_;
goto v___jp_1070_;
}
else
{
lean_object* v___x_1123_; 
v___x_1123_ = lean_io_realpath(v_val_1117_);
if (lean_obj_tag(v___x_1123_) == 0)
{
lean_object* v_a_1124_; lean_object* v___x_1126_; 
v_a_1124_ = lean_ctor_get(v___x_1123_, 0);
lean_inc(v_a_1124_);
lean_dec_ref_known(v___x_1123_, 1);
if (v_isShared_1120_ == 0)
{
lean_ctor_set(v___x_1119_, 0, v_a_1124_);
v___x_1126_ = v___x_1119_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1127_; 
v_reuseFailAlloc_1127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1127_, 0, v_a_1124_);
v___x_1126_ = v_reuseFailAlloc_1127_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
v_a_1071_ = v___x_1126_;
goto v___jp_1070_;
}
}
else
{
lean_object* v_a_1128_; lean_object* v___x_1130_; uint8_t v_isShared_1131_; uint8_t v_isSharedCheck_1135_; 
lean_del_object(v___x_1119_);
lean_dec_ref(v_lean_1068_);
lean_dec_ref(v_lake_1067_);
lean_del_object(v___x_1049_);
lean_dec(v_a_1047_);
lean_dec(v_a_1042_);
lean_dec_ref(v_relManifestFile_1039_);
lean_dec(v_snd_1037_);
lean_dec(v_fst_1036_);
lean_dec_ref(v_req_1032_);
v_a_1128_ = lean_ctor_get(v___x_1123_, 0);
v_isSharedCheck_1135_ = !lean_is_exclusive(v___x_1123_);
if (v_isSharedCheck_1135_ == 0)
{
v___x_1130_ = v___x_1123_;
v_isShared_1131_ = v_isSharedCheck_1135_;
goto v_resetjp_1129_;
}
else
{
lean_inc(v_a_1128_);
lean_dec(v___x_1123_);
v___x_1130_ = lean_box(0);
v_isShared_1131_ = v_isSharedCheck_1135_;
goto v_resetjp_1129_;
}
v_resetjp_1129_:
{
lean_object* v___x_1133_; 
if (v_isShared_1131_ == 0)
{
v___x_1133_ = v___x_1130_;
goto v_reusejp_1132_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v_a_1128_);
v___x_1133_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1132_;
}
v_reusejp_1132_:
{
return v___x_1133_;
}
}
}
}
}
}
else
{
lean_object* v___x_1137_; 
lean_dec(v_lakeConfig_x3f_1069_);
v___x_1137_ = lean_box(0);
v_a_1071_ = v___x_1137_;
goto v___jp_1070_;
}
v___jp_1051_:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1065_; 
v___x_1059_ = l_Array_append___redArg(v___y_1054_, v___y_1058_);
lean_dec_ref(v___y_1058_);
v___x_1060_ = lean_array_to_list(v___x_1059_);
v___x_1061_ = l_List_eraseDups___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv_spec__1(v___x_1060_);
v___x_1062_ = lean_array_mk(v___x_1061_);
v___x_1063_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1063_, 0, v_fst_1036_);
lean_ctor_set(v___x_1063_, 1, v_snd_1037_);
lean_ctor_set(v___x_1063_, 2, v_a_1042_);
lean_ctor_set(v___x_1063_, 3, v___y_1052_);
lean_ctor_set(v___x_1063_, 4, v___y_1053_);
lean_ctor_set(v___x_1063_, 5, v___y_1055_);
lean_ctor_set(v___x_1063_, 6, v___y_1056_);
lean_ctor_set(v___x_1063_, 7, v___x_1062_);
lean_ctor_set(v___x_1063_, 8, v_a_1047_);
lean_ctor_set(v___x_1063_, 9, v___y_1057_);
if (v_isShared_1050_ == 0)
{
lean_ctor_set(v___x_1049_, 0, v___x_1063_);
v___x_1065_ = v___x_1049_;
goto v_reusejp_1064_;
}
else
{
lean_object* v_reuseFailAlloc_1066_; 
v_reuseFailAlloc_1066_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1066_, 0, v___x_1063_);
v___x_1065_ = v_reuseFailAlloc_1066_;
goto v_reusejp_1064_;
}
v_reusejp_1064_:
{
return v___x_1065_;
}
}
v___jp_1070_:
{
lean_object* v___x_1072_; 
v___x_1072_ = lean_io_current_dir();
if (lean_obj_tag(v___x_1072_) == 0)
{
lean_object* v_a_1073_; lean_object* v___x_1074_; 
v_a_1073_ = lean_ctor_get(v___x_1072_, 0);
lean_inc(v_a_1073_);
lean_dec_ref_known(v___x_1072_, 1);
lean_inc(v_a_1071_);
lean_inc(v_a_1047_);
v___x_1074_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv(v_req_1032_, v_a_1047_, v_a_1071_);
lean_dec_ref(v_req_1032_);
if (lean_obj_tag(v___x_1074_) == 0)
{
lean_object* v_a_1075_; lean_object* v___x_1076_; 
v_a_1075_ = lean_ctor_get(v___x_1074_, 0);
lean_inc(v_a_1075_);
lean_dec_ref_known(v___x_1074_, 1);
v___x_1076_ = l_Lake_Check_forbiddenPaths();
if (lean_obj_tag(v___x_1076_) == 0)
{
lean_object* v_a_1077_; lean_object* v_sysroot_1078_; lean_object* v_home_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v_a_1077_ = lean_ctor_get(v___x_1076_, 0);
lean_inc(v_a_1077_);
lean_dec_ref_known(v___x_1076_, 1);
v_sysroot_1078_ = lean_ctor_get(v_lean_1068_, 0);
lean_inc_ref(v_sysroot_1078_);
lean_dec_ref(v_lean_1068_);
v_home_1079_ = lean_ctor_get(v_lake_1067_, 0);
lean_inc_ref(v_home_1079_);
lean_dec_ref(v_lake_1067_);
lean_inc_n(v_a_1042_, 3);
v___x_1080_ = l_Lake_joinRelative(v_a_1042_, v_relManifestFile_1039_);
v___x_1081_ = l_Lake_toolchainFileName;
v___x_1082_ = l_Lake_joinRelative(v_a_1042_, v___x_1081_);
v___x_1083_ = lean_unsigned_to_nat(3u);
v___x_1084_ = lean_mk_empty_array_with_capacity(v___x_1083_);
v___x_1085_ = lean_array_push(v___x_1084_, v_a_1042_);
v___x_1086_ = lean_array_push(v___x_1085_, v_sysroot_1078_);
v___x_1087_ = lean_array_push(v___x_1086_, v_home_1079_);
if (lean_obj_tag(v_a_1071_) == 0)
{
lean_object* v___x_1088_; 
v___x_1088_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__1));
v___y_1052_ = v___x_1080_;
v___y_1053_ = v___x_1082_;
v___y_1054_ = v___x_1087_;
v___y_1055_ = v_a_1073_;
v___y_1056_ = v_a_1075_;
v___y_1057_ = v_a_1077_;
v___y_1058_ = v___x_1088_;
goto v___jp_1051_;
}
else
{
lean_object* v_val_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; 
v_val_1089_ = lean_ctor_get(v_a_1071_, 0);
lean_inc(v_val_1089_);
lean_dec_ref_known(v_a_1071_, 1);
v___x_1090_ = lean_unsigned_to_nat(1u);
v___x_1091_ = lean_mk_empty_array_with_capacity(v___x_1090_);
v___x_1092_ = lean_array_push(v___x_1091_, v_val_1089_);
v___y_1052_ = v___x_1080_;
v___y_1053_ = v___x_1082_;
v___y_1054_ = v___x_1087_;
v___y_1055_ = v_a_1073_;
v___y_1056_ = v_a_1075_;
v___y_1057_ = v_a_1077_;
v___y_1058_ = v___x_1092_;
goto v___jp_1051_;
}
}
else
{
lean_object* v_a_1093_; lean_object* v___x_1095_; uint8_t v_isShared_1096_; uint8_t v_isSharedCheck_1100_; 
lean_dec(v_a_1075_);
lean_dec(v_a_1073_);
lean_dec(v_a_1071_);
lean_dec_ref(v_lean_1068_);
lean_dec_ref(v_lake_1067_);
lean_del_object(v___x_1049_);
lean_dec(v_a_1047_);
lean_dec(v_a_1042_);
lean_dec_ref(v_relManifestFile_1039_);
lean_dec(v_snd_1037_);
lean_dec(v_fst_1036_);
v_a_1093_ = lean_ctor_get(v___x_1076_, 0);
v_isSharedCheck_1100_ = !lean_is_exclusive(v___x_1076_);
if (v_isSharedCheck_1100_ == 0)
{
v___x_1095_ = v___x_1076_;
v_isShared_1096_ = v_isSharedCheck_1100_;
goto v_resetjp_1094_;
}
else
{
lean_inc(v_a_1093_);
lean_dec(v___x_1076_);
v___x_1095_ = lean_box(0);
v_isShared_1096_ = v_isSharedCheck_1100_;
goto v_resetjp_1094_;
}
v_resetjp_1094_:
{
lean_object* v___x_1098_; 
if (v_isShared_1096_ == 0)
{
v___x_1098_ = v___x_1095_;
goto v_reusejp_1097_;
}
else
{
lean_object* v_reuseFailAlloc_1099_; 
v_reuseFailAlloc_1099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1099_, 0, v_a_1093_);
v___x_1098_ = v_reuseFailAlloc_1099_;
goto v_reusejp_1097_;
}
v_reusejp_1097_:
{
return v___x_1098_;
}
}
}
}
else
{
lean_object* v_a_1101_; lean_object* v___x_1103_; uint8_t v_isShared_1104_; uint8_t v_isSharedCheck_1108_; 
lean_dec(v_a_1073_);
lean_dec(v_a_1071_);
lean_dec_ref(v_lean_1068_);
lean_dec_ref(v_lake_1067_);
lean_del_object(v___x_1049_);
lean_dec(v_a_1047_);
lean_dec(v_a_1042_);
lean_dec_ref(v_relManifestFile_1039_);
lean_dec(v_snd_1037_);
lean_dec(v_fst_1036_);
v_a_1101_ = lean_ctor_get(v___x_1074_, 0);
v_isSharedCheck_1108_ = !lean_is_exclusive(v___x_1074_);
if (v_isSharedCheck_1108_ == 0)
{
v___x_1103_ = v___x_1074_;
v_isShared_1104_ = v_isSharedCheck_1108_;
goto v_resetjp_1102_;
}
else
{
lean_inc(v_a_1101_);
lean_dec(v___x_1074_);
v___x_1103_ = lean_box(0);
v_isShared_1104_ = v_isSharedCheck_1108_;
goto v_resetjp_1102_;
}
v_resetjp_1102_:
{
lean_object* v___x_1106_; 
if (v_isShared_1104_ == 0)
{
v___x_1106_ = v___x_1103_;
goto v_reusejp_1105_;
}
else
{
lean_object* v_reuseFailAlloc_1107_; 
v_reuseFailAlloc_1107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1107_, 0, v_a_1101_);
v___x_1106_ = v_reuseFailAlloc_1107_;
goto v_reusejp_1105_;
}
v_reusejp_1105_:
{
return v___x_1106_;
}
}
}
}
else
{
lean_object* v_a_1109_; lean_object* v___x_1111_; uint8_t v_isShared_1112_; uint8_t v_isSharedCheck_1116_; 
lean_dec(v_a_1071_);
lean_dec_ref(v_lean_1068_);
lean_dec_ref(v_lake_1067_);
lean_del_object(v___x_1049_);
lean_dec(v_a_1047_);
lean_dec(v_a_1042_);
lean_dec_ref(v_relManifestFile_1039_);
lean_dec(v_snd_1037_);
lean_dec(v_fst_1036_);
lean_dec_ref(v_req_1032_);
v_a_1109_ = lean_ctor_get(v___x_1072_, 0);
v_isSharedCheck_1116_ = !lean_is_exclusive(v___x_1072_);
if (v_isSharedCheck_1116_ == 0)
{
v___x_1111_ = v___x_1072_;
v_isShared_1112_ = v_isSharedCheck_1116_;
goto v_resetjp_1110_;
}
else
{
lean_inc(v_a_1109_);
lean_dec(v___x_1072_);
v___x_1111_ = lean_box(0);
v_isShared_1112_ = v_isSharedCheck_1116_;
goto v_resetjp_1110_;
}
v_resetjp_1110_:
{
lean_object* v___x_1114_; 
if (v_isShared_1112_ == 0)
{
v___x_1114_ = v___x_1111_;
goto v_reusejp_1113_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v_a_1109_);
v___x_1114_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1113_;
}
v_reusejp_1113_:
{
return v___x_1114_;
}
}
}
}
}
}
else
{
lean_object* v_a_1139_; lean_object* v___x_1141_; uint8_t v_isShared_1142_; uint8_t v_isSharedCheck_1146_; 
lean_dec(v_a_1042_);
lean_dec_ref(v_relManifestFile_1039_);
lean_dec(v_snd_1037_);
lean_dec(v_fst_1036_);
lean_dec_ref(v_req_1032_);
v_a_1139_ = lean_ctor_get(v___x_1045_, 0);
v_isSharedCheck_1146_ = !lean_is_exclusive(v___x_1045_);
if (v_isSharedCheck_1146_ == 0)
{
v___x_1141_ = v___x_1045_;
v_isShared_1142_ = v_isSharedCheck_1146_;
goto v_resetjp_1140_;
}
else
{
lean_inc(v_a_1139_);
lean_dec(v___x_1045_);
v___x_1141_ = lean_box(0);
v_isShared_1142_ = v_isSharedCheck_1146_;
goto v_resetjp_1140_;
}
v_resetjp_1140_:
{
lean_object* v___x_1144_; 
if (v_isShared_1142_ == 0)
{
v___x_1144_ = v___x_1141_;
goto v_reusejp_1143_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v_a_1139_);
v___x_1144_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1143_;
}
v_reusejp_1143_:
{
return v___x_1144_;
}
}
}
}
else
{
lean_object* v_a_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1154_; 
lean_dec_ref(v_relManifestFile_1039_);
lean_dec(v_snd_1037_);
lean_dec(v_fst_1036_);
lean_dec_ref(v_req_1032_);
v_a_1147_ = lean_ctor_get(v___x_1041_, 0);
v_isSharedCheck_1154_ = !lean_is_exclusive(v___x_1041_);
if (v_isSharedCheck_1154_ == 0)
{
v___x_1149_ = v___x_1041_;
v_isShared_1150_ = v_isSharedCheck_1154_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_a_1147_);
lean_dec(v___x_1041_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1154_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v___x_1152_; 
if (v_isShared_1150_ == 0)
{
v___x_1152_ = v___x_1149_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1153_; 
v_reuseFailAlloc_1153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1153_, 0, v_a_1147_);
v___x_1152_ = v_reuseFailAlloc_1153_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
return v___x_1152_;
}
}
}
}
else
{
lean_object* v_a_1155_; lean_object* v___x_1157_; uint8_t v_isShared_1158_; uint8_t v_isSharedCheck_1162_; 
lean_dec_ref(v_req_1032_);
v_a_1155_ = lean_ctor_get(v___x_1034_, 0);
v_isSharedCheck_1162_ = !lean_is_exclusive(v___x_1034_);
if (v_isSharedCheck_1162_ == 0)
{
v___x_1157_ = v___x_1034_;
v_isShared_1158_ = v_isSharedCheck_1162_;
goto v_resetjp_1156_;
}
else
{
lean_inc(v_a_1155_);
lean_dec(v___x_1034_);
v___x_1157_ = lean_box(0);
v_isShared_1158_ = v_isSharedCheck_1162_;
goto v_resetjp_1156_;
}
v_resetjp_1156_:
{
lean_object* v___x_1160_; 
if (v_isShared_1158_ == 0)
{
v___x_1160_ = v___x_1157_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1161_; 
v_reuseFailAlloc_1161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1161_, 0, v_a_1155_);
v___x_1160_ = v_reuseFailAlloc_1161_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
return v___x_1160_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___boxed(lean_object* v_req_1163_, lean_object* v_a_1164_){
_start:
{
lean_object* v_res_1165_; 
v_res_1165_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest(v_req_1163_);
return v_res_1165_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___lam__0(uint8_t v_stdout_1166_, lean_object* v_spawnArgs_1167_){
_start:
{
lean_object* v_toStdioConfig_1169_; lean_object* v_cmd_1170_; lean_object* v_args_1171_; lean_object* v_cwd_1172_; lean_object* v_env_1173_; uint8_t v_inheritEnv_1174_; uint8_t v_setsid_1175_; lean_object* v___x_1177_; uint8_t v_isShared_1178_; uint8_t v_isSharedCheck_1202_; 
v_toStdioConfig_1169_ = lean_ctor_get(v_spawnArgs_1167_, 0);
v_cmd_1170_ = lean_ctor_get(v_spawnArgs_1167_, 1);
v_args_1171_ = lean_ctor_get(v_spawnArgs_1167_, 2);
v_cwd_1172_ = lean_ctor_get(v_spawnArgs_1167_, 3);
v_env_1173_ = lean_ctor_get(v_spawnArgs_1167_, 4);
v_inheritEnv_1174_ = lean_ctor_get_uint8(v_spawnArgs_1167_, sizeof(void*)*5);
v_setsid_1175_ = lean_ctor_get_uint8(v_spawnArgs_1167_, sizeof(void*)*5 + 1);
v_isSharedCheck_1202_ = !lean_is_exclusive(v_spawnArgs_1167_);
if (v_isSharedCheck_1202_ == 0)
{
v___x_1177_ = v_spawnArgs_1167_;
v_isShared_1178_ = v_isSharedCheck_1202_;
goto v_resetjp_1176_;
}
else
{
lean_inc(v_env_1173_);
lean_inc(v_cwd_1172_);
lean_inc(v_args_1171_);
lean_inc(v_cmd_1170_);
lean_inc(v_toStdioConfig_1169_);
lean_dec(v_spawnArgs_1167_);
v___x_1177_ = lean_box(0);
v_isShared_1178_ = v_isSharedCheck_1202_;
goto v_resetjp_1176_;
}
v_resetjp_1176_:
{
uint8_t v_stdin_1179_; uint8_t v_stderr_1180_; lean_object* v___x_1182_; uint8_t v_isShared_1183_; uint8_t v_isSharedCheck_1201_; 
v_stdin_1179_ = lean_ctor_get_uint8(v_toStdioConfig_1169_, 0);
v_stderr_1180_ = lean_ctor_get_uint8(v_toStdioConfig_1169_, 2);
v_isSharedCheck_1201_ = !lean_is_exclusive(v_toStdioConfig_1169_);
if (v_isSharedCheck_1201_ == 0)
{
v___x_1182_ = v_toStdioConfig_1169_;
v_isShared_1183_ = v_isSharedCheck_1201_;
goto v_resetjp_1181_;
}
else
{
lean_dec(v_toStdioConfig_1169_);
v___x_1182_ = lean_box(0);
v_isShared_1183_ = v_isSharedCheck_1201_;
goto v_resetjp_1181_;
}
v_resetjp_1181_:
{
lean_object* v___x_1185_; 
if (v_isShared_1183_ == 0)
{
v___x_1185_ = v___x_1182_;
goto v_reusejp_1184_;
}
else
{
lean_object* v_reuseFailAlloc_1200_; 
v_reuseFailAlloc_1200_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v_reuseFailAlloc_1200_, 0, v_stdin_1179_);
lean_ctor_set_uint8(v_reuseFailAlloc_1200_, 2, v_stderr_1180_);
v___x_1185_ = v_reuseFailAlloc_1200_;
goto v_reusejp_1184_;
}
v_reusejp_1184_:
{
lean_object* v___x_1187_; 
lean_ctor_set_uint8(v___x_1185_, 1, v_stdout_1166_);
lean_inc_ref(v___x_1185_);
if (v_isShared_1178_ == 0)
{
lean_ctor_set(v___x_1177_, 0, v___x_1185_);
v___x_1187_ = v___x_1177_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v___x_1185_);
lean_ctor_set(v_reuseFailAlloc_1199_, 1, v_cmd_1170_);
lean_ctor_set(v_reuseFailAlloc_1199_, 2, v_args_1171_);
lean_ctor_set(v_reuseFailAlloc_1199_, 3, v_cwd_1172_);
lean_ctor_set(v_reuseFailAlloc_1199_, 4, v_env_1173_);
lean_ctor_set_uint8(v_reuseFailAlloc_1199_, sizeof(void*)*5, v_inheritEnv_1174_);
lean_ctor_set_uint8(v_reuseFailAlloc_1199_, sizeof(void*)*5 + 1, v_setsid_1175_);
v___x_1187_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
lean_object* v___x_1188_; 
v___x_1188_ = lean_io_process_spawn(v___x_1187_);
if (lean_obj_tag(v___x_1188_) == 0)
{
lean_object* v_a_1189_; lean_object* v___x_1190_; 
v_a_1189_ = lean_ctor_get(v___x_1188_, 0);
lean_inc(v_a_1189_);
lean_dec_ref_known(v___x_1188_, 1);
v___x_1190_ = lean_io_process_child_wait(v___x_1185_, v_a_1189_);
lean_dec(v_a_1189_);
lean_dec_ref(v___x_1185_);
return v___x_1190_;
}
else
{
lean_object* v_a_1191_; lean_object* v___x_1193_; uint8_t v_isShared_1194_; uint8_t v_isSharedCheck_1198_; 
lean_dec_ref(v___x_1185_);
v_a_1191_ = lean_ctor_get(v___x_1188_, 0);
v_isSharedCheck_1198_ = !lean_is_exclusive(v___x_1188_);
if (v_isSharedCheck_1198_ == 0)
{
v___x_1193_ = v___x_1188_;
v_isShared_1194_ = v_isSharedCheck_1198_;
goto v_resetjp_1192_;
}
else
{
lean_inc(v_a_1191_);
lean_dec(v___x_1188_);
v___x_1193_ = lean_box(0);
v_isShared_1194_ = v_isSharedCheck_1198_;
goto v_resetjp_1192_;
}
v_resetjp_1192_:
{
lean_object* v___x_1196_; 
if (v_isShared_1194_ == 0)
{
v___x_1196_ = v___x_1193_;
goto v_reusejp_1195_;
}
else
{
lean_object* v_reuseFailAlloc_1197_; 
v_reuseFailAlloc_1197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1197_, 0, v_a_1191_);
v___x_1196_ = v_reuseFailAlloc_1197_;
goto v_reusejp_1195_;
}
v_reusejp_1195_:
{
return v___x_1196_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___lam__0___boxed(lean_object* v_stdout_1203_, lean_object* v_spawnArgs_1204_, lean_object* v___y_1205_){
_start:
{
uint8_t v_stdout_boxed_1206_; lean_object* v_res_1207_; 
v_stdout_boxed_1206_ = lean_unbox(v_stdout_1203_);
v_res_1207_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___lam__0(v_stdout_boxed_1206_, v_spawnArgs_1204_);
return v_res_1207_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__2(lean_object* v_invocation_1208_, lean_object* v___x_1209_, lean_object* v_x_1210_){
_start:
{
lean_object* v___x_1212_; 
v___x_1212_ = lean_apply_2(v_invocation_1208_, v___x_1209_, lean_box(0));
if (lean_obj_tag(v___x_1212_) == 0)
{
lean_object* v_a_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; 
v_a_1213_ = lean_ctor_get(v___x_1212_, 0);
lean_inc(v_a_1213_);
lean_dec_ref_known(v___x_1212_, 1);
v___x_1214_ = lean_box(0);
v___x_1215_ = lean_box(0);
v___x_1216_ = l_IO_Process_output(v_a_1213_, v___x_1214_);
if (lean_obj_tag(v___x_1216_) == 0)
{
lean_object* v___x_1218_; uint8_t v_isShared_1219_; uint8_t v_isSharedCheck_1223_; 
v_isSharedCheck_1223_ = !lean_is_exclusive(v___x_1216_);
if (v_isSharedCheck_1223_ == 0)
{
lean_object* v_unused_1224_; 
v_unused_1224_ = lean_ctor_get(v___x_1216_, 0);
lean_dec(v_unused_1224_);
v___x_1218_ = v___x_1216_;
v_isShared_1219_ = v_isSharedCheck_1223_;
goto v_resetjp_1217_;
}
else
{
lean_dec(v___x_1216_);
v___x_1218_ = lean_box(0);
v_isShared_1219_ = v_isSharedCheck_1223_;
goto v_resetjp_1217_;
}
v_resetjp_1217_:
{
lean_object* v___x_1221_; 
if (v_isShared_1219_ == 0)
{
lean_ctor_set(v___x_1218_, 0, v___x_1215_);
v___x_1221_ = v___x_1218_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v___x_1215_);
v___x_1221_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
return v___x_1221_;
}
}
}
else
{
lean_object* v___x_1226_; uint8_t v_isShared_1227_; uint8_t v_isSharedCheck_1231_; 
v_isSharedCheck_1231_ = !lean_is_exclusive(v___x_1216_);
if (v_isSharedCheck_1231_ == 0)
{
lean_object* v_unused_1232_; 
v_unused_1232_ = lean_ctor_get(v___x_1216_, 0);
lean_dec(v_unused_1232_);
v___x_1226_ = v___x_1216_;
v_isShared_1227_ = v_isSharedCheck_1231_;
goto v_resetjp_1225_;
}
else
{
lean_dec(v___x_1216_);
v___x_1226_ = lean_box(0);
v_isShared_1227_ = v_isSharedCheck_1231_;
goto v_resetjp_1225_;
}
v_resetjp_1225_:
{
lean_object* v___x_1229_; 
if (v_isShared_1227_ == 0)
{
lean_ctor_set_tag(v___x_1226_, 0);
lean_ctor_set(v___x_1226_, 0, v___x_1215_);
v___x_1229_ = v___x_1226_;
goto v_reusejp_1228_;
}
else
{
lean_object* v_reuseFailAlloc_1230_; 
v_reuseFailAlloc_1230_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1230_, 0, v___x_1215_);
v___x_1229_ = v_reuseFailAlloc_1230_;
goto v_reusejp_1228_;
}
v_reusejp_1228_:
{
return v___x_1229_;
}
}
}
}
else
{
lean_object* v_a_1233_; lean_object* v___x_1235_; uint8_t v_isShared_1236_; uint8_t v_isSharedCheck_1240_; 
v_a_1233_ = lean_ctor_get(v___x_1212_, 0);
v_isSharedCheck_1240_ = !lean_is_exclusive(v___x_1212_);
if (v_isSharedCheck_1240_ == 0)
{
v___x_1235_ = v___x_1212_;
v_isShared_1236_ = v_isSharedCheck_1240_;
goto v_resetjp_1234_;
}
else
{
lean_inc(v_a_1233_);
lean_dec(v___x_1212_);
v___x_1235_ = lean_box(0);
v_isShared_1236_ = v_isSharedCheck_1240_;
goto v_resetjp_1234_;
}
v_resetjp_1234_:
{
lean_object* v___x_1238_; 
if (v_isShared_1236_ == 0)
{
v___x_1238_ = v___x_1235_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v_a_1233_);
v___x_1238_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
return v___x_1238_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__2___boxed(lean_object* v_invocation_1241_, lean_object* v___x_1242_, lean_object* v_x_1243_, lean_object* v___y_1244_){
_start:
{
lean_object* v_res_1245_; 
v_res_1245_ = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__2(v_invocation_1241_, v___x_1242_, v_x_1243_);
lean_dec(v_x_1243_);
return v_res_1245_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__0(lean_object* v_path_1246_){
_start:
{
uint8_t v___x_1248_; uint8_t v___x_1249_; 
v___x_1248_ = l_System_FilePath_pathExists(v_path_1246_);
lean_inc_ref(v_path_1246_);
v___x_1249_ = l_System_FilePath_isAbsolute(v_path_1246_);
if (v___x_1249_ == 0)
{
lean_object* v___x_1250_; 
v___x_1250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1250_, 0, v_path_1246_);
return v___x_1250_;
}
else
{
if (v___x_1248_ == 0)
{
lean_object* v___x_1251_; 
v___x_1251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1251_, 0, v_path_1246_);
return v___x_1251_;
}
else
{
lean_object* v___x_1252_; 
v___x_1252_ = lean_io_realpath(v_path_1246_);
return v___x_1252_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__0___boxed(lean_object* v_path_1253_, lean_object* v___y_1254_){
_start:
{
lean_object* v_res_1255_; 
v_res_1255_ = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__0(v_path_1253_);
return v_res_1255_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0(size_t v_sz_1257_, size_t v_i_1258_, lean_object* v_bs_1259_){
_start:
{
uint8_t v___x_1260_; 
v___x_1260_ = lean_usize_dec_lt(v_i_1258_, v_sz_1257_);
if (v___x_1260_ == 0)
{
return v_bs_1259_;
}
else
{
lean_object* v_v_1261_; lean_object* v_fst_1262_; lean_object* v_snd_1263_; lean_object* v___x_1264_; lean_object* v_bs_x27_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; size_t v___x_1269_; size_t v___x_1270_; lean_object* v___x_1271_; 
v_v_1261_ = lean_array_uget_borrowed(v_bs_1259_, v_i_1258_);
v_fst_1262_ = lean_ctor_get(v_v_1261_, 0);
lean_inc(v_fst_1262_);
v_snd_1263_ = lean_ctor_get(v_v_1261_, 1);
lean_inc(v_snd_1263_);
v___x_1264_ = lean_unsigned_to_nat(0u);
v_bs_x27_1265_ = lean_array_uset(v_bs_1259_, v_i_1258_, v___x_1264_);
v___x_1266_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0___closed__0));
v___x_1267_ = lean_string_append(v_fst_1262_, v___x_1266_);
v___x_1268_ = lean_string_append(v___x_1267_, v_snd_1263_);
lean_dec(v_snd_1263_);
v___x_1269_ = ((size_t)1ULL);
v___x_1270_ = lean_usize_add(v_i_1258_, v___x_1269_);
v___x_1271_ = lean_array_uset(v_bs_x27_1265_, v_i_1258_, v___x_1268_);
v_i_1258_ = v___x_1270_;
v_bs_1259_ = v___x_1271_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0___boxed(lean_object* v_sz_1273_, lean_object* v_i_1274_, lean_object* v_bs_1275_){
_start:
{
size_t v_sz_boxed_1276_; size_t v_i_boxed_1277_; lean_object* v_res_1278_; 
v_sz_boxed_1276_ = lean_unbox_usize(v_sz_1273_);
lean_dec(v_sz_1273_);
v_i_boxed_1277_ = lean_unbox_usize(v_i_1274_);
lean_dec(v_i_1274_);
v_res_1278_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0(v_sz_boxed_1276_, v_i_boxed_1277_, v_bs_1275_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1(lean_object* v_path_1283_, lean_object* v_a_1284_, lean_object* v_envBin_1285_, lean_object* v_spawnArgs_1286_){
_start:
{
lean_object* v___x_1288_; 
v___x_1288_ = l___private_Lake_CLI_Check_0__Lake_Check_sandboxEnv(v_spawnArgs_1286_);
if (lean_obj_tag(v___x_1288_) == 0)
{
lean_object* v_a_1289_; lean_object* v___x_1291_; uint8_t v_isShared_1292_; uint8_t v_isSharedCheck_1313_; 
v_a_1289_ = lean_ctor_get(v___x_1288_, 0);
v_isSharedCheck_1313_ = !lean_is_exclusive(v___x_1288_);
if (v_isSharedCheck_1313_ == 0)
{
v___x_1291_ = v___x_1288_;
v_isShared_1292_ = v_isSharedCheck_1313_;
goto v_resetjp_1290_;
}
else
{
lean_inc(v_a_1289_);
lean_dec(v___x_1288_);
v___x_1291_ = lean_box(0);
v_isShared_1292_ = v_isSharedCheck_1313_;
goto v_resetjp_1290_;
}
v_resetjp_1290_:
{
lean_object* v___x_1293_; lean_object* v_cwd_1294_; size_t v_sz_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; size_t v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; uint8_t v___x_1307_; uint8_t v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1311_; 
v___x_1293_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__3));
v_cwd_1294_ = lean_ctor_get(v_spawnArgs_1286_, 8);
lean_inc(v_cwd_1294_);
v_sz_1295_ = lean_array_size(v_a_1289_);
v___x_1296_ = lean_unsigned_to_nat(1u);
v___x_1297_ = lean_mk_empty_array_with_capacity(v___x_1296_);
v___x_1298_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1___closed__0));
v___x_1299_ = ((size_t)0ULL);
v___x_1300_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__0(v_sz_1295_, v___x_1299_, v_a_1289_);
v___x_1301_ = l_Array_append___redArg(v___x_1298_, v___x_1300_);
lean_dec_ref(v___x_1300_);
v___x_1302_ = lean_array_push(v___x_1297_, v_path_1283_);
v___x_1303_ = l_Array_append___redArg(v___x_1301_, v___x_1302_);
lean_dec_ref(v___x_1302_);
v___x_1304_ = l___private_Lake_CLI_Check_0__Lake_Check_buildSeatbeltArgs(v_spawnArgs_1286_, v_a_1284_);
v___x_1305_ = l_Array_append___redArg(v___x_1303_, v___x_1304_);
lean_dec_ref(v___x_1304_);
v___x_1306_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__0));
v___x_1307_ = 1;
v___x_1308_ = 0;
v___x_1309_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1309_, 0, v___x_1293_);
lean_ctor_set(v___x_1309_, 1, v_envBin_1285_);
lean_ctor_set(v___x_1309_, 2, v___x_1305_);
lean_ctor_set(v___x_1309_, 3, v_cwd_1294_);
lean_ctor_set(v___x_1309_, 4, v___x_1306_);
lean_ctor_set_uint8(v___x_1309_, sizeof(void*)*5, v___x_1307_);
lean_ctor_set_uint8(v___x_1309_, sizeof(void*)*5 + 1, v___x_1308_);
if (v_isShared_1292_ == 0)
{
lean_ctor_set(v___x_1291_, 0, v___x_1309_);
v___x_1311_ = v___x_1291_;
goto v_reusejp_1310_;
}
else
{
lean_object* v_reuseFailAlloc_1312_; 
v_reuseFailAlloc_1312_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1312_, 0, v___x_1309_);
v___x_1311_ = v_reuseFailAlloc_1312_;
goto v_reusejp_1310_;
}
v_reusejp_1310_:
{
return v___x_1311_;
}
}
}
else
{
lean_object* v_a_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1321_; 
lean_dec_ref(v_spawnArgs_1286_);
lean_dec_ref(v_envBin_1285_);
lean_dec_ref(v_a_1284_);
lean_dec_ref(v_path_1283_);
v_a_1314_ = lean_ctor_get(v___x_1288_, 0);
v_isSharedCheck_1321_ = !lean_is_exclusive(v___x_1288_);
if (v_isSharedCheck_1321_ == 0)
{
v___x_1316_ = v___x_1288_;
v_isShared_1317_ = v_isSharedCheck_1321_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_a_1314_);
lean_dec(v___x_1288_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1321_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v___x_1319_; 
if (v_isShared_1317_ == 0)
{
v___x_1319_ = v___x_1316_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v_a_1314_);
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
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1___boxed(lean_object* v_path_1322_, lean_object* v_a_1323_, lean_object* v_envBin_1324_, lean_object* v_spawnArgs_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v_res_1327_; 
v_res_1327_ = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1(v_path_1322_, v_a_1323_, v_envBin_1324_, v_spawnArgs_1325_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1(size_t v_sz_1328_, size_t v_i_1329_, lean_object* v_bs_1330_){
_start:
{
uint8_t v___x_1332_; 
v___x_1332_ = lean_usize_dec_lt(v_i_1329_, v_sz_1328_);
if (v___x_1332_ == 0)
{
lean_object* v___x_1333_; 
v___x_1333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1333_, 0, v_bs_1330_);
return v___x_1333_;
}
else
{
lean_object* v_v_1334_; lean_object* v___x_1335_; lean_object* v_bs_x27_1336_; lean_object* v_a_1338_; uint8_t v___x_1343_; uint8_t v___x_1344_; 
v_v_1334_ = lean_array_uget(v_bs_1330_, v_i_1329_);
v___x_1335_ = lean_unsigned_to_nat(0u);
v_bs_x27_1336_ = lean_array_uset(v_bs_1330_, v_i_1329_, v___x_1335_);
v___x_1343_ = l_System_FilePath_pathExists(v_v_1334_);
lean_inc(v_v_1334_);
v___x_1344_ = l_System_FilePath_isAbsolute(v_v_1334_);
if (v___x_1344_ == 0)
{
v_a_1338_ = v_v_1334_;
goto v___jp_1337_;
}
else
{
if (v___x_1343_ == 0)
{
v_a_1338_ = v_v_1334_;
goto v___jp_1337_;
}
else
{
lean_object* v___x_1345_; 
v___x_1345_ = lean_io_realpath(v_v_1334_);
if (lean_obj_tag(v___x_1345_) == 0)
{
lean_object* v_a_1346_; 
v_a_1346_ = lean_ctor_get(v___x_1345_, 0);
lean_inc(v_a_1346_);
lean_dec_ref_known(v___x_1345_, 1);
v_a_1338_ = v_a_1346_;
goto v___jp_1337_;
}
else
{
lean_object* v_a_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1354_; 
lean_dec_ref(v_bs_x27_1336_);
v_a_1347_ = lean_ctor_get(v___x_1345_, 0);
v_isSharedCheck_1354_ = !lean_is_exclusive(v___x_1345_);
if (v_isSharedCheck_1354_ == 0)
{
v___x_1349_ = v___x_1345_;
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_a_1347_);
lean_dec(v___x_1345_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v___x_1352_; 
if (v_isShared_1350_ == 0)
{
v___x_1352_ = v___x_1349_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v_a_1347_);
v___x_1352_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
return v___x_1352_;
}
}
}
}
}
v___jp_1337_:
{
size_t v___x_1339_; size_t v___x_1340_; lean_object* v___x_1341_; 
v___x_1339_ = ((size_t)1ULL);
v___x_1340_ = lean_usize_add(v_i_1329_, v___x_1339_);
v___x_1341_ = lean_array_uset(v_bs_x27_1336_, v_i_1329_, v_a_1338_);
v_i_1329_ = v___x_1340_;
v_bs_1330_ = v___x_1341_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1___boxed(lean_object* v_sz_1355_, lean_object* v_i_1356_, lean_object* v_bs_1357_, lean_object* v___y_1358_){
_start:
{
size_t v_sz_boxed_1359_; size_t v_i_boxed_1360_; lean_object* v_res_1361_; 
v_sz_boxed_1359_ = lean_unbox_usize(v_sz_1355_);
lean_dec(v_sz_1355_);
v_i_boxed_1360_ = lean_unbox_usize(v_i_1356_);
lean_dec(v_i_1356_);
v_res_1361_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1(v_sz_boxed_1359_, v_i_boxed_1360_, v_bs_1357_);
return v_res_1361_;
}
}
static lean_object* _init_l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1369_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_findSandbox___closed__2));
v___x_1370_ = lean_unsigned_to_nat(2u);
v___x_1371_ = lean_mk_empty_array_with_capacity(v___x_1370_);
v___x_1372_ = lean_array_push(v___x_1371_, v___x_1369_);
return v___x_1372_;
}
}
static lean_object* _init_l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__9(void){
_start:
{
lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; 
v___x_1377_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__8));
v___x_1378_ = lean_unsigned_to_nat(2u);
v___x_1379_ = lean_mk_empty_array_with_capacity(v___x_1378_);
v___x_1380_ = lean_array_push(v___x_1379_, v___x_1377_);
return v___x_1380_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg(lean_object* v_sandbox_1383_, lean_object* v_envBin_1384_, lean_object* v_projectDir_1385_, lean_object* v_spawnArgs_1386_, lean_object* v_k_1387_){
_start:
{
lean_object* v___x_1389_; 
v___x_1389_ = l___private_Lake_CLI_Check_0__Lake_Check_withSandboxInvocation_checkRoot();
if (lean_obj_tag(v___x_1389_) == 0)
{
lean_dec_ref_known(v___x_1389_, 1);
switch(lean_obj_tag(v_sandbox_1383_))
{
case 0:
{
lean_object* v___x_1390_; lean_object* v_cmd_1391_; lean_object* v_args_1392_; lean_object* v_envOverride_1393_; lean_object* v_cwd_1394_; lean_object* v___y_1396_; 
lean_dec_ref(v_envBin_1384_);
v___x_1390_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__3));
v_cmd_1391_ = lean_ctor_get(v_spawnArgs_1386_, 0);
lean_inc_ref(v_cmd_1391_);
v_args_1392_ = lean_ctor_get(v_spawnArgs_1386_, 1);
lean_inc_ref(v_args_1392_);
v_envOverride_1393_ = lean_ctor_get(v_spawnArgs_1386_, 3);
lean_inc_ref(v_envOverride_1393_);
v_cwd_1394_ = lean_ctor_get(v_spawnArgs_1386_, 8);
lean_inc(v_cwd_1394_);
lean_dec_ref(v_spawnArgs_1386_);
if (lean_obj_tag(v_cwd_1394_) == 0)
{
v___y_1396_ = v_projectDir_1385_;
goto v___jp_1395_;
}
else
{
lean_object* v_val_1404_; 
lean_dec_ref(v_projectDir_1385_);
v_val_1404_ = lean_ctor_get(v_cwd_1394_, 0);
lean_inc(v_val_1404_);
lean_dec_ref_known(v_cwd_1394_, 1);
v___y_1396_ = v_val_1404_;
goto v___jp_1395_;
}
v___jp_1395_:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; uint8_t v___x_1400_; uint8_t v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1397_, 0, v___y_1396_);
v___x_1398_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__3));
v___x_1399_ = lean_array_push(v_envOverride_1393_, v___x_1398_);
v___x_1400_ = 1;
v___x_1401_ = 0;
v___x_1402_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1402_, 0, v___x_1390_);
lean_ctor_set(v___x_1402_, 1, v_cmd_1391_);
lean_ctor_set(v___x_1402_, 2, v_args_1392_);
lean_ctor_set(v___x_1402_, 3, v___x_1397_);
lean_ctor_set(v___x_1402_, 4, v___x_1399_);
lean_ctor_set_uint8(v___x_1402_, sizeof(void*)*5, v___x_1400_);
lean_ctor_set_uint8(v___x_1402_, sizeof(void*)*5 + 1, v___x_1401_);
v___x_1403_ = lean_apply_2(v_k_1387_, v___x_1402_, lean_box(0));
return v___x_1403_;
}
}
case 1:
{
lean_object* v_path_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1432_; 
v_path_1405_ = lean_ctor_get(v_sandbox_1383_, 0);
v_isSharedCheck_1432_ = !lean_is_exclusive(v_sandbox_1383_);
if (v_isSharedCheck_1432_ == 0)
{
v___x_1407_ = v_sandbox_1383_;
v_isShared_1408_ = v_isSharedCheck_1432_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_path_1405_);
lean_dec(v_sandbox_1383_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1432_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
lean_object* v___x_1409_; 
v___x_1409_ = l___private_Lake_CLI_Check_0__Lake_Check_sandboxEnv(v_spawnArgs_1386_);
if (lean_obj_tag(v___x_1409_) == 0)
{
lean_object* v_a_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1417_; 
v_a_1410_ = lean_ctor_get(v___x_1409_, 0);
lean_inc(v_a_1410_);
lean_dec_ref_known(v___x_1409_, 1);
v___x_1411_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain___closed__3));
v___x_1412_ = lean_obj_once(&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__4, &l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__4_once, _init_l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__4);
v___x_1413_ = lean_array_push(v___x_1412_, v_path_1405_);
lean_inc_ref(v_projectDir_1385_);
v___x_1414_ = l___private_Lake_CLI_Check_0__Lake_Check_buildBwrapArgs(v_spawnArgs_1386_, v_a_1410_, v_projectDir_1385_);
lean_dec(v_a_1410_);
v___x_1415_ = l_Array_append___redArg(v___x_1413_, v___x_1414_);
lean_dec_ref(v___x_1414_);
if (v_isShared_1408_ == 0)
{
lean_ctor_set(v___x_1407_, 0, v_projectDir_1385_);
v___x_1417_ = v___x_1407_;
goto v_reusejp_1416_;
}
else
{
lean_object* v_reuseFailAlloc_1423_; 
v_reuseFailAlloc_1423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1423_, 0, v_projectDir_1385_);
v___x_1417_ = v_reuseFailAlloc_1423_;
goto v_reusejp_1416_;
}
v_reusejp_1416_:
{
lean_object* v___x_1418_; uint8_t v___x_1419_; uint8_t v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1418_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_sandboxEnv___closed__0));
v___x_1419_ = 1;
v___x_1420_ = 0;
v___x_1421_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1421_, 0, v___x_1411_);
lean_ctor_set(v___x_1421_, 1, v_envBin_1384_);
lean_ctor_set(v___x_1421_, 2, v___x_1415_);
lean_ctor_set(v___x_1421_, 3, v___x_1417_);
lean_ctor_set(v___x_1421_, 4, v___x_1418_);
lean_ctor_set_uint8(v___x_1421_, sizeof(void*)*5, v___x_1419_);
lean_ctor_set_uint8(v___x_1421_, sizeof(void*)*5 + 1, v___x_1420_);
v___x_1422_ = lean_apply_2(v_k_1387_, v___x_1421_, lean_box(0));
return v___x_1422_;
}
}
else
{
lean_object* v_a_1424_; lean_object* v___x_1426_; uint8_t v_isShared_1427_; uint8_t v_isSharedCheck_1431_; 
lean_del_object(v___x_1407_);
lean_dec_ref(v_path_1405_);
lean_dec_ref(v_k_1387_);
lean_dec_ref(v_spawnArgs_1386_);
lean_dec_ref(v_projectDir_1385_);
lean_dec_ref(v_envBin_1384_);
v_a_1424_ = lean_ctor_get(v___x_1409_, 0);
v_isSharedCheck_1431_ = !lean_is_exclusive(v___x_1409_);
if (v_isSharedCheck_1431_ == 0)
{
v___x_1426_ = v___x_1409_;
v_isShared_1427_ = v_isSharedCheck_1431_;
goto v_resetjp_1425_;
}
else
{
lean_inc(v_a_1424_);
lean_dec(v___x_1409_);
v___x_1426_ = lean_box(0);
v_isShared_1427_ = v_isSharedCheck_1431_;
goto v_resetjp_1425_;
}
v_resetjp_1425_:
{
lean_object* v___x_1429_; 
if (v_isShared_1427_ == 0)
{
v___x_1429_ = v___x_1426_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1430_; 
v_reuseFailAlloc_1430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1430_, 0, v_a_1424_);
v___x_1429_ = v_reuseFailAlloc_1430_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
return v___x_1429_;
}
}
}
}
}
default: 
{
lean_object* v_path_1433_; lean_object* v___x_1434_; 
v_path_1433_ = lean_ctor_get(v_sandbox_1383_, 0);
lean_inc_ref(v_path_1433_);
lean_dec_ref_known(v_sandbox_1383_, 1);
v___x_1434_ = lean_io_create_tempdir();
if (lean_obj_tag(v___x_1434_) == 0)
{
lean_object* v_a_1435_; lean_object* v___x_1436_; 
v_a_1435_ = lean_ctor_get(v___x_1434_, 0);
lean_inc(v_a_1435_);
lean_dec_ref_known(v___x_1434_, 1);
v___x_1436_ = lean_io_realpath(v_a_1435_);
if (lean_obj_tag(v___x_1436_) == 0)
{
lean_object* v_a_1437_; lean_object* v_invocation_1438_; lean_object* v___x_1439_; lean_object* v_home_1440_; lean_object* v___x_1441_; lean_object* v_tmp_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; uint8_t v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v_a_1453_; lean_object* v___x_1471_; 
v_a_1437_ = lean_ctor_get(v___x_1436_, 0);
lean_inc_n(v_a_1437_, 5);
lean_dec_ref_known(v___x_1436_, 1);
lean_inc_ref(v_envBin_1384_);
lean_inc_ref(v_path_1433_);
v_invocation_1438_ = lean_alloc_closure((void*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v_invocation_1438_, 0, v_path_1433_);
lean_closure_set(v_invocation_1438_, 1, v_a_1437_);
lean_closure_set(v_invocation_1438_, 2, v_envBin_1384_);
v___x_1439_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__5));
v_home_1440_ = l_System_FilePath_join(v_a_1437_, v___x_1439_);
v___x_1441_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__6));
v_tmp_1442_ = l_System_FilePath_join(v_a_1437_, v___x_1441_);
v___x_1443_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__7));
v___x_1444_ = lean_unsigned_to_nat(2u);
v___x_1445_ = lean_mk_empty_array_with_capacity(v___x_1444_);
v___x_1446_ = lean_obj_once(&l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__9, &l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__9_once, _init_l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__9);
v___x_1447_ = lean_array_push(v___x_1446_, v_a_1437_);
v___x_1448_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__1));
v___x_1449_ = 0;
v___x_1450_ = lean_box(0);
v___x_1451_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v___x_1451_, 0, v___x_1443_);
lean_ctor_set(v___x_1451_, 1, v___x_1447_);
lean_ctor_set(v___x_1451_, 2, v___x_1448_);
lean_ctor_set(v___x_1451_, 3, v___x_1448_);
lean_ctor_set(v___x_1451_, 4, v___x_1448_);
lean_ctor_set(v___x_1451_, 5, v___x_1448_);
lean_ctor_set(v___x_1451_, 6, v___x_1448_);
lean_ctor_set(v___x_1451_, 7, v___x_1448_);
lean_ctor_set(v___x_1451_, 8, v___x_1450_);
lean_ctor_set_uint8(v___x_1451_, sizeof(void*)*9, v___x_1449_);
v___x_1471_ = lean_io_create_dir(v_home_1440_);
if (lean_obj_tag(v___x_1471_) == 0)
{
lean_object* v___x_1472_; 
lean_dec_ref_known(v___x_1471_, 1);
v___x_1472_ = lean_io_create_dir(v_tmp_1442_);
if (lean_obj_tag(v___x_1472_) == 0)
{
lean_object* v_cmd_1473_; lean_object* v_args_1474_; lean_object* v_envPass_1475_; lean_object* v_envOverride_1476_; lean_object* v_readablePaths_1477_; lean_object* v_writablePaths_1478_; lean_object* v_protectedPaths_1479_; lean_object* v_tmpfsPaths_1480_; uint8_t v_network_1481_; lean_object* v_cwd_1482_; lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1573_; 
lean_dec_ref_known(v___x_1472_, 1);
v_cmd_1473_ = lean_ctor_get(v_spawnArgs_1386_, 0);
v_args_1474_ = lean_ctor_get(v_spawnArgs_1386_, 1);
v_envPass_1475_ = lean_ctor_get(v_spawnArgs_1386_, 2);
v_envOverride_1476_ = lean_ctor_get(v_spawnArgs_1386_, 3);
v_readablePaths_1477_ = lean_ctor_get(v_spawnArgs_1386_, 4);
v_writablePaths_1478_ = lean_ctor_get(v_spawnArgs_1386_, 5);
v_protectedPaths_1479_ = lean_ctor_get(v_spawnArgs_1386_, 6);
v_tmpfsPaths_1480_ = lean_ctor_get(v_spawnArgs_1386_, 7);
v_network_1481_ = lean_ctor_get_uint8(v_spawnArgs_1386_, sizeof(void*)*9);
v_cwd_1482_ = lean_ctor_get(v_spawnArgs_1386_, 8);
v_isSharedCheck_1573_ = !lean_is_exclusive(v_spawnArgs_1386_);
if (v_isSharedCheck_1573_ == 0)
{
v___x_1484_ = v_spawnArgs_1386_;
v_isShared_1485_ = v_isSharedCheck_1573_;
goto v_resetjp_1483_;
}
else
{
lean_inc(v_cwd_1482_);
lean_inc(v_tmpfsPaths_1480_);
lean_inc(v_protectedPaths_1479_);
lean_inc(v_writablePaths_1478_);
lean_inc(v_readablePaths_1477_);
lean_inc(v_envOverride_1476_);
lean_inc(v_envPass_1475_);
lean_inc(v_args_1474_);
lean_inc(v_cmd_1473_);
lean_dec(v_spawnArgs_1386_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1573_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v___x_1486_; 
v___x_1486_ = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__0(v_cmd_1473_);
if (lean_obj_tag(v___x_1486_) == 0)
{
lean_object* v_a_1487_; size_t v_sz_1488_; size_t v___x_1489_; lean_object* v___x_1490_; 
v_a_1487_ = lean_ctor_get(v___x_1486_, 0);
lean_inc(v_a_1487_);
lean_dec_ref_known(v___x_1486_, 1);
v_sz_1488_ = lean_array_size(v_readablePaths_1477_);
v___x_1489_ = ((size_t)0ULL);
v___x_1490_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1(v_sz_1488_, v___x_1489_, v_readablePaths_1477_);
if (lean_obj_tag(v___x_1490_) == 0)
{
lean_object* v_a_1491_; size_t v_sz_1492_; lean_object* v___x_1493_; 
v_a_1491_ = lean_ctor_get(v___x_1490_, 0);
lean_inc(v_a_1491_);
lean_dec_ref_known(v___x_1490_, 1);
v_sz_1492_ = lean_array_size(v_writablePaths_1478_);
v___x_1493_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1(v_sz_1492_, v___x_1489_, v_writablePaths_1478_);
if (lean_obj_tag(v___x_1493_) == 0)
{
lean_object* v_a_1494_; size_t v_sz_1495_; lean_object* v___x_1496_; 
v_a_1494_ = lean_ctor_get(v___x_1493_, 0);
lean_inc(v_a_1494_);
lean_dec_ref_known(v___x_1493_, 1);
v_sz_1495_ = lean_array_size(v_protectedPaths_1479_);
v___x_1496_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1(v_sz_1495_, v___x_1489_, v_protectedPaths_1479_);
if (lean_obj_tag(v___x_1496_) == 0)
{
lean_object* v_a_1497_; lean_object* v___x_1499_; uint8_t v_isShared_1500_; uint8_t v_isSharedCheck_1568_; 
v_a_1497_ = lean_ctor_get(v___x_1496_, 0);
v_isSharedCheck_1568_ = !lean_is_exclusive(v___x_1496_);
if (v_isSharedCheck_1568_ == 0)
{
v___x_1499_ = v___x_1496_;
v_isShared_1500_ = v_isSharedCheck_1568_;
goto v_resetjp_1498_;
}
else
{
lean_inc(v_a_1497_);
lean_dec(v___x_1496_);
v___x_1499_ = lean_box(0);
v_isShared_1500_ = v_isSharedCheck_1568_;
goto v_resetjp_1498_;
}
v_resetjp_1498_:
{
size_t v_sz_1501_; lean_object* v___x_1502_; 
v_sz_1501_ = lean_array_size(v_tmpfsPaths_1480_);
v___x_1502_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0_spec__1(v_sz_1501_, v___x_1489_, v_tmpfsPaths_1480_);
if (lean_obj_tag(v___x_1502_) == 0)
{
lean_object* v_a_1503_; lean_object* v___x_1505_; uint8_t v_isShared_1506_; uint8_t v_isSharedCheck_1566_; 
v_a_1503_ = lean_ctor_get(v___x_1502_, 0);
v_isSharedCheck_1566_ = !lean_is_exclusive(v___x_1502_);
if (v_isSharedCheck_1566_ == 0)
{
v___x_1505_ = v___x_1502_;
v_isShared_1506_ = v_isSharedCheck_1566_;
goto v_resetjp_1504_;
}
else
{
lean_inc(v_a_1503_);
lean_dec(v___x_1502_);
v___x_1505_ = lean_box(0);
v_isShared_1506_ = v_isSharedCheck_1566_;
goto v_resetjp_1504_;
}
v_resetjp_1504_:
{
lean_object* v___y_1508_; 
if (lean_obj_tag(v_cwd_1482_) == 0)
{
v___y_1508_ = v_projectDir_1385_;
goto v___jp_1507_;
}
else
{
lean_object* v_val_1565_; 
lean_dec_ref(v_projectDir_1385_);
v_val_1565_ = lean_ctor_get(v_cwd_1482_, 0);
lean_inc(v_val_1565_);
lean_dec_ref_known(v_cwd_1482_, 1);
v___y_1508_ = v_val_1565_;
goto v___jp_1507_;
}
v___jp_1507_:
{
lean_object* v___x_1509_; 
v___x_1509_ = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__0(v___y_1508_);
if (lean_obj_tag(v___x_1509_) == 0)
{
lean_object* v_a_1510_; lean_object* v___x_1512_; uint8_t v_isShared_1513_; uint8_t v_isSharedCheck_1563_; 
v_a_1510_ = lean_ctor_get(v___x_1509_, 0);
v_isSharedCheck_1563_ = !lean_is_exclusive(v___x_1509_);
if (v_isSharedCheck_1563_ == 0)
{
v___x_1512_ = v___x_1509_;
v_isShared_1513_ = v_isSharedCheck_1563_;
goto v_resetjp_1511_;
}
else
{
lean_inc(v_a_1510_);
lean_dec(v___x_1509_);
v___x_1512_ = lean_box(0);
v_isShared_1513_ = v_isSharedCheck_1563_;
goto v_resetjp_1511_;
}
v_resetjp_1511_:
{
lean_object* v___x_1514_; lean_object* v___x_1516_; 
v___x_1514_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__10));
if (v_isShared_1513_ == 0)
{
lean_ctor_set_tag(v___x_1512_, 1);
lean_ctor_set(v___x_1512_, 0, v_home_1440_);
v___x_1516_ = v___x_1512_;
goto v_reusejp_1515_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v_home_1440_);
v___x_1516_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1515_;
}
v_reusejp_1515_:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1520_; 
v___x_1517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1517_, 0, v___x_1514_);
lean_ctor_set(v___x_1517_, 1, v___x_1516_);
v___x_1518_ = ((lean_object*)(l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___closed__11));
if (v_isShared_1506_ == 0)
{
lean_ctor_set_tag(v___x_1505_, 1);
lean_ctor_set(v___x_1505_, 0, v_tmp_1442_);
v___x_1520_ = v___x_1505_;
goto v_reusejp_1519_;
}
else
{
lean_object* v_reuseFailAlloc_1561_; 
v_reuseFailAlloc_1561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1561_, 0, v_tmp_1442_);
v___x_1520_ = v_reuseFailAlloc_1561_;
goto v_reusejp_1519_;
}
v_reusejp_1519_:
{
lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1526_; 
v___x_1521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1521_, 0, v___x_1518_);
lean_ctor_set(v___x_1521_, 1, v___x_1520_);
v___x_1522_ = lean_array_push(v___x_1445_, v___x_1517_);
v___x_1523_ = lean_array_push(v___x_1522_, v___x_1521_);
v___x_1524_ = l_Array_append___redArg(v_envOverride_1476_, v___x_1523_);
lean_dec_ref(v___x_1523_);
if (v_isShared_1500_ == 0)
{
lean_ctor_set_tag(v___x_1499_, 1);
lean_ctor_set(v___x_1499_, 0, v_a_1510_);
v___x_1526_ = v___x_1499_;
goto v_reusejp_1525_;
}
else
{
lean_object* v_reuseFailAlloc_1560_; 
v_reuseFailAlloc_1560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1560_, 0, v_a_1510_);
v___x_1526_ = v_reuseFailAlloc_1560_;
goto v_reusejp_1525_;
}
v_reusejp_1525_:
{
lean_object* v___x_1528_; 
if (v_isShared_1485_ == 0)
{
lean_ctor_set(v___x_1484_, 8, v___x_1526_);
lean_ctor_set(v___x_1484_, 7, v_a_1503_);
lean_ctor_set(v___x_1484_, 6, v_a_1497_);
lean_ctor_set(v___x_1484_, 5, v_a_1494_);
lean_ctor_set(v___x_1484_, 4, v_a_1491_);
lean_ctor_set(v___x_1484_, 3, v___x_1524_);
lean_ctor_set(v___x_1484_, 0, v_a_1487_);
v___x_1528_ = v___x_1484_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1559_; 
v_reuseFailAlloc_1559_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_1559_, 0, v_a_1487_);
lean_ctor_set(v_reuseFailAlloc_1559_, 1, v_args_1474_);
lean_ctor_set(v_reuseFailAlloc_1559_, 2, v_envPass_1475_);
lean_ctor_set(v_reuseFailAlloc_1559_, 3, v___x_1524_);
lean_ctor_set(v_reuseFailAlloc_1559_, 4, v_a_1491_);
lean_ctor_set(v_reuseFailAlloc_1559_, 5, v_a_1494_);
lean_ctor_set(v_reuseFailAlloc_1559_, 6, v_a_1497_);
lean_ctor_set(v_reuseFailAlloc_1559_, 7, v_a_1503_);
lean_ctor_set(v_reuseFailAlloc_1559_, 8, v___x_1526_);
lean_ctor_set_uint8(v_reuseFailAlloc_1559_, sizeof(void*)*9, v_network_1481_);
v___x_1528_ = v_reuseFailAlloc_1559_;
goto v_reusejp_1527_;
}
v_reusejp_1527_:
{
lean_object* v___x_1529_; 
v___x_1529_ = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__1(v_path_1433_, v_a_1437_, v_envBin_1384_, v___x_1528_);
if (lean_obj_tag(v___x_1529_) == 0)
{
lean_object* v_a_1530_; lean_object* v___x_1531_; 
v_a_1530_ = lean_ctor_get(v___x_1529_, 0);
lean_inc(v_a_1530_);
lean_dec_ref_known(v___x_1529_, 1);
v___x_1531_ = lean_apply_2(v_k_1387_, v_a_1530_, lean_box(0));
if (lean_obj_tag(v___x_1531_) == 0)
{
lean_object* v_a_1532_; lean_object* v___x_1534_; uint8_t v_isShared_1535_; uint8_t v_isSharedCheck_1556_; 
v_a_1532_ = lean_ctor_get(v___x_1531_, 0);
v_isSharedCheck_1556_ = !lean_is_exclusive(v___x_1531_);
if (v_isSharedCheck_1556_ == 0)
{
v___x_1534_ = v___x_1531_;
v_isShared_1535_ = v_isSharedCheck_1556_;
goto v_resetjp_1533_;
}
else
{
lean_inc(v_a_1532_);
lean_dec(v___x_1531_);
v___x_1534_ = lean_box(0);
v_isShared_1535_ = v_isSharedCheck_1556_;
goto v_resetjp_1533_;
}
v_resetjp_1533_:
{
lean_object* v___x_1537_; 
lean_inc(v_a_1532_);
if (v_isShared_1535_ == 0)
{
lean_ctor_set_tag(v___x_1534_, 1);
v___x_1537_ = v___x_1534_;
goto v_reusejp_1536_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v_a_1532_);
v___x_1537_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1536_;
}
v_reusejp_1536_:
{
lean_object* v___x_1538_; 
v___x_1538_ = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__2(v_invocation_1438_, v___x_1451_, v___x_1537_);
lean_dec_ref(v___x_1537_);
if (lean_obj_tag(v___x_1538_) == 0)
{
lean_object* v___x_1540_; uint8_t v_isShared_1541_; uint8_t v_isSharedCheck_1545_; 
v_isSharedCheck_1545_ = !lean_is_exclusive(v___x_1538_);
if (v_isSharedCheck_1545_ == 0)
{
lean_object* v_unused_1546_; 
v_unused_1546_ = lean_ctor_get(v___x_1538_, 0);
lean_dec(v_unused_1546_);
v___x_1540_ = v___x_1538_;
v_isShared_1541_ = v_isSharedCheck_1545_;
goto v_resetjp_1539_;
}
else
{
lean_dec(v___x_1538_);
v___x_1540_ = lean_box(0);
v_isShared_1541_ = v_isSharedCheck_1545_;
goto v_resetjp_1539_;
}
v_resetjp_1539_:
{
lean_object* v___x_1543_; 
if (v_isShared_1541_ == 0)
{
lean_ctor_set(v___x_1540_, 0, v_a_1532_);
v___x_1543_ = v___x_1540_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1544_; 
v_reuseFailAlloc_1544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1544_, 0, v_a_1532_);
v___x_1543_ = v_reuseFailAlloc_1544_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
return v___x_1543_;
}
}
}
else
{
lean_object* v_a_1547_; lean_object* v___x_1549_; uint8_t v_isShared_1550_; uint8_t v_isSharedCheck_1554_; 
lean_dec(v_a_1532_);
v_a_1547_ = lean_ctor_get(v___x_1538_, 0);
v_isSharedCheck_1554_ = !lean_is_exclusive(v___x_1538_);
if (v_isSharedCheck_1554_ == 0)
{
v___x_1549_ = v___x_1538_;
v_isShared_1550_ = v_isSharedCheck_1554_;
goto v_resetjp_1548_;
}
else
{
lean_inc(v_a_1547_);
lean_dec(v___x_1538_);
v___x_1549_ = lean_box(0);
v_isShared_1550_ = v_isSharedCheck_1554_;
goto v_resetjp_1548_;
}
v_resetjp_1548_:
{
lean_object* v___x_1552_; 
if (v_isShared_1550_ == 0)
{
v___x_1552_ = v___x_1549_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1553_; 
v_reuseFailAlloc_1553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1553_, 0, v_a_1547_);
v___x_1552_ = v_reuseFailAlloc_1553_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
return v___x_1552_;
}
}
}
}
}
}
else
{
lean_object* v_a_1557_; 
v_a_1557_ = lean_ctor_get(v___x_1531_, 0);
lean_inc(v_a_1557_);
lean_dec_ref_known(v___x_1531_, 1);
v_a_1453_ = v_a_1557_;
goto v___jp_1452_;
}
}
else
{
lean_object* v_a_1558_; 
lean_dec_ref(v_k_1387_);
v_a_1558_ = lean_ctor_get(v___x_1529_, 0);
lean_inc(v_a_1558_);
lean_dec_ref_known(v___x_1529_, 1);
v_a_1453_ = v_a_1558_;
goto v___jp_1452_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1564_; 
lean_del_object(v___x_1505_);
lean_dec(v_a_1503_);
lean_del_object(v___x_1499_);
lean_dec(v_a_1497_);
lean_dec(v_a_1494_);
lean_dec(v_a_1491_);
lean_dec(v_a_1487_);
lean_del_object(v___x_1484_);
lean_dec_ref(v_envOverride_1476_);
lean_dec_ref(v_envPass_1475_);
lean_dec_ref(v_args_1474_);
lean_dec_ref(v___x_1445_);
lean_dec_ref(v_tmp_1442_);
lean_dec_ref(v_home_1440_);
lean_dec(v_a_1437_);
lean_dec_ref(v_path_1433_);
lean_dec_ref(v_k_1387_);
lean_dec_ref(v_envBin_1384_);
v_a_1564_ = lean_ctor_get(v___x_1509_, 0);
lean_inc(v_a_1564_);
lean_dec_ref_known(v___x_1509_, 1);
v_a_1453_ = v_a_1564_;
goto v___jp_1452_;
}
}
}
}
else
{
lean_object* v_a_1567_; 
lean_del_object(v___x_1499_);
lean_dec(v_a_1497_);
lean_dec(v_a_1494_);
lean_dec(v_a_1491_);
lean_dec(v_a_1487_);
lean_del_object(v___x_1484_);
lean_dec(v_cwd_1482_);
lean_dec_ref(v_envOverride_1476_);
lean_dec_ref(v_envPass_1475_);
lean_dec_ref(v_args_1474_);
lean_dec_ref(v___x_1445_);
lean_dec_ref(v_tmp_1442_);
lean_dec_ref(v_home_1440_);
lean_dec(v_a_1437_);
lean_dec_ref(v_path_1433_);
lean_dec_ref(v_k_1387_);
lean_dec_ref(v_projectDir_1385_);
lean_dec_ref(v_envBin_1384_);
v_a_1567_ = lean_ctor_get(v___x_1502_, 0);
lean_inc(v_a_1567_);
lean_dec_ref_known(v___x_1502_, 1);
v_a_1453_ = v_a_1567_;
goto v___jp_1452_;
}
}
}
else
{
lean_object* v_a_1569_; 
lean_dec(v_a_1494_);
lean_dec(v_a_1491_);
lean_dec(v_a_1487_);
lean_del_object(v___x_1484_);
lean_dec(v_cwd_1482_);
lean_dec_ref(v_tmpfsPaths_1480_);
lean_dec_ref(v_envOverride_1476_);
lean_dec_ref(v_envPass_1475_);
lean_dec_ref(v_args_1474_);
lean_dec_ref(v___x_1445_);
lean_dec_ref(v_tmp_1442_);
lean_dec_ref(v_home_1440_);
lean_dec(v_a_1437_);
lean_dec_ref(v_path_1433_);
lean_dec_ref(v_k_1387_);
lean_dec_ref(v_projectDir_1385_);
lean_dec_ref(v_envBin_1384_);
v_a_1569_ = lean_ctor_get(v___x_1496_, 0);
lean_inc(v_a_1569_);
lean_dec_ref_known(v___x_1496_, 1);
v_a_1453_ = v_a_1569_;
goto v___jp_1452_;
}
}
else
{
lean_object* v_a_1570_; 
lean_dec(v_a_1491_);
lean_dec(v_a_1487_);
lean_del_object(v___x_1484_);
lean_dec(v_cwd_1482_);
lean_dec_ref(v_tmpfsPaths_1480_);
lean_dec_ref(v_protectedPaths_1479_);
lean_dec_ref(v_envOverride_1476_);
lean_dec_ref(v_envPass_1475_);
lean_dec_ref(v_args_1474_);
lean_dec_ref(v___x_1445_);
lean_dec_ref(v_tmp_1442_);
lean_dec_ref(v_home_1440_);
lean_dec(v_a_1437_);
lean_dec_ref(v_path_1433_);
lean_dec_ref(v_k_1387_);
lean_dec_ref(v_projectDir_1385_);
lean_dec_ref(v_envBin_1384_);
v_a_1570_ = lean_ctor_get(v___x_1493_, 0);
lean_inc(v_a_1570_);
lean_dec_ref_known(v___x_1493_, 1);
v_a_1453_ = v_a_1570_;
goto v___jp_1452_;
}
}
else
{
lean_object* v_a_1571_; 
lean_dec(v_a_1487_);
lean_del_object(v___x_1484_);
lean_dec(v_cwd_1482_);
lean_dec_ref(v_tmpfsPaths_1480_);
lean_dec_ref(v_protectedPaths_1479_);
lean_dec_ref(v_writablePaths_1478_);
lean_dec_ref(v_envOverride_1476_);
lean_dec_ref(v_envPass_1475_);
lean_dec_ref(v_args_1474_);
lean_dec_ref(v___x_1445_);
lean_dec_ref(v_tmp_1442_);
lean_dec_ref(v_home_1440_);
lean_dec(v_a_1437_);
lean_dec_ref(v_path_1433_);
lean_dec_ref(v_k_1387_);
lean_dec_ref(v_projectDir_1385_);
lean_dec_ref(v_envBin_1384_);
v_a_1571_ = lean_ctor_get(v___x_1490_, 0);
lean_inc(v_a_1571_);
lean_dec_ref_known(v___x_1490_, 1);
v_a_1453_ = v_a_1571_;
goto v___jp_1452_;
}
}
else
{
lean_object* v_a_1572_; 
lean_del_object(v___x_1484_);
lean_dec(v_cwd_1482_);
lean_dec_ref(v_tmpfsPaths_1480_);
lean_dec_ref(v_protectedPaths_1479_);
lean_dec_ref(v_writablePaths_1478_);
lean_dec_ref(v_readablePaths_1477_);
lean_dec_ref(v_envOverride_1476_);
lean_dec_ref(v_envPass_1475_);
lean_dec_ref(v_args_1474_);
lean_dec_ref(v___x_1445_);
lean_dec_ref(v_tmp_1442_);
lean_dec_ref(v_home_1440_);
lean_dec(v_a_1437_);
lean_dec_ref(v_path_1433_);
lean_dec_ref(v_k_1387_);
lean_dec_ref(v_projectDir_1385_);
lean_dec_ref(v_envBin_1384_);
v_a_1572_ = lean_ctor_get(v___x_1486_, 0);
lean_inc(v_a_1572_);
lean_dec_ref_known(v___x_1486_, 1);
v_a_1453_ = v_a_1572_;
goto v___jp_1452_;
}
}
}
else
{
lean_object* v_a_1574_; 
lean_dec_ref(v___x_1445_);
lean_dec_ref(v_tmp_1442_);
lean_dec_ref(v_home_1440_);
lean_dec(v_a_1437_);
lean_dec_ref(v_path_1433_);
lean_dec_ref(v_k_1387_);
lean_dec_ref(v_spawnArgs_1386_);
lean_dec_ref(v_projectDir_1385_);
lean_dec_ref(v_envBin_1384_);
v_a_1574_ = lean_ctor_get(v___x_1472_, 0);
lean_inc(v_a_1574_);
lean_dec_ref_known(v___x_1472_, 1);
v_a_1453_ = v_a_1574_;
goto v___jp_1452_;
}
}
else
{
lean_object* v_a_1575_; 
lean_dec_ref(v___x_1445_);
lean_dec_ref(v_tmp_1442_);
lean_dec_ref(v_home_1440_);
lean_dec(v_a_1437_);
lean_dec_ref(v_path_1433_);
lean_dec_ref(v_k_1387_);
lean_dec_ref(v_spawnArgs_1386_);
lean_dec_ref(v_projectDir_1385_);
lean_dec_ref(v_envBin_1384_);
v_a_1575_ = lean_ctor_get(v___x_1471_, 0);
lean_inc(v_a_1575_);
lean_dec_ref_known(v___x_1471_, 1);
v_a_1453_ = v_a_1575_;
goto v___jp_1452_;
}
v___jp_1452_:
{
lean_object* v___x_1454_; 
v___x_1454_ = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___lam__2(v_invocation_1438_, v___x_1451_, v___x_1450_);
if (lean_obj_tag(v___x_1454_) == 0)
{
lean_object* v___x_1456_; uint8_t v_isShared_1457_; uint8_t v_isSharedCheck_1461_; 
v_isSharedCheck_1461_ = !lean_is_exclusive(v___x_1454_);
if (v_isSharedCheck_1461_ == 0)
{
lean_object* v_unused_1462_; 
v_unused_1462_ = lean_ctor_get(v___x_1454_, 0);
lean_dec(v_unused_1462_);
v___x_1456_ = v___x_1454_;
v_isShared_1457_ = v_isSharedCheck_1461_;
goto v_resetjp_1455_;
}
else
{
lean_dec(v___x_1454_);
v___x_1456_ = lean_box(0);
v_isShared_1457_ = v_isSharedCheck_1461_;
goto v_resetjp_1455_;
}
v_resetjp_1455_:
{
lean_object* v___x_1459_; 
if (v_isShared_1457_ == 0)
{
lean_ctor_set_tag(v___x_1456_, 1);
lean_ctor_set(v___x_1456_, 0, v_a_1453_);
v___x_1459_ = v___x_1456_;
goto v_reusejp_1458_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v_a_1453_);
v___x_1459_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1458_;
}
v_reusejp_1458_:
{
return v___x_1459_;
}
}
}
else
{
lean_object* v_a_1463_; lean_object* v___x_1465_; uint8_t v_isShared_1466_; uint8_t v_isSharedCheck_1470_; 
lean_dec(v_a_1453_);
v_a_1463_ = lean_ctor_get(v___x_1454_, 0);
v_isSharedCheck_1470_ = !lean_is_exclusive(v___x_1454_);
if (v_isSharedCheck_1470_ == 0)
{
v___x_1465_ = v___x_1454_;
v_isShared_1466_ = v_isSharedCheck_1470_;
goto v_resetjp_1464_;
}
else
{
lean_inc(v_a_1463_);
lean_dec(v___x_1454_);
v___x_1465_ = lean_box(0);
v_isShared_1466_ = v_isSharedCheck_1470_;
goto v_resetjp_1464_;
}
v_resetjp_1464_:
{
lean_object* v___x_1468_; 
if (v_isShared_1466_ == 0)
{
v___x_1468_ = v___x_1465_;
goto v_reusejp_1467_;
}
else
{
lean_object* v_reuseFailAlloc_1469_; 
v_reuseFailAlloc_1469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1469_, 0, v_a_1463_);
v___x_1468_ = v_reuseFailAlloc_1469_;
goto v_reusejp_1467_;
}
v_reusejp_1467_:
{
return v___x_1468_;
}
}
}
}
}
else
{
lean_object* v_a_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1583_; 
lean_dec_ref(v_path_1433_);
lean_dec_ref(v_k_1387_);
lean_dec_ref(v_spawnArgs_1386_);
lean_dec_ref(v_projectDir_1385_);
lean_dec_ref(v_envBin_1384_);
v_a_1576_ = lean_ctor_get(v___x_1436_, 0);
v_isSharedCheck_1583_ = !lean_is_exclusive(v___x_1436_);
if (v_isSharedCheck_1583_ == 0)
{
v___x_1578_ = v___x_1436_;
v_isShared_1579_ = v_isSharedCheck_1583_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_a_1576_);
lean_dec(v___x_1436_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1583_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
lean_object* v___x_1581_; 
if (v_isShared_1579_ == 0)
{
v___x_1581_ = v___x_1578_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v_a_1576_);
v___x_1581_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
return v___x_1581_;
}
}
}
}
else
{
lean_object* v_a_1584_; lean_object* v___x_1586_; uint8_t v_isShared_1587_; uint8_t v_isSharedCheck_1591_; 
lean_dec_ref(v_path_1433_);
lean_dec_ref(v_k_1387_);
lean_dec_ref(v_spawnArgs_1386_);
lean_dec_ref(v_projectDir_1385_);
lean_dec_ref(v_envBin_1384_);
v_a_1584_ = lean_ctor_get(v___x_1434_, 0);
v_isSharedCheck_1591_ = !lean_is_exclusive(v___x_1434_);
if (v_isSharedCheck_1591_ == 0)
{
v___x_1586_ = v___x_1434_;
v_isShared_1587_ = v_isSharedCheck_1591_;
goto v_resetjp_1585_;
}
else
{
lean_inc(v_a_1584_);
lean_dec(v___x_1434_);
v___x_1586_ = lean_box(0);
v_isShared_1587_ = v_isSharedCheck_1591_;
goto v_resetjp_1585_;
}
v_resetjp_1585_:
{
lean_object* v___x_1589_; 
if (v_isShared_1587_ == 0)
{
v___x_1589_ = v___x_1586_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1590_; 
v_reuseFailAlloc_1590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1590_, 0, v_a_1584_);
v___x_1589_ = v_reuseFailAlloc_1590_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
return v___x_1589_;
}
}
}
}
}
}
else
{
lean_object* v_a_1592_; lean_object* v___x_1594_; uint8_t v_isShared_1595_; uint8_t v_isSharedCheck_1599_; 
lean_dec_ref(v_k_1387_);
lean_dec_ref(v_spawnArgs_1386_);
lean_dec_ref(v_projectDir_1385_);
lean_dec_ref(v_envBin_1384_);
lean_dec(v_sandbox_1383_);
v_a_1592_ = lean_ctor_get(v___x_1389_, 0);
v_isSharedCheck_1599_ = !lean_is_exclusive(v___x_1389_);
if (v_isSharedCheck_1599_ == 0)
{
v___x_1594_ = v___x_1389_;
v_isShared_1595_ = v_isSharedCheck_1599_;
goto v_resetjp_1593_;
}
else
{
lean_inc(v_a_1592_);
lean_dec(v___x_1389_);
v___x_1594_ = lean_box(0);
v_isShared_1595_ = v_isSharedCheck_1599_;
goto v_resetjp_1593_;
}
v_resetjp_1593_:
{
lean_object* v___x_1597_; 
if (v_isShared_1595_ == 0)
{
v___x_1597_ = v___x_1594_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v_a_1592_);
v___x_1597_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
return v___x_1597_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg___boxed(lean_object* v_sandbox_1600_, lean_object* v_envBin_1601_, lean_object* v_projectDir_1602_, lean_object* v_spawnArgs_1603_, lean_object* v_k_1604_, lean_object* v___y_1605_){
_start:
{
lean_object* v_res_1606_; 
v_res_1606_ = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg(v_sandbox_1600_, v_envBin_1601_, v_projectDir_1602_, v_spawnArgs_1603_, v_k_1604_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn(lean_object* v_s_1608_, lean_object* v_req_1609_, lean_object* v_args_1610_, uint8_t v_resolves_1611_, uint8_t v_writesProject_1612_, uint8_t v_stdout_1613_){
_start:
{
lean_object* v_sandbox_1615_; lean_object* v_envBin_1616_; lean_object* v_projectDir_1617_; lean_object* v_manifest_1618_; lean_object* v_toolchainFile_1619_; lean_object* v_cwd_1620_; lean_object* v_env_1621_; lean_object* v_readablePaths_1622_; lean_object* v_cache_x3f_1623_; lean_object* v_forbidden_1624_; lean_object* v___x_1625_; lean_object* v___f_1626_; lean_object* v___y_1628_; lean_object* v___y_1629_; lean_object* v___y_1630_; lean_object* v___y_1631_; lean_object* v___y_1632_; lean_object* v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1639_; lean_object* v___y_1640_; lean_object* v___y_1641_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v___x_1649_; lean_object* v_gitDir_1650_; uint8_t v___y_1652_; lean_object* v___y_1653_; lean_object* v___y_1654_; lean_object* v___y_1655_; lean_object* v___y_1656_; lean_object* v___y_1657_; uint8_t v___y_1663_; lean_object* v___y_1664_; lean_object* v___y_1665_; lean_object* v___y_1666_; lean_object* v___y_1667_; lean_object* v___y_1668_; lean_object* v___y_1669_; uint8_t v___y_1677_; lean_object* v___y_1678_; lean_object* v___y_1679_; lean_object* v___y_1680_; lean_object* v___y_1681_; lean_object* v___y_1682_; uint8_t v___x_1688_; lean_object* v___y_1690_; 
v_sandbox_1615_ = lean_ctor_get(v_s_1608_, 0);
lean_inc(v_sandbox_1615_);
v_envBin_1616_ = lean_ctor_get(v_s_1608_, 1);
lean_inc_ref(v_envBin_1616_);
v_projectDir_1617_ = lean_ctor_get(v_s_1608_, 2);
lean_inc_ref_n(v_projectDir_1617_, 2);
v_manifest_1618_ = lean_ctor_get(v_s_1608_, 3);
lean_inc_ref(v_manifest_1618_);
v_toolchainFile_1619_ = lean_ctor_get(v_s_1608_, 4);
lean_inc_ref(v_toolchainFile_1619_);
v_cwd_1620_ = lean_ctor_get(v_s_1608_, 5);
lean_inc_ref(v_cwd_1620_);
v_env_1621_ = lean_ctor_get(v_s_1608_, 6);
lean_inc_ref(v_env_1621_);
v_readablePaths_1622_ = lean_ctor_get(v_s_1608_, 7);
lean_inc_ref(v_readablePaths_1622_);
v_cache_x3f_1623_ = lean_ctor_get(v_s_1608_, 8);
lean_inc(v_cache_x3f_1623_);
v_forbidden_1624_ = lean_ctor_get(v_s_1608_, 9);
lean_inc_ref(v_forbidden_1624_);
lean_dec_ref(v_s_1608_);
v___x_1625_ = lean_box(v_stdout_1613_);
v___f_1626_ = lean_alloc_closure((void*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1626_, 0, v___x_1625_);
v___x_1649_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___closed__0));
v_gitDir_1650_ = l_Lake_joinRelative(v_projectDir_1617_, v___x_1649_);
v___x_1688_ = l_System_FilePath_pathExists(v_toolchainFile_1619_);
if (v_resolves_1611_ == 0)
{
lean_dec_ref(v_toolchainFile_1619_);
goto v___jp_1705_;
}
else
{
if (v___x_1688_ == 0)
{
lean_dec_ref(v_toolchainFile_1619_);
goto v___jp_1705_;
}
else
{
lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; 
v___x_1707_ = lean_unsigned_to_nat(1u);
v___x_1708_ = lean_mk_empty_array_with_capacity(v___x_1707_);
v___x_1709_ = lean_array_push(v___x_1708_, v_toolchainFile_1619_);
v___y_1690_ = v___x_1709_;
goto v___jp_1689_;
}
}
v___jp_1627_:
{
lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; 
v___x_1633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1633_, 0, v_cwd_1620_);
lean_inc_ref(v___y_1629_);
v___x_1634_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v___x_1634_, 0, v___y_1630_);
lean_ctor_set(v___x_1634_, 1, v_args_1610_);
lean_ctor_set(v___x_1634_, 2, v___y_1629_);
lean_ctor_set(v___x_1634_, 3, v_env_1621_);
lean_ctor_set(v___x_1634_, 4, v_readablePaths_1622_);
lean_ctor_set(v___x_1634_, 5, v___y_1631_);
lean_ctor_set(v___x_1634_, 6, v___y_1628_);
lean_ctor_set(v___x_1634_, 7, v___y_1632_);
lean_ctor_set(v___x_1634_, 8, v___x_1633_);
lean_ctor_set_uint8(v___x_1634_, sizeof(void*)*9, v_resolves_1611_);
v___x_1635_ = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg(v_sandbox_1615_, v_envBin_1616_, v_projectDir_1617_, v___x_1634_, v___f_1626_);
return v___x_1635_;
}
v___jp_1636_:
{
if (v_resolves_1611_ == 0)
{
v___y_1628_ = v___y_1641_;
v___y_1629_ = v___y_1638_;
v___y_1630_ = v___y_1637_;
v___y_1631_ = v___y_1640_;
v___y_1632_ = v_forbidden_1624_;
goto v___jp_1627_;
}
else
{
lean_object* v___x_1642_; 
lean_dec_ref(v_forbidden_1624_);
v___x_1642_ = lean_mk_empty_array_with_capacity(v___y_1639_);
v___y_1628_ = v___y_1641_;
v___y_1629_ = v___y_1638_;
v___y_1630_ = v___y_1637_;
v___y_1631_ = v___y_1640_;
v___y_1632_ = v___x_1642_;
goto v___jp_1627_;
}
}
v___jp_1643_:
{
lean_object* v___x_1648_; 
v___x_1648_ = lean_mk_empty_array_with_capacity(v___y_1647_);
v___y_1637_ = v___y_1645_;
v___y_1638_ = v___y_1644_;
v___y_1639_ = v___y_1647_;
v___y_1640_ = v___y_1646_;
v___y_1641_ = v___x_1648_;
goto v___jp_1636_;
}
v___jp_1651_:
{
lean_object* v___x_1658_; 
v___x_1658_ = l_Array_append___redArg(v___y_1655_, v___y_1657_);
lean_dec_ref(v___y_1657_);
if (v_writesProject_1612_ == 0)
{
lean_dec_ref(v_gitDir_1650_);
v___y_1644_ = v___y_1653_;
v___y_1645_ = v___y_1654_;
v___y_1646_ = v___x_1658_;
v___y_1647_ = v___y_1656_;
goto v___jp_1643_;
}
else
{
if (v___y_1652_ == 0)
{
lean_dec_ref(v_gitDir_1650_);
v___y_1644_ = v___y_1653_;
v___y_1645_ = v___y_1654_;
v___y_1646_ = v___x_1658_;
v___y_1647_ = v___y_1656_;
goto v___jp_1643_;
}
else
{
lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; 
v___x_1659_ = lean_unsigned_to_nat(1u);
v___x_1660_ = lean_mk_empty_array_with_capacity(v___x_1659_);
v___x_1661_ = lean_array_push(v___x_1660_, v_gitDir_1650_);
v___y_1637_ = v___y_1654_;
v___y_1638_ = v___y_1653_;
v___y_1639_ = v___y_1656_;
v___y_1640_ = v___x_1658_;
v___y_1641_ = v___x_1661_;
goto v___jp_1636_;
}
}
}
v___jp_1662_:
{
lean_object* v___x_1670_; 
v___x_1670_ = l_Array_append___redArg(v___y_1667_, v___y_1669_);
lean_dec_ref(v___y_1669_);
if (v_resolves_1611_ == 0)
{
lean_object* v___x_1671_; 
lean_dec_ref(v___y_1668_);
lean_dec_ref(v_manifest_1618_);
v___x_1671_ = lean_mk_empty_array_with_capacity(v___y_1666_);
v___y_1652_ = v___y_1663_;
v___y_1653_ = v___y_1665_;
v___y_1654_ = v___y_1664_;
v___y_1655_ = v___x_1670_;
v___y_1656_ = v___y_1666_;
v___y_1657_ = v___x_1671_;
goto v___jp_1651_;
}
else
{
lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; 
v___x_1672_ = lean_unsigned_to_nat(1u);
v___x_1673_ = lean_mk_empty_array_with_capacity(v___x_1672_);
v___x_1674_ = lean_array_push(v___x_1673_, v_manifest_1618_);
v___x_1675_ = l_Array_append___redArg(v___x_1674_, v___y_1668_);
lean_dec_ref(v___y_1668_);
v___y_1652_ = v___y_1663_;
v___y_1653_ = v___y_1665_;
v___y_1654_ = v___y_1664_;
v___y_1655_ = v___x_1670_;
v___y_1656_ = v___y_1666_;
v___y_1657_ = v___x_1675_;
goto v___jp_1651_;
}
}
v___jp_1676_:
{
if (lean_obj_tag(v_cache_x3f_1623_) == 0)
{
lean_object* v___x_1683_; 
v___x_1683_ = lean_mk_empty_array_with_capacity(v___y_1680_);
v___y_1663_ = v___y_1677_;
v___y_1664_ = v___y_1679_;
v___y_1665_ = v___y_1678_;
v___y_1666_ = v___y_1680_;
v___y_1667_ = v___y_1682_;
v___y_1668_ = v___y_1681_;
v___y_1669_ = v___x_1683_;
goto v___jp_1662_;
}
else
{
lean_object* v_val_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; 
v_val_1684_ = lean_ctor_get(v_cache_x3f_1623_, 0);
lean_inc(v_val_1684_);
lean_dec_ref_known(v_cache_x3f_1623_, 1);
v___x_1685_ = lean_unsigned_to_nat(1u);
v___x_1686_ = lean_mk_empty_array_with_capacity(v___x_1685_);
v___x_1687_ = lean_array_push(v___x_1686_, v_val_1684_);
v___y_1663_ = v___y_1677_;
v___y_1664_ = v___y_1679_;
v___y_1665_ = v___y_1678_;
v___y_1666_ = v___y_1680_;
v___y_1667_ = v___y_1682_;
v___y_1668_ = v___y_1681_;
v___y_1669_ = v___x_1687_;
goto v___jp_1662_;
}
}
v___jp_1689_:
{
uint8_t v___x_1691_; lean_object* v_lakeEnv_1692_; lean_object* v_lake_1693_; lean_object* v_lake_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; 
v___x_1691_ = l_System_FilePath_pathExists(v_gitDir_1650_);
v_lakeEnv_1692_ = lean_ctor_get(v_req_1609_, 4);
lean_inc_ref(v_lakeEnv_1692_);
lean_dec_ref(v_req_1609_);
v_lake_1693_ = lean_ctor_get(v_lakeEnv_1692_, 0);
lean_inc_ref(v_lake_1693_);
lean_dec_ref(v_lakeEnv_1692_);
v_lake_1694_ = lean_ctor_get(v_lake_1693_, 5);
lean_inc_ref(v_lake_1694_);
lean_dec_ref(v_lake_1693_);
v___x_1695_ = lean_unsigned_to_nat(0u);
v___x_1696_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__1));
if (v_writesProject_1612_ == 0)
{
lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; 
v___x_1697_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__0));
lean_inc_ref(v_projectDir_1617_);
v___x_1698_ = l_Lake_joinRelative(v_projectDir_1617_, v___x_1697_);
v___x_1699_ = lean_unsigned_to_nat(1u);
v___x_1700_ = lean_mk_empty_array_with_capacity(v___x_1699_);
v___x_1701_ = lean_array_push(v___x_1700_, v___x_1698_);
v___y_1677_ = v___x_1691_;
v___y_1678_ = v___x_1696_;
v___y_1679_ = v_lake_1694_;
v___y_1680_ = v___x_1695_;
v___y_1681_ = v___y_1690_;
v___y_1682_ = v___x_1701_;
goto v___jp_1676_;
}
else
{
lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; 
v___x_1702_ = lean_unsigned_to_nat(1u);
v___x_1703_ = lean_mk_empty_array_with_capacity(v___x_1702_);
lean_inc_ref(v_projectDir_1617_);
v___x_1704_ = lean_array_push(v___x_1703_, v_projectDir_1617_);
v___y_1677_ = v___x_1691_;
v___y_1678_ = v___x_1696_;
v___y_1679_ = v_lake_1694_;
v___y_1680_ = v___x_1695_;
v___y_1681_ = v___y_1690_;
v___y_1682_ = v___x_1704_;
goto v___jp_1676_;
}
}
v___jp_1705_:
{
lean_object* v___x_1706_; 
v___x_1706_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest___closed__1));
v___y_1690_ = v___x_1706_;
goto v___jp_1689_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___boxed(lean_object* v_s_1710_, lean_object* v_req_1711_, lean_object* v_args_1712_, lean_object* v_resolves_1713_, lean_object* v_writesProject_1714_, lean_object* v_stdout_1715_, lean_object* v_a_1716_){
_start:
{
uint8_t v_resolves_boxed_1717_; uint8_t v_writesProject_boxed_1718_; uint8_t v_stdout_boxed_1719_; lean_object* v_res_1720_; 
v_resolves_boxed_1717_ = lean_unbox(v_resolves_1713_);
v_writesProject_boxed_1718_ = lean_unbox(v_writesProject_1714_);
v_stdout_boxed_1719_ = lean_unbox(v_stdout_1715_);
v_res_1720_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn(v_s_1710_, v_req_1711_, v_args_1712_, v_resolves_boxed_1717_, v_writesProject_boxed_1718_, v_stdout_boxed_1719_);
return v_res_1720_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0(lean_object* v_00_u03b1_1721_, lean_object* v_sandbox_1722_, lean_object* v_envBin_1723_, lean_object* v_projectDir_1724_, lean_object* v_spawnArgs_1725_, lean_object* v_k_1726_){
_start:
{
lean_object* v___x_1728_; 
v___x_1728_ = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___redArg(v_sandbox_1722_, v_envBin_1723_, v_projectDir_1724_, v_spawnArgs_1725_, v_k_1726_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0___boxed(lean_object* v_00_u03b1_1729_, lean_object* v_sandbox_1730_, lean_object* v_envBin_1731_, lean_object* v_projectDir_1732_, lean_object* v_spawnArgs_1733_, lean_object* v_k_1734_, lean_object* v___y_1735_){
_start:
{
lean_object* v_res_1736_; 
v_res_1736_ = l_Lake_Check_withSandboxInvocation___at___00__private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn_spec__0(v_00_u03b1_1729_, v_sandbox_1730_, v_envBin_1731_, v_projectDir_1732_, v_spawnArgs_1733_, v_k_1734_);
return v_res_1736_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolving(lean_object* v_s_1737_, lean_object* v_req_1738_, lean_object* v_x_1739_){
_start:
{
lean_object* v_manifest_1741_; lean_object* v_toolchainFile_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; 
v_manifest_1741_ = lean_ctor_get(v_s_1737_, 3);
lean_inc_ref(v_manifest_1741_);
v_toolchainFile_1742_ = lean_ctor_get(v_s_1737_, 4);
lean_inc_ref(v_toolchainFile_1742_);
lean_dec_ref(v_s_1737_);
v___x_1743_ = lean_alloc_closure((void*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withManifest___boxed), 4, 3);
lean_closure_set(v___x_1743_, 0, lean_box(0));
lean_closure_set(v___x_1743_, 1, v_manifest_1741_);
lean_closure_set(v___x_1743_, 2, v_x_1739_);
v___x_1744_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_withToolchain(v_req_1738_, v_toolchainFile_1742_, v___x_1743_);
lean_dec_ref(v_toolchainFile_1742_);
return v___x_1744_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolving___boxed(lean_object* v_s_1745_, lean_object* v_req_1746_, lean_object* v_x_1747_, lean_object* v_a_1748_){
_start:
{
lean_object* v_res_1749_; 
v_res_1749_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolving(v_s_1745_, v_req_1746_, v_x_1747_);
return v_res_1749_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve(lean_object* v_s_1758_, lean_object* v_req_1759_){
_start:
{
lean_object* v_loadArgs_1761_; lean_object* v___x_1762_; lean_object* v_args_1763_; uint8_t v___x_1764_; uint8_t v___x_1765_; uint8_t v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; 
v_loadArgs_1761_ = lean_ctor_get(v_req_1759_, 1);
v___x_1762_ = ((lean_object*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___closed__2));
lean_inc_ref(v_loadArgs_1761_);
v_args_1763_ = l_Array_append___redArg(v_loadArgs_1761_, v___x_1762_);
v___x_1764_ = 1;
v___x_1765_ = 0;
v___x_1766_ = 2;
v___x_1767_ = lean_box(v___x_1764_);
v___x_1768_ = lean_box(v___x_1765_);
v___x_1769_ = lean_box(v___x_1766_);
lean_inc_ref(v_req_1759_);
lean_inc_ref(v_s_1758_);
v___x_1770_ = lean_alloc_closure((void*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___boxed), 7, 6);
lean_closure_set(v___x_1770_, 0, v_s_1758_);
lean_closure_set(v___x_1770_, 1, v_req_1759_);
lean_closure_set(v___x_1770_, 2, v_args_1763_);
lean_closure_set(v___x_1770_, 3, v___x_1767_);
lean_closure_set(v___x_1770_, 4, v___x_1768_);
lean_closure_set(v___x_1770_, 5, v___x_1769_);
v___x_1771_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolving(v_s_1758_, v_req_1759_, v___x_1770_);
return v___x_1771_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve___boxed(lean_object* v_s_1772_, lean_object* v_req_1773_, lean_object* v_a_1774_){
_start:
{
lean_object* v_res_1775_; 
v_res_1775_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve(v_s_1772_, v_req_1773_);
return v_res_1775_;
}
}
LEAN_EXPORT lean_object* l_Lake_Sandbox_run(lean_object* v_req_1776_){
_start:
{
lean_object* v___x_1778_; 
lean_inc_ref(v_req_1776_);
v___x_1778_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_ofRequest(v_req_1776_);
if (lean_obj_tag(v___x_1778_) == 0)
{
lean_object* v_policy_1779_; uint8_t v_resolves_1780_; 
v_policy_1779_ = lean_ctor_get(v_req_1776_, 5);
v_resolves_1780_ = lean_ctor_get_uint8(v_policy_1779_, 0);
if (v_resolves_1780_ == 0)
{
lean_object* v_a_1781_; lean_object* v_args_1782_; uint8_t v_writesProject_1783_; uint8_t v_toleratesUnresolved_1784_; lean_object* v___x_1785_; 
v_a_1781_ = lean_ctor_get(v___x_1778_, 0);
lean_inc_n(v_a_1781_, 2);
lean_dec_ref_known(v___x_1778_, 1);
v_args_1782_ = lean_ctor_get(v_req_1776_, 0);
lean_inc_ref(v_args_1782_);
v_writesProject_1783_ = lean_ctor_get_uint8(v_policy_1779_, 1);
v_toleratesUnresolved_1784_ = lean_ctor_get_uint8(v_policy_1779_, 2);
lean_inc_ref(v_req_1776_);
v___x_1785_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolve(v_a_1781_, v_req_1776_);
if (lean_obj_tag(v___x_1785_) == 0)
{
lean_object* v_a_1786_; uint8_t v___y_1788_; uint32_t v___x_1791_; uint32_t v___x_1792_; uint8_t v___x_1793_; 
v_a_1786_ = lean_ctor_get(v___x_1785_, 0);
v___x_1791_ = 0;
v___x_1792_ = lean_unbox_uint32(v_a_1786_);
v___x_1793_ = lean_uint32_dec_eq(v___x_1792_, v___x_1791_);
if (v___x_1793_ == 0)
{
if (v_toleratesUnresolved_1784_ == 0)
{
lean_dec_ref(v_args_1782_);
lean_dec(v_a_1781_);
lean_dec_ref(v_req_1776_);
return v___x_1785_;
}
else
{
lean_dec_ref_known(v___x_1785_, 1);
v___y_1788_ = v_resolves_1780_;
goto v___jp_1787_;
}
}
else
{
lean_dec_ref_known(v___x_1785_, 1);
v___y_1788_ = v_resolves_1780_;
goto v___jp_1787_;
}
v___jp_1787_:
{
uint8_t v___x_1789_; lean_object* v___x_1790_; 
v___x_1789_ = 1;
v___x_1790_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn(v_a_1781_, v_req_1776_, v_args_1782_, v___y_1788_, v_writesProject_1783_, v___x_1789_);
return v___x_1790_;
}
}
else
{
lean_dec_ref(v_args_1782_);
lean_dec(v_a_1781_);
lean_dec_ref(v_req_1776_);
return v___x_1785_;
}
}
else
{
lean_object* v_a_1794_; lean_object* v_args_1795_; uint8_t v_writesProject_1796_; uint8_t v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; 
v_a_1794_ = lean_ctor_get(v___x_1778_, 0);
lean_inc_n(v_a_1794_, 2);
lean_dec_ref_known(v___x_1778_, 1);
v_args_1795_ = lean_ctor_get(v_req_1776_, 0);
v_writesProject_1796_ = lean_ctor_get_uint8(v_policy_1779_, 1);
v___x_1797_ = 1;
v___x_1798_ = lean_box(v_resolves_1780_);
v___x_1799_ = lean_box(v_writesProject_1796_);
v___x_1800_ = lean_box(v___x_1797_);
lean_inc_ref(v_args_1795_);
lean_inc_ref(v_req_1776_);
v___x_1801_ = lean_alloc_closure((void*)(l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_spawn___boxed), 7, 6);
lean_closure_set(v___x_1801_, 0, v_a_1794_);
lean_closure_set(v___x_1801_, 1, v_req_1776_);
lean_closure_set(v___x_1801_, 2, v_args_1795_);
lean_closure_set(v___x_1801_, 3, v___x_1798_);
lean_closure_set(v___x_1801_, 4, v___x_1799_);
lean_closure_set(v___x_1801_, 5, v___x_1800_);
v___x_1802_ = l___private_Lake_CLI_Sandbox_0__Lake_Sandbox_Setup_resolving(v_a_1794_, v_req_1776_, v___x_1801_);
return v___x_1802_;
}
}
else
{
lean_object* v_a_1803_; lean_object* v___x_1805_; uint8_t v_isShared_1806_; uint8_t v_isSharedCheck_1810_; 
lean_dec_ref(v_req_1776_);
v_a_1803_ = lean_ctor_get(v___x_1778_, 0);
v_isSharedCheck_1810_ = !lean_is_exclusive(v___x_1778_);
if (v_isSharedCheck_1810_ == 0)
{
v___x_1805_ = v___x_1778_;
v_isShared_1806_ = v_isSharedCheck_1810_;
goto v_resetjp_1804_;
}
else
{
lean_inc(v_a_1803_);
lean_dec(v___x_1778_);
v___x_1805_ = lean_box(0);
v_isShared_1806_ = v_isSharedCheck_1810_;
goto v_resetjp_1804_;
}
v_resetjp_1804_:
{
lean_object* v___x_1808_; 
if (v_isShared_1806_ == 0)
{
v___x_1808_ = v___x_1805_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1809_; 
v_reuseFailAlloc_1809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1809_, 0, v_a_1803_);
v___x_1808_ = v_reuseFailAlloc_1809_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
return v___x_1808_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Sandbox_run___boxed(lean_object* v_req_1811_, lean_object* v_a_1812_){
_start:
{
lean_object* v_res_1813_; 
v_res_1813_ = l_Lake_Sandbox_run(v_req_1811_);
return v_res_1813_;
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
