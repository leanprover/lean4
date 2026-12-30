// Lean compiler output
// Module: Lean.Shell
// Imports: import Lean.Elab.Frontend import Lean.Elab.ParseImportsFast import Lean.Server.Watchdog import Lean.Server.FileWorker import Lean.Compiler.LCNF.EmitC import Init.System.Platform import Init.Data.String.Lossy import Lean.Compiler.Options import Std.Async.Process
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
extern lean_object* l_Lean_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_instToStringString___lam__0___boxed(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_eprint___redArg(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_io_get_num_heartbeats();
lean_object* lean_st_mk_ref(lean_object*);
extern lean_object* l_Lean_maxRecDepth;
struct lean_results_1 l_Lean_Compiler_LCNF_emitC(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* lean_io_prim_handle_write(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_toString(lean_object*);
struct lean_results_1 l_Lean_InternalExceptionId_getName(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
extern lean_object* l_Lean_inheritedTraceOptions;
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_get_stderr();
uint32_t lean_internal_get_hardware_concurrency(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_String_Slice_toName(lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_getOptionDecls();
struct lean_results_1 l_Lean_Language_Lean_setOption(lean_object*, lean_object*, lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
extern lean_object* l_Lean_version_specialDesc;
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_versionStringCore;
extern uint8_t l_Lean_version_isRelease;
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_uv_os_getpid();
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
uint8_t l_System_FilePath_pathExists(lean_object*);
lean_object* lean_io_remove_file(lean_object*);
lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);
lean_object* lean_io_prim_handle_flush(lean_object*);
lean_object* lean_io_rename(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_IO_FS_Stream_putStrLn(lean_object*, lean_object*);
extern lean_object* l_Lean_githash;
extern lean_object* l_System_Platform_target;
lean_object* lean_get_stdout();
lean_object* l_String_toName(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_load_dynlib(lean_object*);
lean_object* lean_load_plugin(lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* lean_string_slice_to_nat(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint32_t lean_uint32_of_nat(lean_object*);
extern lean_object* l_Lean_Compiler_compiler_postponeCompile;
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
extern lean_object* l_System_Platform_numBits;
lean_object* lean_nat_pow(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_internal_has_llvm_backend(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint32_t lean_uint32_add(uint32_t, uint32_t);
extern lean_object* l_Lean_Options_empty;
extern lean_object* l_Lean_instInhabitedFileMap_default;
lean_object* l_Lean_Core_getMaxHeartbeats(lean_object*);
extern lean_object* l_Lean_firstFrontendMacroScope;
extern lean_object* l_Lean_NameSet_empty;
struct lean_results_1 l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_printImportsJson(lean_object*);
lean_object* lean_io_exit(uint8_t, uint32_t);
lean_object* lean_display_cumulative_profiling_times();
lean_object* l_Lean_Options_mergeBy(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_runFrontend(lean_object*, lean_object*, lean_object*, lean_object*, uint32_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_moduleNameOfFileName(lean_object*, lean_object*);
struct lean_results_1 l_Lean_ModuleSetup_load(lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
uint8_t l_String_Slice_beq(lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_printImportSrcs(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_printImports(lean_object*, lean_object*);
struct lean_results_1 l_IO_FS_readBinFile(lean_object*);
lean_object* lean_get_stdin();
struct lean_results_1 l_IO_FS_Stream_readBinToEnd(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* lean_array_mk(lean_object*);
struct lean_results_1 l_IO_FS_Stream_lines(lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_Server_Watchdog_watchdogMain(lean_object*);
struct lean_results_1 l_Lean_Server_FileWorker_workerMain(lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_mul(size_t, size_t);
size_t lean_usize_shift_left(size_t, size_t);
struct lean_results_1 l_Lean_getBuildDir();
struct lean_results_1 l_Lean_getLibDir(lean_object*);
uint32_t lean_eval_main(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_runMain___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_init_llvm();
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_initLLVM___boxed(lean_object*);
lean_object* lean_emit_llvm(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_emitLLVM___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_internal_has_address_sanitizer(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_hasAddressSanitizer___boxed(lean_object*);
uint8_t lean_internal_is_multi_thread(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_isMultiThread___boxed(lean_object*);
uint8_t lean_internal_is_debug(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_isDebug___boxed(lean_object*);
lean_object* lean_internal_get_build_type(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_getBuildType___boxed(lean_object*);
lean_object* lean_internal_get_default_max_memory(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_getDefaultMaxMemory___boxed(lean_object*);
lean_object* lean_internal_set_max_memory(size_t);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_setMaxMemory___boxed(lean_object*, lean_object*);
lean_object* lean_internal_get_default_max_heartbeat(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_getDefaultMaxHeartbeat___boxed(lean_object*);
lean_object* lean_internal_set_max_heartbeat(size_t);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_setMaxHeartbeat___boxed(lean_object*, lean_object*);
uint8_t lean_internal_get_default_verbose(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_getDefaultVerbose___boxed(lean_object*);
lean_object* lean_internal_set_exit_on_panic(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_setExitOnPanic___boxed(lean_object*, lean_object*);
lean_object* lean_internal_set_thread_stack_size(size_t);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_setThreadStackSize___boxed(lean_object*, lean_object*);
lean_object* lean_internal_enable_debug(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_enableDebug___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Shell_0__Lean_shortVersionString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Shell_0__Lean_shortVersionString___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shortVersionString___closed__0_value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_shortVersionString___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lean_Shell_0__Lean_shortVersionString___closed__1;
static const lean_string_object l___private_Lean_Shell_0__Lean_shortVersionString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l___private_Lean_Shell_0__Lean_shortVersionString___closed__2 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shortVersionString___closed__2_value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_shortVersionString___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_shortVersionString___closed__3;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_shortVersionString___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_shortVersionString___closed__4;
static const lean_string_object l___private_Lean_Shell_0__Lean_shortVersionString___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "-pre"};
static const lean_object* l___private_Lean_Shell_0__Lean_shortVersionString___closed__5 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shortVersionString___closed__5_value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_shortVersionString___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_shortVersionString___closed__6;
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_shortVersionString;
static const lean_string_object l___private_Lean_Shell_0__Lean_versionHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean (version "};
static const lean_object* l___private_Lean_Shell_0__Lean_versionHeader___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_versionHeader___closed__0_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_versionHeader___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l___private_Lean_Shell_0__Lean_versionHeader___closed__1 = (const lean_object*)&l___private_Lean_Shell_0__Lean_versionHeader___closed__1_value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_versionHeader___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_versionHeader___closed__2;
static const lean_string_object l___private_Lean_Shell_0__Lean_versionHeader___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Shell_0__Lean_versionHeader___closed__3 = (const lean_object*)&l___private_Lean_Shell_0__Lean_versionHeader___closed__3_value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_versionHeader___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lean_Shell_0__Lean_versionHeader___closed__4;
static const lean_string_object l___private_Lean_Shell_0__Lean_versionHeader___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ", commit "};
static const lean_object* l___private_Lean_Shell_0__Lean_versionHeader___closed__5 = (const lean_object*)&l___private_Lean_Shell_0__Lean_versionHeader___closed__5_value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_versionHeader___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lean_Shell_0__Lean_versionHeader___closed__6;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_versionHeader___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_versionHeader___closed__7;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_versionHeader___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_versionHeader___closed__8;
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_versionHeader;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_featuresString___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lean_Shell_0__Lean_featuresString___closed__0;
static const lean_string_object l___private_Lean_Shell_0__Lean_featuresString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l___private_Lean_Shell_0__Lean_featuresString___closed__1 = (const lean_object*)&l___private_Lean_Shell_0__Lean_featuresString___closed__1_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_featuresString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "[LLVM]"};
static const lean_object* l___private_Lean_Shell_0__Lean_featuresString___closed__2 = (const lean_object*)&l___private_Lean_Shell_0__Lean_featuresString___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_featuresString;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 77, .m_capacity = 77, .m_length = 76, .m_data = "      -D name=value      set a configuration option (see set_option command)"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__0_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 94, .m_capacity = 94, .m_length = 93, .m_data = "      --plugin=file[=fn] load and initialize Lean shared library for registering linters etc."};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__1 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__1_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 94, .m_capacity = 94, .m_length = 93, .m_data = "      --load-dynlib=file load shared library to make its symbols available to the interpreter"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__2 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__2_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 89, .m_capacity = 89, .m_length = 88, .m_data = "      --setup=file       JSON file with module setup data (supersedes the file's header)"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__3 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__3_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "      --json             report Lean output (e.g., messages) as JSON (one per line)"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__4 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__4_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "  -E, --error=kind       report Lean messages of kind as errors"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__5 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__5_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "      --deps             just print dependencies of a Lean input"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__6 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__6_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = "      --src-deps         just print dependency sources of a Lean input"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__7 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__7_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 73, .m_capacity = 73, .m_length = 72, .m_data = "      --print-prefix     print the installation prefix for Lean and exit"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__8 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__8_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 97, .m_capacity = 97, .m_length = 96, .m_data = "      --print-libdir     print the installation directory for Lean's built-in libraries and exit"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__9 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__9_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 92, .m_capacity = 92, .m_length = 91, .m_data = "      --profile          display elaboration/type checking time for each definition/theorem"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__10 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__10_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "      --stats            display environment statistics"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__11 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__11_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 112, .m_capacity = 112, .m_length = 111, .m_data = "      --incr-save=file   EXPERIMENTAL: save a full incremental snapshot of post-elaboration state at end of run"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__12 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__12_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 104, .m_capacity = 104, .m_length = 103, .m_data = "      --incr-load=file   EXPERIMENTAL: reuse a snapshot saved by `--incr-(header-)save` at start of run"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__13 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__13_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "      --incr-header-save=file"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__14 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__14_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 108, .m_capacity = 108, .m_length = 107, .m_data = "                         EXPERIMENTAL: like `--incr-save`, but save only the header (state after importing)"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__15 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__15_value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_displayHelp___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lean_Shell_0__Lean_displayHelp___closed__16;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "      --debug=tag        enable assertions with the given tag"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__17 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__17_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Miscellaneous"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__18 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__18_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "  -h, --help             display this message"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__19 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__19_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "      --features         display features compiler provides (eg. LLVM support)"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__20 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__20_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "  -v, --version          display version information"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__21 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__21_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "  -V, --short-version    display short version number"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__22 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__22_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 86, .m_capacity = 86, .m_length = 85, .m_data = "  -g, --githash          display the git commit hash number used to build this binary"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__23 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__23_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 99, .m_capacity = 99, .m_length = 98, .m_data = "      --run <file>       call the 'main' definition in the given file with the remaining arguments"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__24 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__24_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "  -o, --o=oname          create olean file"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__25 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__25_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "  -i, --i=iname          create ilean file"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__26 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__26_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "  -c, --c=fname          name of the C output file"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__27 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__27_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "  -b, --bc=fname         name of the LLVM bitcode file"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__28 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__28_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "      --stdin            take input from stdin"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__29 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__29_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "  -R, --root=dir         set package root directory from which the module name\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__30 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__30_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "                         of the input file is calculated\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__31 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__31_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "                         (default: current working directory)\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__32 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__32_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 85, .m_capacity = 85, .m_length = 84, .m_data = "  -t, --trust=num        trust level (default: max) 0 means do not trust any macro,\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__33 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__33_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "                         and type check all imported modules\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__34 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__34_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "  -q, --quiet            do not print verbose messages"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__35 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__35_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 78, .m_capacity = 78, .m_length = 77, .m_data = "  -M, --memory=num       maximum amount of memory that should be used by Lean"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__36 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__36_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "                         (in megabytes)"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__37 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__37_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = "  -T, --timeout=num      maximum number of memory allocations per task"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__38 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__38_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 88, .m_capacity = 88, .m_length = 87, .m_data = "                         this is a deterministic way of interrupting long running tasks"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__39 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__39_value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_displayHelp___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lean_Shell_0__Lean_displayHelp___closed__40;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "  -j, --threads=num      number of threads used to process lean files"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__41 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__41_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "  -s, --tstack=num       thread stack size in Kb"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__42 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__42_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "      --server           start lean in server mode"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__43 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__43_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_displayHelp___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "      --worker           start lean in server-worker mode"};
static const lean_object* l___private_Lean_Shell_0__Lean_displayHelp___closed__44 = (const lean_object*)&l___private_Lean_Shell_0__Lean_displayHelp___closed__44_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_displayHelp(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_displayHelp___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_frontend_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_frontend_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_frontend_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_frontend_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_watchdog_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_watchdog_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_watchdog_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_watchdog_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_worker_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_worker_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_worker_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_worker_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Shell_0__Lean_initFn___closed__0_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "max_memory"};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__0_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__0_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_initFn___closed__1_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__0_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(227, 81, 94, 214, 186, 212, 139, 105)}};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__1_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__1_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Shell_0__Lean_initFn___closed__4_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__4_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__4_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_initFn___closed__5_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__4_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__5_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__5_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Shell_0__Lean_initFn___closed__6_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__6_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__6_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_initFn___closed__7_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__5_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__6_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__7_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__7_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Shell_0__Lean_initFn___closed__8_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Shell"};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__8_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__8_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_initFn___closed__9_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__7_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__8_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(32, 69, 169, 154, 100, 37, 235, 16)}};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__9_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__9_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_initFn___closed__10_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__9_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(89, 66, 50, 199, 34, 209, 110, 139)}};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__10_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__10_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_initFn___closed__11_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__10_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__6_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(60, 66, 221, 81, 125, 65, 65, 89)}};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__11_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__11_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Shell_0__Lean_initFn___closed__12_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "maxMemory"};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__12_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__12_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_initFn___closed__13_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__11_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__12_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(28, 55, 113, 152, 101, 101, 83, 88)}};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__13_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__13_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_maxMemory;
static const lean_string_object l___private_Lean_Shell_0__Lean_initFn___closed__0_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "timeout"};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__0_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__0_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_initFn___closed__1_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__0_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(108, 201, 121, 146, 245, 42, 97, 81)}};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__1_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__1_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_initFn___closed__4_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__11_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__0_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(87, 41, 251, 70, 36, 12, 36, 182)}};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__4_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__4_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_timeout;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Shell_0__Lean_initFn___closed__0_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "verbose"};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__0_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__0_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_initFn___closed__1_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__0_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(107, 17, 151, 162, 143, 207, 214, 14)}};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__1_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__1_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_initFn___closed__4_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__11_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__0_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(216, 79, 210, 200, 161, 113, 65, 201)}};
static const lean_object* l___private_Lean_Shell_0__Lean_initFn___closed__4_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Shell_0__Lean_initFn___closed__4_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_verbose;
lean_object* lean_internal_get_option_overrides(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_getOptionOverrides___boxed(lean_object*);
uint32_t lean_internal_get_believer_trust_level(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_getBelieverTrustLevel___boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Shell_0__Lean_defaultTrustLevel___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint32_t l___private_Lean_Shell_0__Lean_defaultTrustLevel___closed__0;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_defaultTrustLevel___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint32_t l___private_Lean_Shell_0__Lean_defaultTrustLevel___closed__1;
LEAN_EXPORT uint32_t l___private_Lean_Shell_0__Lean_defaultTrustLevel;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_defaultNumThreads___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint32_t l___private_Lean_Shell_0__Lean_defaultNumThreads___closed__0;
LEAN_EXPORT uint32_t l___private_Lean_Shell_0__Lean_defaultNumThreads;
static const lean_array_object l___private_Lean_Shell_0__Lean_mkShellOptions___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Shell_0__Lean_mkShellOptions___redArg___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_mkShellOptions___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_mkShellOptions___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_mkShellOptions___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_mkShellOptions___redArg();
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_mkShellOptions___redArg___boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Shell_0__Lean_mkShellOptions___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_mkShellOptions___closed__0;
LEAN_EXPORT lean_object* lean_shell_options_mk(lean_object*);
LEAN_EXPORT uint8_t lean_shell_options_get_run(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_getRun___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Shell_0__Lean_ShellOptions_getProfiler_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Shell_0__Lean_ShellOptions_getProfiler_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_shell_options_get_profiler(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_getProfiler___boxed(lean_object*);
LEAN_EXPORT uint32_t lean_shell_options_get_num_threads(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_getNumThreads___boxed(lean_object*);
static const lean_string_object l___private_Lean_Shell_0__Lean_checkOptArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "argument missing for option '-"};
static const lean_object* l___private_Lean_Shell_0__Lean_checkOptArg___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_checkOptArg___closed__0_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_checkOptArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lean_Shell_0__Lean_checkOptArg___closed__1 = (const lean_object*)&l___private_Lean_Shell_0__Lean_checkOptArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_checkOptArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_checkOptArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__0___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__0___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__0___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Shell_0__Lean_setConfigOption___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "invalid -D parameter, argument must contain '='"};
static const lean_object* l___private_Lean_Shell_0__Lean_setConfigOption___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_setConfigOption___closed__0_value;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_setConfigOption___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_Lean_Shell_0__Lean_setConfigOption___closed__0_value)}};
static const lean_object* l___private_Lean_Shell_0__Lean_setConfigOption___closed__1 = (const lean_object*)&l___private_Lean_Shell_0__Lean_setConfigOption___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_setConfigOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_setConfigOption___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instToStringString___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "error: "};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process_throwExpectedNumeric___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "error: expected numeric argument for option '-"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_throwExpectedNumeric___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process_throwExpectedNumeric___closed__0_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process_throwExpectedNumeric___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "'\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_throwExpectedNumeric___closed__1 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process_throwExpectedNumeric___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_ShellOptions_process_throwExpectedNumeric(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_throwExpectedNumeric___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process_throwTooLarge___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "error: argument value for '-"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_throwTooLarge___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process_throwTooLarge___closed__0_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process_throwTooLarge___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "' is too large\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_throwTooLarge___closed__1 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process_throwTooLarge___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_ShellOptions_process_throwTooLarge(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_throwTooLarge___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_print___at___00IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__1_spec__1(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__1(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__2(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Unknown command line option\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__0_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "H"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__1 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__1_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "Z"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__2 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__2_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "Y"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__3 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__3_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "E"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__4 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__4_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "u"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__5 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__5_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "l"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__6 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__6_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-l"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__7 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__7_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "p"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__8 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__8_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-p"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__9 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__9_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "B"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__10 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__10_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "D"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__11 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__11_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-D"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__12 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__12_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "t"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__13 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__13_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "error: argument value for '-t' is too large\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__14 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__14_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-t"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__15 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__15_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "error: expected numeric argument for option '-t'\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__16 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__16_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "T"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__17 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__17_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-T"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__18 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__18_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "error: expected numeric argument for option '-T'\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__19 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__19_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "M"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__20 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__20_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-M"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__21 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__21_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "error: expected numeric argument for option '-M'\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__22 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__22_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "R"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__23 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__23_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-R"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__24 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__24_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "i"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__25 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__25_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "o"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__26 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__26_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "s"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__27 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__27_value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__28;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "error: argument value for '-s' is too large\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__29 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__29_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-s"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__30 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__30_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "error: expected numeric argument for option '-s'\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__31 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__31_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "b"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__32 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__32_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "c"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__33 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__33_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "j"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__34 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__34_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "error: argument value for '-j' is too large\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__35 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__35_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-j"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__36 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__36_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "error: expected numeric argument for option '-j'\n"};
static const lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__37 = (const lean_object*)&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__37_value;
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1;
LEAN_EXPORT lean_object* lean_shell_options_process(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Shell_0__Lean_shellMain_writeFileAtomically___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "tmp"};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain_writeFileAtomically___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain_writeFileAtomically___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_shellMain_writeFileAtomically(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_shellMain_writeFileAtomically___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Shell_0__Lean_shellMain_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Shell_0__Lean_shellMain_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_String_dropPrefix_x3f___at___00__private_Lean_Shell_0__Lean_shellMain_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "#lang"};
static const lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Shell_0__Lean_shellMain_spec__2___redArg___closed__0 = (const lean_object*)&l_String_dropPrefix_x3f___at___00__private_Lean_Shell_0__Lean_shellMain_spec__2___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Shell_0__Lean_shellMain_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Shell_0__Lean_shellMain_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Shell_0__Lean_shellMain_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Shell_0__Lean_shellMain___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "internal exception "};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___lam__1___closed__0_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_shellMain___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "internal exception #"};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___lam__1___closed__1_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_shellMain___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " (unknown)"};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___lam__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_shellMain___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__1___boxed(lean_object**);
static const lean_string_object l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "C code generation"};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__1;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__2;
static const lean_string_object l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_uniq"};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__3 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__3_value;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(237, 141, 162, 170, 202, 74, 55, 55)}};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__4 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__4_value;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__5 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__5_value;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__6 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__6_value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__7;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__8;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__9;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__10;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_shellMain___lam__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_shellMain_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_shellMain_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00__private_Lean_Shell_0__Lean_shellMain_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lean_Shell_0__Lean_shellMain_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00__private_Lean_Shell_0__Lean_shellMain_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lean_Shell_0__Lean_shellMain_spec__4___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Shell_0__Lean_shellMain___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Shell_0__Lean_shellMain___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___closed__0 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___closed__0_value;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_shellMain___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lean_Shell_0__Lean_shellMain___closed__1;
static lean_once_cell_t l___private_Lean_Shell_0__Lean_shellMain___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Shell_0__Lean_shellMain___closed__2;
static const lean_string_object l___private_Lean_Shell_0__Lean_shellMain___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "LLVM code generation"};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___closed__3 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___closed__3_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_shellMain___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Expected exactly one file name"};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___closed__4 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___closed__4_value;
static const lean_array_object l___private_Lean_Shell_0__Lean_shellMain___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___closed__5 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___closed__5_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_shellMain___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "_stdin"};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___closed__6 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___closed__6_value;
static const lean_ctor_object l___private_Lean_Shell_0__Lean_shellMain___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___closed__6_value),LEAN_SCALAR_PTR_LITERAL(37, 142, 62, 167, 41, 238, 22, 79)}};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___closed__7 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___closed__7_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_shellMain___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "lean4"};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___closed__8 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___closed__8_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_shellMain___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "unknown language '"};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___closed__9 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___closed__9_value;
static const lean_string_object l___private_Lean_Shell_0__Lean_shellMain___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "<stdin>"};
static const lean_object* l___private_Lean_Shell_0__Lean_shellMain___closed__10 = (const lean_object*)&l___private_Lean_Shell_0__Lean_shellMain___closed__10_value;
LEAN_EXPORT lean_object* lean_shell_main(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_shellMain___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_shellMain_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_shellMain_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_runMain___boxed(lean_object* v_env_5_, lean_object* v_opts_6_, lean_object* v_args_7_, lean_object* v_a_00___x40___internal___hyg_8_){
_start:
{
uint32_t v_res_9_; lean_object* v_r_10_; 
v_res_9_ = lean_eval_main(v_env_5_, v_opts_6_, v_args_7_);
lean_dec(v_args_7_);
lean_dec_ref(v_opts_6_);
lean_dec_ref(v_env_5_);
v_r_10_ = lean_box_uint32(v_res_9_);
return v_r_10_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_initLLVM___boxed(lean_object* v_a_00___x40___internal___hyg_12_){
_start:
{
lean_object* v_res_13_; 
v_res_13_ = lean_init_llvm();
return v_res_13_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_emitLLVM___boxed(lean_object* v_env_18_, lean_object* v_modName_19_, lean_object* v_filepath_20_, lean_object* v_a_00___x40___internal___hyg_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = lean_emit_llvm(v_env_18_, v_modName_19_, v_filepath_20_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_hasAddressSanitizer___boxed(lean_object* v_x_00___x40_Lean_Shell_2339721992____hygCtx___hyg_24_){
_start:
{
uint8_t v_res_25_; lean_object* v_r_26_; 
v_res_25_ = lean_internal_has_address_sanitizer(v_x_00___x40_Lean_Shell_2339721992____hygCtx___hyg_24_);
v_r_26_ = lean_box(v_res_25_);
return v_r_26_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_isMultiThread___boxed(lean_object* v_x_00___x40_Lean_Shell_3295292909____hygCtx___hyg_28_){
_start:
{
uint8_t v_res_29_; lean_object* v_r_30_; 
v_res_29_ = lean_internal_is_multi_thread(v_x_00___x40_Lean_Shell_3295292909____hygCtx___hyg_28_);
v_r_30_ = lean_box(v_res_29_);
return v_r_30_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_isDebug___boxed(lean_object* v_x_00___x40_Lean_Shell_97005966____hygCtx___hyg_32_){
_start:
{
uint8_t v_res_33_; lean_object* v_r_34_; 
v_res_33_ = lean_internal_is_debug(v_x_00___x40_Lean_Shell_97005966____hygCtx___hyg_32_);
v_r_34_ = lean_box(v_res_33_);
return v_r_34_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_getBuildType___boxed(lean_object* v_x_00___x40_Lean_Shell_1721435280____hygCtx___hyg_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = lean_internal_get_build_type(v_x_00___x40_Lean_Shell_1721435280____hygCtx___hyg_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_getDefaultMaxMemory___boxed(lean_object* v_x_00___x40_Lean_Shell_1091001955____hygCtx___hyg_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = lean_internal_get_default_max_memory(v_x_00___x40_Lean_Shell_1091001955____hygCtx___hyg_39_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_setMaxMemory___boxed(lean_object* v_max_43_, lean_object* v_a_00___x40___internal___hyg_44_){
_start:
{
size_t v_max_boxed_45_; lean_object* v_res_46_; 
v_max_boxed_45_ = lean_unbox_usize(v_max_43_);
lean_dec(v_max_43_);
v_res_46_ = lean_internal_set_max_memory(v_max_boxed_45_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_getDefaultMaxHeartbeat___boxed(lean_object* v_x_00___x40_Lean_Shell_2736094960____hygCtx___hyg_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = lean_internal_get_default_max_heartbeat(v_x_00___x40_Lean_Shell_2736094960____hygCtx___hyg_48_);
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_setMaxHeartbeat___boxed(lean_object* v_max_52_, lean_object* v_a_00___x40___internal___hyg_53_){
_start:
{
size_t v_max_boxed_54_; lean_object* v_res_55_; 
v_max_boxed_54_ = lean_unbox_usize(v_max_52_);
lean_dec(v_max_52_);
v_res_55_ = lean_internal_set_max_heartbeat(v_max_boxed_54_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_getDefaultVerbose___boxed(lean_object* v_x_00___x40_Lean_Shell_28281146____hygCtx___hyg_57_){
_start:
{
uint8_t v_res_58_; lean_object* v_r_59_; 
v_res_58_ = lean_internal_get_default_verbose(v_x_00___x40_Lean_Shell_28281146____hygCtx___hyg_57_);
v_r_59_ = lean_box(v_res_58_);
return v_r_59_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_setExitOnPanic___boxed(lean_object* v_exit_62_, lean_object* v_a_00___x40___internal___hyg_63_){
_start:
{
uint8_t v_exit_boxed_64_; lean_object* v_res_65_; 
v_exit_boxed_64_ = lean_unbox(v_exit_62_);
v_res_65_ = lean_internal_set_exit_on_panic(v_exit_boxed_64_);
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_setThreadStackSize___boxed(lean_object* v_sz_68_, lean_object* v_a_00___x40___internal___hyg_69_){
_start:
{
size_t v_sz_boxed_70_; lean_object* v_res_71_; 
v_sz_boxed_70_ = lean_unbox_usize(v_sz_68_);
lean_dec(v_sz_68_);
v_res_71_ = lean_internal_set_thread_stack_size(v_sz_boxed_70_);
return v_res_71_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_enableDebug___boxed(lean_object* v_tag_74_, lean_object* v_a_00___x40___internal___hyg_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = lean_internal_enable_debug(v_tag_74_);
lean_dec_ref(v_tag_74_);
return v_res_76_;
}
}
static uint8_t _init_l___private_Lean_Shell_0__Lean_shortVersionString___closed__1(void){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; uint8_t v___x_80_; 
v___x_78_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shortVersionString___closed__0));
v___x_79_ = l_Lean_version_specialDesc;
v___x_80_ = lean_string_dec_eq(v___x_79_, v___x_78_);
return v___x_80_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_shortVersionString___closed__3(void){
_start:
{
lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_82_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shortVersionString___closed__2));
v___x_83_ = l_Lean_versionStringCore;
v___x_84_ = lean_string_append(v___x_83_, v___x_82_);
return v___x_84_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_shortVersionString___closed__4(void){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_85_ = l_Lean_version_specialDesc;
v___x_86_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_shortVersionString___closed__3, &l___private_Lean_Shell_0__Lean_shortVersionString___closed__3_once, _init_l___private_Lean_Shell_0__Lean_shortVersionString___closed__3);
v___x_87_ = lean_string_append(v___x_86_, v___x_85_);
return v___x_87_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_shortVersionString___closed__6(void){
_start:
{
lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_89_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shortVersionString___closed__5));
v___x_90_ = l_Lean_versionStringCore;
v___x_91_ = lean_string_append(v___x_90_, v___x_89_);
return v___x_91_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_shortVersionString(void){
_start:
{
uint8_t v___x_92_; 
v___x_92_ = lean_uint8_once(&l___private_Lean_Shell_0__Lean_shortVersionString___closed__1, &l___private_Lean_Shell_0__Lean_shortVersionString___closed__1_once, _init_l___private_Lean_Shell_0__Lean_shortVersionString___closed__1);
if (v___x_92_ == 0)
{
lean_object* v___x_93_; 
v___x_93_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_shortVersionString___closed__4, &l___private_Lean_Shell_0__Lean_shortVersionString___closed__4_once, _init_l___private_Lean_Shell_0__Lean_shortVersionString___closed__4);
return v___x_93_;
}
else
{
uint8_t v___x_94_; 
v___x_94_ = l_Lean_version_isRelease;
if (v___x_94_ == 0)
{
lean_object* v___x_95_; 
v___x_95_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_shortVersionString___closed__6, &l___private_Lean_Shell_0__Lean_shortVersionString___closed__6_once, _init_l___private_Lean_Shell_0__Lean_shortVersionString___closed__6);
return v___x_95_;
}
else
{
lean_object* v___x_96_; 
v___x_96_ = l_Lean_versionStringCore;
return v___x_96_;
}
}
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_versionHeader___closed__2(void){
_start:
{
lean_object* v___x_99_; lean_object* v___x_100_; 
v___x_99_ = lean_box(0);
v___x_100_ = lean_internal_get_build_type(v___x_99_);
return v___x_100_;
}
}
static uint8_t _init_l___private_Lean_Shell_0__Lean_versionHeader___closed__4(void){
_start:
{
lean_object* v___x_102_; lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_102_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shortVersionString___closed__0));
v___x_103_ = l_Lean_githash;
v___x_104_ = lean_string_dec_eq(v___x_103_, v___x_102_);
return v___x_104_;
}
}
static uint8_t _init_l___private_Lean_Shell_0__Lean_versionHeader___closed__6(void){
_start:
{
lean_object* v___x_106_; lean_object* v___x_107_; uint8_t v___x_108_; 
v___x_106_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shortVersionString___closed__0));
v___x_107_ = l_System_Platform_target;
v___x_108_ = lean_string_dec_eq(v___x_107_, v___x_106_);
return v___x_108_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_versionHeader___closed__7(void){
_start:
{
lean_object* v___x_109_; lean_object* v_ver_110_; lean_object* v___x_111_; 
v___x_109_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_versionHeader___closed__1));
v_ver_110_ = l___private_Lean_Shell_0__Lean_shortVersionString;
v___x_111_ = lean_string_append(v_ver_110_, v___x_109_);
return v___x_111_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_versionHeader___closed__8(void){
_start:
{
lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v_ver_114_; 
v___x_112_ = l_System_Platform_target;
v___x_113_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_versionHeader___closed__7, &l___private_Lean_Shell_0__Lean_versionHeader___closed__7_once, _init_l___private_Lean_Shell_0__Lean_versionHeader___closed__7);
v_ver_114_ = lean_string_append(v___x_113_, v___x_112_);
return v_ver_114_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_versionHeader(void){
_start:
{
lean_object* v_ver_116_; lean_object* v_ver_126_; lean_object* v_ver_132_; uint8_t v___x_133_; 
v_ver_132_ = l___private_Lean_Shell_0__Lean_shortVersionString;
v___x_133_ = lean_uint8_once(&l___private_Lean_Shell_0__Lean_versionHeader___closed__6, &l___private_Lean_Shell_0__Lean_versionHeader___closed__6_once, _init_l___private_Lean_Shell_0__Lean_versionHeader___closed__6);
if (v___x_133_ == 0)
{
lean_object* v_ver_134_; 
v_ver_134_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_versionHeader___closed__8, &l___private_Lean_Shell_0__Lean_versionHeader___closed__8_once, _init_l___private_Lean_Shell_0__Lean_versionHeader___closed__8);
v_ver_126_ = v_ver_134_;
goto v___jp_125_;
}
else
{
v_ver_126_ = v_ver_132_;
goto v___jp_125_;
}
v___jp_115_:
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_117_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_versionHeader___closed__0));
v___x_118_ = lean_string_append(v___x_117_, v_ver_116_);
lean_dec_ref(v_ver_116_);
v___x_119_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_versionHeader___closed__1));
v___x_120_ = lean_string_append(v___x_118_, v___x_119_);
v___x_121_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_versionHeader___closed__2, &l___private_Lean_Shell_0__Lean_versionHeader___closed__2_once, _init_l___private_Lean_Shell_0__Lean_versionHeader___closed__2);
v___x_122_ = lean_string_append(v___x_120_, v___x_121_);
v___x_123_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_versionHeader___closed__3));
v___x_124_ = lean_string_append(v___x_122_, v___x_123_);
return v___x_124_;
}
v___jp_125_:
{
lean_object* v___x_127_; uint8_t v___x_128_; 
v___x_127_ = l_Lean_githash;
v___x_128_ = lean_uint8_once(&l___private_Lean_Shell_0__Lean_versionHeader___closed__4, &l___private_Lean_Shell_0__Lean_versionHeader___closed__4_once, _init_l___private_Lean_Shell_0__Lean_versionHeader___closed__4);
if (v___x_128_ == 0)
{
lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v_ver_131_; 
v___x_129_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_versionHeader___closed__5));
lean_inc_ref(v_ver_126_);
v___x_130_ = lean_string_append(v_ver_126_, v___x_129_);
v_ver_131_ = lean_string_append(v___x_130_, v___x_127_);
v_ver_116_ = v_ver_131_;
goto v___jp_115_;
}
else
{
lean_inc_ref(v_ver_126_);
v_ver_116_ = v_ver_126_;
goto v___jp_115_;
}
}
}
}
static uint8_t _init_l___private_Lean_Shell_0__Lean_featuresString___closed__0(void){
_start:
{
lean_object* v___x_135_; uint8_t v___x_136_; 
v___x_135_ = lean_box(0);
v___x_136_ = lean_internal_has_llvm_backend(v___x_135_);
return v___x_136_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_featuresString(void){
_start:
{
uint8_t v___x_139_; 
v___x_139_ = lean_uint8_once(&l___private_Lean_Shell_0__Lean_featuresString___closed__0, &l___private_Lean_Shell_0__Lean_featuresString___closed__0_once, _init_l___private_Lean_Shell_0__Lean_featuresString___closed__0);
if (v___x_139_ == 0)
{
lean_object* v___x_140_; 
v___x_140_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_featuresString___closed__1));
return v___x_140_;
}
else
{
lean_object* v___x_141_; 
v___x_141_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_featuresString___closed__2));
return v___x_141_;
}
}
}
static uint8_t _init_l___private_Lean_Shell_0__Lean_displayHelp___closed__16(void){
_start:
{
lean_object* v___x_158_; uint8_t v___x_159_; 
v___x_158_ = lean_box(0);
v___x_159_ = lean_internal_is_debug(v___x_158_);
return v___x_159_;
}
}
static uint8_t _init_l___private_Lean_Shell_0__Lean_displayHelp___closed__40(void){
_start:
{
lean_object* v___x_183_; uint8_t v___x_184_; 
v___x_183_ = lean_box(0);
v___x_184_ = lean_internal_is_multi_thread(v___x_183_);
return v___x_184_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_displayHelp(uint8_t v_useStderr_189_){
_start:
{
lean_object* v___y_192_; lean_object* v___y_197_; lean_object* v_out_248_; 
if (v_useStderr_189_ == 0)
{
lean_object* v___x_331_; 
v___x_331_ = lean_get_stdout();
v_out_248_ = v___x_331_;
goto v___jp_247_;
}
else
{
lean_object* v___x_332_; 
v___x_332_ = lean_get_stderr();
v_out_248_ = v___x_332_;
goto v___jp_247_;
}
v___jp_191_:
{
lean_object* v___x_193_; 
v___x_193_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__0));
return l_IO_FS_Stream_putStrLn(v___y_192_, v___x_193_);
}
v___jp_196_:
{
lean_object* v___x_198_; lean_object* v___y_199_; uint8_t v___y_200_; 
v___x_198_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__1));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_198_);
v___y_199_ = _res.v0;
v___y_200_ = _res.v1;
}
if (v___y_200_ == 0)
{
lean_object* v___x_201_; lean_object* v___y_202_; uint8_t v___y_203_; 
lean_dec(v___y_199_);
v___x_201_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__2));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_201_);
v___y_202_ = _res.v0;
v___y_203_ = _res.v1;
}
if (v___y_203_ == 0)
{
lean_object* v___x_204_; lean_object* v___y_205_; uint8_t v___y_206_; 
lean_dec(v___y_202_);
v___x_204_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__3));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_204_);
v___y_205_ = _res.v0;
v___y_206_ = _res.v1;
}
if (v___y_206_ == 0)
{
lean_object* v___x_207_; lean_object* v___y_208_; uint8_t v___y_209_; 
lean_dec(v___y_205_);
v___x_207_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__4));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_207_);
v___y_208_ = _res.v0;
v___y_209_ = _res.v1;
}
if (v___y_209_ == 0)
{
lean_object* v___x_210_; lean_object* v___y_211_; uint8_t v___y_212_; 
lean_dec(v___y_208_);
v___x_210_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__5));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_210_);
v___y_211_ = _res.v0;
v___y_212_ = _res.v1;
}
if (v___y_212_ == 0)
{
lean_object* v___x_213_; lean_object* v___y_214_; uint8_t v___y_215_; 
lean_dec(v___y_211_);
v___x_213_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__6));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_213_);
v___y_214_ = _res.v0;
v___y_215_ = _res.v1;
}
if (v___y_215_ == 0)
{
lean_object* v___x_216_; lean_object* v___y_217_; uint8_t v___y_218_; 
lean_dec(v___y_214_);
v___x_216_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__7));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_216_);
v___y_217_ = _res.v0;
v___y_218_ = _res.v1;
}
if (v___y_218_ == 0)
{
lean_object* v___x_219_; lean_object* v___y_220_; uint8_t v___y_221_; 
lean_dec(v___y_217_);
v___x_219_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__8));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_219_);
v___y_220_ = _res.v0;
v___y_221_ = _res.v1;
}
if (v___y_221_ == 0)
{
lean_object* v___x_222_; lean_object* v___y_223_; uint8_t v___y_224_; 
lean_dec(v___y_220_);
v___x_222_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__9));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_222_);
v___y_223_ = _res.v0;
v___y_224_ = _res.v1;
}
if (v___y_224_ == 0)
{
lean_object* v___x_225_; lean_object* v___y_226_; uint8_t v___y_227_; 
lean_dec(v___y_223_);
v___x_225_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__10));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_225_);
v___y_226_ = _res.v0;
v___y_227_ = _res.v1;
}
if (v___y_227_ == 0)
{
lean_object* v___x_228_; lean_object* v___y_229_; uint8_t v___y_230_; 
lean_dec(v___y_226_);
v___x_228_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__11));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_228_);
v___y_229_ = _res.v0;
v___y_230_ = _res.v1;
}
if (v___y_230_ == 0)
{
lean_object* v___x_231_; lean_object* v___y_232_; uint8_t v___y_233_; 
lean_dec(v___y_229_);
v___x_231_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__12));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_231_);
v___y_232_ = _res.v0;
v___y_233_ = _res.v1;
}
if (v___y_233_ == 0)
{
lean_object* v___x_234_; lean_object* v___y_235_; uint8_t v___y_236_; 
lean_dec(v___y_232_);
v___x_234_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__13));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_234_);
v___y_235_ = _res.v0;
v___y_236_ = _res.v1;
}
if (v___y_236_ == 0)
{
lean_object* v___x_237_; lean_object* v___y_238_; uint8_t v___y_239_; 
lean_dec(v___y_235_);
v___x_237_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__14));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_237_);
v___y_238_ = _res.v0;
v___y_239_ = _res.v1;
}
if (v___y_239_ == 0)
{
lean_object* v___x_240_; lean_object* v___y_241_; uint8_t v___y_242_; 
lean_dec(v___y_238_);
v___x_240_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__15));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_240_);
v___y_241_ = _res.v0;
v___y_242_ = _res.v1;
}
if (v___y_242_ == 0)
{
uint8_t v___x_243_; 
lean_dec(v___y_241_);
v___x_243_ = lean_uint8_once(&l___private_Lean_Shell_0__Lean_displayHelp___closed__16, &l___private_Lean_Shell_0__Lean_displayHelp___closed__16_once, _init_l___private_Lean_Shell_0__Lean_displayHelp___closed__16);
if (v___x_243_ == 0)
{
v___y_192_ = v___y_197_;
goto v___jp_191_;
}
else
{
lean_object* v___x_244_; lean_object* v___y_245_; uint8_t v___y_246_; 
v___x_244_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__17));
lean_inc_ref(v___y_197_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___y_197_, v___x_244_);
v___y_245_ = _res.v0;
v___y_246_ = _res.v1;
}
if (v___y_246_ == 0)
{
lean_dec(v___y_245_);
v___y_192_ = v___y_197_;
goto v___jp_191_;
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_245_, v___y_246_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_241_, v___y_242_};
return _res;
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_238_, v___y_239_};
return _res;
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_235_, v___y_236_};
return _res;
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_232_, v___y_233_};
return _res;
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_229_, v___y_230_};
return _res;
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_226_, v___y_227_};
return _res;
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_223_, v___y_224_};
return _res;
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_220_, v___y_221_};
return _res;
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_217_, v___y_218_};
return _res;
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_214_, v___y_215_};
return _res;
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_211_, v___y_212_};
return _res;
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_208_, v___y_209_};
return _res;
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_205_, v___y_206_};
return _res;
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_202_, v___y_203_};
return _res;
}
}
else
{
lean_dec_ref(v___y_197_);
struct lean_results_1 _res = {v___y_199_, v___y_200_};
return _res;
}
}
v___jp_247_:
{
lean_object* v___x_249_; lean_object* v___y_250_; uint8_t v___y_251_; 
v___x_249_ = l___private_Lean_Shell_0__Lean_versionHeader;
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_249_);
v___y_250_ = _res.v0;
v___y_251_ = _res.v1;
}
if (v___y_251_ == 0)
{
lean_object* v___x_252_; lean_object* v___y_253_; uint8_t v___y_254_; 
lean_dec(v___y_250_);
v___x_252_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__18));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_252_);
v___y_253_ = _res.v0;
v___y_254_ = _res.v1;
}
if (v___y_254_ == 0)
{
lean_object* v___x_255_; lean_object* v___y_256_; uint8_t v___y_257_; 
lean_dec(v___y_253_);
v___x_255_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__19));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_255_);
v___y_256_ = _res.v0;
v___y_257_ = _res.v1;
}
if (v___y_257_ == 0)
{
lean_object* v___x_258_; lean_object* v___y_259_; uint8_t v___y_260_; 
lean_dec(v___y_256_);
v___x_258_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__20));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_258_);
v___y_259_ = _res.v0;
v___y_260_ = _res.v1;
}
if (v___y_260_ == 0)
{
lean_object* v___x_261_; lean_object* v___y_262_; uint8_t v___y_263_; 
lean_dec(v___y_259_);
v___x_261_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__21));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_261_);
v___y_262_ = _res.v0;
v___y_263_ = _res.v1;
}
if (v___y_263_ == 0)
{
lean_object* v___x_264_; lean_object* v___y_265_; uint8_t v___y_266_; 
lean_dec(v___y_262_);
v___x_264_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__22));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_264_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
if (v___y_266_ == 0)
{
lean_object* v___x_267_; lean_object* v___y_268_; uint8_t v___y_269_; 
lean_dec(v___y_265_);
v___x_267_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__23));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_267_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
if (v___y_269_ == 0)
{
lean_object* v___x_270_; lean_object* v___y_271_; uint8_t v___y_272_; 
lean_dec(v___y_268_);
v___x_270_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__24));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_270_);
v___y_271_ = _res.v0;
v___y_272_ = _res.v1;
}
if (v___y_272_ == 0)
{
lean_object* v___x_273_; lean_object* v___y_274_; uint8_t v___y_275_; 
lean_dec(v___y_271_);
v___x_273_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__25));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_273_);
v___y_274_ = _res.v0;
v___y_275_ = _res.v1;
}
if (v___y_275_ == 0)
{
lean_object* v___x_276_; lean_object* v___y_277_; uint8_t v___y_278_; 
lean_dec(v___y_274_);
v___x_276_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__26));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_276_);
v___y_277_ = _res.v0;
v___y_278_ = _res.v1;
}
if (v___y_278_ == 0)
{
lean_object* v___x_279_; lean_object* v___y_280_; uint8_t v___y_281_; 
lean_dec(v___y_277_);
v___x_279_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__27));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_279_);
v___y_280_ = _res.v0;
v___y_281_ = _res.v1;
}
if (v___y_281_ == 0)
{
lean_object* v___x_282_; lean_object* v___y_283_; uint8_t v___y_284_; 
lean_dec(v___y_280_);
v___x_282_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__28));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_282_);
v___y_283_ = _res.v0;
v___y_284_ = _res.v1;
}
if (v___y_284_ == 0)
{
lean_object* v___x_285_; lean_object* v___y_286_; uint8_t v___y_287_; 
lean_dec(v___y_283_);
v___x_285_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__29));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_285_);
v___y_286_ = _res.v0;
v___y_287_ = _res.v1;
}
if (v___y_287_ == 0)
{
lean_object* v___x_288_; lean_object* v___y_289_; uint8_t v___y_290_; 
lean_dec(v___y_286_);
v___x_288_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__30));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_288_);
v___y_289_ = _res.v0;
v___y_290_ = _res.v1;
}
if (v___y_290_ == 0)
{
lean_object* v___x_291_; lean_object* v___y_292_; uint8_t v___y_293_; 
lean_dec(v___y_289_);
v___x_291_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__31));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_291_);
v___y_292_ = _res.v0;
v___y_293_ = _res.v1;
}
if (v___y_293_ == 0)
{
lean_object* v___x_294_; lean_object* v___y_295_; uint8_t v___y_296_; 
lean_dec(v___y_292_);
v___x_294_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__32));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_294_);
v___y_295_ = _res.v0;
v___y_296_ = _res.v1;
}
if (v___y_296_ == 0)
{
lean_object* v___x_297_; lean_object* v___y_298_; uint8_t v___y_299_; 
lean_dec(v___y_295_);
v___x_297_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__33));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_297_);
v___y_298_ = _res.v0;
v___y_299_ = _res.v1;
}
if (v___y_299_ == 0)
{
lean_object* v___x_300_; lean_object* v___y_301_; uint8_t v___y_302_; 
lean_dec(v___y_298_);
v___x_300_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__34));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_300_);
v___y_301_ = _res.v0;
v___y_302_ = _res.v1;
}
if (v___y_302_ == 0)
{
lean_object* v___x_303_; lean_object* v___y_304_; uint8_t v___y_305_; 
lean_dec(v___y_301_);
v___x_303_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__35));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_303_);
v___y_304_ = _res.v0;
v___y_305_ = _res.v1;
}
if (v___y_305_ == 0)
{
lean_object* v___x_306_; lean_object* v___y_307_; uint8_t v___y_308_; 
lean_dec(v___y_304_);
v___x_306_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__36));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_306_);
v___y_307_ = _res.v0;
v___y_308_ = _res.v1;
}
if (v___y_308_ == 0)
{
lean_object* v___x_309_; lean_object* v___y_310_; uint8_t v___y_311_; 
lean_dec(v___y_307_);
v___x_309_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__37));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_309_);
v___y_310_ = _res.v0;
v___y_311_ = _res.v1;
}
if (v___y_311_ == 0)
{
lean_object* v___x_312_; lean_object* v___y_313_; uint8_t v___y_314_; 
lean_dec(v___y_310_);
v___x_312_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__38));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_312_);
v___y_313_ = _res.v0;
v___y_314_ = _res.v1;
}
if (v___y_314_ == 0)
{
lean_object* v___x_315_; lean_object* v___y_316_; uint8_t v___y_317_; 
lean_dec(v___y_313_);
v___x_315_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__39));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_315_);
v___y_316_ = _res.v0;
v___y_317_ = _res.v1;
}
if (v___y_317_ == 0)
{
uint8_t v___x_318_; 
lean_dec(v___y_316_);
v___x_318_ = lean_uint8_once(&l___private_Lean_Shell_0__Lean_displayHelp___closed__40, &l___private_Lean_Shell_0__Lean_displayHelp___closed__40_once, _init_l___private_Lean_Shell_0__Lean_displayHelp___closed__40);
if (v___x_318_ == 0)
{
v___y_197_ = v_out_248_;
goto v___jp_196_;
}
else
{
lean_object* v___x_319_; lean_object* v___y_320_; uint8_t v___y_321_; 
v___x_319_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__41));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_319_);
v___y_320_ = _res.v0;
v___y_321_ = _res.v1;
}
if (v___y_321_ == 0)
{
lean_object* v___x_322_; lean_object* v___y_323_; uint8_t v___y_324_; 
lean_dec(v___y_320_);
v___x_322_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__42));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_322_);
v___y_323_ = _res.v0;
v___y_324_ = _res.v1;
}
if (v___y_324_ == 0)
{
lean_object* v___x_325_; lean_object* v___y_326_; uint8_t v___y_327_; 
lean_dec(v___y_323_);
v___x_325_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__43));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_325_);
v___y_326_ = _res.v0;
v___y_327_ = _res.v1;
}
if (v___y_327_ == 0)
{
lean_object* v___x_328_; lean_object* v___y_329_; uint8_t v___y_330_; 
lean_dec(v___y_326_);
v___x_328_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_displayHelp___closed__44));
lean_inc_ref(v_out_248_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v_out_248_, v___x_328_);
v___y_329_ = _res.v0;
v___y_330_ = _res.v1;
}
if (v___y_330_ == 0)
{
lean_dec(v___y_329_);
v___y_197_ = v_out_248_;
goto v___jp_196_;
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_329_, v___y_330_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_326_, v___y_327_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_323_, v___y_324_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_320_, v___y_321_};
return _res;
}
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_316_, v___y_317_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_313_, v___y_314_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_310_, v___y_311_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_307_, v___y_308_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_304_, v___y_305_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_301_, v___y_302_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_298_, v___y_299_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_295_, v___y_296_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_292_, v___y_293_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_289_, v___y_290_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_286_, v___y_287_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_283_, v___y_284_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_280_, v___y_281_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_277_, v___y_278_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_274_, v___y_275_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_271_, v___y_272_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_268_, v___y_269_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_265_, v___y_266_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_262_, v___y_263_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_259_, v___y_260_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_256_, v___y_257_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_253_, v___y_254_};
return _res;
}
}
else
{
lean_dec_ref(v_out_248_);
struct lean_results_1 _res = {v___y_250_, v___y_251_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_displayHelp___boxed(lean_object* v_useStderr_333_, lean_object* v_a_334_){
_start:
{
uint8_t v_useStderr_boxed_335_; lean_object* v_res_336_; 
v_useStderr_boxed_335_ = lean_unbox(v_useStderr_333_);
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_displayHelp(v_useStderr_boxed_335_);
v_res_336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_336_, 0, _res.v0);
}
return v_res_336_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_ctorIdx___impl(uint8_t v_x_337_){
_start:
{
lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_338_ = lean_box(v_x_337_);
v___x_339_ = lean_obj_tag_nat(v___x_338_);
lean_dec(v___x_338_);
return v___x_339_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_ctorIdx___impl___boxed(lean_object* v_x_340_){
_start:
{
uint8_t v_x_4__boxed_341_; lean_object* v_res_342_; 
v_x_4__boxed_341_ = lean_unbox(v_x_340_);
v_res_342_ = l___private_Lean_Shell_0__Lean_ShellComponent_ctorIdx___impl(v_x_4__boxed_341_);
return v_res_342_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_ctorElim___redArg(lean_object* v_k_343_){
_start:
{
lean_inc(v_k_343_);
return v_k_343_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_ctorElim___redArg___boxed(lean_object* v_k_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l___private_Lean_Shell_0__Lean_ShellComponent_ctorElim___redArg(v_k_344_);
lean_dec(v_k_344_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_ctorElim(lean_object* v_motive_346_, lean_object* v_ctorIdx_347_, uint8_t v_t_348_, lean_object* v_h_349_, lean_object* v_k_350_){
_start:
{
lean_inc(v_k_350_);
return v_k_350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_ctorElim___boxed(lean_object* v_motive_351_, lean_object* v_ctorIdx_352_, lean_object* v_t_353_, lean_object* v_h_354_, lean_object* v_k_355_){
_start:
{
uint8_t v_t_boxed_356_; lean_object* v_res_357_; 
v_t_boxed_356_ = lean_unbox(v_t_353_);
v_res_357_ = l___private_Lean_Shell_0__Lean_ShellComponent_ctorElim(v_motive_351_, v_ctorIdx_352_, v_t_boxed_356_, v_h_354_, v_k_355_);
lean_dec(v_k_355_);
lean_dec(v_ctorIdx_352_);
return v_res_357_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_frontend_elim___redArg(lean_object* v_frontend_358_){
_start:
{
lean_inc(v_frontend_358_);
return v_frontend_358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_frontend_elim___redArg___boxed(lean_object* v_frontend_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l___private_Lean_Shell_0__Lean_ShellComponent_frontend_elim___redArg(v_frontend_359_);
lean_dec(v_frontend_359_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_frontend_elim(lean_object* v_motive_361_, uint8_t v_t_362_, lean_object* v_h_363_, lean_object* v_frontend_364_){
_start:
{
lean_inc(v_frontend_364_);
return v_frontend_364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_frontend_elim___boxed(lean_object* v_motive_365_, lean_object* v_t_366_, lean_object* v_h_367_, lean_object* v_frontend_368_){
_start:
{
uint8_t v_t_boxed_369_; lean_object* v_res_370_; 
v_t_boxed_369_ = lean_unbox(v_t_366_);
v_res_370_ = l___private_Lean_Shell_0__Lean_ShellComponent_frontend_elim(v_motive_365_, v_t_boxed_369_, v_h_367_, v_frontend_368_);
lean_dec(v_frontend_368_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_watchdog_elim___redArg(lean_object* v_watchdog_371_){
_start:
{
lean_inc(v_watchdog_371_);
return v_watchdog_371_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_watchdog_elim___redArg___boxed(lean_object* v_watchdog_372_){
_start:
{
lean_object* v_res_373_; 
v_res_373_ = l___private_Lean_Shell_0__Lean_ShellComponent_watchdog_elim___redArg(v_watchdog_372_);
lean_dec(v_watchdog_372_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_watchdog_elim(lean_object* v_motive_374_, uint8_t v_t_375_, lean_object* v_h_376_, lean_object* v_watchdog_377_){
_start:
{
lean_inc(v_watchdog_377_);
return v_watchdog_377_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_watchdog_elim___boxed(lean_object* v_motive_378_, lean_object* v_t_379_, lean_object* v_h_380_, lean_object* v_watchdog_381_){
_start:
{
uint8_t v_t_boxed_382_; lean_object* v_res_383_; 
v_t_boxed_382_ = lean_unbox(v_t_379_);
v_res_383_ = l___private_Lean_Shell_0__Lean_ShellComponent_watchdog_elim(v_motive_378_, v_t_boxed_382_, v_h_380_, v_watchdog_381_);
lean_dec(v_watchdog_381_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_worker_elim___redArg(lean_object* v_worker_384_){
_start:
{
lean_inc(v_worker_384_);
return v_worker_384_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_worker_elim___redArg___boxed(lean_object* v_worker_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l___private_Lean_Shell_0__Lean_ShellComponent_worker_elim___redArg(v_worker_385_);
lean_dec(v_worker_385_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_worker_elim(lean_object* v_motive_387_, uint8_t v_t_388_, lean_object* v_h_389_, lean_object* v_worker_390_){
_start:
{
lean_inc(v_worker_390_);
return v_worker_390_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellComponent_worker_elim___boxed(lean_object* v_motive_391_, lean_object* v_t_392_, lean_object* v_h_393_, lean_object* v_worker_394_){
_start:
{
uint8_t v_t_boxed_395_; lean_object* v_res_396_; 
v_t_boxed_395_ = lean_unbox(v_t_392_);
v_res_396_ = l___private_Lean_Shell_0__Lean_ShellComponent_worker_elim(v_motive_391_, v_t_boxed_395_, v_h_393_, v_worker_394_);
lean_dec(v_worker_394_);
return v_res_396_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__spec__0(lean_object* v_name_397_, lean_object* v_decl_398_, lean_object* v_ref_399_){
_start:
{
lean_object* v_defValue_401_; lean_object* v_descr_402_; lean_object* v_deprecation_x3f_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; 
v_defValue_401_ = lean_ctor_get(v_decl_398_, 0);
v_descr_402_ = lean_ctor_get(v_decl_398_, 1);
v_deprecation_x3f_403_ = lean_ctor_get(v_decl_398_, 2);
lean_inc(v_defValue_401_);
v___x_404_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_404_, 0, v_defValue_401_);
lean_inc(v_deprecation_x3f_403_);
lean_inc_ref(v_descr_402_);
lean_inc_n(v_name_397_, 2);
v___x_405_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_405_, 0, v_name_397_);
lean_ctor_set(v___x_405_, 1, v_ref_399_);
lean_ctor_set(v___x_405_, 2, v___x_404_);
lean_ctor_set(v___x_405_, 3, v_descr_402_);
lean_ctor_set(v___x_405_, 4, v_deprecation_x3f_403_);
v___x_406_ = lean_register_option(v_name_397_, v___x_405_);
if (lean_ptr_tag(v___x_406_) == 0)
{
lean_object* v___x_407_; uint8_t v_tag_408_; 
lean_dec_ref_known(v___x_406_, 1);
lean_inc(v_defValue_401_);
v___x_407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_407_, 0, v_name_397_);
lean_ctor_set(v___x_407_, 1, v_defValue_401_);
v_tag_408_ = 0;
struct lean_results_1 _res = {v___x_407_, v_tag_408_};
return _res;
}
else
{
lean_object* v_a_409_; uint8_t v_tag_410_; 
lean_dec(v_name_397_);
v_a_409_ = lean_ctor_get(v___x_406_, 0);
lean_inc(v_a_409_);
lean_dec_ref_known(v___x_406_, 1);
v_tag_410_ = 1;
struct lean_results_1 _res = {v_a_409_, v_tag_410_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__spec__0___boxed(lean_object* v_name_411_, lean_object* v_decl_412_, lean_object* v_ref_413_, lean_object* v_a_414_){
_start:
{
lean_object* v_res_415_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__spec__0(v_name_411_, v_decl_412_, v_ref_413_);
v_res_415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_415_, 0, _res.v0);
}
lean_dec_ref(v_decl_412_);
return v_res_415_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_419_ = lean_box(0);
v___x_420_ = lean_internal_get_default_max_memory(v___x_419_);
return v___x_420_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_421_ = lean_box(0);
v___x_422_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shortVersionString___closed__0));
v___x_423_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_, &l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__once, _init_l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_);
v___x_424_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_424_, 0, v___x_423_);
lean_ctor_set(v___x_424_, 1, v___x_422_);
lean_ctor_set(v___x_424_, 2, v___x_421_);
return v___x_424_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; 
v___x_448_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_initFn___closed__1_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_));
v___x_449_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_, &l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__once, _init_l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_);
v___x_450_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_initFn___closed__13_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_));
return l_Lean_Option_register___at___00__private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__spec__0(v___x_448_, v___x_449_, v___x_450_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2____boxed(lean_object* v_a_453_){
_start:
{
lean_object* v_res_454_; 
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2_();
v_res_454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_454_, 0, _res.v0);
}
return v_res_454_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_458_ = lean_box(0);
v___x_459_ = lean_internal_get_default_max_heartbeat(v___x_458_);
return v___x_459_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_460_ = lean_box(0);
v___x_461_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shortVersionString___closed__0));
v___x_462_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_, &l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2__once, _init_l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_);
v___x_463_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_463_, 0, v___x_462_);
lean_ctor_set(v___x_463_, 1, v___x_461_);
lean_ctor_set(v___x_463_, 2, v___x_460_);
return v___x_463_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; 
v___x_468_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_initFn___closed__1_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_));
v___x_469_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_, &l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2__once, _init_l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_);
v___x_470_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_initFn___closed__4_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_));
return l_Lean_Option_register___at___00__private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2__spec__0(v___x_468_, v___x_469_, v___x_470_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2____boxed(lean_object* v_a_473_){
_start:
{
lean_object* v_res_474_; 
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2_();
v_res_474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_474_, 0, _res.v0);
}
return v_res_474_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__spec__0(lean_object* v_name_475_, lean_object* v_decl_476_, lean_object* v_ref_477_){
_start:
{
lean_object* v_defValue_479_; lean_object* v_descr_480_; lean_object* v_deprecation_x3f_481_; lean_object* v___x_482_; uint8_t v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v_defValue_479_ = lean_ctor_get(v_decl_476_, 0);
v_descr_480_ = lean_ctor_get(v_decl_476_, 1);
v_deprecation_x3f_481_ = lean_ctor_get(v_decl_476_, 2);
v___x_482_ = lean_alloc_ctor(1, 0, 1);
v___x_483_ = lean_unbox(v_defValue_479_);
lean_ctor_set_uint8(v___x_482_, 0, v___x_483_);
lean_inc(v_deprecation_x3f_481_);
lean_inc_ref(v_descr_480_);
lean_inc_n(v_name_475_, 2);
v___x_484_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_484_, 0, v_name_475_);
lean_ctor_set(v___x_484_, 1, v_ref_477_);
lean_ctor_set(v___x_484_, 2, v___x_482_);
lean_ctor_set(v___x_484_, 3, v_descr_480_);
lean_ctor_set(v___x_484_, 4, v_deprecation_x3f_481_);
v___x_485_ = lean_register_option(v_name_475_, v___x_484_);
if (lean_ptr_tag(v___x_485_) == 0)
{
lean_object* v___x_486_; uint8_t v_tag_487_; 
lean_dec_ref_known(v___x_485_, 1);
lean_inc(v_defValue_479_);
v___x_486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_486_, 0, v_name_475_);
lean_ctor_set(v___x_486_, 1, v_defValue_479_);
v_tag_487_ = 0;
struct lean_results_1 _res = {v___x_486_, v_tag_487_};
return _res;
}
else
{
lean_object* v_a_488_; uint8_t v_tag_489_; 
lean_dec(v_name_475_);
v_a_488_ = lean_ctor_get(v___x_485_, 0);
lean_inc(v_a_488_);
lean_dec_ref_known(v___x_485_, 1);
v_tag_489_ = 1;
struct lean_results_1 _res = {v_a_488_, v_tag_489_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__spec__0___boxed(lean_object* v_name_490_, lean_object* v_decl_491_, lean_object* v_ref_492_, lean_object* v_a_493_){
_start:
{
lean_object* v_res_494_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__spec__0(v_name_490_, v_decl_491_, v_ref_492_);
v_res_494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_494_, 0, _res.v0);
}
lean_dec_ref(v_decl_491_);
return v_res_494_;
}
}
static uint8_t _init_l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_498_; uint8_t v___x_499_; 
v___x_498_ = lean_box(0);
v___x_499_ = lean_internal_get_default_verbose(v___x_498_);
return v___x_499_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_500_; lean_object* v___x_501_; uint8_t v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_500_ = lean_box(0);
v___x_501_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shortVersionString___closed__0));
v___x_502_ = lean_uint8_once(&l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_, &l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__once, _init_l___private_Lean_Shell_0__Lean_initFn___closed__2_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_);
v___x_503_ = lean_box(v___x_502_);
v___x_504_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_504_, 0, v___x_503_);
lean_ctor_set(v___x_504_, 1, v___x_501_);
lean_ctor_set(v___x_504_, 2, v___x_500_);
return v___x_504_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; 
v___x_509_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_initFn___closed__1_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_));
v___x_510_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_, &l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__once, _init_l___private_Lean_Shell_0__Lean_initFn___closed__3_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_);
v___x_511_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_initFn___closed__4_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_));
return l_Lean_Option_register___at___00__private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2__spec__0(v___x_509_, v___x_510_, v___x_511_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2____boxed(lean_object* v_a_514_){
_start:
{
lean_object* v_res_515_; 
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2_();
v_res_515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_515_, 0, _res.v0);
}
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_getOptionOverrides___boxed(lean_object* v_x_00___x40_Lean_Shell_1930944040____hygCtx___hyg_517_){
_start:
{
lean_object* v_res_518_; 
v_res_518_ = lean_internal_get_option_overrides(v_x_00___x40_Lean_Shell_1930944040____hygCtx___hyg_517_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_Internal_getBelieverTrustLevel___boxed(lean_object* v_x_00___x40_Lean_Shell_1075205639____hygCtx___hyg_520_){
_start:
{
uint32_t v_res_521_; lean_object* v_r_522_; 
v_res_521_ = lean_internal_get_believer_trust_level(v_x_00___x40_Lean_Shell_1075205639____hygCtx___hyg_520_);
v_r_522_ = lean_box_uint32(v_res_521_);
return v_r_522_;
}
}
static uint32_t _init_l___private_Lean_Shell_0__Lean_defaultTrustLevel___closed__0(void){
_start:
{
lean_object* v___x_523_; uint32_t v___x_524_; 
v___x_523_ = lean_box(0);
v___x_524_ = lean_internal_get_believer_trust_level(v___x_523_);
return v___x_524_;
}
}
static uint32_t _init_l___private_Lean_Shell_0__Lean_defaultTrustLevel___closed__1(void){
_start:
{
uint32_t v___x_525_; uint32_t v___x_526_; uint32_t v___x_527_; 
v___x_525_ = 1;
v___x_526_ = lean_uint32_once(&l___private_Lean_Shell_0__Lean_defaultTrustLevel___closed__0, &l___private_Lean_Shell_0__Lean_defaultTrustLevel___closed__0_once, _init_l___private_Lean_Shell_0__Lean_defaultTrustLevel___closed__0);
v___x_527_ = lean_uint32_add(v___x_526_, v___x_525_);
return v___x_527_;
}
}
static uint32_t _init_l___private_Lean_Shell_0__Lean_defaultTrustLevel(void){
_start:
{
uint32_t v___x_528_; 
v___x_528_ = lean_uint32_once(&l___private_Lean_Shell_0__Lean_defaultTrustLevel___closed__1, &l___private_Lean_Shell_0__Lean_defaultTrustLevel___closed__1_once, _init_l___private_Lean_Shell_0__Lean_defaultTrustLevel___closed__1);
return v___x_528_;
}
}
static uint32_t _init_l___private_Lean_Shell_0__Lean_defaultNumThreads___closed__0(void){
_start:
{
lean_object* v___x_529_; uint32_t v___x_530_; 
v___x_529_ = lean_box(0);
v___x_530_ = lean_internal_get_hardware_concurrency(v___x_529_);
return v___x_530_;
}
}
static uint32_t _init_l___private_Lean_Shell_0__Lean_defaultNumThreads(void){
_start:
{
uint8_t v___x_531_; 
v___x_531_ = lean_uint8_once(&l___private_Lean_Shell_0__Lean_displayHelp___closed__40, &l___private_Lean_Shell_0__Lean_displayHelp___closed__40_once, _init_l___private_Lean_Shell_0__Lean_displayHelp___closed__40);
if (v___x_531_ == 0)
{
uint32_t v___x_532_; 
v___x_532_ = 0;
return v___x_532_;
}
else
{
uint32_t v___x_533_; 
v___x_533_ = lean_uint32_once(&l___private_Lean_Shell_0__Lean_defaultNumThreads___closed__0, &l___private_Lean_Shell_0__Lean_defaultNumThreads___closed__0_once, _init_l___private_Lean_Shell_0__Lean_defaultNumThreads___closed__0);
return v___x_533_;
}
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_mkShellOptions___redArg___closed__1(void){
_start:
{
lean_object* v___x_536_; uint32_t v___x_537_; uint32_t v___x_538_; uint8_t v___x_539_; uint8_t v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; 
v___x_536_ = lean_box(0);
v___x_537_ = l___private_Lean_Shell_0__Lean_defaultNumThreads;
v___x_538_ = l___private_Lean_Shell_0__Lean_defaultTrustLevel;
v___x_539_ = 0;
v___x_540_ = 0;
v___x_541_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_mkShellOptions___redArg___closed__0));
v___x_542_ = l_Lean_Options_empty;
v___x_543_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v___x_543_, 0, v___x_542_);
lean_ctor_set(v___x_543_, 1, v___x_541_);
lean_ctor_set(v___x_543_, 2, v___x_542_);
lean_ctor_set(v___x_543_, 3, v___x_536_);
lean_ctor_set(v___x_543_, 4, v___x_536_);
lean_ctor_set(v___x_543_, 5, v___x_536_);
lean_ctor_set(v___x_543_, 6, v___x_536_);
lean_ctor_set(v___x_543_, 7, v___x_536_);
lean_ctor_set(v___x_543_, 8, v___x_536_);
lean_ctor_set(v___x_543_, 9, v___x_541_);
lean_ctor_set(v___x_543_, 10, v___x_536_);
lean_ctor_set(v___x_543_, 11, v___x_536_);
lean_ctor_set(v___x_543_, 12, v___x_536_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*13 + 8, v___x_540_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*13 + 9, v___x_539_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*13 + 10, v___x_539_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*13 + 11, v___x_539_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*13 + 12, v___x_539_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*13 + 13, v___x_539_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*13 + 14, v___x_539_);
lean_ctor_set_uint32(v___x_543_, sizeof(void*)*13, v___x_538_);
lean_ctor_set_uint32(v___x_543_, sizeof(void*)*13 + 4, v___x_537_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*13 + 15, v___x_539_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*13 + 16, v___x_539_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*13 + 17, v___x_539_);
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_mkShellOptions___redArg(){
_start:
{
lean_object* v___x_545_; 
v___x_545_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_mkShellOptions___redArg___closed__1, &l___private_Lean_Shell_0__Lean_mkShellOptions___redArg___closed__1_once, _init_l___private_Lean_Shell_0__Lean_mkShellOptions___redArg___closed__1);
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_mkShellOptions___redArg___boxed(lean_object* v___dummy_546_){
_start:
{
lean_object* v_res_547_; 
v_res_547_ = l___private_Lean_Shell_0__Lean_mkShellOptions___redArg();
return v_res_547_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_mkShellOptions___closed__0(void){
_start:
{
lean_object* v___x_548_; 
v___x_548_ = l___private_Lean_Shell_0__Lean_mkShellOptions___redArg();
return v___x_548_;
}
}
LEAN_EXPORT lean_object* lean_shell_options_mk(lean_object* v_x_549_){
_start:
{
lean_object* v___x_550_; 
v___x_550_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_mkShellOptions___closed__0, &l___private_Lean_Shell_0__Lean_mkShellOptions___closed__0_once, _init_l___private_Lean_Shell_0__Lean_mkShellOptions___closed__0);
return v___x_550_;
}
}
LEAN_EXPORT uint8_t lean_shell_options_get_run(lean_object* v_opts_551_){
_start:
{
uint8_t v_run_552_; 
v_run_552_ = lean_ctor_get_uint8(v_opts_551_, sizeof(void*)*13 + 17);
lean_dec_ref(v_opts_551_);
return v_run_552_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_getRun___boxed(lean_object* v_opts_553_){
_start:
{
uint8_t v_res_554_; lean_object* v_r_555_; 
v_res_554_ = lean_shell_options_get_run(v_opts_553_);
v_r_555_ = lean_box(v_res_554_);
return v_r_555_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Shell_0__Lean_ShellOptions_getProfiler_spec__0(lean_object* v_opts_556_, lean_object* v_opt_557_){
_start:
{
lean_object* v_name_558_; lean_object* v_defValue_559_; lean_object* v_map_560_; lean_object* v___x_561_; 
v_name_558_ = lean_ctor_get(v_opt_557_, 0);
v_defValue_559_ = lean_ctor_get(v_opt_557_, 1);
v_map_560_ = lean_ctor_get(v_opts_556_, 0);
v___x_561_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_560_, v_name_558_);
if (!lean_is_scalar(v___x_561_))
{
lean_object* v_val_563_; 
v_val_563_ = lean_ctor_get(v___x_561_, 0);
lean_inc(v_val_563_);
lean_dec_ref_known(v___x_561_, 1);
if (lean_obj_tag(v_val_563_) == 1)
{
uint8_t v_v_564_; 
v_v_564_ = lean_ctor_get_uint8(v_val_563_, 0);
lean_dec_ref_known(v_val_563_, 0);
return v_v_564_;
}
else
{
uint8_t v___x_565_; 
lean_dec(v_val_563_);
v___x_565_ = lean_unbox(v_defValue_559_);
return v___x_565_;
}
}
else
{
uint8_t v___x_562_; 
v___x_562_ = lean_unbox(v_defValue_559_);
return v___x_562_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Shell_0__Lean_ShellOptions_getProfiler_spec__0___boxed(lean_object* v_opts_566_, lean_object* v_opt_567_){
_start:
{
uint8_t v_res_568_; lean_object* v_r_569_; 
v_res_568_ = l_Lean_Option_get___at___00__private_Lean_Shell_0__Lean_ShellOptions_getProfiler_spec__0(v_opts_566_, v_opt_567_);
lean_dec_ref(v_opt_567_);
lean_dec_ref(v_opts_566_);
v_r_569_ = lean_box(v_res_568_);
return v_r_569_;
}
}
LEAN_EXPORT uint8_t lean_shell_options_get_profiler(lean_object* v_opts_570_){
_start:
{
lean_object* v_leanOpts_571_; lean_object* v___x_572_; uint8_t v___x_573_; 
v_leanOpts_571_ = lean_ctor_get(v_opts_570_, 0);
lean_inc_ref(v_leanOpts_571_);
lean_dec_ref(v_opts_570_);
v___x_572_ = l_Lean_profiler;
v___x_573_ = l_Lean_Option_get___at___00__private_Lean_Shell_0__Lean_ShellOptions_getProfiler_spec__0(v_leanOpts_571_, v___x_572_);
lean_dec_ref(v_leanOpts_571_);
return v___x_573_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_getProfiler___boxed(lean_object* v_opts_574_){
_start:
{
uint8_t v_res_575_; lean_object* v_r_576_; 
v_res_575_ = lean_shell_options_get_profiler(v_opts_574_);
v_r_576_ = lean_box(v_res_575_);
return v_r_576_;
}
}
LEAN_EXPORT uint32_t lean_shell_options_get_num_threads(lean_object* v_opts_577_){
_start:
{
uint32_t v_numThreads_578_; 
v_numThreads_578_ = lean_ctor_get_uint32(v_opts_577_, sizeof(void*)*13 + 4);
lean_dec_ref(v_opts_577_);
return v_numThreads_578_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_getNumThreads___boxed(lean_object* v_opts_579_){
_start:
{
uint32_t v_res_580_; lean_object* v_r_581_; 
v_res_580_ = lean_shell_options_get_num_threads(v_opts_579_);
v_r_581_ = lean_box_uint32(v_res_580_);
return v_r_581_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_checkOptArg(lean_object* v_optName_584_, lean_object* v_optArg_x3f_585_){
_start:
{
if (lean_obj_tag(v_optArg_x3f_585_) == 1)
{
lean_object* v_val_587_; uint8_t v_tag_588_; 
v_val_587_ = lean_ctor_get(v_optArg_x3f_585_, 0);
v_tag_588_ = 0;
lean_inc(v_val_587_);
struct lean_results_1 _res = {v_val_587_, v_tag_588_};
return _res;
}
else
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; uint8_t v_tag_594_; 
v___x_589_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_checkOptArg___closed__0));
v___x_590_ = lean_string_append(v___x_589_, v_optName_584_);
v___x_591_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_checkOptArg___closed__1));
v___x_592_ = lean_string_append(v___x_590_, v___x_591_);
v___x_593_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_593_, 0, v___x_592_);
v_tag_594_ = 1;
struct lean_results_1 _res = {v___x_593_, v_tag_594_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_checkOptArg___boxed(lean_object* v_optName_595_, lean_object* v_optArg_x3f_596_, lean_object* v_a_597_){
_start:
{
lean_object* v_res_598_; 
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v_optName_595_, v_optArg_x3f_596_);
v_res_598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_598_, 0, _res.v0);
}
lean_dec(v_optArg_x3f_596_);
lean_dec_ref(v_optName_595_);
return v_res_598_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__0(lean_object* v_o_602_, lean_object* v_k_603_, lean_object* v_v_604_){
_start:
{
lean_object* v_map_605_; uint8_t v_hasTrace_606_; lean_object* v___x_608_; uint8_t v_isShared_609_; uint8_t v_isSharedCheck_620_; 
v_map_605_ = lean_ctor_get(v_o_602_, 0);
v_hasTrace_606_ = lean_ctor_get_uint8(v_o_602_, sizeof(void*)*1);
v_isSharedCheck_620_ = !lean_is_exclusive(v_o_602_);
if (v_isSharedCheck_620_ == 0)
{
v___x_608_ = v_o_602_;
v_isShared_609_ = v_isSharedCheck_620_;
goto v_resetjp_607_;
}
else
{
lean_inc(v_map_605_);
lean_dec(v_o_602_);
v___x_608_ = lean_box(0);
v_isShared_609_ = v_isSharedCheck_620_;
goto v_resetjp_607_;
}
v_resetjp_607_:
{
lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_610_, 0, v_v_604_);
lean_inc(v_k_603_);
v___x_611_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_603_, v___x_610_, v_map_605_);
if (v_hasTrace_606_ == 0)
{
lean_object* v___x_612_; uint8_t v___x_613_; lean_object* v___x_615_; 
v___x_612_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__0___closed__1));
v___x_613_ = l_Lean_Name_isPrefixOf(v___x_612_, v_k_603_);
lean_dec(v_k_603_);
if (v_isShared_609_ == 0)
{
lean_ctor_set(v___x_608_, 0, v___x_611_);
v___x_615_ = v___x_608_;
goto v_reusejp_614_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v___x_611_);
v___x_615_ = v_reuseFailAlloc_616_;
goto v_reusejp_614_;
}
v_reusejp_614_:
{
lean_ctor_set_uint8(v___x_615_, sizeof(void*)*1, v___x_613_);
return v___x_615_;
}
}
else
{
lean_object* v___x_618_; 
lean_dec(v_k_603_);
if (v_isShared_609_ == 0)
{
lean_ctor_set(v___x_608_, 0, v___x_611_);
v___x_618_ = v___x_608_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_619_; 
v_reuseFailAlloc_619_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_619_, 0, v___x_611_);
lean_ctor_set_uint8(v_reuseFailAlloc_619_, sizeof(void*)*1, v_hasTrace_606_);
v___x_618_ = v_reuseFailAlloc_619_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
return v___x_618_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__1___redArg(lean_object* v___x_621_, lean_object* v_arg_622_, lean_object* v_a_623_, lean_object* v_b_624_){
_start:
{
uint8_t v_decide_625_; 
v_decide_625_ = lean_nat_dec_eq(v_a_623_, v___x_621_);
if (v_decide_625_ == 0)
{
uint32_t v___x_626_; uint32_t v___x_627_; uint8_t v___x_628_; 
v___x_626_ = lean_string_utf8_get_fast(v_arg_622_, v_a_623_);
v___x_627_ = 61;
v___x_628_ = lean_uint32_dec_eq(v___x_626_, v___x_627_);
if (v___x_628_ == 0)
{
lean_object* v___x_629_; lean_object* v___x_630_; 
v___x_629_ = lean_box(0);
v___x_630_ = lean_string_utf8_next_fast(v_arg_622_, v_a_623_);
lean_dec(v_a_623_);
v_a_623_ = v___x_630_;
v_b_624_ = v___x_629_;
goto _start;
}
else
{
lean_object* v___x_632_; 
v___x_632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_632_, 0, v_a_623_);
return v___x_632_;
}
}
else
{
lean_dec(v_a_623_);
lean_inc(v_b_624_);
return v_b_624_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__1___redArg___boxed(lean_object* v___x_633_, lean_object* v_arg_634_, lean_object* v_a_635_, lean_object* v_b_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__1___redArg(v___x_633_, v_arg_634_, v_a_635_, v_b_636_);
lean_dec(v_b_636_);
lean_dec_ref(v_arg_634_);
lean_dec(v___x_633_);
return v_res_637_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_setConfigOption(lean_object* v_opts_641_, lean_object* v_arg_642_){
_start:
{
lean_object* v___y_645_; lean_object* v_searcher_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; 
v_searcher_664_ = lean_unsigned_to_nat(0u);
v___x_665_ = lean_string_utf8_byte_size(v_arg_642_);
v___x_666_ = lean_box(0);
v___x_667_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__1___redArg(v___x_665_, v_arg_642_, v_searcher_664_, v___x_666_);
if (!lean_is_scalar(v___x_667_))
{
lean_object* v_val_668_; 
v_val_668_ = lean_ctor_get(v___x_667_, 0);
lean_inc(v_val_668_);
lean_dec_ref_known(v___x_667_, 1);
v___y_645_ = v_val_668_;
goto v___jp_644_;
}
else
{
v___y_645_ = v___x_665_;
goto v___jp_644_;
}
v___jp_644_:
{
lean_object* v___x_646_; uint8_t v_decide_647_; 
v___x_646_ = lean_string_utf8_byte_size(v_arg_642_);
v_decide_647_ = lean_nat_dec_eq(v___y_645_, v___x_646_);
if (v_decide_647_ == 0)
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v_name_650_; lean_object* v___x_651_; lean_object* v_val_652_; lean_object* v___y_653_; uint8_t v___y_654_; 
v___x_648_ = lean_unsigned_to_nat(0u);
lean_inc(v___y_645_);
lean_inc_ref(v_arg_642_);
v___x_649_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_649_, 0, v_arg_642_);
lean_ctor_set(v___x_649_, 1, v___x_648_);
lean_ctor_set(v___x_649_, 2, v___y_645_);
v_name_650_ = l_String_Slice_toName(v___x_649_);
lean_dec_ref_known(v___x_649_, 3);
v___x_651_ = lean_string_utf8_next_fast(v_arg_642_, v___y_645_);
lean_dec(v___y_645_);
v_val_652_ = lean_string_utf8_extract_fast(v_arg_642_, v___x_651_, v___x_646_);
lean_dec_ref(v_arg_642_);
{
struct lean_results_1 _res = l_Lean_getOptionDecls();
v___y_653_ = _res.v0;
v___y_654_ = _res.v1;
}
if (v___y_654_ == 0)
{
lean_object* v___x_655_; 
v___x_655_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___y_653_, v_name_650_);
lean_dec(v___y_653_);
if (lean_obj_tag(v___x_655_) == 1)
{
lean_object* v_val_656_; 
v_val_656_ = lean_ctor_get(v___x_655_, 0);
lean_inc(v_val_656_);
lean_dec_ref_known(v___x_655_, 1);
return l_Lean_Language_Lean_setOption(v_opts_641_, v_val_656_, v_name_650_, v_val_652_);
}
else
{
lean_object* v___x_659_; uint8_t v_tag_660_; 
lean_dec(v___x_655_);
v___x_659_ = l_Lean_Options_set___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__0(v_opts_641_, v_name_650_, v_val_652_);
v_tag_660_ = 0;
struct lean_results_1 _res = {v___x_659_, v_tag_660_};
return _res;
}
}
else
{
uint8_t v_tag_661_; 
lean_dec_ref(v_val_652_);
lean_dec(v_name_650_);
lean_dec_ref(v_opts_641_);
v_tag_661_ = 1;
struct lean_results_1 _res = {v___y_653_, v_tag_661_};
return _res;
}
}
else
{
lean_object* v___x_662_; uint8_t v_tag_663_; 
lean_dec(v___y_645_);
lean_dec_ref(v_arg_642_);
lean_dec_ref(v_opts_641_);
v___x_662_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_setConfigOption___closed__1));
v_tag_663_ = 1;
struct lean_results_1 _res = {v___x_662_, v_tag_663_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_setConfigOption___boxed(lean_object* v_opts_669_, lean_object* v_arg_670_, lean_object* v_a_671_){
_start:
{
lean_object* v_res_672_; 
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_setConfigOption(v_opts_669_, v_arg_670_);
v_res_672_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_672_, 0, _res.v0);
}
return v_res_672_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__1(lean_object* v___x_673_, lean_object* v___x_674_, lean_object* v_arg_675_, lean_object* v_inst_676_, lean_object* v_R_677_, lean_object* v_a_678_, lean_object* v_b_679_, lean_object* v_c_680_){
_start:
{
lean_object* v___x_681_; 
v___x_681_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__1___redArg(v___x_673_, v_arg_675_, v_a_678_, v_b_679_);
return v___x_681_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__1___boxed(lean_object* v___x_682_, lean_object* v___x_683_, lean_object* v_arg_684_, lean_object* v_inst_685_, lean_object* v_R_686_, lean_object* v_a_687_, lean_object* v_b_688_, lean_object* v_c_689_){
_start:
{
lean_object* v_res_690_; 
v_res_690_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__1(v___x_682_, v___x_683_, v_arg_684_, v_inst_685_, v_R_686_, v_a_687_, v_b_688_, v_c_689_);
lean_dec(v_b_688_);
lean_dec_ref(v_arg_684_);
lean_dec_ref(v___x_683_);
lean_dec(v___x_682_);
return v_res_690_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint(lean_object* v_msg_692_){
_start:
{
lean_object* v___f_694_; lean_object* v___y_695_; uint8_t v___y_696_; 
v___f_694_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___redArg(v___f_694_, v_msg_692_);
v___y_695_ = _res.v0;
v___y_696_ = _res.v1;
}
if (v___y_696_ == 0)
{
uint8_t v_tag_697_; 
v_tag_697_ = 0;
struct lean_results_1 _res = {v___y_695_, v_tag_697_};
return _res;
}
else
{
lean_object* v___x_698_; uint8_t v_tag_699_; 
lean_dec(v___y_695_);
v___x_698_ = lean_box(0);
v_tag_699_ = 0;
struct lean_results_1 _res = {v___x_698_, v_tag_699_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint___boxed(lean_object* v_msg_700_, lean_object* v_a_701_){
_start:
{
lean_object* v_res_702_; 
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint(v_msg_700_);
v_res_702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_702_, 0, _res.v0);
}
return v_res_702_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1(void){
_start:
{
uint32_t v___x_705_; lean_object* v___x_706_; 
v___x_705_ = 1;
v___x_706_ = lean_box_uint32(v___x_705_);
return v___x_706_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg(lean_object* v_x_707_){
_start:
{
lean_object* v___x_717_; 
v___x_717_ = lean_apply_1(v_x_707_, lean_box(0));
if (lean_ptr_tag(v___x_717_) == 0)
{
lean_object* v_a_718_; uint8_t v_tag_719_; 
v_a_718_ = lean_ctor_get(v___x_717_, 0);
lean_inc(v_a_718_);
lean_dec_ref_known(v___x_717_, 1);
v_tag_719_ = 0;
struct lean_results_1 _res = {v_a_718_, v_tag_719_};
return _res;
}
else
{
lean_object* v_a_720_; lean_object* v___x_726_; lean_object* v___f_727_; lean_object* v___y_728_; uint8_t v___y_729_; 
v_a_720_ = lean_ctor_get(v___x_717_, 0);
lean_inc(v_a_720_);
lean_dec_ref_known(v___x_717_, 1);
v___x_726_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
v___f_727_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___redArg(v___f_727_, v___x_726_);
v___y_728_ = _res.v0;
v___y_729_ = _res.v1;
}
lean_dec(v___y_728_);
goto v___jp_721_;
v___jp_721_:
{
lean_object* v___x_722_; lean_object* v___f_723_; lean_object* v___y_724_; uint8_t v___y_725_; 
v___x_722_ = lean_io_error_to_string(v_a_720_);
v___f_723_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___redArg(v___f_723_, v___x_722_);
v___y_724_ = _res.v0;
v___y_725_ = _res.v1;
}
lean_dec(v___y_724_);
goto v___jp_712_;
}
}
v___jp_709_:
{
uint8_t v_tag_710_; lean_object* v___x_711_; 
v_tag_710_ = 1;
v___x_711_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_711_, v_tag_710_};
return _res;
}
v___jp_712_:
{
lean_object* v___x_713_; lean_object* v___f_714_; lean_object* v___y_715_; uint8_t v___y_716_; 
v___x_713_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
v___f_714_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___redArg(v___f_714_, v___x_713_);
v___y_715_ = _res.v0;
v___y_716_ = _res.v1;
}
lean_dec(v___y_715_);
goto v___jp_709_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed(lean_object* v_x_730_, lean_object* v_a_731_){
_start:
{
lean_object* v_res_732_; 
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg(v_x_730_);
v_res_732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_732_, 0, _res.v0);
}
return v_res_732_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO(lean_object* v_00_u03b1_733_, lean_object* v_x_734_){
_start:
{
lean_object* v___x_744_; 
v___x_744_ = lean_apply_1(v_x_734_, lean_box(0));
if (lean_ptr_tag(v___x_744_) == 0)
{
lean_object* v_a_745_; uint8_t v_tag_746_; 
v_a_745_ = lean_ctor_get(v___x_744_, 0);
lean_inc(v_a_745_);
lean_dec_ref_known(v___x_744_, 1);
v_tag_746_ = 0;
struct lean_results_1 _res = {v_a_745_, v_tag_746_};
return _res;
}
else
{
lean_object* v_a_747_; lean_object* v___x_753_; lean_object* v___f_754_; lean_object* v___y_755_; uint8_t v___y_756_; 
v_a_747_ = lean_ctor_get(v___x_744_, 0);
lean_inc(v_a_747_);
lean_dec_ref_known(v___x_744_, 1);
v___x_753_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
v___f_754_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___redArg(v___f_754_, v___x_753_);
v___y_755_ = _res.v0;
v___y_756_ = _res.v1;
}
lean_dec(v___y_755_);
goto v___jp_748_;
v___jp_748_:
{
lean_object* v___x_749_; lean_object* v___f_750_; lean_object* v___y_751_; uint8_t v___y_752_; 
v___x_749_ = lean_io_error_to_string(v_a_747_);
v___f_750_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___redArg(v___f_750_, v___x_749_);
v___y_751_ = _res.v0;
v___y_752_ = _res.v1;
}
lean_dec(v___y_751_);
goto v___jp_739_;
}
}
v___jp_736_:
{
uint8_t v_tag_737_; lean_object* v___x_738_; 
v_tag_737_ = 1;
v___x_738_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_738_, v_tag_737_};
return _res;
}
v___jp_739_:
{
lean_object* v___x_740_; lean_object* v___f_741_; lean_object* v___y_742_; uint8_t v___y_743_; 
v___x_740_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
v___f_741_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___redArg(v___f_741_, v___x_740_);
v___y_742_ = _res.v0;
v___y_743_ = _res.v1;
}
lean_dec(v___y_742_);
goto v___jp_736_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___boxed(lean_object* v_00_u03b1_757_, lean_object* v_x_758_, lean_object* v_a_759_){
_start:
{
lean_object* v_res_760_; 
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO(v_00_u03b1_757_, v_x_758_);
v_res_760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_760_, 0, _res.v0);
}
return v_res_760_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_ShellOptions_process_throwExpectedNumeric(lean_object* v_opt_763_){
_start:
{
lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___f_772_; lean_object* v___y_773_; uint8_t v___y_774_; 
v___x_768_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_throwExpectedNumeric___closed__0));
v___x_769_ = lean_string_append(v___x_768_, v_opt_763_);
v___x_770_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_throwExpectedNumeric___closed__1));
v___x_771_ = lean_string_append(v___x_769_, v___x_770_);
v___f_772_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___redArg(v___f_772_, v___x_771_);
v___y_773_ = _res.v0;
v___y_774_ = _res.v1;
}
lean_dec(v___y_773_);
goto v___jp_765_;
v___jp_765_:
{
uint8_t v_tag_766_; lean_object* v___x_767_; 
v_tag_766_ = 1;
v___x_767_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_767_, v_tag_766_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_throwExpectedNumeric___boxed(lean_object* v_opt_775_, lean_object* v_a_776_){
_start:
{
lean_object* v_res_777_; 
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_ShellOptions_process_throwExpectedNumeric(v_opt_775_);
v_res_777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_777_, 0, _res.v0);
}
lean_dec_ref(v_opt_775_);
return v_res_777_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_ShellOptions_process_throwTooLarge(lean_object* v_opt_780_){
_start:
{
lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___f_789_; lean_object* v___y_790_; uint8_t v___y_791_; 
v___x_785_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_throwTooLarge___closed__0));
v___x_786_ = lean_string_append(v___x_785_, v_opt_780_);
v___x_787_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_throwTooLarge___closed__1));
v___x_788_ = lean_string_append(v___x_786_, v___x_787_);
v___f_789_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_eprint___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___redArg(v___f_789_, v___x_788_);
v___y_790_ = _res.v0;
v___y_791_ = _res.v1;
}
lean_dec(v___y_790_);
goto v___jp_782_;
v___jp_782_:
{
uint8_t v_tag_783_; lean_object* v___x_784_; 
v_tag_783_ = 1;
v___x_784_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_784_, v_tag_783_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process_throwTooLarge___boxed(lean_object* v_opt_792_, lean_object* v_a_793_){
_start:
{
lean_object* v_res_794_; 
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_ShellOptions_process_throwTooLarge(v_opt_792_);
v_res_794_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_794_, 0, _res.v0);
}
lean_dec_ref(v_opt_792_);
return v_res_794_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(lean_object* v_s_795_){
_start:
{
lean_object* v___x_797_; lean_object* v_putStr_798_; lean_object* v___x_799_; 
v___x_797_ = lean_get_stderr();
v_putStr_798_ = lean_ctor_get(v___x_797_, 4);
lean_inc_ref(v_putStr_798_);
lean_dec_ref(v___x_797_);
v___x_799_ = lean_apply_2(v_putStr_798_, v_s_795_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_799_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_799_);
lean_dec_ref(v___x_799_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0___boxed(lean_object* v_s_800_, lean_object* v_a_801_){
_start:
{
lean_object* v_res_802_; 
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v_s_800_);
v_res_802_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_802_, 0, _res.v0);
}
return v_res_802_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_print___at___00IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3_spec__5(lean_object* v_s_803_){
_start:
{
lean_object* v___x_805_; lean_object* v_putStr_806_; lean_object* v___x_807_; 
v___x_805_ = lean_get_stdout();
v_putStr_806_ = lean_ctor_get(v___x_805_, 4);
lean_inc_ref(v_putStr_806_);
lean_dec_ref(v___x_805_);
v___x_807_ = lean_apply_2(v_putStr_806_, v_s_803_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_807_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_807_);
lean_dec_ref(v___x_807_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3_spec__5___boxed(lean_object* v_s_808_, lean_object* v_a_809_){
_start:
{
lean_object* v_res_810_; 
{
struct lean_results_1 _res = l_IO_print___at___00IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3_spec__5(v_s_808_);
v_res_810_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_810_, 0, _res.v0);
}
return v_res_810_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(lean_object* v_s_811_){
_start:
{
uint32_t v___x_813_; lean_object* v___x_814_; 
v___x_813_ = 10;
v___x_814_ = lean_string_push(v_s_811_, v___x_813_);
return l_IO_print___at___00IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3_spec__5(v___x_814_);
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3___boxed(lean_object* v_s_817_, lean_object* v_a_818_){
_start:
{
lean_object* v_res_819_; 
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(v_s_817_);
v_res_819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_819_, 0, _res.v0);
}
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__1_spec__1(lean_object* v_o_820_, lean_object* v_k_821_, uint8_t v_v_822_){
_start:
{
lean_object* v_map_823_; uint8_t v_hasTrace_824_; lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_838_; 
v_map_823_ = lean_ctor_get(v_o_820_, 0);
v_hasTrace_824_ = lean_ctor_get_uint8(v_o_820_, sizeof(void*)*1);
v_isSharedCheck_838_ = !lean_is_exclusive(v_o_820_);
if (v_isSharedCheck_838_ == 0)
{
v___x_826_ = v_o_820_;
v_isShared_827_ = v_isSharedCheck_838_;
goto v_resetjp_825_;
}
else
{
lean_inc(v_map_823_);
lean_dec(v_o_820_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_838_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
lean_object* v___x_828_; lean_object* v___x_829_; 
v___x_828_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_828_, 0, v_v_822_);
lean_inc(v_k_821_);
v___x_829_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_821_, v___x_828_, v_map_823_);
if (v_hasTrace_824_ == 0)
{
lean_object* v___x_830_; uint8_t v___x_831_; lean_object* v___x_833_; 
v___x_830_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__0___closed__1));
v___x_831_ = l_Lean_Name_isPrefixOf(v___x_830_, v_k_821_);
lean_dec(v_k_821_);
if (v_isShared_827_ == 0)
{
lean_ctor_set(v___x_826_, 0, v___x_829_);
v___x_833_ = v___x_826_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v___x_829_);
v___x_833_ = v_reuseFailAlloc_834_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
lean_ctor_set_uint8(v___x_833_, sizeof(void*)*1, v___x_831_);
return v___x_833_;
}
}
else
{
lean_object* v___x_836_; 
lean_dec(v_k_821_);
if (v_isShared_827_ == 0)
{
lean_ctor_set(v___x_826_, 0, v___x_829_);
v___x_836_ = v___x_826_;
goto v_reusejp_835_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v___x_829_);
lean_ctor_set_uint8(v_reuseFailAlloc_837_, sizeof(void*)*1, v_hasTrace_824_);
v___x_836_ = v_reuseFailAlloc_837_;
goto v_reusejp_835_;
}
v_reusejp_835_:
{
return v___x_836_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__1_spec__1___boxed(lean_object* v_o_839_, lean_object* v_k_840_, lean_object* v_v_841_){
_start:
{
uint8_t v_v_boxed_842_; lean_object* v_res_843_; 
v_v_boxed_842_ = lean_unbox(v_v_841_);
v_res_843_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__1_spec__1(v_o_839_, v_k_840_, v_v_boxed_842_);
return v_res_843_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__1(lean_object* v_opts_844_, lean_object* v_opt_845_, uint8_t v_val_846_){
_start:
{
lean_object* v_name_847_; lean_object* v___x_848_; 
v_name_847_ = lean_ctor_get(v_opt_845_, 0);
lean_inc(v_name_847_);
lean_dec_ref(v_opt_845_);
v___x_848_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__1_spec__1(v_opts_844_, v_name_847_, v_val_846_);
return v___x_848_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__1___boxed(lean_object* v_opts_849_, lean_object* v_opt_850_, lean_object* v_val_851_){
_start:
{
uint8_t v_val_boxed_852_; lean_object* v_res_853_; 
v_val_boxed_852_ = lean_unbox(v_val_851_);
v_res_853_ = l_Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__1(v_opts_849_, v_opt_850_, v_val_boxed_852_);
return v_res_853_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__2_spec__3(lean_object* v_o_854_, lean_object* v_k_855_, lean_object* v_v_856_){
_start:
{
lean_object* v_map_857_; uint8_t v_hasTrace_858_; lean_object* v___x_860_; uint8_t v_isShared_861_; uint8_t v_isSharedCheck_872_; 
v_map_857_ = lean_ctor_get(v_o_854_, 0);
v_hasTrace_858_ = lean_ctor_get_uint8(v_o_854_, sizeof(void*)*1);
v_isSharedCheck_872_ = !lean_is_exclusive(v_o_854_);
if (v_isSharedCheck_872_ == 0)
{
v___x_860_ = v_o_854_;
v_isShared_861_ = v_isSharedCheck_872_;
goto v_resetjp_859_;
}
else
{
lean_inc(v_map_857_);
lean_dec(v_o_854_);
v___x_860_ = lean_box(0);
v_isShared_861_ = v_isSharedCheck_872_;
goto v_resetjp_859_;
}
v_resetjp_859_:
{
lean_object* v___x_862_; lean_object* v___x_863_; 
v___x_862_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_862_, 0, v_v_856_);
lean_inc(v_k_855_);
v___x_863_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_855_, v___x_862_, v_map_857_);
if (v_hasTrace_858_ == 0)
{
lean_object* v___x_864_; uint8_t v___x_865_; lean_object* v___x_867_; 
v___x_864_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__0___closed__1));
v___x_865_ = l_Lean_Name_isPrefixOf(v___x_864_, v_k_855_);
lean_dec(v_k_855_);
if (v_isShared_861_ == 0)
{
lean_ctor_set(v___x_860_, 0, v___x_863_);
v___x_867_ = v___x_860_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v___x_863_);
v___x_867_ = v_reuseFailAlloc_868_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
lean_ctor_set_uint8(v___x_867_, sizeof(void*)*1, v___x_865_);
return v___x_867_;
}
}
else
{
lean_object* v___x_870_; 
lean_dec(v_k_855_);
if (v_isShared_861_ == 0)
{
lean_ctor_set(v___x_860_, 0, v___x_863_);
v___x_870_ = v___x_860_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_871_; 
v_reuseFailAlloc_871_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_871_, 0, v___x_863_);
lean_ctor_set_uint8(v_reuseFailAlloc_871_, sizeof(void*)*1, v_hasTrace_858_);
v___x_870_ = v_reuseFailAlloc_871_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
return v___x_870_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__2(lean_object* v_opts_873_, lean_object* v_opt_874_, lean_object* v_val_875_){
_start:
{
lean_object* v_name_876_; lean_object* v___x_877_; 
v_name_876_ = lean_ctor_get(v_opt_874_, 0);
lean_inc(v_name_876_);
lean_dec_ref(v_opt_874_);
v___x_877_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__2_spec__3(v_opts_873_, v_name_876_, v_val_875_);
return v___x_877_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__28(void){
_start:
{
lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; 
v___x_906_ = l_System_Platform_numBits;
v___x_907_ = lean_unsigned_to_nat(2u);
v___x_908_ = lean_nat_pow(v___x_907_, v___x_906_);
return v___x_908_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1(void){
_start:
{
uint32_t v___x_918_; lean_object* v___x_919_; 
v___x_918_ = 0;
v___x_919_ = lean_box_uint32(v___x_918_);
return v___x_919_;
}
}
LEAN_EXPORT lean_object* lean_shell_options_process(lean_object* v_opts_920_, uint32_t v_opt_921_, lean_object* v_optArg_x3f_922_){
_start:
{
lean_object* v___y_1044_; lean_object* v___y_1104_; uint32_t v___x_1167_; uint8_t v___x_1168_; 
v___x_1167_ = 101;
v___x_1168_ = lean_uint32_dec_eq(v_opt_921_, v___x_1167_);
if (v___x_1168_ == 0)
{
uint32_t v___x_1169_; uint8_t v___x_1170_; 
v___x_1169_ = 106;
v___x_1170_ = lean_uint32_dec_eq(v_opt_921_, v___x_1169_);
if (v___x_1170_ == 0)
{
uint32_t v___x_1171_; uint8_t v___x_1172_; 
v___x_1171_ = 118;
v___x_1172_ = lean_uint32_dec_eq(v_opt_921_, v___x_1171_);
if (v___x_1172_ == 0)
{
uint32_t v___x_1173_; uint8_t v___x_1174_; 
v___x_1173_ = 86;
v___x_1174_ = lean_uint32_dec_eq(v_opt_921_, v___x_1173_);
if (v___x_1174_ == 0)
{
uint32_t v___x_1175_; uint8_t v___x_1176_; 
v___x_1175_ = 103;
v___x_1176_ = lean_uint32_dec_eq(v_opt_921_, v___x_1175_);
if (v___x_1176_ == 0)
{
uint32_t v___x_1177_; uint8_t v___x_1178_; 
v___x_1177_ = 104;
v___x_1178_ = lean_uint32_dec_eq(v_opt_921_, v___x_1177_);
if (v___x_1178_ == 0)
{
uint32_t v___x_1179_; uint8_t v___x_1180_; 
v___x_1179_ = 102;
v___x_1180_ = lean_uint32_dec_eq(v_opt_921_, v___x_1179_);
if (v___x_1180_ == 0)
{
uint32_t v___x_1181_; uint8_t v___x_1182_; 
v___x_1181_ = 99;
v___x_1182_ = lean_uint32_dec_eq(v_opt_921_, v___x_1181_);
if (v___x_1182_ == 0)
{
uint32_t v___x_1183_; uint8_t v___x_1184_; 
v___x_1183_ = 98;
v___x_1184_ = lean_uint32_dec_eq(v_opt_921_, v___x_1183_);
if (v___x_1184_ == 0)
{
uint32_t v___x_1185_; uint8_t v___x_1186_; 
v___x_1185_ = 115;
v___x_1186_ = lean_uint32_dec_eq(v_opt_921_, v___x_1185_);
if (v___x_1186_ == 0)
{
uint32_t v___x_1187_; uint8_t v___x_1188_; 
v___x_1187_ = 73;
v___x_1188_ = lean_uint32_dec_eq(v_opt_921_, v___x_1187_);
if (v___x_1188_ == 0)
{
uint32_t v___x_1189_; uint8_t v___x_1190_; 
v___x_1189_ = 114;
v___x_1190_ = lean_uint32_dec_eq(v_opt_921_, v___x_1189_);
if (v___x_1190_ == 0)
{
uint32_t v___x_1191_; uint8_t v___x_1192_; 
v___x_1191_ = 111;
v___x_1192_ = lean_uint32_dec_eq(v_opt_921_, v___x_1191_);
if (v___x_1192_ == 0)
{
uint32_t v___x_1193_; uint8_t v___x_1194_; 
v___x_1193_ = 105;
v___x_1194_ = lean_uint32_dec_eq(v_opt_921_, v___x_1193_);
if (v___x_1194_ == 0)
{
uint32_t v___x_1195_; uint8_t v___x_1196_; 
v___x_1195_ = 82;
v___x_1196_ = lean_uint32_dec_eq(v_opt_921_, v___x_1195_);
if (v___x_1196_ == 0)
{
uint32_t v___x_1197_; uint8_t v___x_1198_; 
v___x_1197_ = 77;
v___x_1198_ = lean_uint32_dec_eq(v_opt_921_, v___x_1197_);
if (v___x_1198_ == 0)
{
uint32_t v___x_1199_; uint8_t v___x_1200_; 
v___x_1199_ = 84;
v___x_1200_ = lean_uint32_dec_eq(v_opt_921_, v___x_1199_);
if (v___x_1200_ == 0)
{
uint32_t v___x_1201_; uint8_t v___x_1202_; 
v___x_1201_ = 116;
v___x_1202_ = lean_uint32_dec_eq(v_opt_921_, v___x_1201_);
if (v___x_1202_ == 0)
{
uint32_t v___x_1203_; uint8_t v___x_1204_; 
v___x_1203_ = 113;
v___x_1204_ = lean_uint32_dec_eq(v_opt_921_, v___x_1203_);
if (v___x_1204_ == 0)
{
uint32_t v___x_1205_; uint8_t v___x_1206_; 
v___x_1205_ = 100;
v___x_1206_ = lean_uint32_dec_eq(v_opt_921_, v___x_1205_);
if (v___x_1206_ == 0)
{
uint32_t v___x_1207_; uint8_t v___x_1208_; 
v___x_1207_ = 79;
v___x_1208_ = lean_uint32_dec_eq(v_opt_921_, v___x_1207_);
if (v___x_1208_ == 0)
{
uint32_t v___x_1209_; uint8_t v___x_1210_; 
v___x_1209_ = 78;
v___x_1210_ = lean_uint32_dec_eq(v_opt_921_, v___x_1209_);
if (v___x_1210_ == 0)
{
uint32_t v___x_1211_; uint8_t v___x_1212_; 
v___x_1211_ = 74;
v___x_1212_ = lean_uint32_dec_eq(v_opt_921_, v___x_1211_);
if (v___x_1212_ == 0)
{
uint32_t v___x_1213_; uint8_t v___x_1214_; 
v___x_1213_ = 97;
v___x_1214_ = lean_uint32_dec_eq(v_opt_921_, v___x_1213_);
if (v___x_1214_ == 0)
{
uint32_t v___x_1215_; uint8_t v___x_1216_; 
v___x_1215_ = 120;
v___x_1216_ = lean_uint32_dec_eq(v_opt_921_, v___x_1215_);
if (v___x_1216_ == 0)
{
uint32_t v___x_1217_; uint8_t v___x_1218_; 
v___x_1217_ = 76;
v___x_1218_ = lean_uint32_dec_eq(v_opt_921_, v___x_1217_);
if (v___x_1218_ == 0)
{
uint32_t v___x_1219_; uint8_t v___x_1220_; 
v___x_1219_ = 68;
v___x_1220_ = lean_uint32_dec_eq(v_opt_921_, v___x_1219_);
if (v___x_1220_ == 0)
{
uint32_t v___x_1221_; uint8_t v___x_1222_; 
v___x_1221_ = 83;
v___x_1222_ = lean_uint32_dec_eq(v_opt_921_, v___x_1221_);
if (v___x_1222_ == 0)
{
uint32_t v___x_1223_; uint8_t v___x_1224_; 
v___x_1223_ = 87;
v___x_1224_ = lean_uint32_dec_eq(v_opt_921_, v___x_1223_);
if (v___x_1224_ == 0)
{
uint32_t v___x_1225_; uint8_t v___x_1226_; 
v___x_1225_ = 80;
v___x_1226_ = lean_uint32_dec_eq(v_opt_921_, v___x_1225_);
if (v___x_1226_ == 0)
{
uint32_t v___x_1227_; uint8_t v___x_1228_; 
v___x_1227_ = 66;
v___x_1228_ = lean_uint32_dec_eq(v_opt_921_, v___x_1227_);
if (v___x_1228_ == 0)
{
uint32_t v___x_1229_; uint8_t v___x_1230_; 
v___x_1229_ = 112;
v___x_1230_ = lean_uint32_dec_eq(v_opt_921_, v___x_1229_);
if (v___x_1230_ == 0)
{
uint32_t v___x_1231_; uint8_t v___x_1232_; 
v___x_1231_ = 108;
v___x_1232_ = lean_uint32_dec_eq(v_opt_921_, v___x_1231_);
if (v___x_1232_ == 0)
{
uint32_t v___x_1233_; uint8_t v___x_1234_; 
v___x_1233_ = 117;
v___x_1234_ = lean_uint32_dec_eq(v_opt_921_, v___x_1233_);
if (v___x_1234_ == 0)
{
uint32_t v___x_1235_; uint8_t v___x_1236_; 
v___x_1235_ = 69;
v___x_1236_ = lean_uint32_dec_eq(v_opt_921_, v___x_1235_);
if (v___x_1236_ == 0)
{
uint32_t v___x_1237_; uint8_t v___x_1238_; 
v___x_1237_ = 89;
v___x_1238_ = lean_uint32_dec_eq(v_opt_921_, v___x_1237_);
if (v___x_1238_ == 0)
{
uint32_t v___x_1239_; uint8_t v___x_1240_; 
v___x_1239_ = 90;
v___x_1240_ = lean_uint32_dec_eq(v_opt_921_, v___x_1239_);
if (v___x_1240_ == 0)
{
uint32_t v___x_1241_; uint8_t v___x_1242_; 
v___x_1241_ = 72;
v___x_1242_ = lean_uint32_dec_eq(v_opt_921_, v___x_1241_);
if (v___x_1242_ == 0)
{
lean_dec(v_optArg_x3f_922_);
lean_dec_ref(v_opts_920_);
goto v___jp_1057_;
}
else
{
lean_object* v___x_1243_; lean_object* v___y_1244_; uint8_t v___y_1245_; 
v___x_1243_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__1));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_1243_, v_optArg_x3f_922_);
v___y_1244_ = _res.v0;
v___y_1245_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_1245_ == 0)
{
lean_object* v_leanOpts_1246_; lean_object* v_forwardedArgs_1247_; uint8_t v_component_1248_; uint8_t v_printPrefix_1249_; uint8_t v_printLibDir_1250_; uint8_t v_useStdin_1251_; uint8_t v_onlyDeps_1252_; uint8_t v_onlySrcDeps_1253_; uint8_t v_depsJson_1254_; lean_object* v_opts_1255_; uint32_t v_trustLevel_1256_; uint32_t v_numThreads_1257_; lean_object* v_rootDir_x3f_1258_; lean_object* v_setupFileName_x3f_1259_; lean_object* v_oleanFileName_x3f_1260_; lean_object* v_ileanFileName_x3f_1261_; lean_object* v_cFileName_x3f_1262_; lean_object* v_bcFileName_x3f_1263_; uint8_t v_jsonOutput_1264_; lean_object* v_errorOnKinds_1265_; uint8_t v_printStats_1266_; uint8_t v_run_1267_; lean_object* v_incrSaveFileName_x3f_1268_; lean_object* v_incrLoadFileName_x3f_1269_; lean_object* v___x_1271_; uint8_t v_isShared_1272_; uint8_t v_isSharedCheck_1278_; 
v_leanOpts_1246_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1247_ = lean_ctor_get(v_opts_920_, 1);
v_component_1248_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1249_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1250_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1251_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1252_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1253_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1254_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1255_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1256_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1257_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1258_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1259_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1260_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1261_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1262_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1263_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1264_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1265_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1266_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1267_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1268_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1269_ = lean_ctor_get(v_opts_920_, 11);
v_isSharedCheck_1278_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1278_ == 0)
{
lean_object* v_unused_1279_; 
v_unused_1279_ = lean_ctor_get(v_opts_920_, 12);
lean_dec(v_unused_1279_);
v___x_1271_ = v_opts_920_;
v_isShared_1272_ = v_isSharedCheck_1278_;
goto v_resetjp_1270_;
}
else
{
lean_inc(v_incrLoadFileName_x3f_1269_);
lean_inc(v_incrSaveFileName_x3f_1268_);
lean_inc(v_errorOnKinds_1265_);
lean_inc(v_bcFileName_x3f_1263_);
lean_inc(v_cFileName_x3f_1262_);
lean_inc(v_ileanFileName_x3f_1261_);
lean_inc(v_oleanFileName_x3f_1260_);
lean_inc(v_setupFileName_x3f_1259_);
lean_inc(v_rootDir_x3f_1258_);
lean_inc(v_opts_1255_);
lean_inc(v_forwardedArgs_1247_);
lean_inc(v_leanOpts_1246_);
lean_dec(v_opts_920_);
v___x_1271_ = lean_box(0);
v_isShared_1272_ = v_isSharedCheck_1278_;
goto v_resetjp_1270_;
}
v_resetjp_1270_:
{
lean_object* v___x_1273_; lean_object* v___x_1275_; 
v___x_1273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1273_, 0, v___y_1244_);
if (v_isShared_1272_ == 0)
{
lean_ctor_set(v___x_1271_, 12, v___x_1273_);
v___x_1275_ = v___x_1271_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v_leanOpts_1246_);
lean_ctor_set(v_reuseFailAlloc_1277_, 1, v_forwardedArgs_1247_);
lean_ctor_set(v_reuseFailAlloc_1277_, 2, v_opts_1255_);
lean_ctor_set(v_reuseFailAlloc_1277_, 3, v_rootDir_x3f_1258_);
lean_ctor_set(v_reuseFailAlloc_1277_, 4, v_setupFileName_x3f_1259_);
lean_ctor_set(v_reuseFailAlloc_1277_, 5, v_oleanFileName_x3f_1260_);
lean_ctor_set(v_reuseFailAlloc_1277_, 6, v_ileanFileName_x3f_1261_);
lean_ctor_set(v_reuseFailAlloc_1277_, 7, v_cFileName_x3f_1262_);
lean_ctor_set(v_reuseFailAlloc_1277_, 8, v_bcFileName_x3f_1263_);
lean_ctor_set(v_reuseFailAlloc_1277_, 9, v_errorOnKinds_1265_);
lean_ctor_set(v_reuseFailAlloc_1277_, 10, v_incrSaveFileName_x3f_1268_);
lean_ctor_set(v_reuseFailAlloc_1277_, 11, v_incrLoadFileName_x3f_1269_);
lean_ctor_set(v_reuseFailAlloc_1277_, 12, v___x_1273_);
lean_ctor_set_uint8(v_reuseFailAlloc_1277_, sizeof(void*)*13 + 8, v_component_1248_);
lean_ctor_set_uint8(v_reuseFailAlloc_1277_, sizeof(void*)*13 + 9, v_printPrefix_1249_);
lean_ctor_set_uint8(v_reuseFailAlloc_1277_, sizeof(void*)*13 + 10, v_printLibDir_1250_);
lean_ctor_set_uint8(v_reuseFailAlloc_1277_, sizeof(void*)*13 + 11, v_useStdin_1251_);
lean_ctor_set_uint8(v_reuseFailAlloc_1277_, sizeof(void*)*13 + 12, v_onlyDeps_1252_);
lean_ctor_set_uint8(v_reuseFailAlloc_1277_, sizeof(void*)*13 + 13, v_onlySrcDeps_1253_);
lean_ctor_set_uint8(v_reuseFailAlloc_1277_, sizeof(void*)*13 + 14, v_depsJson_1254_);
lean_ctor_set_uint32(v_reuseFailAlloc_1277_, sizeof(void*)*13, v_trustLevel_1256_);
lean_ctor_set_uint32(v_reuseFailAlloc_1277_, sizeof(void*)*13 + 4, v_numThreads_1257_);
lean_ctor_set_uint8(v_reuseFailAlloc_1277_, sizeof(void*)*13 + 15, v_jsonOutput_1264_);
lean_ctor_set_uint8(v_reuseFailAlloc_1277_, sizeof(void*)*13 + 16, v_printStats_1266_);
lean_ctor_set_uint8(v_reuseFailAlloc_1277_, sizeof(void*)*13 + 17, v_run_1267_);
v___x_1275_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
lean_object* v___x_1276_; 
v___x_1276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1276_, 0, v___x_1275_);
return v___x_1276_;
}
}
}
else
{
lean_object* v___x_1284_; lean_object* v___y_1285_; uint8_t v___y_1286_; 
lean_dec_ref(v_opts_920_);
v___x_1284_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1284_);
v___y_1285_ = _res.v0;
v___y_1286_ = _res.v1;
}
lean_dec(v___y_1285_);
goto v___jp_1280_;
v___jp_1280_:
{
lean_object* v___x_1281_; lean_object* v___y_1282_; uint8_t v___y_1283_; 
v___x_1281_ = lean_io_error_to_string(v___y_1244_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1281_);
v___y_1282_ = _res.v0;
v___y_1283_ = _res.v1;
}
lean_dec(v___y_1282_);
goto v___jp_1032_;
}
}
}
}
else
{
lean_object* v___x_1287_; lean_object* v___y_1288_; uint8_t v___y_1289_; 
v___x_1287_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__2));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_1287_, v_optArg_x3f_922_);
v___y_1288_ = _res.v0;
v___y_1289_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_1289_ == 0)
{
lean_object* v_leanOpts_1290_; lean_object* v_forwardedArgs_1291_; uint8_t v_component_1292_; uint8_t v_printPrefix_1293_; uint8_t v_printLibDir_1294_; uint8_t v_useStdin_1295_; uint8_t v_onlyDeps_1296_; uint8_t v_onlySrcDeps_1297_; uint8_t v_depsJson_1298_; lean_object* v_opts_1299_; uint32_t v_trustLevel_1300_; uint32_t v_numThreads_1301_; lean_object* v_rootDir_x3f_1302_; lean_object* v_setupFileName_x3f_1303_; lean_object* v_oleanFileName_x3f_1304_; lean_object* v_ileanFileName_x3f_1305_; lean_object* v_cFileName_x3f_1306_; lean_object* v_bcFileName_x3f_1307_; uint8_t v_jsonOutput_1308_; lean_object* v_errorOnKinds_1309_; uint8_t v_printStats_1310_; uint8_t v_run_1311_; lean_object* v_incrSaveFileName_x3f_1312_; lean_object* v_incrHeaderSaveFileName_x3f_1313_; lean_object* v___x_1315_; uint8_t v_isShared_1316_; uint8_t v_isSharedCheck_1322_; 
v_leanOpts_1290_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1291_ = lean_ctor_get(v_opts_920_, 1);
v_component_1292_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1293_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1294_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1295_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1296_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1297_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1298_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1299_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1300_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1301_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1302_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1303_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1304_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1305_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1306_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1307_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1308_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1309_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1310_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1311_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1312_ = lean_ctor_get(v_opts_920_, 10);
v_incrHeaderSaveFileName_x3f_1313_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1322_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1322_ == 0)
{
lean_object* v_unused_1323_; 
v_unused_1323_ = lean_ctor_get(v_opts_920_, 11);
lean_dec(v_unused_1323_);
v___x_1315_ = v_opts_920_;
v_isShared_1316_ = v_isSharedCheck_1322_;
goto v_resetjp_1314_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1313_);
lean_inc(v_incrSaveFileName_x3f_1312_);
lean_inc(v_errorOnKinds_1309_);
lean_inc(v_bcFileName_x3f_1307_);
lean_inc(v_cFileName_x3f_1306_);
lean_inc(v_ileanFileName_x3f_1305_);
lean_inc(v_oleanFileName_x3f_1304_);
lean_inc(v_setupFileName_x3f_1303_);
lean_inc(v_rootDir_x3f_1302_);
lean_inc(v_opts_1299_);
lean_inc(v_forwardedArgs_1291_);
lean_inc(v_leanOpts_1290_);
lean_dec(v_opts_920_);
v___x_1315_ = lean_box(0);
v_isShared_1316_ = v_isSharedCheck_1322_;
goto v_resetjp_1314_;
}
v_resetjp_1314_:
{
lean_object* v___x_1317_; lean_object* v___x_1319_; 
v___x_1317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1317_, 0, v___y_1288_);
if (v_isShared_1316_ == 0)
{
lean_ctor_set(v___x_1315_, 11, v___x_1317_);
v___x_1319_ = v___x_1315_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1321_; 
v_reuseFailAlloc_1321_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1321_, 0, v_leanOpts_1290_);
lean_ctor_set(v_reuseFailAlloc_1321_, 1, v_forwardedArgs_1291_);
lean_ctor_set(v_reuseFailAlloc_1321_, 2, v_opts_1299_);
lean_ctor_set(v_reuseFailAlloc_1321_, 3, v_rootDir_x3f_1302_);
lean_ctor_set(v_reuseFailAlloc_1321_, 4, v_setupFileName_x3f_1303_);
lean_ctor_set(v_reuseFailAlloc_1321_, 5, v_oleanFileName_x3f_1304_);
lean_ctor_set(v_reuseFailAlloc_1321_, 6, v_ileanFileName_x3f_1305_);
lean_ctor_set(v_reuseFailAlloc_1321_, 7, v_cFileName_x3f_1306_);
lean_ctor_set(v_reuseFailAlloc_1321_, 8, v_bcFileName_x3f_1307_);
lean_ctor_set(v_reuseFailAlloc_1321_, 9, v_errorOnKinds_1309_);
lean_ctor_set(v_reuseFailAlloc_1321_, 10, v_incrSaveFileName_x3f_1312_);
lean_ctor_set(v_reuseFailAlloc_1321_, 11, v___x_1317_);
lean_ctor_set(v_reuseFailAlloc_1321_, 12, v_incrHeaderSaveFileName_x3f_1313_);
lean_ctor_set_uint8(v_reuseFailAlloc_1321_, sizeof(void*)*13 + 8, v_component_1292_);
lean_ctor_set_uint8(v_reuseFailAlloc_1321_, sizeof(void*)*13 + 9, v_printPrefix_1293_);
lean_ctor_set_uint8(v_reuseFailAlloc_1321_, sizeof(void*)*13 + 10, v_printLibDir_1294_);
lean_ctor_set_uint8(v_reuseFailAlloc_1321_, sizeof(void*)*13 + 11, v_useStdin_1295_);
lean_ctor_set_uint8(v_reuseFailAlloc_1321_, sizeof(void*)*13 + 12, v_onlyDeps_1296_);
lean_ctor_set_uint8(v_reuseFailAlloc_1321_, sizeof(void*)*13 + 13, v_onlySrcDeps_1297_);
lean_ctor_set_uint8(v_reuseFailAlloc_1321_, sizeof(void*)*13 + 14, v_depsJson_1298_);
lean_ctor_set_uint32(v_reuseFailAlloc_1321_, sizeof(void*)*13, v_trustLevel_1300_);
lean_ctor_set_uint32(v_reuseFailAlloc_1321_, sizeof(void*)*13 + 4, v_numThreads_1301_);
lean_ctor_set_uint8(v_reuseFailAlloc_1321_, sizeof(void*)*13 + 15, v_jsonOutput_1308_);
lean_ctor_set_uint8(v_reuseFailAlloc_1321_, sizeof(void*)*13 + 16, v_printStats_1310_);
lean_ctor_set_uint8(v_reuseFailAlloc_1321_, sizeof(void*)*13 + 17, v_run_1311_);
v___x_1319_ = v_reuseFailAlloc_1321_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
lean_object* v___x_1320_; 
v___x_1320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1320_, 0, v___x_1319_);
return v___x_1320_;
}
}
}
else
{
lean_object* v___x_1328_; lean_object* v___y_1329_; uint8_t v___y_1330_; 
lean_dec_ref(v_opts_920_);
v___x_1328_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1328_);
v___y_1329_ = _res.v0;
v___y_1330_ = _res.v1;
}
lean_dec(v___y_1329_);
goto v___jp_1324_;
v___jp_1324_:
{
lean_object* v___x_1325_; lean_object* v___y_1326_; uint8_t v___y_1327_; 
v___x_1325_ = lean_io_error_to_string(v___y_1288_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1325_);
v___y_1326_ = _res.v0;
v___y_1327_ = _res.v1;
}
lean_dec(v___y_1326_);
goto v___jp_1064_;
}
}
}
}
else
{
lean_object* v___x_1331_; lean_object* v___y_1332_; uint8_t v___y_1333_; 
v___x_1331_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__3));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_1331_, v_optArg_x3f_922_);
v___y_1332_ = _res.v0;
v___y_1333_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_1333_ == 0)
{
lean_object* v_leanOpts_1334_; lean_object* v_forwardedArgs_1335_; uint8_t v_component_1336_; uint8_t v_printPrefix_1337_; uint8_t v_printLibDir_1338_; uint8_t v_useStdin_1339_; uint8_t v_onlyDeps_1340_; uint8_t v_onlySrcDeps_1341_; uint8_t v_depsJson_1342_; lean_object* v_opts_1343_; uint32_t v_trustLevel_1344_; uint32_t v_numThreads_1345_; lean_object* v_rootDir_x3f_1346_; lean_object* v_setupFileName_x3f_1347_; lean_object* v_oleanFileName_x3f_1348_; lean_object* v_ileanFileName_x3f_1349_; lean_object* v_cFileName_x3f_1350_; lean_object* v_bcFileName_x3f_1351_; uint8_t v_jsonOutput_1352_; lean_object* v_errorOnKinds_1353_; uint8_t v_printStats_1354_; uint8_t v_run_1355_; lean_object* v_incrLoadFileName_x3f_1356_; lean_object* v_incrHeaderSaveFileName_x3f_1357_; lean_object* v___x_1359_; uint8_t v_isShared_1360_; uint8_t v_isSharedCheck_1366_; 
v_leanOpts_1334_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1335_ = lean_ctor_get(v_opts_920_, 1);
v_component_1336_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1337_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1338_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1339_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1340_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1341_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1342_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1343_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1344_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1345_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1346_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1347_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1348_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1349_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1350_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1351_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1352_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1353_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1354_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1355_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrLoadFileName_x3f_1356_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1357_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1366_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1366_ == 0)
{
lean_object* v_unused_1367_; 
v_unused_1367_ = lean_ctor_get(v_opts_920_, 10);
lean_dec(v_unused_1367_);
v___x_1359_ = v_opts_920_;
v_isShared_1360_ = v_isSharedCheck_1366_;
goto v_resetjp_1358_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1357_);
lean_inc(v_incrLoadFileName_x3f_1356_);
lean_inc(v_errorOnKinds_1353_);
lean_inc(v_bcFileName_x3f_1351_);
lean_inc(v_cFileName_x3f_1350_);
lean_inc(v_ileanFileName_x3f_1349_);
lean_inc(v_oleanFileName_x3f_1348_);
lean_inc(v_setupFileName_x3f_1347_);
lean_inc(v_rootDir_x3f_1346_);
lean_inc(v_opts_1343_);
lean_inc(v_forwardedArgs_1335_);
lean_inc(v_leanOpts_1334_);
lean_dec(v_opts_920_);
v___x_1359_ = lean_box(0);
v_isShared_1360_ = v_isSharedCheck_1366_;
goto v_resetjp_1358_;
}
v_resetjp_1358_:
{
lean_object* v___x_1361_; lean_object* v___x_1363_; 
v___x_1361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1361_, 0, v___y_1332_);
if (v_isShared_1360_ == 0)
{
lean_ctor_set(v___x_1359_, 10, v___x_1361_);
v___x_1363_ = v___x_1359_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v_leanOpts_1334_);
lean_ctor_set(v_reuseFailAlloc_1365_, 1, v_forwardedArgs_1335_);
lean_ctor_set(v_reuseFailAlloc_1365_, 2, v_opts_1343_);
lean_ctor_set(v_reuseFailAlloc_1365_, 3, v_rootDir_x3f_1346_);
lean_ctor_set(v_reuseFailAlloc_1365_, 4, v_setupFileName_x3f_1347_);
lean_ctor_set(v_reuseFailAlloc_1365_, 5, v_oleanFileName_x3f_1348_);
lean_ctor_set(v_reuseFailAlloc_1365_, 6, v_ileanFileName_x3f_1349_);
lean_ctor_set(v_reuseFailAlloc_1365_, 7, v_cFileName_x3f_1350_);
lean_ctor_set(v_reuseFailAlloc_1365_, 8, v_bcFileName_x3f_1351_);
lean_ctor_set(v_reuseFailAlloc_1365_, 9, v_errorOnKinds_1353_);
lean_ctor_set(v_reuseFailAlloc_1365_, 10, v___x_1361_);
lean_ctor_set(v_reuseFailAlloc_1365_, 11, v_incrLoadFileName_x3f_1356_);
lean_ctor_set(v_reuseFailAlloc_1365_, 12, v_incrHeaderSaveFileName_x3f_1357_);
lean_ctor_set_uint8(v_reuseFailAlloc_1365_, sizeof(void*)*13 + 8, v_component_1336_);
lean_ctor_set_uint8(v_reuseFailAlloc_1365_, sizeof(void*)*13 + 9, v_printPrefix_1337_);
lean_ctor_set_uint8(v_reuseFailAlloc_1365_, sizeof(void*)*13 + 10, v_printLibDir_1338_);
lean_ctor_set_uint8(v_reuseFailAlloc_1365_, sizeof(void*)*13 + 11, v_useStdin_1339_);
lean_ctor_set_uint8(v_reuseFailAlloc_1365_, sizeof(void*)*13 + 12, v_onlyDeps_1340_);
lean_ctor_set_uint8(v_reuseFailAlloc_1365_, sizeof(void*)*13 + 13, v_onlySrcDeps_1341_);
lean_ctor_set_uint8(v_reuseFailAlloc_1365_, sizeof(void*)*13 + 14, v_depsJson_1342_);
lean_ctor_set_uint32(v_reuseFailAlloc_1365_, sizeof(void*)*13, v_trustLevel_1344_);
lean_ctor_set_uint32(v_reuseFailAlloc_1365_, sizeof(void*)*13 + 4, v_numThreads_1345_);
lean_ctor_set_uint8(v_reuseFailAlloc_1365_, sizeof(void*)*13 + 15, v_jsonOutput_1352_);
lean_ctor_set_uint8(v_reuseFailAlloc_1365_, sizeof(void*)*13 + 16, v_printStats_1354_);
lean_ctor_set_uint8(v_reuseFailAlloc_1365_, sizeof(void*)*13 + 17, v_run_1355_);
v___x_1363_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
lean_object* v___x_1364_; 
v___x_1364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1363_);
return v___x_1364_;
}
}
}
else
{
lean_object* v___x_1372_; lean_object* v___y_1373_; uint8_t v___y_1374_; 
lean_dec_ref(v_opts_920_);
v___x_1372_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1372_);
v___y_1373_ = _res.v0;
v___y_1374_ = _res.v1;
}
lean_dec(v___y_1373_);
goto v___jp_1368_;
v___jp_1368_:
{
lean_object* v___x_1369_; lean_object* v___y_1370_; uint8_t v___y_1371_; 
v___x_1369_ = lean_io_error_to_string(v___y_1332_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1369_);
v___y_1370_ = _res.v0;
v___y_1371_ = _res.v1;
}
lean_dec(v___y_1370_);
goto v___jp_1025_;
}
}
}
}
else
{
lean_object* v___x_1375_; lean_object* v___y_1376_; uint8_t v___y_1377_; 
v___x_1375_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__4));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_1375_, v_optArg_x3f_922_);
v___y_1376_ = _res.v0;
v___y_1377_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_1377_ == 0)
{
lean_object* v_leanOpts_1378_; lean_object* v_forwardedArgs_1379_; uint8_t v_component_1380_; uint8_t v_printPrefix_1381_; uint8_t v_printLibDir_1382_; uint8_t v_useStdin_1383_; uint8_t v_onlyDeps_1384_; uint8_t v_onlySrcDeps_1385_; uint8_t v_depsJson_1386_; lean_object* v_opts_1387_; uint32_t v_trustLevel_1388_; uint32_t v_numThreads_1389_; lean_object* v_rootDir_x3f_1390_; lean_object* v_setupFileName_x3f_1391_; lean_object* v_oleanFileName_x3f_1392_; lean_object* v_ileanFileName_x3f_1393_; lean_object* v_cFileName_x3f_1394_; lean_object* v_bcFileName_x3f_1395_; uint8_t v_jsonOutput_1396_; lean_object* v_errorOnKinds_1397_; uint8_t v_printStats_1398_; uint8_t v_run_1399_; lean_object* v_incrSaveFileName_x3f_1400_; lean_object* v_incrLoadFileName_x3f_1401_; lean_object* v_incrHeaderSaveFileName_x3f_1402_; lean_object* v___x_1404_; uint8_t v_isShared_1405_; uint8_t v_isSharedCheck_1412_; 
v_leanOpts_1378_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1379_ = lean_ctor_get(v_opts_920_, 1);
v_component_1380_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1381_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1382_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1383_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1384_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1385_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1386_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1387_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1388_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1389_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1390_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1391_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1392_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1393_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1394_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1395_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1396_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1397_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1398_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1399_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1400_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1401_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1402_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1412_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1412_ == 0)
{
v___x_1404_ = v_opts_920_;
v_isShared_1405_ = v_isSharedCheck_1412_;
goto v_resetjp_1403_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1402_);
lean_inc(v_incrLoadFileName_x3f_1401_);
lean_inc(v_incrSaveFileName_x3f_1400_);
lean_inc(v_errorOnKinds_1397_);
lean_inc(v_bcFileName_x3f_1395_);
lean_inc(v_cFileName_x3f_1394_);
lean_inc(v_ileanFileName_x3f_1393_);
lean_inc(v_oleanFileName_x3f_1392_);
lean_inc(v_setupFileName_x3f_1391_);
lean_inc(v_rootDir_x3f_1390_);
lean_inc(v_opts_1387_);
lean_inc(v_forwardedArgs_1379_);
lean_inc(v_leanOpts_1378_);
lean_dec(v_opts_920_);
v___x_1404_ = lean_box(0);
v_isShared_1405_ = v_isSharedCheck_1412_;
goto v_resetjp_1403_;
}
v_resetjp_1403_:
{
lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1409_; 
v___x_1406_ = l_String_toName(v___y_1376_);
v___x_1407_ = lean_array_push(v_errorOnKinds_1397_, v___x_1406_);
if (v_isShared_1405_ == 0)
{
lean_ctor_set(v___x_1404_, 9, v___x_1407_);
v___x_1409_ = v___x_1404_;
goto v_reusejp_1408_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v_leanOpts_1378_);
lean_ctor_set(v_reuseFailAlloc_1411_, 1, v_forwardedArgs_1379_);
lean_ctor_set(v_reuseFailAlloc_1411_, 2, v_opts_1387_);
lean_ctor_set(v_reuseFailAlloc_1411_, 3, v_rootDir_x3f_1390_);
lean_ctor_set(v_reuseFailAlloc_1411_, 4, v_setupFileName_x3f_1391_);
lean_ctor_set(v_reuseFailAlloc_1411_, 5, v_oleanFileName_x3f_1392_);
lean_ctor_set(v_reuseFailAlloc_1411_, 6, v_ileanFileName_x3f_1393_);
lean_ctor_set(v_reuseFailAlloc_1411_, 7, v_cFileName_x3f_1394_);
lean_ctor_set(v_reuseFailAlloc_1411_, 8, v_bcFileName_x3f_1395_);
lean_ctor_set(v_reuseFailAlloc_1411_, 9, v___x_1407_);
lean_ctor_set(v_reuseFailAlloc_1411_, 10, v_incrSaveFileName_x3f_1400_);
lean_ctor_set(v_reuseFailAlloc_1411_, 11, v_incrLoadFileName_x3f_1401_);
lean_ctor_set(v_reuseFailAlloc_1411_, 12, v_incrHeaderSaveFileName_x3f_1402_);
lean_ctor_set_uint8(v_reuseFailAlloc_1411_, sizeof(void*)*13 + 8, v_component_1380_);
lean_ctor_set_uint8(v_reuseFailAlloc_1411_, sizeof(void*)*13 + 9, v_printPrefix_1381_);
lean_ctor_set_uint8(v_reuseFailAlloc_1411_, sizeof(void*)*13 + 10, v_printLibDir_1382_);
lean_ctor_set_uint8(v_reuseFailAlloc_1411_, sizeof(void*)*13 + 11, v_useStdin_1383_);
lean_ctor_set_uint8(v_reuseFailAlloc_1411_, sizeof(void*)*13 + 12, v_onlyDeps_1384_);
lean_ctor_set_uint8(v_reuseFailAlloc_1411_, sizeof(void*)*13 + 13, v_onlySrcDeps_1385_);
lean_ctor_set_uint8(v_reuseFailAlloc_1411_, sizeof(void*)*13 + 14, v_depsJson_1386_);
lean_ctor_set_uint32(v_reuseFailAlloc_1411_, sizeof(void*)*13, v_trustLevel_1388_);
lean_ctor_set_uint32(v_reuseFailAlloc_1411_, sizeof(void*)*13 + 4, v_numThreads_1389_);
lean_ctor_set_uint8(v_reuseFailAlloc_1411_, sizeof(void*)*13 + 15, v_jsonOutput_1396_);
lean_ctor_set_uint8(v_reuseFailAlloc_1411_, sizeof(void*)*13 + 16, v_printStats_1398_);
lean_ctor_set_uint8(v_reuseFailAlloc_1411_, sizeof(void*)*13 + 17, v_run_1399_);
v___x_1409_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1408_;
}
v_reusejp_1408_:
{
lean_object* v___x_1410_; 
v___x_1410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1410_, 0, v___x_1409_);
return v___x_1410_;
}
}
}
else
{
lean_object* v___x_1417_; lean_object* v___y_1418_; uint8_t v___y_1419_; 
lean_dec_ref(v_opts_920_);
v___x_1417_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1417_);
v___y_1418_ = _res.v0;
v___y_1419_ = _res.v1;
}
lean_dec(v___y_1418_);
goto v___jp_1413_;
v___jp_1413_:
{
lean_object* v___x_1414_; lean_object* v___y_1415_; uint8_t v___y_1416_; 
v___x_1414_ = lean_io_error_to_string(v___y_1376_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1414_);
v___y_1415_ = _res.v0;
v___y_1416_ = _res.v1;
}
lean_dec(v___y_1415_);
goto v___jp_1071_;
}
}
}
}
else
{
lean_object* v___x_1420_; lean_object* v___y_1421_; uint8_t v___y_1422_; 
v___x_1420_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__5));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_1420_, v_optArg_x3f_922_);
v___y_1421_ = _res.v0;
v___y_1422_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_1422_ == 0)
{
lean_object* v_leanOpts_1423_; lean_object* v_forwardedArgs_1424_; uint8_t v_component_1425_; uint8_t v_printPrefix_1426_; uint8_t v_printLibDir_1427_; uint8_t v_useStdin_1428_; uint8_t v_onlyDeps_1429_; uint8_t v_onlySrcDeps_1430_; uint8_t v_depsJson_1431_; lean_object* v_opts_1432_; uint32_t v_trustLevel_1433_; uint32_t v_numThreads_1434_; lean_object* v_rootDir_x3f_1435_; lean_object* v_oleanFileName_x3f_1436_; lean_object* v_ileanFileName_x3f_1437_; lean_object* v_cFileName_x3f_1438_; lean_object* v_bcFileName_x3f_1439_; uint8_t v_jsonOutput_1440_; lean_object* v_errorOnKinds_1441_; uint8_t v_printStats_1442_; uint8_t v_run_1443_; lean_object* v_incrSaveFileName_x3f_1444_; lean_object* v_incrLoadFileName_x3f_1445_; lean_object* v_incrHeaderSaveFileName_x3f_1446_; lean_object* v___x_1448_; uint8_t v_isShared_1449_; uint8_t v_isSharedCheck_1455_; 
v_leanOpts_1423_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1424_ = lean_ctor_get(v_opts_920_, 1);
v_component_1425_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1426_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1427_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1428_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1429_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1430_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1431_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1432_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1433_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1434_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1435_ = lean_ctor_get(v_opts_920_, 3);
v_oleanFileName_x3f_1436_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1437_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1438_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1439_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1440_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1441_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1442_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1443_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1444_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1445_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1446_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1455_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1455_ == 0)
{
lean_object* v_unused_1456_; 
v_unused_1456_ = lean_ctor_get(v_opts_920_, 4);
lean_dec(v_unused_1456_);
v___x_1448_ = v_opts_920_;
v_isShared_1449_ = v_isSharedCheck_1455_;
goto v_resetjp_1447_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1446_);
lean_inc(v_incrLoadFileName_x3f_1445_);
lean_inc(v_incrSaveFileName_x3f_1444_);
lean_inc(v_errorOnKinds_1441_);
lean_inc(v_bcFileName_x3f_1439_);
lean_inc(v_cFileName_x3f_1438_);
lean_inc(v_ileanFileName_x3f_1437_);
lean_inc(v_oleanFileName_x3f_1436_);
lean_inc(v_rootDir_x3f_1435_);
lean_inc(v_opts_1432_);
lean_inc(v_forwardedArgs_1424_);
lean_inc(v_leanOpts_1423_);
lean_dec(v_opts_920_);
v___x_1448_ = lean_box(0);
v_isShared_1449_ = v_isSharedCheck_1455_;
goto v_resetjp_1447_;
}
v_resetjp_1447_:
{
lean_object* v___x_1450_; lean_object* v___x_1452_; 
v___x_1450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1450_, 0, v___y_1421_);
if (v_isShared_1449_ == 0)
{
lean_ctor_set(v___x_1448_, 4, v___x_1450_);
v___x_1452_ = v___x_1448_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1454_; 
v_reuseFailAlloc_1454_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1454_, 0, v_leanOpts_1423_);
lean_ctor_set(v_reuseFailAlloc_1454_, 1, v_forwardedArgs_1424_);
lean_ctor_set(v_reuseFailAlloc_1454_, 2, v_opts_1432_);
lean_ctor_set(v_reuseFailAlloc_1454_, 3, v_rootDir_x3f_1435_);
lean_ctor_set(v_reuseFailAlloc_1454_, 4, v___x_1450_);
lean_ctor_set(v_reuseFailAlloc_1454_, 5, v_oleanFileName_x3f_1436_);
lean_ctor_set(v_reuseFailAlloc_1454_, 6, v_ileanFileName_x3f_1437_);
lean_ctor_set(v_reuseFailAlloc_1454_, 7, v_cFileName_x3f_1438_);
lean_ctor_set(v_reuseFailAlloc_1454_, 8, v_bcFileName_x3f_1439_);
lean_ctor_set(v_reuseFailAlloc_1454_, 9, v_errorOnKinds_1441_);
lean_ctor_set(v_reuseFailAlloc_1454_, 10, v_incrSaveFileName_x3f_1444_);
lean_ctor_set(v_reuseFailAlloc_1454_, 11, v_incrLoadFileName_x3f_1445_);
lean_ctor_set(v_reuseFailAlloc_1454_, 12, v_incrHeaderSaveFileName_x3f_1446_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*13 + 8, v_component_1425_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*13 + 9, v_printPrefix_1426_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*13 + 10, v_printLibDir_1427_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*13 + 11, v_useStdin_1428_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*13 + 12, v_onlyDeps_1429_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*13 + 13, v_onlySrcDeps_1430_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*13 + 14, v_depsJson_1431_);
lean_ctor_set_uint32(v_reuseFailAlloc_1454_, sizeof(void*)*13, v_trustLevel_1433_);
lean_ctor_set_uint32(v_reuseFailAlloc_1454_, sizeof(void*)*13 + 4, v_numThreads_1434_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*13 + 15, v_jsonOutput_1440_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*13 + 16, v_printStats_1442_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*13 + 17, v_run_1443_);
v___x_1452_ = v_reuseFailAlloc_1454_;
goto v_reusejp_1451_;
}
v_reusejp_1451_:
{
lean_object* v___x_1453_; 
v___x_1453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1453_, 0, v___x_1452_);
return v___x_1453_;
}
}
}
else
{
lean_object* v___x_1461_; lean_object* v___y_1462_; uint8_t v___y_1463_; 
lean_dec_ref(v_opts_920_);
v___x_1461_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1461_);
v___y_1462_ = _res.v0;
v___y_1463_ = _res.v1;
}
lean_dec(v___y_1462_);
goto v___jp_1457_;
v___jp_1457_:
{
lean_object* v___x_1458_; lean_object* v___y_1459_; uint8_t v___y_1460_; 
v___x_1458_ = lean_io_error_to_string(v___y_1421_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1458_);
v___y_1459_ = _res.v0;
v___y_1460_ = _res.v1;
}
lean_dec(v___y_1459_);
goto v___jp_1018_;
}
}
}
}
else
{
lean_object* v___x_1464_; lean_object* v___y_1465_; uint8_t v___y_1466_; 
v___x_1464_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__6));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_1464_, v_optArg_x3f_922_);
v___y_1465_ = _res.v0;
v___y_1466_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_1466_ == 0)
{
lean_object* v___x_1467_; 
lean_inc(v___y_1465_);
v___x_1467_ = lean_load_dynlib(v___y_1465_);
if (lean_ptr_tag(v___x_1467_) == 0)
{
lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1509_; 
v_isSharedCheck_1509_ = !lean_is_exclusive(v___x_1467_);
if (v_isSharedCheck_1509_ == 0)
{
lean_object* v_unused_1510_; 
v_unused_1510_ = lean_ctor_get(v___x_1467_, 0);
lean_dec(v_unused_1510_);
v___x_1469_ = v___x_1467_;
v_isShared_1470_ = v_isSharedCheck_1509_;
goto v_resetjp_1468_;
}
else
{
lean_dec(v___x_1467_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1509_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
lean_object* v_leanOpts_1471_; lean_object* v_forwardedArgs_1472_; uint8_t v_component_1473_; uint8_t v_printPrefix_1474_; uint8_t v_printLibDir_1475_; uint8_t v_useStdin_1476_; uint8_t v_onlyDeps_1477_; uint8_t v_onlySrcDeps_1478_; uint8_t v_depsJson_1479_; lean_object* v_opts_1480_; uint32_t v_trustLevel_1481_; uint32_t v_numThreads_1482_; lean_object* v_rootDir_x3f_1483_; lean_object* v_setupFileName_x3f_1484_; lean_object* v_oleanFileName_x3f_1485_; lean_object* v_ileanFileName_x3f_1486_; lean_object* v_cFileName_x3f_1487_; lean_object* v_bcFileName_x3f_1488_; uint8_t v_jsonOutput_1489_; lean_object* v_errorOnKinds_1490_; uint8_t v_printStats_1491_; uint8_t v_run_1492_; lean_object* v_incrSaveFileName_x3f_1493_; lean_object* v_incrLoadFileName_x3f_1494_; lean_object* v_incrHeaderSaveFileName_x3f_1495_; lean_object* v___x_1497_; uint8_t v_isShared_1498_; uint8_t v_isSharedCheck_1508_; 
v_leanOpts_1471_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1472_ = lean_ctor_get(v_opts_920_, 1);
v_component_1473_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1474_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1475_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1476_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1477_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1478_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1479_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1480_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1481_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1482_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1483_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1484_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1485_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1486_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1487_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1488_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1489_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1490_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1491_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1492_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1493_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1494_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1495_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1508_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1508_ == 0)
{
v___x_1497_ = v_opts_920_;
v_isShared_1498_ = v_isSharedCheck_1508_;
goto v_resetjp_1496_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1495_);
lean_inc(v_incrLoadFileName_x3f_1494_);
lean_inc(v_incrSaveFileName_x3f_1493_);
lean_inc(v_errorOnKinds_1490_);
lean_inc(v_bcFileName_x3f_1488_);
lean_inc(v_cFileName_x3f_1487_);
lean_inc(v_ileanFileName_x3f_1486_);
lean_inc(v_oleanFileName_x3f_1485_);
lean_inc(v_setupFileName_x3f_1484_);
lean_inc(v_rootDir_x3f_1483_);
lean_inc(v_opts_1480_);
lean_inc(v_forwardedArgs_1472_);
lean_inc(v_leanOpts_1471_);
lean_dec(v_opts_920_);
v___x_1497_ = lean_box(0);
v_isShared_1498_ = v_isSharedCheck_1508_;
goto v_resetjp_1496_;
}
v_resetjp_1496_:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1503_; 
v___x_1499_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__7));
v___x_1500_ = lean_string_append(v___x_1499_, v___y_1465_);
lean_dec(v___y_1465_);
v___x_1501_ = lean_array_push(v_forwardedArgs_1472_, v___x_1500_);
if (v_isShared_1498_ == 0)
{
lean_ctor_set(v___x_1497_, 1, v___x_1501_);
v___x_1503_ = v___x_1497_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1507_; 
v_reuseFailAlloc_1507_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1507_, 0, v_leanOpts_1471_);
lean_ctor_set(v_reuseFailAlloc_1507_, 1, v___x_1501_);
lean_ctor_set(v_reuseFailAlloc_1507_, 2, v_opts_1480_);
lean_ctor_set(v_reuseFailAlloc_1507_, 3, v_rootDir_x3f_1483_);
lean_ctor_set(v_reuseFailAlloc_1507_, 4, v_setupFileName_x3f_1484_);
lean_ctor_set(v_reuseFailAlloc_1507_, 5, v_oleanFileName_x3f_1485_);
lean_ctor_set(v_reuseFailAlloc_1507_, 6, v_ileanFileName_x3f_1486_);
lean_ctor_set(v_reuseFailAlloc_1507_, 7, v_cFileName_x3f_1487_);
lean_ctor_set(v_reuseFailAlloc_1507_, 8, v_bcFileName_x3f_1488_);
lean_ctor_set(v_reuseFailAlloc_1507_, 9, v_errorOnKinds_1490_);
lean_ctor_set(v_reuseFailAlloc_1507_, 10, v_incrSaveFileName_x3f_1493_);
lean_ctor_set(v_reuseFailAlloc_1507_, 11, v_incrLoadFileName_x3f_1494_);
lean_ctor_set(v_reuseFailAlloc_1507_, 12, v_incrHeaderSaveFileName_x3f_1495_);
lean_ctor_set_uint8(v_reuseFailAlloc_1507_, sizeof(void*)*13 + 8, v_component_1473_);
lean_ctor_set_uint8(v_reuseFailAlloc_1507_, sizeof(void*)*13 + 9, v_printPrefix_1474_);
lean_ctor_set_uint8(v_reuseFailAlloc_1507_, sizeof(void*)*13 + 10, v_printLibDir_1475_);
lean_ctor_set_uint8(v_reuseFailAlloc_1507_, sizeof(void*)*13 + 11, v_useStdin_1476_);
lean_ctor_set_uint8(v_reuseFailAlloc_1507_, sizeof(void*)*13 + 12, v_onlyDeps_1477_);
lean_ctor_set_uint8(v_reuseFailAlloc_1507_, sizeof(void*)*13 + 13, v_onlySrcDeps_1478_);
lean_ctor_set_uint8(v_reuseFailAlloc_1507_, sizeof(void*)*13 + 14, v_depsJson_1479_);
lean_ctor_set_uint32(v_reuseFailAlloc_1507_, sizeof(void*)*13, v_trustLevel_1481_);
lean_ctor_set_uint32(v_reuseFailAlloc_1507_, sizeof(void*)*13 + 4, v_numThreads_1482_);
lean_ctor_set_uint8(v_reuseFailAlloc_1507_, sizeof(void*)*13 + 15, v_jsonOutput_1489_);
lean_ctor_set_uint8(v_reuseFailAlloc_1507_, sizeof(void*)*13 + 16, v_printStats_1491_);
lean_ctor_set_uint8(v_reuseFailAlloc_1507_, sizeof(void*)*13 + 17, v_run_1492_);
v___x_1503_ = v_reuseFailAlloc_1507_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
lean_object* v___x_1505_; 
if (v_isShared_1470_ == 0)
{
lean_ctor_set(v___x_1469_, 0, v___x_1503_);
v___x_1505_ = v___x_1469_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1506_; 
v_reuseFailAlloc_1506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1506_, 0, v___x_1503_);
v___x_1505_ = v_reuseFailAlloc_1506_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
return v___x_1505_;
}
}
}
}
}
else
{
lean_object* v_a_1511_; lean_object* v___x_1516_; lean_object* v___y_1517_; uint8_t v___y_1518_; 
lean_dec(v___y_1465_);
lean_dec_ref(v_opts_920_);
v_a_1511_ = lean_ctor_get(v___x_1467_, 0);
lean_inc(v_a_1511_);
lean_dec_ref_known(v___x_1467_, 1);
v___x_1516_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1516_);
v___y_1517_ = _res.v0;
v___y_1518_ = _res.v1;
}
lean_dec(v___y_1517_);
goto v___jp_1512_;
v___jp_1512_:
{
lean_object* v___x_1513_; lean_object* v___y_1514_; uint8_t v___y_1515_; 
v___x_1513_ = lean_io_error_to_string(v_a_1511_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1513_);
v___y_1514_ = _res.v0;
v___y_1515_ = _res.v1;
}
lean_dec(v___y_1514_);
goto v___jp_1078_;
}
}
}
else
{
lean_object* v___x_1523_; lean_object* v___y_1524_; uint8_t v___y_1525_; 
lean_dec_ref(v_opts_920_);
v___x_1523_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1523_);
v___y_1524_ = _res.v0;
v___y_1525_ = _res.v1;
}
lean_dec(v___y_1524_);
goto v___jp_1519_;
v___jp_1519_:
{
lean_object* v___x_1520_; lean_object* v___y_1521_; uint8_t v___y_1522_; 
v___x_1520_ = lean_io_error_to_string(v___y_1465_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1520_);
v___y_1521_ = _res.v0;
v___y_1522_ = _res.v1;
}
lean_dec(v___y_1521_);
goto v___jp_1085_;
}
}
}
}
else
{
lean_object* v___x_1526_; lean_object* v___y_1527_; uint8_t v___y_1528_; 
v___x_1526_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__8));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_1526_, v_optArg_x3f_922_);
v___y_1527_ = _res.v0;
v___y_1528_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_1528_ == 0)
{
lean_object* v_fst_1530_; lean_object* v_snd_1531_; lean_object* v___y_1581_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; 
v___x_1590_ = lean_unsigned_to_nat(0u);
v___x_1591_ = lean_string_utf8_byte_size(v___y_1527_);
v___x_1592_ = lean_box(0);
v___x_1593_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_setConfigOption_spec__1___redArg(v___x_1591_, v___y_1527_, v___x_1590_, v___x_1592_);
if (!lean_is_scalar(v___x_1593_))
{
lean_object* v_val_1594_; 
v_val_1594_ = lean_ctor_get(v___x_1593_, 0);
lean_inc(v_val_1594_);
lean_dec_ref_known(v___x_1593_, 1);
v___y_1581_ = v_val_1594_;
goto v___jp_1580_;
}
else
{
v___y_1581_ = v___x_1591_;
goto v___jp_1580_;
}
v___jp_1529_:
{
lean_object* v___x_1532_; 
v___x_1532_ = lean_load_plugin(v_fst_1530_, v_snd_1531_);
if (lean_ptr_tag(v___x_1532_) == 0)
{
lean_object* v___x_1534_; uint8_t v_isShared_1535_; uint8_t v_isSharedCheck_1574_; 
v_isSharedCheck_1574_ = !lean_is_exclusive(v___x_1532_);
if (v_isSharedCheck_1574_ == 0)
{
lean_object* v_unused_1575_; 
v_unused_1575_ = lean_ctor_get(v___x_1532_, 0);
lean_dec(v_unused_1575_);
v___x_1534_ = v___x_1532_;
v_isShared_1535_ = v_isSharedCheck_1574_;
goto v_resetjp_1533_;
}
else
{
lean_dec(v___x_1532_);
v___x_1534_ = lean_box(0);
v_isShared_1535_ = v_isSharedCheck_1574_;
goto v_resetjp_1533_;
}
v_resetjp_1533_:
{
lean_object* v_leanOpts_1536_; lean_object* v_forwardedArgs_1537_; uint8_t v_component_1538_; uint8_t v_printPrefix_1539_; uint8_t v_printLibDir_1540_; uint8_t v_useStdin_1541_; uint8_t v_onlyDeps_1542_; uint8_t v_onlySrcDeps_1543_; uint8_t v_depsJson_1544_; lean_object* v_opts_1545_; uint32_t v_trustLevel_1546_; uint32_t v_numThreads_1547_; lean_object* v_rootDir_x3f_1548_; lean_object* v_setupFileName_x3f_1549_; lean_object* v_oleanFileName_x3f_1550_; lean_object* v_ileanFileName_x3f_1551_; lean_object* v_cFileName_x3f_1552_; lean_object* v_bcFileName_x3f_1553_; uint8_t v_jsonOutput_1554_; lean_object* v_errorOnKinds_1555_; uint8_t v_printStats_1556_; uint8_t v_run_1557_; lean_object* v_incrSaveFileName_x3f_1558_; lean_object* v_incrLoadFileName_x3f_1559_; lean_object* v_incrHeaderSaveFileName_x3f_1560_; lean_object* v___x_1562_; uint8_t v_isShared_1563_; uint8_t v_isSharedCheck_1573_; 
v_leanOpts_1536_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1537_ = lean_ctor_get(v_opts_920_, 1);
v_component_1538_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1539_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1540_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1541_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1542_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1543_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1544_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1545_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1546_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1547_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1548_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1549_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1550_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1551_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1552_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1553_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1554_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1555_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1556_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1557_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1558_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1559_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1560_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1573_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1573_ == 0)
{
v___x_1562_ = v_opts_920_;
v_isShared_1563_ = v_isSharedCheck_1573_;
goto v_resetjp_1561_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1560_);
lean_inc(v_incrLoadFileName_x3f_1559_);
lean_inc(v_incrSaveFileName_x3f_1558_);
lean_inc(v_errorOnKinds_1555_);
lean_inc(v_bcFileName_x3f_1553_);
lean_inc(v_cFileName_x3f_1552_);
lean_inc(v_ileanFileName_x3f_1551_);
lean_inc(v_oleanFileName_x3f_1550_);
lean_inc(v_setupFileName_x3f_1549_);
lean_inc(v_rootDir_x3f_1548_);
lean_inc(v_opts_1545_);
lean_inc(v_forwardedArgs_1537_);
lean_inc(v_leanOpts_1536_);
lean_dec(v_opts_920_);
v___x_1562_ = lean_box(0);
v_isShared_1563_ = v_isSharedCheck_1573_;
goto v_resetjp_1561_;
}
v_resetjp_1561_:
{
lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1568_; 
v___x_1564_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__9));
v___x_1565_ = lean_string_append(v___x_1564_, v___y_1527_);
lean_dec(v___y_1527_);
v___x_1566_ = lean_array_push(v_forwardedArgs_1537_, v___x_1565_);
if (v_isShared_1563_ == 0)
{
lean_ctor_set(v___x_1562_, 1, v___x_1566_);
v___x_1568_ = v___x_1562_;
goto v_reusejp_1567_;
}
else
{
lean_object* v_reuseFailAlloc_1572_; 
v_reuseFailAlloc_1572_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1572_, 0, v_leanOpts_1536_);
lean_ctor_set(v_reuseFailAlloc_1572_, 1, v___x_1566_);
lean_ctor_set(v_reuseFailAlloc_1572_, 2, v_opts_1545_);
lean_ctor_set(v_reuseFailAlloc_1572_, 3, v_rootDir_x3f_1548_);
lean_ctor_set(v_reuseFailAlloc_1572_, 4, v_setupFileName_x3f_1549_);
lean_ctor_set(v_reuseFailAlloc_1572_, 5, v_oleanFileName_x3f_1550_);
lean_ctor_set(v_reuseFailAlloc_1572_, 6, v_ileanFileName_x3f_1551_);
lean_ctor_set(v_reuseFailAlloc_1572_, 7, v_cFileName_x3f_1552_);
lean_ctor_set(v_reuseFailAlloc_1572_, 8, v_bcFileName_x3f_1553_);
lean_ctor_set(v_reuseFailAlloc_1572_, 9, v_errorOnKinds_1555_);
lean_ctor_set(v_reuseFailAlloc_1572_, 10, v_incrSaveFileName_x3f_1558_);
lean_ctor_set(v_reuseFailAlloc_1572_, 11, v_incrLoadFileName_x3f_1559_);
lean_ctor_set(v_reuseFailAlloc_1572_, 12, v_incrHeaderSaveFileName_x3f_1560_);
lean_ctor_set_uint8(v_reuseFailAlloc_1572_, sizeof(void*)*13 + 8, v_component_1538_);
lean_ctor_set_uint8(v_reuseFailAlloc_1572_, sizeof(void*)*13 + 9, v_printPrefix_1539_);
lean_ctor_set_uint8(v_reuseFailAlloc_1572_, sizeof(void*)*13 + 10, v_printLibDir_1540_);
lean_ctor_set_uint8(v_reuseFailAlloc_1572_, sizeof(void*)*13 + 11, v_useStdin_1541_);
lean_ctor_set_uint8(v_reuseFailAlloc_1572_, sizeof(void*)*13 + 12, v_onlyDeps_1542_);
lean_ctor_set_uint8(v_reuseFailAlloc_1572_, sizeof(void*)*13 + 13, v_onlySrcDeps_1543_);
lean_ctor_set_uint8(v_reuseFailAlloc_1572_, sizeof(void*)*13 + 14, v_depsJson_1544_);
lean_ctor_set_uint32(v_reuseFailAlloc_1572_, sizeof(void*)*13, v_trustLevel_1546_);
lean_ctor_set_uint32(v_reuseFailAlloc_1572_, sizeof(void*)*13 + 4, v_numThreads_1547_);
lean_ctor_set_uint8(v_reuseFailAlloc_1572_, sizeof(void*)*13 + 15, v_jsonOutput_1554_);
lean_ctor_set_uint8(v_reuseFailAlloc_1572_, sizeof(void*)*13 + 16, v_printStats_1556_);
lean_ctor_set_uint8(v_reuseFailAlloc_1572_, sizeof(void*)*13 + 17, v_run_1557_);
v___x_1568_ = v_reuseFailAlloc_1572_;
goto v_reusejp_1567_;
}
v_reusejp_1567_:
{
lean_object* v___x_1570_; 
if (v_isShared_1535_ == 0)
{
lean_ctor_set(v___x_1534_, 0, v___x_1568_);
v___x_1570_ = v___x_1534_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1571_; 
v_reuseFailAlloc_1571_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1571_, 0, v___x_1568_);
v___x_1570_ = v_reuseFailAlloc_1571_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
return v___x_1570_;
}
}
}
}
}
else
{
lean_object* v_a_1576_; lean_object* v___x_1577_; lean_object* v___y_1578_; uint8_t v___y_1579_; 
lean_dec(v___y_1527_);
lean_dec_ref(v_opts_920_);
v_a_1576_ = lean_ctor_get(v___x_1532_, 0);
lean_inc(v_a_1576_);
lean_dec_ref_known(v___x_1532_, 1);
v___x_1577_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1577_);
v___y_1578_ = _res.v0;
v___y_1579_ = _res.v1;
}
lean_dec(v___y_1578_);
v___y_1104_ = v_a_1576_;
goto v___jp_1103_;
}
}
v___jp_1580_:
{
lean_object* v___x_1582_; uint8_t v_decide_1583_; 
v___x_1582_ = lean_string_utf8_byte_size(v___y_1527_);
v_decide_1583_ = lean_nat_dec_eq(v___y_1581_, v___x_1582_);
if (v_decide_1583_ == 0)
{
lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1584_ = lean_unsigned_to_nat(0u);
v___x_1585_ = lean_string_utf8_next_fast(v___y_1527_, v___y_1581_);
v___x_1586_ = lean_string_utf8_extract_fast(v___y_1527_, v___x_1584_, v___y_1581_);
lean_dec(v___y_1581_);
v___x_1587_ = lean_string_utf8_extract_fast(v___y_1527_, v___x_1585_, v___x_1582_);
v___x_1588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1588_, 0, v___x_1587_);
v_fst_1530_ = v___x_1586_;
v_snd_1531_ = v___x_1588_;
goto v___jp_1529_;
}
else
{
lean_object* v___x_1589_; 
lean_dec(v___y_1581_);
v___x_1589_ = lean_box(0);
lean_inc(v___y_1527_);
v_fst_1530_ = v___y_1527_;
v_snd_1531_ = v___x_1589_;
goto v___jp_1529_;
}
}
}
else
{
lean_object* v___x_1599_; lean_object* v___y_1600_; uint8_t v___y_1601_; 
lean_dec_ref(v_opts_920_);
v___x_1599_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1599_);
v___y_1600_ = _res.v0;
v___y_1601_ = _res.v1;
}
lean_dec(v___y_1600_);
goto v___jp_1595_;
v___jp_1595_:
{
lean_object* v___x_1596_; lean_object* v___y_1597_; uint8_t v___y_1598_; 
v___x_1596_ = lean_io_error_to_string(v___y_1527_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1596_);
v___y_1597_ = _res.v0;
v___y_1598_ = _res.v1;
}
lean_dec(v___y_1597_);
goto v___jp_1099_;
}
}
}
}
else
{
uint8_t v___x_1602_; 
v___x_1602_ = lean_uint8_once(&l___private_Lean_Shell_0__Lean_displayHelp___closed__16, &l___private_Lean_Shell_0__Lean_displayHelp___closed__16_once, _init_l___private_Lean_Shell_0__Lean_displayHelp___closed__16);
if (v___x_1602_ == 0)
{
lean_dec(v_optArg_x3f_922_);
lean_dec_ref(v_opts_920_);
goto v___jp_1057_;
}
else
{
lean_object* v___x_1603_; lean_object* v___y_1604_; uint8_t v___y_1605_; 
v___x_1603_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__10));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_1603_, v_optArg_x3f_922_);
v___y_1604_ = _res.v0;
v___y_1605_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_1605_ == 0)
{
lean_object* v___x_1606_; lean_object* v___x_1607_; 
v___x_1606_ = lean_internal_enable_debug(v___y_1604_);
lean_dec(v___y_1604_);
v___x_1607_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1607_, 0, v_opts_920_);
return v___x_1607_;
}
else
{
lean_object* v___x_1612_; lean_object* v___y_1613_; uint8_t v___y_1614_; 
lean_dec_ref(v_opts_920_);
v___x_1612_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1612_);
v___y_1613_ = _res.v0;
v___y_1614_ = _res.v1;
}
lean_dec(v___y_1613_);
goto v___jp_1608_;
v___jp_1608_:
{
lean_object* v___x_1609_; lean_object* v___y_1610_; uint8_t v___y_1611_; 
v___x_1609_ = lean_io_error_to_string(v___y_1604_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1609_);
v___y_1610_ = _res.v0;
v___y_1611_ = _res.v1;
}
lean_dec(v___y_1610_);
goto v___jp_1111_;
}
}
}
}
}
else
{
lean_object* v_leanOpts_1615_; lean_object* v_forwardedArgs_1616_; uint8_t v_component_1617_; uint8_t v_printPrefix_1618_; uint8_t v_printLibDir_1619_; uint8_t v_useStdin_1620_; uint8_t v_onlyDeps_1621_; uint8_t v_onlySrcDeps_1622_; uint8_t v_depsJson_1623_; lean_object* v_opts_1624_; uint32_t v_trustLevel_1625_; uint32_t v_numThreads_1626_; lean_object* v_rootDir_x3f_1627_; lean_object* v_setupFileName_x3f_1628_; lean_object* v_oleanFileName_x3f_1629_; lean_object* v_ileanFileName_x3f_1630_; lean_object* v_cFileName_x3f_1631_; lean_object* v_bcFileName_x3f_1632_; uint8_t v_jsonOutput_1633_; lean_object* v_errorOnKinds_1634_; uint8_t v_printStats_1635_; uint8_t v_run_1636_; lean_object* v_incrSaveFileName_x3f_1637_; lean_object* v_incrLoadFileName_x3f_1638_; lean_object* v_incrHeaderSaveFileName_x3f_1639_; lean_object* v___x_1641_; uint8_t v_isShared_1642_; uint8_t v_isSharedCheck_1649_; 
lean_dec(v_optArg_x3f_922_);
v_leanOpts_1615_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1616_ = lean_ctor_get(v_opts_920_, 1);
v_component_1617_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1618_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1619_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1620_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1621_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1622_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1623_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1624_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1625_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1626_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1627_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1628_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1629_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1630_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1631_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1632_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1633_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1634_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1635_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1636_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1637_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1638_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1639_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1649_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1649_ == 0)
{
v___x_1641_ = v_opts_920_;
v_isShared_1642_ = v_isSharedCheck_1649_;
goto v_resetjp_1640_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1639_);
lean_inc(v_incrLoadFileName_x3f_1638_);
lean_inc(v_incrSaveFileName_x3f_1637_);
lean_inc(v_errorOnKinds_1634_);
lean_inc(v_bcFileName_x3f_1632_);
lean_inc(v_cFileName_x3f_1631_);
lean_inc(v_ileanFileName_x3f_1630_);
lean_inc(v_oleanFileName_x3f_1629_);
lean_inc(v_setupFileName_x3f_1628_);
lean_inc(v_rootDir_x3f_1627_);
lean_inc(v_opts_1624_);
lean_inc(v_forwardedArgs_1616_);
lean_inc(v_leanOpts_1615_);
lean_dec(v_opts_920_);
v___x_1641_ = lean_box(0);
v_isShared_1642_ = v_isSharedCheck_1649_;
goto v_resetjp_1640_;
}
v_resetjp_1640_:
{
lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1646_; 
v___x_1643_ = l_Lean_profiler;
v___x_1644_ = l_Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__1(v_leanOpts_1615_, v___x_1643_, v___x_1226_);
if (v_isShared_1642_ == 0)
{
lean_ctor_set(v___x_1641_, 0, v___x_1644_);
v___x_1646_ = v___x_1641_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v___x_1644_);
lean_ctor_set(v_reuseFailAlloc_1648_, 1, v_forwardedArgs_1616_);
lean_ctor_set(v_reuseFailAlloc_1648_, 2, v_opts_1624_);
lean_ctor_set(v_reuseFailAlloc_1648_, 3, v_rootDir_x3f_1627_);
lean_ctor_set(v_reuseFailAlloc_1648_, 4, v_setupFileName_x3f_1628_);
lean_ctor_set(v_reuseFailAlloc_1648_, 5, v_oleanFileName_x3f_1629_);
lean_ctor_set(v_reuseFailAlloc_1648_, 6, v_ileanFileName_x3f_1630_);
lean_ctor_set(v_reuseFailAlloc_1648_, 7, v_cFileName_x3f_1631_);
lean_ctor_set(v_reuseFailAlloc_1648_, 8, v_bcFileName_x3f_1632_);
lean_ctor_set(v_reuseFailAlloc_1648_, 9, v_errorOnKinds_1634_);
lean_ctor_set(v_reuseFailAlloc_1648_, 10, v_incrSaveFileName_x3f_1637_);
lean_ctor_set(v_reuseFailAlloc_1648_, 11, v_incrLoadFileName_x3f_1638_);
lean_ctor_set(v_reuseFailAlloc_1648_, 12, v_incrHeaderSaveFileName_x3f_1639_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*13 + 8, v_component_1617_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*13 + 9, v_printPrefix_1618_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*13 + 10, v_printLibDir_1619_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*13 + 11, v_useStdin_1620_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*13 + 12, v_onlyDeps_1621_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*13 + 13, v_onlySrcDeps_1622_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*13 + 14, v_depsJson_1623_);
lean_ctor_set_uint32(v_reuseFailAlloc_1648_, sizeof(void*)*13, v_trustLevel_1625_);
lean_ctor_set_uint32(v_reuseFailAlloc_1648_, sizeof(void*)*13 + 4, v_numThreads_1626_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*13 + 15, v_jsonOutput_1633_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*13 + 16, v_printStats_1635_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*13 + 17, v_run_1636_);
v___x_1646_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
lean_object* v___x_1647_; 
v___x_1647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1647_, 0, v___x_1646_);
return v___x_1647_;
}
}
}
}
else
{
lean_object* v_leanOpts_1650_; lean_object* v_forwardedArgs_1651_; uint8_t v_printPrefix_1652_; uint8_t v_printLibDir_1653_; uint8_t v_useStdin_1654_; uint8_t v_onlyDeps_1655_; uint8_t v_onlySrcDeps_1656_; uint8_t v_depsJson_1657_; lean_object* v_opts_1658_; uint32_t v_trustLevel_1659_; uint32_t v_numThreads_1660_; lean_object* v_rootDir_x3f_1661_; lean_object* v_setupFileName_x3f_1662_; lean_object* v_oleanFileName_x3f_1663_; lean_object* v_ileanFileName_x3f_1664_; lean_object* v_cFileName_x3f_1665_; lean_object* v_bcFileName_x3f_1666_; uint8_t v_jsonOutput_1667_; lean_object* v_errorOnKinds_1668_; uint8_t v_printStats_1669_; uint8_t v_run_1670_; lean_object* v_incrSaveFileName_x3f_1671_; lean_object* v_incrLoadFileName_x3f_1672_; lean_object* v_incrHeaderSaveFileName_x3f_1673_; lean_object* v___x_1675_; uint8_t v_isShared_1676_; uint8_t v_isSharedCheck_1682_; 
lean_dec(v_optArg_x3f_922_);
v_leanOpts_1650_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1651_ = lean_ctor_get(v_opts_920_, 1);
v_printPrefix_1652_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1653_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1654_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1655_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1656_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1657_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1658_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1659_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1660_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1661_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1662_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1663_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1664_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1665_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1666_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1667_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1668_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1669_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1670_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1671_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1672_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1673_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1682_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1682_ == 0)
{
v___x_1675_ = v_opts_920_;
v_isShared_1676_ = v_isSharedCheck_1682_;
goto v_resetjp_1674_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1673_);
lean_inc(v_incrLoadFileName_x3f_1672_);
lean_inc(v_incrSaveFileName_x3f_1671_);
lean_inc(v_errorOnKinds_1668_);
lean_inc(v_bcFileName_x3f_1666_);
lean_inc(v_cFileName_x3f_1665_);
lean_inc(v_ileanFileName_x3f_1664_);
lean_inc(v_oleanFileName_x3f_1663_);
lean_inc(v_setupFileName_x3f_1662_);
lean_inc(v_rootDir_x3f_1661_);
lean_inc(v_opts_1658_);
lean_inc(v_forwardedArgs_1651_);
lean_inc(v_leanOpts_1650_);
lean_dec(v_opts_920_);
v___x_1675_ = lean_box(0);
v_isShared_1676_ = v_isSharedCheck_1682_;
goto v_resetjp_1674_;
}
v_resetjp_1674_:
{
uint8_t v___x_1677_; lean_object* v___x_1679_; 
v___x_1677_ = 2;
if (v_isShared_1676_ == 0)
{
v___x_1679_ = v___x_1675_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1681_; 
v_reuseFailAlloc_1681_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1681_, 0, v_leanOpts_1650_);
lean_ctor_set(v_reuseFailAlloc_1681_, 1, v_forwardedArgs_1651_);
lean_ctor_set(v_reuseFailAlloc_1681_, 2, v_opts_1658_);
lean_ctor_set(v_reuseFailAlloc_1681_, 3, v_rootDir_x3f_1661_);
lean_ctor_set(v_reuseFailAlloc_1681_, 4, v_setupFileName_x3f_1662_);
lean_ctor_set(v_reuseFailAlloc_1681_, 5, v_oleanFileName_x3f_1663_);
lean_ctor_set(v_reuseFailAlloc_1681_, 6, v_ileanFileName_x3f_1664_);
lean_ctor_set(v_reuseFailAlloc_1681_, 7, v_cFileName_x3f_1665_);
lean_ctor_set(v_reuseFailAlloc_1681_, 8, v_bcFileName_x3f_1666_);
lean_ctor_set(v_reuseFailAlloc_1681_, 9, v_errorOnKinds_1668_);
lean_ctor_set(v_reuseFailAlloc_1681_, 10, v_incrSaveFileName_x3f_1671_);
lean_ctor_set(v_reuseFailAlloc_1681_, 11, v_incrLoadFileName_x3f_1672_);
lean_ctor_set(v_reuseFailAlloc_1681_, 12, v_incrHeaderSaveFileName_x3f_1673_);
lean_ctor_set_uint8(v_reuseFailAlloc_1681_, sizeof(void*)*13 + 9, v_printPrefix_1652_);
lean_ctor_set_uint8(v_reuseFailAlloc_1681_, sizeof(void*)*13 + 10, v_printLibDir_1653_);
lean_ctor_set_uint8(v_reuseFailAlloc_1681_, sizeof(void*)*13 + 11, v_useStdin_1654_);
lean_ctor_set_uint8(v_reuseFailAlloc_1681_, sizeof(void*)*13 + 12, v_onlyDeps_1655_);
lean_ctor_set_uint8(v_reuseFailAlloc_1681_, sizeof(void*)*13 + 13, v_onlySrcDeps_1656_);
lean_ctor_set_uint8(v_reuseFailAlloc_1681_, sizeof(void*)*13 + 14, v_depsJson_1657_);
lean_ctor_set_uint32(v_reuseFailAlloc_1681_, sizeof(void*)*13, v_trustLevel_1659_);
lean_ctor_set_uint32(v_reuseFailAlloc_1681_, sizeof(void*)*13 + 4, v_numThreads_1660_);
lean_ctor_set_uint8(v_reuseFailAlloc_1681_, sizeof(void*)*13 + 15, v_jsonOutput_1667_);
lean_ctor_set_uint8(v_reuseFailAlloc_1681_, sizeof(void*)*13 + 16, v_printStats_1669_);
lean_ctor_set_uint8(v_reuseFailAlloc_1681_, sizeof(void*)*13 + 17, v_run_1670_);
v___x_1679_ = v_reuseFailAlloc_1681_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
lean_object* v___x_1680_; 
lean_ctor_set_uint8(v___x_1679_, sizeof(void*)*13 + 8, v___x_1677_);
v___x_1680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1680_, 0, v___x_1679_);
return v___x_1680_;
}
}
}
}
else
{
lean_object* v_leanOpts_1683_; lean_object* v_forwardedArgs_1684_; uint8_t v_printPrefix_1685_; uint8_t v_printLibDir_1686_; uint8_t v_useStdin_1687_; uint8_t v_onlyDeps_1688_; uint8_t v_onlySrcDeps_1689_; uint8_t v_depsJson_1690_; lean_object* v_opts_1691_; uint32_t v_trustLevel_1692_; uint32_t v_numThreads_1693_; lean_object* v_rootDir_x3f_1694_; lean_object* v_setupFileName_x3f_1695_; lean_object* v_oleanFileName_x3f_1696_; lean_object* v_ileanFileName_x3f_1697_; lean_object* v_cFileName_x3f_1698_; lean_object* v_bcFileName_x3f_1699_; uint8_t v_jsonOutput_1700_; lean_object* v_errorOnKinds_1701_; uint8_t v_printStats_1702_; uint8_t v_run_1703_; lean_object* v_incrSaveFileName_x3f_1704_; lean_object* v_incrLoadFileName_x3f_1705_; lean_object* v_incrHeaderSaveFileName_x3f_1706_; lean_object* v___x_1708_; uint8_t v_isShared_1709_; uint8_t v_isSharedCheck_1715_; 
lean_dec(v_optArg_x3f_922_);
v_leanOpts_1683_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1684_ = lean_ctor_get(v_opts_920_, 1);
v_printPrefix_1685_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1686_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1687_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1688_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1689_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1690_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1691_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1692_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1693_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1694_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1695_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1696_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1697_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1698_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1699_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1700_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1701_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1702_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1703_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1704_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1705_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1706_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1715_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1715_ == 0)
{
v___x_1708_ = v_opts_920_;
v_isShared_1709_ = v_isSharedCheck_1715_;
goto v_resetjp_1707_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1706_);
lean_inc(v_incrLoadFileName_x3f_1705_);
lean_inc(v_incrSaveFileName_x3f_1704_);
lean_inc(v_errorOnKinds_1701_);
lean_inc(v_bcFileName_x3f_1699_);
lean_inc(v_cFileName_x3f_1698_);
lean_inc(v_ileanFileName_x3f_1697_);
lean_inc(v_oleanFileName_x3f_1696_);
lean_inc(v_setupFileName_x3f_1695_);
lean_inc(v_rootDir_x3f_1694_);
lean_inc(v_opts_1691_);
lean_inc(v_forwardedArgs_1684_);
lean_inc(v_leanOpts_1683_);
lean_dec(v_opts_920_);
v___x_1708_ = lean_box(0);
v_isShared_1709_ = v_isSharedCheck_1715_;
goto v_resetjp_1707_;
}
v_resetjp_1707_:
{
uint8_t v___x_1710_; lean_object* v___x_1712_; 
v___x_1710_ = 1;
if (v_isShared_1709_ == 0)
{
v___x_1712_ = v___x_1708_;
goto v_reusejp_1711_;
}
else
{
lean_object* v_reuseFailAlloc_1714_; 
v_reuseFailAlloc_1714_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1714_, 0, v_leanOpts_1683_);
lean_ctor_set(v_reuseFailAlloc_1714_, 1, v_forwardedArgs_1684_);
lean_ctor_set(v_reuseFailAlloc_1714_, 2, v_opts_1691_);
lean_ctor_set(v_reuseFailAlloc_1714_, 3, v_rootDir_x3f_1694_);
lean_ctor_set(v_reuseFailAlloc_1714_, 4, v_setupFileName_x3f_1695_);
lean_ctor_set(v_reuseFailAlloc_1714_, 5, v_oleanFileName_x3f_1696_);
lean_ctor_set(v_reuseFailAlloc_1714_, 6, v_ileanFileName_x3f_1697_);
lean_ctor_set(v_reuseFailAlloc_1714_, 7, v_cFileName_x3f_1698_);
lean_ctor_set(v_reuseFailAlloc_1714_, 8, v_bcFileName_x3f_1699_);
lean_ctor_set(v_reuseFailAlloc_1714_, 9, v_errorOnKinds_1701_);
lean_ctor_set(v_reuseFailAlloc_1714_, 10, v_incrSaveFileName_x3f_1704_);
lean_ctor_set(v_reuseFailAlloc_1714_, 11, v_incrLoadFileName_x3f_1705_);
lean_ctor_set(v_reuseFailAlloc_1714_, 12, v_incrHeaderSaveFileName_x3f_1706_);
lean_ctor_set_uint8(v_reuseFailAlloc_1714_, sizeof(void*)*13 + 9, v_printPrefix_1685_);
lean_ctor_set_uint8(v_reuseFailAlloc_1714_, sizeof(void*)*13 + 10, v_printLibDir_1686_);
lean_ctor_set_uint8(v_reuseFailAlloc_1714_, sizeof(void*)*13 + 11, v_useStdin_1687_);
lean_ctor_set_uint8(v_reuseFailAlloc_1714_, sizeof(void*)*13 + 12, v_onlyDeps_1688_);
lean_ctor_set_uint8(v_reuseFailAlloc_1714_, sizeof(void*)*13 + 13, v_onlySrcDeps_1689_);
lean_ctor_set_uint8(v_reuseFailAlloc_1714_, sizeof(void*)*13 + 14, v_depsJson_1690_);
lean_ctor_set_uint32(v_reuseFailAlloc_1714_, sizeof(void*)*13, v_trustLevel_1692_);
lean_ctor_set_uint32(v_reuseFailAlloc_1714_, sizeof(void*)*13 + 4, v_numThreads_1693_);
lean_ctor_set_uint8(v_reuseFailAlloc_1714_, sizeof(void*)*13 + 15, v_jsonOutput_1700_);
lean_ctor_set_uint8(v_reuseFailAlloc_1714_, sizeof(void*)*13 + 16, v_printStats_1702_);
lean_ctor_set_uint8(v_reuseFailAlloc_1714_, sizeof(void*)*13 + 17, v_run_1703_);
v___x_1712_ = v_reuseFailAlloc_1714_;
goto v_reusejp_1711_;
}
v_reusejp_1711_:
{
lean_object* v___x_1713_; 
lean_ctor_set_uint8(v___x_1712_, sizeof(void*)*13 + 8, v___x_1710_);
v___x_1713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1713_, 0, v___x_1712_);
return v___x_1713_;
}
}
}
}
else
{
lean_object* v___x_1716_; lean_object* v___y_1717_; uint8_t v___y_1718_; 
v___x_1716_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__11));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_1716_, v_optArg_x3f_922_);
v___y_1717_ = _res.v0;
v___y_1718_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_1718_ == 0)
{
lean_object* v_leanOpts_1719_; lean_object* v_forwardedArgs_1720_; uint8_t v_component_1721_; uint8_t v_printPrefix_1722_; uint8_t v_printLibDir_1723_; uint8_t v_useStdin_1724_; uint8_t v_onlyDeps_1725_; uint8_t v_onlySrcDeps_1726_; uint8_t v_depsJson_1727_; lean_object* v_opts_1728_; uint32_t v_trustLevel_1729_; uint32_t v_numThreads_1730_; lean_object* v_rootDir_x3f_1731_; lean_object* v_setupFileName_x3f_1732_; lean_object* v_oleanFileName_x3f_1733_; lean_object* v_ileanFileName_x3f_1734_; lean_object* v_cFileName_x3f_1735_; lean_object* v_bcFileName_x3f_1736_; uint8_t v_jsonOutput_1737_; lean_object* v_errorOnKinds_1738_; uint8_t v_printStats_1739_; uint8_t v_run_1740_; lean_object* v_incrSaveFileName_x3f_1741_; lean_object* v_incrLoadFileName_x3f_1742_; lean_object* v_incrHeaderSaveFileName_x3f_1743_; lean_object* v___x_1745_; uint8_t v_isShared_1746_; uint8_t v_isSharedCheck_1763_; 
v_leanOpts_1719_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1720_ = lean_ctor_get(v_opts_920_, 1);
v_component_1721_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1722_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1723_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1724_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1725_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1726_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1727_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1728_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1729_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1730_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1731_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1732_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1733_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1734_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1735_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1736_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1737_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1738_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1739_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1740_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1741_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1742_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1743_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1763_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1763_ == 0)
{
v___x_1745_ = v_opts_920_;
v_isShared_1746_ = v_isSharedCheck_1763_;
goto v_resetjp_1744_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1743_);
lean_inc(v_incrLoadFileName_x3f_1742_);
lean_inc(v_incrSaveFileName_x3f_1741_);
lean_inc(v_errorOnKinds_1738_);
lean_inc(v_bcFileName_x3f_1736_);
lean_inc(v_cFileName_x3f_1735_);
lean_inc(v_ileanFileName_x3f_1734_);
lean_inc(v_oleanFileName_x3f_1733_);
lean_inc(v_setupFileName_x3f_1732_);
lean_inc(v_rootDir_x3f_1731_);
lean_inc(v_opts_1728_);
lean_inc(v_forwardedArgs_1720_);
lean_inc(v_leanOpts_1719_);
lean_dec(v_opts_920_);
v___x_1745_ = lean_box(0);
v_isShared_1746_ = v_isSharedCheck_1763_;
goto v_resetjp_1744_;
}
v_resetjp_1744_:
{
lean_object* v___y_1747_; uint8_t v___y_1748_; 
lean_inc(v___y_1717_);
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_setConfigOption(v_leanOpts_1719_, v___y_1717_);
v___y_1747_ = _res.v0;
v___y_1748_ = _res.v1;
}
if (v___y_1748_ == 0)
{
lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1753_; 
v___x_1749_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__12));
v___x_1750_ = lean_string_append(v___x_1749_, v___y_1717_);
lean_dec(v___y_1717_);
v___x_1751_ = lean_array_push(v_forwardedArgs_1720_, v___x_1750_);
if (v_isShared_1746_ == 0)
{
lean_ctor_set(v___x_1745_, 1, v___x_1751_);
lean_ctor_set(v___x_1745_, 0, v___y_1747_);
v___x_1753_ = v___x_1745_;
goto v_reusejp_1752_;
}
else
{
lean_object* v_reuseFailAlloc_1755_; 
v_reuseFailAlloc_1755_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1755_, 0, v___y_1747_);
lean_ctor_set(v_reuseFailAlloc_1755_, 1, v___x_1751_);
lean_ctor_set(v_reuseFailAlloc_1755_, 2, v_opts_1728_);
lean_ctor_set(v_reuseFailAlloc_1755_, 3, v_rootDir_x3f_1731_);
lean_ctor_set(v_reuseFailAlloc_1755_, 4, v_setupFileName_x3f_1732_);
lean_ctor_set(v_reuseFailAlloc_1755_, 5, v_oleanFileName_x3f_1733_);
lean_ctor_set(v_reuseFailAlloc_1755_, 6, v_ileanFileName_x3f_1734_);
lean_ctor_set(v_reuseFailAlloc_1755_, 7, v_cFileName_x3f_1735_);
lean_ctor_set(v_reuseFailAlloc_1755_, 8, v_bcFileName_x3f_1736_);
lean_ctor_set(v_reuseFailAlloc_1755_, 9, v_errorOnKinds_1738_);
lean_ctor_set(v_reuseFailAlloc_1755_, 10, v_incrSaveFileName_x3f_1741_);
lean_ctor_set(v_reuseFailAlloc_1755_, 11, v_incrLoadFileName_x3f_1742_);
lean_ctor_set(v_reuseFailAlloc_1755_, 12, v_incrHeaderSaveFileName_x3f_1743_);
lean_ctor_set_uint8(v_reuseFailAlloc_1755_, sizeof(void*)*13 + 8, v_component_1721_);
lean_ctor_set_uint8(v_reuseFailAlloc_1755_, sizeof(void*)*13 + 9, v_printPrefix_1722_);
lean_ctor_set_uint8(v_reuseFailAlloc_1755_, sizeof(void*)*13 + 10, v_printLibDir_1723_);
lean_ctor_set_uint8(v_reuseFailAlloc_1755_, sizeof(void*)*13 + 11, v_useStdin_1724_);
lean_ctor_set_uint8(v_reuseFailAlloc_1755_, sizeof(void*)*13 + 12, v_onlyDeps_1725_);
lean_ctor_set_uint8(v_reuseFailAlloc_1755_, sizeof(void*)*13 + 13, v_onlySrcDeps_1726_);
lean_ctor_set_uint8(v_reuseFailAlloc_1755_, sizeof(void*)*13 + 14, v_depsJson_1727_);
lean_ctor_set_uint32(v_reuseFailAlloc_1755_, sizeof(void*)*13, v_trustLevel_1729_);
lean_ctor_set_uint32(v_reuseFailAlloc_1755_, sizeof(void*)*13 + 4, v_numThreads_1730_);
lean_ctor_set_uint8(v_reuseFailAlloc_1755_, sizeof(void*)*13 + 15, v_jsonOutput_1737_);
lean_ctor_set_uint8(v_reuseFailAlloc_1755_, sizeof(void*)*13 + 16, v_printStats_1739_);
lean_ctor_set_uint8(v_reuseFailAlloc_1755_, sizeof(void*)*13 + 17, v_run_1740_);
v___x_1753_ = v_reuseFailAlloc_1755_;
goto v_reusejp_1752_;
}
v_reusejp_1752_:
{
lean_object* v___x_1754_; 
v___x_1754_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1754_, 0, v___x_1753_);
return v___x_1754_;
}
}
else
{
lean_object* v___x_1760_; lean_object* v___y_1761_; uint8_t v___y_1762_; 
lean_del_object(v___x_1745_);
lean_dec(v_incrHeaderSaveFileName_x3f_1743_);
lean_dec(v_incrLoadFileName_x3f_1742_);
lean_dec(v_incrSaveFileName_x3f_1741_);
lean_dec_ref(v_errorOnKinds_1738_);
lean_dec(v_bcFileName_x3f_1736_);
lean_dec(v_cFileName_x3f_1735_);
lean_dec(v_ileanFileName_x3f_1734_);
lean_dec(v_oleanFileName_x3f_1733_);
lean_dec(v_setupFileName_x3f_1732_);
lean_dec(v_rootDir_x3f_1731_);
lean_dec_ref(v_opts_1728_);
lean_dec_ref(v_forwardedArgs_1720_);
lean_dec(v___y_1717_);
v___x_1760_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1760_);
v___y_1761_ = _res.v0;
v___y_1762_ = _res.v1;
}
lean_dec(v___y_1761_);
goto v___jp_1756_;
v___jp_1756_:
{
lean_object* v___x_1757_; lean_object* v___y_1758_; uint8_t v___y_1759_; 
v___x_1757_ = lean_io_error_to_string(v___y_1747_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1757_);
v___y_1758_ = _res.v0;
v___y_1759_ = _res.v1;
}
lean_dec(v___y_1758_);
goto v___jp_1004_;
}
}
}
}
else
{
lean_object* v___x_1768_; lean_object* v___y_1769_; uint8_t v___y_1770_; 
lean_dec_ref(v_opts_920_);
v___x_1768_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1768_);
v___y_1769_ = _res.v0;
v___y_1770_ = _res.v1;
}
lean_dec(v___y_1769_);
goto v___jp_1764_;
v___jp_1764_:
{
lean_object* v___x_1765_; lean_object* v___y_1766_; uint8_t v___y_1767_; 
v___x_1765_ = lean_io_error_to_string(v___y_1717_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1765_);
v___y_1766_ = _res.v0;
v___y_1767_ = _res.v1;
}
lean_dec(v___y_1766_);
goto v___jp_1011_;
}
}
}
}
else
{
lean_object* v_leanOpts_1771_; lean_object* v_forwardedArgs_1772_; uint8_t v_component_1773_; uint8_t v_printPrefix_1774_; uint8_t v_useStdin_1775_; uint8_t v_onlyDeps_1776_; uint8_t v_onlySrcDeps_1777_; uint8_t v_depsJson_1778_; lean_object* v_opts_1779_; uint32_t v_trustLevel_1780_; uint32_t v_numThreads_1781_; lean_object* v_rootDir_x3f_1782_; lean_object* v_setupFileName_x3f_1783_; lean_object* v_oleanFileName_x3f_1784_; lean_object* v_ileanFileName_x3f_1785_; lean_object* v_cFileName_x3f_1786_; lean_object* v_bcFileName_x3f_1787_; uint8_t v_jsonOutput_1788_; lean_object* v_errorOnKinds_1789_; uint8_t v_printStats_1790_; uint8_t v_run_1791_; lean_object* v_incrSaveFileName_x3f_1792_; lean_object* v_incrLoadFileName_x3f_1793_; lean_object* v_incrHeaderSaveFileName_x3f_1794_; lean_object* v___x_1796_; uint8_t v_isShared_1797_; uint8_t v_isSharedCheck_1802_; 
lean_dec(v_optArg_x3f_922_);
v_leanOpts_1771_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1772_ = lean_ctor_get(v_opts_920_, 1);
v_component_1773_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1774_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_useStdin_1775_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1776_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1777_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1778_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1779_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1780_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1781_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1782_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1783_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1784_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1785_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1786_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1787_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1788_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1789_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1790_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1791_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1792_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1793_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1794_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1802_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1802_ == 0)
{
v___x_1796_ = v_opts_920_;
v_isShared_1797_ = v_isSharedCheck_1802_;
goto v_resetjp_1795_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1794_);
lean_inc(v_incrLoadFileName_x3f_1793_);
lean_inc(v_incrSaveFileName_x3f_1792_);
lean_inc(v_errorOnKinds_1789_);
lean_inc(v_bcFileName_x3f_1787_);
lean_inc(v_cFileName_x3f_1786_);
lean_inc(v_ileanFileName_x3f_1785_);
lean_inc(v_oleanFileName_x3f_1784_);
lean_inc(v_setupFileName_x3f_1783_);
lean_inc(v_rootDir_x3f_1782_);
lean_inc(v_opts_1779_);
lean_inc(v_forwardedArgs_1772_);
lean_inc(v_leanOpts_1771_);
lean_dec(v_opts_920_);
v___x_1796_ = lean_box(0);
v_isShared_1797_ = v_isSharedCheck_1802_;
goto v_resetjp_1795_;
}
v_resetjp_1795_:
{
lean_object* v___x_1799_; 
if (v_isShared_1797_ == 0)
{
v___x_1799_ = v___x_1796_;
goto v_reusejp_1798_;
}
else
{
lean_object* v_reuseFailAlloc_1801_; 
v_reuseFailAlloc_1801_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1801_, 0, v_leanOpts_1771_);
lean_ctor_set(v_reuseFailAlloc_1801_, 1, v_forwardedArgs_1772_);
lean_ctor_set(v_reuseFailAlloc_1801_, 2, v_opts_1779_);
lean_ctor_set(v_reuseFailAlloc_1801_, 3, v_rootDir_x3f_1782_);
lean_ctor_set(v_reuseFailAlloc_1801_, 4, v_setupFileName_x3f_1783_);
lean_ctor_set(v_reuseFailAlloc_1801_, 5, v_oleanFileName_x3f_1784_);
lean_ctor_set(v_reuseFailAlloc_1801_, 6, v_ileanFileName_x3f_1785_);
lean_ctor_set(v_reuseFailAlloc_1801_, 7, v_cFileName_x3f_1786_);
lean_ctor_set(v_reuseFailAlloc_1801_, 8, v_bcFileName_x3f_1787_);
lean_ctor_set(v_reuseFailAlloc_1801_, 9, v_errorOnKinds_1789_);
lean_ctor_set(v_reuseFailAlloc_1801_, 10, v_incrSaveFileName_x3f_1792_);
lean_ctor_set(v_reuseFailAlloc_1801_, 11, v_incrLoadFileName_x3f_1793_);
lean_ctor_set(v_reuseFailAlloc_1801_, 12, v_incrHeaderSaveFileName_x3f_1794_);
lean_ctor_set_uint8(v_reuseFailAlloc_1801_, sizeof(void*)*13 + 8, v_component_1773_);
lean_ctor_set_uint8(v_reuseFailAlloc_1801_, sizeof(void*)*13 + 9, v_printPrefix_1774_);
lean_ctor_set_uint8(v_reuseFailAlloc_1801_, sizeof(void*)*13 + 11, v_useStdin_1775_);
lean_ctor_set_uint8(v_reuseFailAlloc_1801_, sizeof(void*)*13 + 12, v_onlyDeps_1776_);
lean_ctor_set_uint8(v_reuseFailAlloc_1801_, sizeof(void*)*13 + 13, v_onlySrcDeps_1777_);
lean_ctor_set_uint8(v_reuseFailAlloc_1801_, sizeof(void*)*13 + 14, v_depsJson_1778_);
lean_ctor_set_uint32(v_reuseFailAlloc_1801_, sizeof(void*)*13, v_trustLevel_1780_);
lean_ctor_set_uint32(v_reuseFailAlloc_1801_, sizeof(void*)*13 + 4, v_numThreads_1781_);
lean_ctor_set_uint8(v_reuseFailAlloc_1801_, sizeof(void*)*13 + 15, v_jsonOutput_1788_);
lean_ctor_set_uint8(v_reuseFailAlloc_1801_, sizeof(void*)*13 + 16, v_printStats_1790_);
lean_ctor_set_uint8(v_reuseFailAlloc_1801_, sizeof(void*)*13 + 17, v_run_1791_);
v___x_1799_ = v_reuseFailAlloc_1801_;
goto v_reusejp_1798_;
}
v_reusejp_1798_:
{
lean_object* v___x_1800_; 
lean_ctor_set_uint8(v___x_1799_, sizeof(void*)*13 + 10, v___x_1218_);
v___x_1800_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1800_, 0, v___x_1799_);
return v___x_1800_;
}
}
}
}
else
{
lean_object* v_leanOpts_1803_; lean_object* v_forwardedArgs_1804_; uint8_t v_component_1805_; uint8_t v_printLibDir_1806_; uint8_t v_useStdin_1807_; uint8_t v_onlyDeps_1808_; uint8_t v_onlySrcDeps_1809_; uint8_t v_depsJson_1810_; lean_object* v_opts_1811_; uint32_t v_trustLevel_1812_; uint32_t v_numThreads_1813_; lean_object* v_rootDir_x3f_1814_; lean_object* v_setupFileName_x3f_1815_; lean_object* v_oleanFileName_x3f_1816_; lean_object* v_ileanFileName_x3f_1817_; lean_object* v_cFileName_x3f_1818_; lean_object* v_bcFileName_x3f_1819_; uint8_t v_jsonOutput_1820_; lean_object* v_errorOnKinds_1821_; uint8_t v_printStats_1822_; uint8_t v_run_1823_; lean_object* v_incrSaveFileName_x3f_1824_; lean_object* v_incrLoadFileName_x3f_1825_; lean_object* v_incrHeaderSaveFileName_x3f_1826_; lean_object* v___x_1828_; uint8_t v_isShared_1829_; uint8_t v_isSharedCheck_1834_; 
lean_dec(v_optArg_x3f_922_);
v_leanOpts_1803_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1804_ = lean_ctor_get(v_opts_920_, 1);
v_component_1805_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printLibDir_1806_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1807_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1808_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1809_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1810_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1811_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1812_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1813_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1814_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1815_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1816_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1817_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1818_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1819_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1820_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1821_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1822_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1823_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1824_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1825_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1826_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1834_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1834_ == 0)
{
v___x_1828_ = v_opts_920_;
v_isShared_1829_ = v_isSharedCheck_1834_;
goto v_resetjp_1827_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1826_);
lean_inc(v_incrLoadFileName_x3f_1825_);
lean_inc(v_incrSaveFileName_x3f_1824_);
lean_inc(v_errorOnKinds_1821_);
lean_inc(v_bcFileName_x3f_1819_);
lean_inc(v_cFileName_x3f_1818_);
lean_inc(v_ileanFileName_x3f_1817_);
lean_inc(v_oleanFileName_x3f_1816_);
lean_inc(v_setupFileName_x3f_1815_);
lean_inc(v_rootDir_x3f_1814_);
lean_inc(v_opts_1811_);
lean_inc(v_forwardedArgs_1804_);
lean_inc(v_leanOpts_1803_);
lean_dec(v_opts_920_);
v___x_1828_ = lean_box(0);
v_isShared_1829_ = v_isSharedCheck_1834_;
goto v_resetjp_1827_;
}
v_resetjp_1827_:
{
lean_object* v___x_1831_; 
if (v_isShared_1829_ == 0)
{
v___x_1831_ = v___x_1828_;
goto v_reusejp_1830_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v_leanOpts_1803_);
lean_ctor_set(v_reuseFailAlloc_1833_, 1, v_forwardedArgs_1804_);
lean_ctor_set(v_reuseFailAlloc_1833_, 2, v_opts_1811_);
lean_ctor_set(v_reuseFailAlloc_1833_, 3, v_rootDir_x3f_1814_);
lean_ctor_set(v_reuseFailAlloc_1833_, 4, v_setupFileName_x3f_1815_);
lean_ctor_set(v_reuseFailAlloc_1833_, 5, v_oleanFileName_x3f_1816_);
lean_ctor_set(v_reuseFailAlloc_1833_, 6, v_ileanFileName_x3f_1817_);
lean_ctor_set(v_reuseFailAlloc_1833_, 7, v_cFileName_x3f_1818_);
lean_ctor_set(v_reuseFailAlloc_1833_, 8, v_bcFileName_x3f_1819_);
lean_ctor_set(v_reuseFailAlloc_1833_, 9, v_errorOnKinds_1821_);
lean_ctor_set(v_reuseFailAlloc_1833_, 10, v_incrSaveFileName_x3f_1824_);
lean_ctor_set(v_reuseFailAlloc_1833_, 11, v_incrLoadFileName_x3f_1825_);
lean_ctor_set(v_reuseFailAlloc_1833_, 12, v_incrHeaderSaveFileName_x3f_1826_);
lean_ctor_set_uint8(v_reuseFailAlloc_1833_, sizeof(void*)*13 + 8, v_component_1805_);
lean_ctor_set_uint8(v_reuseFailAlloc_1833_, sizeof(void*)*13 + 10, v_printLibDir_1806_);
lean_ctor_set_uint8(v_reuseFailAlloc_1833_, sizeof(void*)*13 + 11, v_useStdin_1807_);
lean_ctor_set_uint8(v_reuseFailAlloc_1833_, sizeof(void*)*13 + 12, v_onlyDeps_1808_);
lean_ctor_set_uint8(v_reuseFailAlloc_1833_, sizeof(void*)*13 + 13, v_onlySrcDeps_1809_);
lean_ctor_set_uint8(v_reuseFailAlloc_1833_, sizeof(void*)*13 + 14, v_depsJson_1810_);
lean_ctor_set_uint32(v_reuseFailAlloc_1833_, sizeof(void*)*13, v_trustLevel_1812_);
lean_ctor_set_uint32(v_reuseFailAlloc_1833_, sizeof(void*)*13 + 4, v_numThreads_1813_);
lean_ctor_set_uint8(v_reuseFailAlloc_1833_, sizeof(void*)*13 + 15, v_jsonOutput_1820_);
lean_ctor_set_uint8(v_reuseFailAlloc_1833_, sizeof(void*)*13 + 16, v_printStats_1822_);
lean_ctor_set_uint8(v_reuseFailAlloc_1833_, sizeof(void*)*13 + 17, v_run_1823_);
v___x_1831_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1830_;
}
v_reusejp_1830_:
{
lean_object* v___x_1832_; 
lean_ctor_set_uint8(v___x_1831_, sizeof(void*)*13 + 9, v___x_1216_);
v___x_1832_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1832_, 0, v___x_1831_);
return v___x_1832_;
}
}
}
}
else
{
lean_object* v_leanOpts_1835_; lean_object* v_forwardedArgs_1836_; uint8_t v_component_1837_; uint8_t v_printPrefix_1838_; uint8_t v_printLibDir_1839_; uint8_t v_useStdin_1840_; uint8_t v_onlyDeps_1841_; uint8_t v_onlySrcDeps_1842_; uint8_t v_depsJson_1843_; lean_object* v_opts_1844_; uint32_t v_trustLevel_1845_; uint32_t v_numThreads_1846_; lean_object* v_rootDir_x3f_1847_; lean_object* v_setupFileName_x3f_1848_; lean_object* v_oleanFileName_x3f_1849_; lean_object* v_ileanFileName_x3f_1850_; lean_object* v_cFileName_x3f_1851_; lean_object* v_bcFileName_x3f_1852_; uint8_t v_jsonOutput_1853_; lean_object* v_errorOnKinds_1854_; uint8_t v_run_1855_; lean_object* v_incrSaveFileName_x3f_1856_; lean_object* v_incrLoadFileName_x3f_1857_; lean_object* v_incrHeaderSaveFileName_x3f_1858_; lean_object* v___x_1860_; uint8_t v_isShared_1861_; uint8_t v_isSharedCheck_1866_; 
lean_dec(v_optArg_x3f_922_);
v_leanOpts_1835_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1836_ = lean_ctor_get(v_opts_920_, 1);
v_component_1837_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1838_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1839_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1840_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1841_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1842_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1843_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1844_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1845_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1846_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1847_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1848_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1849_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1850_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1851_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1852_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1853_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1854_ = lean_ctor_get(v_opts_920_, 9);
v_run_1855_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1856_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1857_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1858_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1866_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1866_ == 0)
{
v___x_1860_ = v_opts_920_;
v_isShared_1861_ = v_isSharedCheck_1866_;
goto v_resetjp_1859_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1858_);
lean_inc(v_incrLoadFileName_x3f_1857_);
lean_inc(v_incrSaveFileName_x3f_1856_);
lean_inc(v_errorOnKinds_1854_);
lean_inc(v_bcFileName_x3f_1852_);
lean_inc(v_cFileName_x3f_1851_);
lean_inc(v_ileanFileName_x3f_1850_);
lean_inc(v_oleanFileName_x3f_1849_);
lean_inc(v_setupFileName_x3f_1848_);
lean_inc(v_rootDir_x3f_1847_);
lean_inc(v_opts_1844_);
lean_inc(v_forwardedArgs_1836_);
lean_inc(v_leanOpts_1835_);
lean_dec(v_opts_920_);
v___x_1860_ = lean_box(0);
v_isShared_1861_ = v_isSharedCheck_1866_;
goto v_resetjp_1859_;
}
v_resetjp_1859_:
{
lean_object* v___x_1863_; 
if (v_isShared_1861_ == 0)
{
v___x_1863_ = v___x_1860_;
goto v_reusejp_1862_;
}
else
{
lean_object* v_reuseFailAlloc_1865_; 
v_reuseFailAlloc_1865_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1865_, 0, v_leanOpts_1835_);
lean_ctor_set(v_reuseFailAlloc_1865_, 1, v_forwardedArgs_1836_);
lean_ctor_set(v_reuseFailAlloc_1865_, 2, v_opts_1844_);
lean_ctor_set(v_reuseFailAlloc_1865_, 3, v_rootDir_x3f_1847_);
lean_ctor_set(v_reuseFailAlloc_1865_, 4, v_setupFileName_x3f_1848_);
lean_ctor_set(v_reuseFailAlloc_1865_, 5, v_oleanFileName_x3f_1849_);
lean_ctor_set(v_reuseFailAlloc_1865_, 6, v_ileanFileName_x3f_1850_);
lean_ctor_set(v_reuseFailAlloc_1865_, 7, v_cFileName_x3f_1851_);
lean_ctor_set(v_reuseFailAlloc_1865_, 8, v_bcFileName_x3f_1852_);
lean_ctor_set(v_reuseFailAlloc_1865_, 9, v_errorOnKinds_1854_);
lean_ctor_set(v_reuseFailAlloc_1865_, 10, v_incrSaveFileName_x3f_1856_);
lean_ctor_set(v_reuseFailAlloc_1865_, 11, v_incrLoadFileName_x3f_1857_);
lean_ctor_set(v_reuseFailAlloc_1865_, 12, v_incrHeaderSaveFileName_x3f_1858_);
lean_ctor_set_uint8(v_reuseFailAlloc_1865_, sizeof(void*)*13 + 8, v_component_1837_);
lean_ctor_set_uint8(v_reuseFailAlloc_1865_, sizeof(void*)*13 + 9, v_printPrefix_1838_);
lean_ctor_set_uint8(v_reuseFailAlloc_1865_, sizeof(void*)*13 + 10, v_printLibDir_1839_);
lean_ctor_set_uint8(v_reuseFailAlloc_1865_, sizeof(void*)*13 + 11, v_useStdin_1840_);
lean_ctor_set_uint8(v_reuseFailAlloc_1865_, sizeof(void*)*13 + 12, v_onlyDeps_1841_);
lean_ctor_set_uint8(v_reuseFailAlloc_1865_, sizeof(void*)*13 + 13, v_onlySrcDeps_1842_);
lean_ctor_set_uint8(v_reuseFailAlloc_1865_, sizeof(void*)*13 + 14, v_depsJson_1843_);
lean_ctor_set_uint32(v_reuseFailAlloc_1865_, sizeof(void*)*13, v_trustLevel_1845_);
lean_ctor_set_uint32(v_reuseFailAlloc_1865_, sizeof(void*)*13 + 4, v_numThreads_1846_);
lean_ctor_set_uint8(v_reuseFailAlloc_1865_, sizeof(void*)*13 + 15, v_jsonOutput_1853_);
lean_ctor_set_uint8(v_reuseFailAlloc_1865_, sizeof(void*)*13 + 17, v_run_1855_);
v___x_1863_ = v_reuseFailAlloc_1865_;
goto v_reusejp_1862_;
}
v_reusejp_1862_:
{
lean_object* v___x_1864_; 
lean_ctor_set_uint8(v___x_1863_, sizeof(void*)*13 + 16, v___x_1214_);
v___x_1864_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1864_, 0, v___x_1863_);
return v___x_1864_;
}
}
}
}
else
{
lean_object* v_leanOpts_1867_; lean_object* v_forwardedArgs_1868_; uint8_t v_component_1869_; uint8_t v_printPrefix_1870_; uint8_t v_printLibDir_1871_; uint8_t v_useStdin_1872_; uint8_t v_onlyDeps_1873_; uint8_t v_onlySrcDeps_1874_; uint8_t v_depsJson_1875_; lean_object* v_opts_1876_; uint32_t v_trustLevel_1877_; uint32_t v_numThreads_1878_; lean_object* v_rootDir_x3f_1879_; lean_object* v_setupFileName_x3f_1880_; lean_object* v_oleanFileName_x3f_1881_; lean_object* v_ileanFileName_x3f_1882_; lean_object* v_cFileName_x3f_1883_; lean_object* v_bcFileName_x3f_1884_; lean_object* v_errorOnKinds_1885_; uint8_t v_printStats_1886_; uint8_t v_run_1887_; lean_object* v_incrSaveFileName_x3f_1888_; lean_object* v_incrLoadFileName_x3f_1889_; lean_object* v_incrHeaderSaveFileName_x3f_1890_; lean_object* v___x_1892_; uint8_t v_isShared_1893_; uint8_t v_isSharedCheck_1898_; 
lean_dec(v_optArg_x3f_922_);
v_leanOpts_1867_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1868_ = lean_ctor_get(v_opts_920_, 1);
v_component_1869_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1870_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1871_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1872_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1873_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_1874_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1875_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1876_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1877_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1878_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1879_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1880_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1881_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1882_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1883_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1884_ = lean_ctor_get(v_opts_920_, 8);
v_errorOnKinds_1885_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1886_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1887_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1888_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1889_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1890_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1898_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1898_ == 0)
{
v___x_1892_ = v_opts_920_;
v_isShared_1893_ = v_isSharedCheck_1898_;
goto v_resetjp_1891_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1890_);
lean_inc(v_incrLoadFileName_x3f_1889_);
lean_inc(v_incrSaveFileName_x3f_1888_);
lean_inc(v_errorOnKinds_1885_);
lean_inc(v_bcFileName_x3f_1884_);
lean_inc(v_cFileName_x3f_1883_);
lean_inc(v_ileanFileName_x3f_1882_);
lean_inc(v_oleanFileName_x3f_1881_);
lean_inc(v_setupFileName_x3f_1880_);
lean_inc(v_rootDir_x3f_1879_);
lean_inc(v_opts_1876_);
lean_inc(v_forwardedArgs_1868_);
lean_inc(v_leanOpts_1867_);
lean_dec(v_opts_920_);
v___x_1892_ = lean_box(0);
v_isShared_1893_ = v_isSharedCheck_1898_;
goto v_resetjp_1891_;
}
v_resetjp_1891_:
{
lean_object* v___x_1895_; 
if (v_isShared_1893_ == 0)
{
v___x_1895_ = v___x_1892_;
goto v_reusejp_1894_;
}
else
{
lean_object* v_reuseFailAlloc_1897_; 
v_reuseFailAlloc_1897_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1897_, 0, v_leanOpts_1867_);
lean_ctor_set(v_reuseFailAlloc_1897_, 1, v_forwardedArgs_1868_);
lean_ctor_set(v_reuseFailAlloc_1897_, 2, v_opts_1876_);
lean_ctor_set(v_reuseFailAlloc_1897_, 3, v_rootDir_x3f_1879_);
lean_ctor_set(v_reuseFailAlloc_1897_, 4, v_setupFileName_x3f_1880_);
lean_ctor_set(v_reuseFailAlloc_1897_, 5, v_oleanFileName_x3f_1881_);
lean_ctor_set(v_reuseFailAlloc_1897_, 6, v_ileanFileName_x3f_1882_);
lean_ctor_set(v_reuseFailAlloc_1897_, 7, v_cFileName_x3f_1883_);
lean_ctor_set(v_reuseFailAlloc_1897_, 8, v_bcFileName_x3f_1884_);
lean_ctor_set(v_reuseFailAlloc_1897_, 9, v_errorOnKinds_1885_);
lean_ctor_set(v_reuseFailAlloc_1897_, 10, v_incrSaveFileName_x3f_1888_);
lean_ctor_set(v_reuseFailAlloc_1897_, 11, v_incrLoadFileName_x3f_1889_);
lean_ctor_set(v_reuseFailAlloc_1897_, 12, v_incrHeaderSaveFileName_x3f_1890_);
lean_ctor_set_uint8(v_reuseFailAlloc_1897_, sizeof(void*)*13 + 8, v_component_1869_);
lean_ctor_set_uint8(v_reuseFailAlloc_1897_, sizeof(void*)*13 + 9, v_printPrefix_1870_);
lean_ctor_set_uint8(v_reuseFailAlloc_1897_, sizeof(void*)*13 + 10, v_printLibDir_1871_);
lean_ctor_set_uint8(v_reuseFailAlloc_1897_, sizeof(void*)*13 + 11, v_useStdin_1872_);
lean_ctor_set_uint8(v_reuseFailAlloc_1897_, sizeof(void*)*13 + 12, v_onlyDeps_1873_);
lean_ctor_set_uint8(v_reuseFailAlloc_1897_, sizeof(void*)*13 + 13, v_onlySrcDeps_1874_);
lean_ctor_set_uint8(v_reuseFailAlloc_1897_, sizeof(void*)*13 + 14, v_depsJson_1875_);
lean_ctor_set_uint32(v_reuseFailAlloc_1897_, sizeof(void*)*13, v_trustLevel_1877_);
lean_ctor_set_uint32(v_reuseFailAlloc_1897_, sizeof(void*)*13 + 4, v_numThreads_1878_);
lean_ctor_set_uint8(v_reuseFailAlloc_1897_, sizeof(void*)*13 + 16, v_printStats_1886_);
lean_ctor_set_uint8(v_reuseFailAlloc_1897_, sizeof(void*)*13 + 17, v_run_1887_);
v___x_1895_ = v_reuseFailAlloc_1897_;
goto v_reusejp_1894_;
}
v_reusejp_1894_:
{
lean_object* v___x_1896_; 
lean_ctor_set_uint8(v___x_1895_, sizeof(void*)*13 + 15, v___x_1212_);
v___x_1896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1896_, 0, v___x_1895_);
return v___x_1896_;
}
}
}
}
else
{
lean_object* v_leanOpts_1899_; lean_object* v_forwardedArgs_1900_; uint8_t v_component_1901_; uint8_t v_printPrefix_1902_; uint8_t v_printLibDir_1903_; uint8_t v_useStdin_1904_; uint8_t v_onlySrcDeps_1905_; lean_object* v_opts_1906_; uint32_t v_trustLevel_1907_; uint32_t v_numThreads_1908_; lean_object* v_rootDir_x3f_1909_; lean_object* v_setupFileName_x3f_1910_; lean_object* v_oleanFileName_x3f_1911_; lean_object* v_ileanFileName_x3f_1912_; lean_object* v_cFileName_x3f_1913_; lean_object* v_bcFileName_x3f_1914_; uint8_t v_jsonOutput_1915_; lean_object* v_errorOnKinds_1916_; uint8_t v_printStats_1917_; uint8_t v_run_1918_; lean_object* v_incrSaveFileName_x3f_1919_; lean_object* v_incrLoadFileName_x3f_1920_; lean_object* v_incrHeaderSaveFileName_x3f_1921_; lean_object* v___x_1923_; uint8_t v_isShared_1924_; uint8_t v_isSharedCheck_1929_; 
lean_dec(v_optArg_x3f_922_);
v_leanOpts_1899_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1900_ = lean_ctor_get(v_opts_920_, 1);
v_component_1901_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1902_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1903_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1904_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlySrcDeps_1905_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_opts_1906_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1907_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1908_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1909_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1910_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1911_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1912_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1913_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1914_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1915_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1916_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1917_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1918_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1919_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1920_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1921_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1929_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1929_ == 0)
{
v___x_1923_ = v_opts_920_;
v_isShared_1924_ = v_isSharedCheck_1929_;
goto v_resetjp_1922_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1921_);
lean_inc(v_incrLoadFileName_x3f_1920_);
lean_inc(v_incrSaveFileName_x3f_1919_);
lean_inc(v_errorOnKinds_1916_);
lean_inc(v_bcFileName_x3f_1914_);
lean_inc(v_cFileName_x3f_1913_);
lean_inc(v_ileanFileName_x3f_1912_);
lean_inc(v_oleanFileName_x3f_1911_);
lean_inc(v_setupFileName_x3f_1910_);
lean_inc(v_rootDir_x3f_1909_);
lean_inc(v_opts_1906_);
lean_inc(v_forwardedArgs_1900_);
lean_inc(v_leanOpts_1899_);
lean_dec(v_opts_920_);
v___x_1923_ = lean_box(0);
v_isShared_1924_ = v_isSharedCheck_1929_;
goto v_resetjp_1922_;
}
v_resetjp_1922_:
{
lean_object* v___x_1926_; 
if (v_isShared_1924_ == 0)
{
v___x_1926_ = v___x_1923_;
goto v_reusejp_1925_;
}
else
{
lean_object* v_reuseFailAlloc_1928_; 
v_reuseFailAlloc_1928_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1928_, 0, v_leanOpts_1899_);
lean_ctor_set(v_reuseFailAlloc_1928_, 1, v_forwardedArgs_1900_);
lean_ctor_set(v_reuseFailAlloc_1928_, 2, v_opts_1906_);
lean_ctor_set(v_reuseFailAlloc_1928_, 3, v_rootDir_x3f_1909_);
lean_ctor_set(v_reuseFailAlloc_1928_, 4, v_setupFileName_x3f_1910_);
lean_ctor_set(v_reuseFailAlloc_1928_, 5, v_oleanFileName_x3f_1911_);
lean_ctor_set(v_reuseFailAlloc_1928_, 6, v_ileanFileName_x3f_1912_);
lean_ctor_set(v_reuseFailAlloc_1928_, 7, v_cFileName_x3f_1913_);
lean_ctor_set(v_reuseFailAlloc_1928_, 8, v_bcFileName_x3f_1914_);
lean_ctor_set(v_reuseFailAlloc_1928_, 9, v_errorOnKinds_1916_);
lean_ctor_set(v_reuseFailAlloc_1928_, 10, v_incrSaveFileName_x3f_1919_);
lean_ctor_set(v_reuseFailAlloc_1928_, 11, v_incrLoadFileName_x3f_1920_);
lean_ctor_set(v_reuseFailAlloc_1928_, 12, v_incrHeaderSaveFileName_x3f_1921_);
lean_ctor_set_uint8(v_reuseFailAlloc_1928_, sizeof(void*)*13 + 8, v_component_1901_);
lean_ctor_set_uint8(v_reuseFailAlloc_1928_, sizeof(void*)*13 + 9, v_printPrefix_1902_);
lean_ctor_set_uint8(v_reuseFailAlloc_1928_, sizeof(void*)*13 + 10, v_printLibDir_1903_);
lean_ctor_set_uint8(v_reuseFailAlloc_1928_, sizeof(void*)*13 + 11, v_useStdin_1904_);
lean_ctor_set_uint8(v_reuseFailAlloc_1928_, sizeof(void*)*13 + 13, v_onlySrcDeps_1905_);
lean_ctor_set_uint32(v_reuseFailAlloc_1928_, sizeof(void*)*13, v_trustLevel_1907_);
lean_ctor_set_uint32(v_reuseFailAlloc_1928_, sizeof(void*)*13 + 4, v_numThreads_1908_);
lean_ctor_set_uint8(v_reuseFailAlloc_1928_, sizeof(void*)*13 + 15, v_jsonOutput_1915_);
lean_ctor_set_uint8(v_reuseFailAlloc_1928_, sizeof(void*)*13 + 16, v_printStats_1917_);
lean_ctor_set_uint8(v_reuseFailAlloc_1928_, sizeof(void*)*13 + 17, v_run_1918_);
v___x_1926_ = v_reuseFailAlloc_1928_;
goto v_reusejp_1925_;
}
v_reusejp_1925_:
{
lean_object* v___x_1927_; 
lean_ctor_set_uint8(v___x_1926_, sizeof(void*)*13 + 12, v___x_1210_);
lean_ctor_set_uint8(v___x_1926_, sizeof(void*)*13 + 14, v___x_1210_);
v___x_1927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1927_, 0, v___x_1926_);
return v___x_1927_;
}
}
}
}
else
{
lean_object* v_leanOpts_1930_; lean_object* v_forwardedArgs_1931_; uint8_t v_component_1932_; uint8_t v_printPrefix_1933_; uint8_t v_printLibDir_1934_; uint8_t v_useStdin_1935_; uint8_t v_onlyDeps_1936_; uint8_t v_depsJson_1937_; lean_object* v_opts_1938_; uint32_t v_trustLevel_1939_; uint32_t v_numThreads_1940_; lean_object* v_rootDir_x3f_1941_; lean_object* v_setupFileName_x3f_1942_; lean_object* v_oleanFileName_x3f_1943_; lean_object* v_ileanFileName_x3f_1944_; lean_object* v_cFileName_x3f_1945_; lean_object* v_bcFileName_x3f_1946_; uint8_t v_jsonOutput_1947_; lean_object* v_errorOnKinds_1948_; uint8_t v_printStats_1949_; uint8_t v_run_1950_; lean_object* v_incrSaveFileName_x3f_1951_; lean_object* v_incrLoadFileName_x3f_1952_; lean_object* v_incrHeaderSaveFileName_x3f_1953_; lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1961_; 
lean_dec(v_optArg_x3f_922_);
v_leanOpts_1930_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1931_ = lean_ctor_get(v_opts_920_, 1);
v_component_1932_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1933_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1934_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1935_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_1936_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_depsJson_1937_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1938_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1939_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1940_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1941_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1942_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1943_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1944_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1945_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1946_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1947_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1948_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1949_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1950_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1951_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1952_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1953_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1961_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1961_ == 0)
{
v___x_1955_ = v_opts_920_;
v_isShared_1956_ = v_isSharedCheck_1961_;
goto v_resetjp_1954_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1953_);
lean_inc(v_incrLoadFileName_x3f_1952_);
lean_inc(v_incrSaveFileName_x3f_1951_);
lean_inc(v_errorOnKinds_1948_);
lean_inc(v_bcFileName_x3f_1946_);
lean_inc(v_cFileName_x3f_1945_);
lean_inc(v_ileanFileName_x3f_1944_);
lean_inc(v_oleanFileName_x3f_1943_);
lean_inc(v_setupFileName_x3f_1942_);
lean_inc(v_rootDir_x3f_1941_);
lean_inc(v_opts_1938_);
lean_inc(v_forwardedArgs_1931_);
lean_inc(v_leanOpts_1930_);
lean_dec(v_opts_920_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1961_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
lean_object* v___x_1958_; 
if (v_isShared_1956_ == 0)
{
v___x_1958_ = v___x_1955_;
goto v_reusejp_1957_;
}
else
{
lean_object* v_reuseFailAlloc_1960_; 
v_reuseFailAlloc_1960_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1960_, 0, v_leanOpts_1930_);
lean_ctor_set(v_reuseFailAlloc_1960_, 1, v_forwardedArgs_1931_);
lean_ctor_set(v_reuseFailAlloc_1960_, 2, v_opts_1938_);
lean_ctor_set(v_reuseFailAlloc_1960_, 3, v_rootDir_x3f_1941_);
lean_ctor_set(v_reuseFailAlloc_1960_, 4, v_setupFileName_x3f_1942_);
lean_ctor_set(v_reuseFailAlloc_1960_, 5, v_oleanFileName_x3f_1943_);
lean_ctor_set(v_reuseFailAlloc_1960_, 6, v_ileanFileName_x3f_1944_);
lean_ctor_set(v_reuseFailAlloc_1960_, 7, v_cFileName_x3f_1945_);
lean_ctor_set(v_reuseFailAlloc_1960_, 8, v_bcFileName_x3f_1946_);
lean_ctor_set(v_reuseFailAlloc_1960_, 9, v_errorOnKinds_1948_);
lean_ctor_set(v_reuseFailAlloc_1960_, 10, v_incrSaveFileName_x3f_1951_);
lean_ctor_set(v_reuseFailAlloc_1960_, 11, v_incrLoadFileName_x3f_1952_);
lean_ctor_set(v_reuseFailAlloc_1960_, 12, v_incrHeaderSaveFileName_x3f_1953_);
lean_ctor_set_uint8(v_reuseFailAlloc_1960_, sizeof(void*)*13 + 8, v_component_1932_);
lean_ctor_set_uint8(v_reuseFailAlloc_1960_, sizeof(void*)*13 + 9, v_printPrefix_1933_);
lean_ctor_set_uint8(v_reuseFailAlloc_1960_, sizeof(void*)*13 + 10, v_printLibDir_1934_);
lean_ctor_set_uint8(v_reuseFailAlloc_1960_, sizeof(void*)*13 + 11, v_useStdin_1935_);
lean_ctor_set_uint8(v_reuseFailAlloc_1960_, sizeof(void*)*13 + 12, v_onlyDeps_1936_);
lean_ctor_set_uint8(v_reuseFailAlloc_1960_, sizeof(void*)*13 + 14, v_depsJson_1937_);
lean_ctor_set_uint32(v_reuseFailAlloc_1960_, sizeof(void*)*13, v_trustLevel_1939_);
lean_ctor_set_uint32(v_reuseFailAlloc_1960_, sizeof(void*)*13 + 4, v_numThreads_1940_);
lean_ctor_set_uint8(v_reuseFailAlloc_1960_, sizeof(void*)*13 + 15, v_jsonOutput_1947_);
lean_ctor_set_uint8(v_reuseFailAlloc_1960_, sizeof(void*)*13 + 16, v_printStats_1949_);
lean_ctor_set_uint8(v_reuseFailAlloc_1960_, sizeof(void*)*13 + 17, v_run_1950_);
v___x_1958_ = v_reuseFailAlloc_1960_;
goto v_reusejp_1957_;
}
v_reusejp_1957_:
{
lean_object* v___x_1959_; 
lean_ctor_set_uint8(v___x_1958_, sizeof(void*)*13 + 13, v___x_1208_);
v___x_1959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1959_, 0, v___x_1958_);
return v___x_1959_;
}
}
}
}
else
{
lean_object* v_leanOpts_1962_; lean_object* v_forwardedArgs_1963_; uint8_t v_component_1964_; uint8_t v_printPrefix_1965_; uint8_t v_printLibDir_1966_; uint8_t v_useStdin_1967_; uint8_t v_onlySrcDeps_1968_; uint8_t v_depsJson_1969_; lean_object* v_opts_1970_; uint32_t v_trustLevel_1971_; uint32_t v_numThreads_1972_; lean_object* v_rootDir_x3f_1973_; lean_object* v_setupFileName_x3f_1974_; lean_object* v_oleanFileName_x3f_1975_; lean_object* v_ileanFileName_x3f_1976_; lean_object* v_cFileName_x3f_1977_; lean_object* v_bcFileName_x3f_1978_; uint8_t v_jsonOutput_1979_; lean_object* v_errorOnKinds_1980_; uint8_t v_printStats_1981_; uint8_t v_run_1982_; lean_object* v_incrSaveFileName_x3f_1983_; lean_object* v_incrLoadFileName_x3f_1984_; lean_object* v_incrHeaderSaveFileName_x3f_1985_; lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_1993_; 
lean_dec(v_optArg_x3f_922_);
v_leanOpts_1962_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1963_ = lean_ctor_get(v_opts_920_, 1);
v_component_1964_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1965_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1966_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1967_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlySrcDeps_1968_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_1969_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_1970_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_1971_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_1972_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_1973_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_1974_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_1975_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_1976_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_1977_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_1978_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_1979_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_1980_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_1981_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_1982_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_1983_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_1984_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_1985_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_1993_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_1993_ == 0)
{
v___x_1987_ = v_opts_920_;
v_isShared_1988_ = v_isSharedCheck_1993_;
goto v_resetjp_1986_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_1985_);
lean_inc(v_incrLoadFileName_x3f_1984_);
lean_inc(v_incrSaveFileName_x3f_1983_);
lean_inc(v_errorOnKinds_1980_);
lean_inc(v_bcFileName_x3f_1978_);
lean_inc(v_cFileName_x3f_1977_);
lean_inc(v_ileanFileName_x3f_1976_);
lean_inc(v_oleanFileName_x3f_1975_);
lean_inc(v_setupFileName_x3f_1974_);
lean_inc(v_rootDir_x3f_1973_);
lean_inc(v_opts_1970_);
lean_inc(v_forwardedArgs_1963_);
lean_inc(v_leanOpts_1962_);
lean_dec(v_opts_920_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_1993_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
lean_object* v___x_1990_; 
if (v_isShared_1988_ == 0)
{
v___x_1990_ = v___x_1987_;
goto v_reusejp_1989_;
}
else
{
lean_object* v_reuseFailAlloc_1992_; 
v_reuseFailAlloc_1992_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_1992_, 0, v_leanOpts_1962_);
lean_ctor_set(v_reuseFailAlloc_1992_, 1, v_forwardedArgs_1963_);
lean_ctor_set(v_reuseFailAlloc_1992_, 2, v_opts_1970_);
lean_ctor_set(v_reuseFailAlloc_1992_, 3, v_rootDir_x3f_1973_);
lean_ctor_set(v_reuseFailAlloc_1992_, 4, v_setupFileName_x3f_1974_);
lean_ctor_set(v_reuseFailAlloc_1992_, 5, v_oleanFileName_x3f_1975_);
lean_ctor_set(v_reuseFailAlloc_1992_, 6, v_ileanFileName_x3f_1976_);
lean_ctor_set(v_reuseFailAlloc_1992_, 7, v_cFileName_x3f_1977_);
lean_ctor_set(v_reuseFailAlloc_1992_, 8, v_bcFileName_x3f_1978_);
lean_ctor_set(v_reuseFailAlloc_1992_, 9, v_errorOnKinds_1980_);
lean_ctor_set(v_reuseFailAlloc_1992_, 10, v_incrSaveFileName_x3f_1983_);
lean_ctor_set(v_reuseFailAlloc_1992_, 11, v_incrLoadFileName_x3f_1984_);
lean_ctor_set(v_reuseFailAlloc_1992_, 12, v_incrHeaderSaveFileName_x3f_1985_);
lean_ctor_set_uint8(v_reuseFailAlloc_1992_, sizeof(void*)*13 + 8, v_component_1964_);
lean_ctor_set_uint8(v_reuseFailAlloc_1992_, sizeof(void*)*13 + 9, v_printPrefix_1965_);
lean_ctor_set_uint8(v_reuseFailAlloc_1992_, sizeof(void*)*13 + 10, v_printLibDir_1966_);
lean_ctor_set_uint8(v_reuseFailAlloc_1992_, sizeof(void*)*13 + 11, v_useStdin_1967_);
lean_ctor_set_uint8(v_reuseFailAlloc_1992_, sizeof(void*)*13 + 13, v_onlySrcDeps_1968_);
lean_ctor_set_uint8(v_reuseFailAlloc_1992_, sizeof(void*)*13 + 14, v_depsJson_1969_);
lean_ctor_set_uint32(v_reuseFailAlloc_1992_, sizeof(void*)*13, v_trustLevel_1971_);
lean_ctor_set_uint32(v_reuseFailAlloc_1992_, sizeof(void*)*13 + 4, v_numThreads_1972_);
lean_ctor_set_uint8(v_reuseFailAlloc_1992_, sizeof(void*)*13 + 15, v_jsonOutput_1979_);
lean_ctor_set_uint8(v_reuseFailAlloc_1992_, sizeof(void*)*13 + 16, v_printStats_1981_);
lean_ctor_set_uint8(v_reuseFailAlloc_1992_, sizeof(void*)*13 + 17, v_run_1982_);
v___x_1990_ = v_reuseFailAlloc_1992_;
goto v_reusejp_1989_;
}
v_reusejp_1989_:
{
lean_object* v___x_1991_; 
lean_ctor_set_uint8(v___x_1990_, sizeof(void*)*13 + 12, v___x_1206_);
v___x_1991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1990_);
return v___x_1991_;
}
}
}
}
else
{
lean_object* v_leanOpts_1994_; lean_object* v_forwardedArgs_1995_; uint8_t v_component_1996_; uint8_t v_printPrefix_1997_; uint8_t v_printLibDir_1998_; uint8_t v_useStdin_1999_; uint8_t v_onlyDeps_2000_; uint8_t v_onlySrcDeps_2001_; uint8_t v_depsJson_2002_; lean_object* v_opts_2003_; uint32_t v_trustLevel_2004_; uint32_t v_numThreads_2005_; lean_object* v_rootDir_x3f_2006_; lean_object* v_setupFileName_x3f_2007_; lean_object* v_oleanFileName_x3f_2008_; lean_object* v_ileanFileName_x3f_2009_; lean_object* v_cFileName_x3f_2010_; lean_object* v_bcFileName_x3f_2011_; uint8_t v_jsonOutput_2012_; lean_object* v_errorOnKinds_2013_; uint8_t v_printStats_2014_; uint8_t v_run_2015_; lean_object* v_incrSaveFileName_x3f_2016_; lean_object* v_incrLoadFileName_x3f_2017_; lean_object* v_incrHeaderSaveFileName_x3f_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2028_; 
lean_dec(v_optArg_x3f_922_);
v_leanOpts_1994_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_1995_ = lean_ctor_get(v_opts_920_, 1);
v_component_1996_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_1997_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_1998_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_1999_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_2000_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_2001_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_2002_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_2003_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_2004_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_2005_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_2006_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_2007_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_2008_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_2009_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_2010_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_2011_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_2012_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_2013_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_2014_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_2015_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_2016_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_2017_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_2018_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_2028_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_2028_ == 0)
{
v___x_2020_ = v_opts_920_;
v_isShared_2021_ = v_isSharedCheck_2028_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_2018_);
lean_inc(v_incrLoadFileName_x3f_2017_);
lean_inc(v_incrSaveFileName_x3f_2016_);
lean_inc(v_errorOnKinds_2013_);
lean_inc(v_bcFileName_x3f_2011_);
lean_inc(v_cFileName_x3f_2010_);
lean_inc(v_ileanFileName_x3f_2009_);
lean_inc(v_oleanFileName_x3f_2008_);
lean_inc(v_setupFileName_x3f_2007_);
lean_inc(v_rootDir_x3f_2006_);
lean_inc(v_opts_2003_);
lean_inc(v_forwardedArgs_1995_);
lean_inc(v_leanOpts_1994_);
lean_dec(v_opts_920_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2028_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2025_; 
v___x_2022_ = l___private_Lean_Shell_0__Lean_verbose;
v___x_2023_ = l_Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__1(v_leanOpts_1994_, v___x_2022_, v___x_1202_);
if (v_isShared_2021_ == 0)
{
lean_ctor_set(v___x_2020_, 0, v___x_2023_);
v___x_2025_ = v___x_2020_;
goto v_reusejp_2024_;
}
else
{
lean_object* v_reuseFailAlloc_2027_; 
v_reuseFailAlloc_2027_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_2027_, 0, v___x_2023_);
lean_ctor_set(v_reuseFailAlloc_2027_, 1, v_forwardedArgs_1995_);
lean_ctor_set(v_reuseFailAlloc_2027_, 2, v_opts_2003_);
lean_ctor_set(v_reuseFailAlloc_2027_, 3, v_rootDir_x3f_2006_);
lean_ctor_set(v_reuseFailAlloc_2027_, 4, v_setupFileName_x3f_2007_);
lean_ctor_set(v_reuseFailAlloc_2027_, 5, v_oleanFileName_x3f_2008_);
lean_ctor_set(v_reuseFailAlloc_2027_, 6, v_ileanFileName_x3f_2009_);
lean_ctor_set(v_reuseFailAlloc_2027_, 7, v_cFileName_x3f_2010_);
lean_ctor_set(v_reuseFailAlloc_2027_, 8, v_bcFileName_x3f_2011_);
lean_ctor_set(v_reuseFailAlloc_2027_, 9, v_errorOnKinds_2013_);
lean_ctor_set(v_reuseFailAlloc_2027_, 10, v_incrSaveFileName_x3f_2016_);
lean_ctor_set(v_reuseFailAlloc_2027_, 11, v_incrLoadFileName_x3f_2017_);
lean_ctor_set(v_reuseFailAlloc_2027_, 12, v_incrHeaderSaveFileName_x3f_2018_);
lean_ctor_set_uint8(v_reuseFailAlloc_2027_, sizeof(void*)*13 + 8, v_component_1996_);
lean_ctor_set_uint8(v_reuseFailAlloc_2027_, sizeof(void*)*13 + 9, v_printPrefix_1997_);
lean_ctor_set_uint8(v_reuseFailAlloc_2027_, sizeof(void*)*13 + 10, v_printLibDir_1998_);
lean_ctor_set_uint8(v_reuseFailAlloc_2027_, sizeof(void*)*13 + 11, v_useStdin_1999_);
lean_ctor_set_uint8(v_reuseFailAlloc_2027_, sizeof(void*)*13 + 12, v_onlyDeps_2000_);
lean_ctor_set_uint8(v_reuseFailAlloc_2027_, sizeof(void*)*13 + 13, v_onlySrcDeps_2001_);
lean_ctor_set_uint8(v_reuseFailAlloc_2027_, sizeof(void*)*13 + 14, v_depsJson_2002_);
lean_ctor_set_uint32(v_reuseFailAlloc_2027_, sizeof(void*)*13, v_trustLevel_2004_);
lean_ctor_set_uint32(v_reuseFailAlloc_2027_, sizeof(void*)*13 + 4, v_numThreads_2005_);
lean_ctor_set_uint8(v_reuseFailAlloc_2027_, sizeof(void*)*13 + 15, v_jsonOutput_2012_);
lean_ctor_set_uint8(v_reuseFailAlloc_2027_, sizeof(void*)*13 + 16, v_printStats_2014_);
lean_ctor_set_uint8(v_reuseFailAlloc_2027_, sizeof(void*)*13 + 17, v_run_2015_);
v___x_2025_ = v_reuseFailAlloc_2027_;
goto v_reusejp_2024_;
}
v_reusejp_2024_:
{
lean_object* v___x_2026_; 
v___x_2026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2026_, 0, v___x_2025_);
return v___x_2026_;
}
}
}
}
else
{
lean_object* v___x_2029_; lean_object* v___y_2030_; uint8_t v___y_2031_; 
v___x_2029_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__13));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_2029_, v_optArg_x3f_922_);
v___y_2030_ = _res.v0;
v___y_2031_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_2031_ == 0)
{
lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; 
v___x_2032_ = lean_unsigned_to_nat(0u);
v___x_2033_ = lean_string_utf8_byte_size(v___y_2030_);
lean_inc(v___y_2030_);
v___x_2034_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2034_, 0, v___y_2030_);
lean_ctor_set(v___x_2034_, 1, v___x_2032_);
lean_ctor_set(v___x_2034_, 2, v___x_2033_);
v___x_2035_ = lean_string_slice_to_nat(v___x_2034_);
if (lean_obj_tag(v___x_2035_) == 1)
{
lean_object* v_val_2036_; lean_object* v___x_2038_; uint8_t v_isShared_2039_; uint8_t v_isSharedCheck_2083_; 
v_val_2036_ = lean_ctor_get(v___x_2035_, 0);
v_isSharedCheck_2083_ = !lean_is_exclusive(v___x_2035_);
if (v_isSharedCheck_2083_ == 0)
{
v___x_2038_ = v___x_2035_;
v_isShared_2039_ = v_isSharedCheck_2083_;
goto v_resetjp_2037_;
}
else
{
lean_inc(v_val_2036_);
lean_dec(v___x_2035_);
v___x_2038_ = lean_box(0);
v_isShared_2039_ = v_isSharedCheck_2083_;
goto v_resetjp_2037_;
}
v_resetjp_2037_:
{
lean_object* v___x_2040_; uint8_t v___x_2041_; 
v___x_2040_ = lean_uint64_to_nat(4294967296ULL);
v___x_2041_ = lean_nat_dec_lt(v_val_2036_, v___x_2040_);
lean_dec(v___x_2040_);
if (v___x_2041_ == 0)
{
lean_object* v___x_2042_; lean_object* v___y_2043_; uint8_t v___y_2044_; 
lean_del_object(v___x_2038_);
lean_dec(v_val_2036_);
lean_dec(v___y_2030_);
lean_dec_ref(v_opts_920_);
v___x_2042_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__14));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2042_);
v___y_2043_ = _res.v0;
v___y_2044_ = _res.v1;
}
lean_dec(v___y_2043_);
goto v___jp_991_;
}
else
{
lean_object* v_leanOpts_2045_; lean_object* v_forwardedArgs_2046_; uint8_t v_component_2047_; uint8_t v_printPrefix_2048_; uint8_t v_printLibDir_2049_; uint8_t v_useStdin_2050_; uint8_t v_onlyDeps_2051_; uint8_t v_onlySrcDeps_2052_; uint8_t v_depsJson_2053_; lean_object* v_opts_2054_; uint32_t v_numThreads_2055_; lean_object* v_rootDir_x3f_2056_; lean_object* v_setupFileName_x3f_2057_; lean_object* v_oleanFileName_x3f_2058_; lean_object* v_ileanFileName_x3f_2059_; lean_object* v_cFileName_x3f_2060_; lean_object* v_bcFileName_x3f_2061_; uint8_t v_jsonOutput_2062_; lean_object* v_errorOnKinds_2063_; uint8_t v_printStats_2064_; uint8_t v_run_2065_; lean_object* v_incrSaveFileName_x3f_2066_; lean_object* v_incrLoadFileName_x3f_2067_; lean_object* v_incrHeaderSaveFileName_x3f_2068_; lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2082_; 
v_leanOpts_2045_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_2046_ = lean_ctor_get(v_opts_920_, 1);
v_component_2047_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_2048_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_2049_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_2050_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_2051_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_2052_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_2053_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_2054_ = lean_ctor_get(v_opts_920_, 2);
v_numThreads_2055_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_2056_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_2057_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_2058_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_2059_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_2060_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_2061_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_2062_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_2063_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_2064_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_2065_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_2066_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_2067_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_2068_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_2082_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_2082_ == 0)
{
v___x_2070_ = v_opts_920_;
v_isShared_2071_ = v_isSharedCheck_2082_;
goto v_resetjp_2069_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_2068_);
lean_inc(v_incrLoadFileName_x3f_2067_);
lean_inc(v_incrSaveFileName_x3f_2066_);
lean_inc(v_errorOnKinds_2063_);
lean_inc(v_bcFileName_x3f_2061_);
lean_inc(v_cFileName_x3f_2060_);
lean_inc(v_ileanFileName_x3f_2059_);
lean_inc(v_oleanFileName_x3f_2058_);
lean_inc(v_setupFileName_x3f_2057_);
lean_inc(v_rootDir_x3f_2056_);
lean_inc(v_opts_2054_);
lean_inc(v_forwardedArgs_2046_);
lean_inc(v_leanOpts_2045_);
lean_dec(v_opts_920_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2082_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
uint32_t v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2077_; 
v___x_2072_ = lean_uint32_of_nat(v_val_2036_);
lean_dec(v_val_2036_);
v___x_2073_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__15));
v___x_2074_ = lean_string_append(v___x_2073_, v___y_2030_);
lean_dec(v___y_2030_);
v___x_2075_ = lean_array_push(v_forwardedArgs_2046_, v___x_2074_);
if (v_isShared_2071_ == 0)
{
lean_ctor_set(v___x_2070_, 1, v___x_2075_);
v___x_2077_ = v___x_2070_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2081_; 
v_reuseFailAlloc_2081_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_2081_, 0, v_leanOpts_2045_);
lean_ctor_set(v_reuseFailAlloc_2081_, 1, v___x_2075_);
lean_ctor_set(v_reuseFailAlloc_2081_, 2, v_opts_2054_);
lean_ctor_set(v_reuseFailAlloc_2081_, 3, v_rootDir_x3f_2056_);
lean_ctor_set(v_reuseFailAlloc_2081_, 4, v_setupFileName_x3f_2057_);
lean_ctor_set(v_reuseFailAlloc_2081_, 5, v_oleanFileName_x3f_2058_);
lean_ctor_set(v_reuseFailAlloc_2081_, 6, v_ileanFileName_x3f_2059_);
lean_ctor_set(v_reuseFailAlloc_2081_, 7, v_cFileName_x3f_2060_);
lean_ctor_set(v_reuseFailAlloc_2081_, 8, v_bcFileName_x3f_2061_);
lean_ctor_set(v_reuseFailAlloc_2081_, 9, v_errorOnKinds_2063_);
lean_ctor_set(v_reuseFailAlloc_2081_, 10, v_incrSaveFileName_x3f_2066_);
lean_ctor_set(v_reuseFailAlloc_2081_, 11, v_incrLoadFileName_x3f_2067_);
lean_ctor_set(v_reuseFailAlloc_2081_, 12, v_incrHeaderSaveFileName_x3f_2068_);
lean_ctor_set_uint8(v_reuseFailAlloc_2081_, sizeof(void*)*13 + 8, v_component_2047_);
lean_ctor_set_uint8(v_reuseFailAlloc_2081_, sizeof(void*)*13 + 9, v_printPrefix_2048_);
lean_ctor_set_uint8(v_reuseFailAlloc_2081_, sizeof(void*)*13 + 10, v_printLibDir_2049_);
lean_ctor_set_uint8(v_reuseFailAlloc_2081_, sizeof(void*)*13 + 11, v_useStdin_2050_);
lean_ctor_set_uint8(v_reuseFailAlloc_2081_, sizeof(void*)*13 + 12, v_onlyDeps_2051_);
lean_ctor_set_uint8(v_reuseFailAlloc_2081_, sizeof(void*)*13 + 13, v_onlySrcDeps_2052_);
lean_ctor_set_uint8(v_reuseFailAlloc_2081_, sizeof(void*)*13 + 14, v_depsJson_2053_);
lean_ctor_set_uint32(v_reuseFailAlloc_2081_, sizeof(void*)*13 + 4, v_numThreads_2055_);
lean_ctor_set_uint8(v_reuseFailAlloc_2081_, sizeof(void*)*13 + 15, v_jsonOutput_2062_);
lean_ctor_set_uint8(v_reuseFailAlloc_2081_, sizeof(void*)*13 + 16, v_printStats_2064_);
lean_ctor_set_uint8(v_reuseFailAlloc_2081_, sizeof(void*)*13 + 17, v_run_2065_);
v___x_2077_ = v_reuseFailAlloc_2081_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
lean_object* v___x_2079_; 
lean_ctor_set_uint32(v___x_2077_, sizeof(void*)*13, v___x_2072_);
if (v_isShared_2039_ == 0)
{
lean_ctor_set_tag(v___x_2038_, 0);
lean_ctor_set(v___x_2038_, 0, v___x_2077_);
v___x_2079_ = v___x_2038_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v___x_2077_);
v___x_2079_ = v_reuseFailAlloc_2080_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
return v___x_2079_;
}
}
}
}
}
}
else
{
lean_object* v___x_2084_; lean_object* v___y_2085_; uint8_t v___y_2086_; 
lean_dec(v___x_2035_);
lean_dec(v___y_2030_);
lean_dec_ref(v_opts_920_);
v___x_2084_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__16));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2084_);
v___y_2085_ = _res.v0;
v___y_2086_ = _res.v1;
}
lean_dec(v___y_2085_);
goto v___jp_988_;
}
}
else
{
lean_object* v___x_2091_; lean_object* v___y_2092_; uint8_t v___y_2093_; 
lean_dec_ref(v_opts_920_);
v___x_2091_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2091_);
v___y_2092_ = _res.v0;
v___y_2093_ = _res.v1;
}
lean_dec(v___y_2092_);
goto v___jp_2087_;
v___jp_2087_:
{
lean_object* v___x_2088_; lean_object* v___y_2089_; uint8_t v___y_2090_; 
v___x_2088_ = lean_io_error_to_string(v___y_2030_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2088_);
v___y_2089_ = _res.v0;
v___y_2090_ = _res.v1;
}
lean_dec(v___y_2089_);
goto v___jp_997_;
}
}
}
}
else
{
lean_object* v___x_2094_; lean_object* v___y_2095_; uint8_t v___y_2096_; 
v___x_2094_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__17));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_2094_, v_optArg_x3f_922_);
v___y_2095_ = _res.v0;
v___y_2096_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_2096_ == 0)
{
lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; 
v___x_2097_ = lean_unsigned_to_nat(0u);
v___x_2098_ = lean_string_utf8_byte_size(v___y_2095_);
lean_inc(v___y_2095_);
v___x_2099_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2099_, 0, v___y_2095_);
lean_ctor_set(v___x_2099_, 1, v___x_2097_);
lean_ctor_set(v___x_2099_, 2, v___x_2098_);
v___x_2100_ = lean_string_slice_to_nat(v___x_2099_);
if (lean_obj_tag(v___x_2100_) == 1)
{
lean_object* v_val_2101_; lean_object* v___x_2103_; uint8_t v_isShared_2104_; uint8_t v_isSharedCheck_2145_; 
v_val_2101_ = lean_ctor_get(v___x_2100_, 0);
v_isSharedCheck_2145_ = !lean_is_exclusive(v___x_2100_);
if (v_isSharedCheck_2145_ == 0)
{
v___x_2103_ = v___x_2100_;
v_isShared_2104_ = v_isSharedCheck_2145_;
goto v_resetjp_2102_;
}
else
{
lean_inc(v_val_2101_);
lean_dec(v___x_2100_);
v___x_2103_ = lean_box(0);
v_isShared_2104_ = v_isSharedCheck_2145_;
goto v_resetjp_2102_;
}
v_resetjp_2102_:
{
lean_object* v_leanOpts_2105_; lean_object* v_forwardedArgs_2106_; uint8_t v_component_2107_; uint8_t v_printPrefix_2108_; uint8_t v_printLibDir_2109_; uint8_t v_useStdin_2110_; uint8_t v_onlyDeps_2111_; uint8_t v_onlySrcDeps_2112_; uint8_t v_depsJson_2113_; lean_object* v_opts_2114_; uint32_t v_trustLevel_2115_; uint32_t v_numThreads_2116_; lean_object* v_rootDir_x3f_2117_; lean_object* v_setupFileName_x3f_2118_; lean_object* v_oleanFileName_x3f_2119_; lean_object* v_ileanFileName_x3f_2120_; lean_object* v_cFileName_x3f_2121_; lean_object* v_bcFileName_x3f_2122_; uint8_t v_jsonOutput_2123_; lean_object* v_errorOnKinds_2124_; uint8_t v_printStats_2125_; uint8_t v_run_2126_; lean_object* v_incrSaveFileName_x3f_2127_; lean_object* v_incrLoadFileName_x3f_2128_; lean_object* v_incrHeaderSaveFileName_x3f_2129_; lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2144_; 
v_leanOpts_2105_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_2106_ = lean_ctor_get(v_opts_920_, 1);
v_component_2107_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_2108_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_2109_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_2110_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_2111_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_2112_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_2113_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_2114_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_2115_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_2116_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_2117_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_2118_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_2119_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_2120_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_2121_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_2122_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_2123_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_2124_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_2125_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_2126_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_2127_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_2128_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_2129_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_2144_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_2144_ == 0)
{
v___x_2131_ = v_opts_920_;
v_isShared_2132_ = v_isSharedCheck_2144_;
goto v_resetjp_2130_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_2129_);
lean_inc(v_incrLoadFileName_x3f_2128_);
lean_inc(v_incrSaveFileName_x3f_2127_);
lean_inc(v_errorOnKinds_2124_);
lean_inc(v_bcFileName_x3f_2122_);
lean_inc(v_cFileName_x3f_2121_);
lean_inc(v_ileanFileName_x3f_2120_);
lean_inc(v_oleanFileName_x3f_2119_);
lean_inc(v_setupFileName_x3f_2118_);
lean_inc(v_rootDir_x3f_2117_);
lean_inc(v_opts_2114_);
lean_inc(v_forwardedArgs_2106_);
lean_inc(v_leanOpts_2105_);
lean_dec(v_opts_920_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2144_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2139_; 
v___x_2133_ = l___private_Lean_Shell_0__Lean_timeout;
v___x_2134_ = l_Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__2(v_leanOpts_2105_, v___x_2133_, v_val_2101_);
v___x_2135_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__18));
v___x_2136_ = lean_string_append(v___x_2135_, v___y_2095_);
lean_dec(v___y_2095_);
v___x_2137_ = lean_array_push(v_forwardedArgs_2106_, v___x_2136_);
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 1, v___x_2137_);
lean_ctor_set(v___x_2131_, 0, v___x_2134_);
v___x_2139_ = v___x_2131_;
goto v_reusejp_2138_;
}
else
{
lean_object* v_reuseFailAlloc_2143_; 
v_reuseFailAlloc_2143_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_2143_, 0, v___x_2134_);
lean_ctor_set(v_reuseFailAlloc_2143_, 1, v___x_2137_);
lean_ctor_set(v_reuseFailAlloc_2143_, 2, v_opts_2114_);
lean_ctor_set(v_reuseFailAlloc_2143_, 3, v_rootDir_x3f_2117_);
lean_ctor_set(v_reuseFailAlloc_2143_, 4, v_setupFileName_x3f_2118_);
lean_ctor_set(v_reuseFailAlloc_2143_, 5, v_oleanFileName_x3f_2119_);
lean_ctor_set(v_reuseFailAlloc_2143_, 6, v_ileanFileName_x3f_2120_);
lean_ctor_set(v_reuseFailAlloc_2143_, 7, v_cFileName_x3f_2121_);
lean_ctor_set(v_reuseFailAlloc_2143_, 8, v_bcFileName_x3f_2122_);
lean_ctor_set(v_reuseFailAlloc_2143_, 9, v_errorOnKinds_2124_);
lean_ctor_set(v_reuseFailAlloc_2143_, 10, v_incrSaveFileName_x3f_2127_);
lean_ctor_set(v_reuseFailAlloc_2143_, 11, v_incrLoadFileName_x3f_2128_);
lean_ctor_set(v_reuseFailAlloc_2143_, 12, v_incrHeaderSaveFileName_x3f_2129_);
lean_ctor_set_uint8(v_reuseFailAlloc_2143_, sizeof(void*)*13 + 8, v_component_2107_);
lean_ctor_set_uint8(v_reuseFailAlloc_2143_, sizeof(void*)*13 + 9, v_printPrefix_2108_);
lean_ctor_set_uint8(v_reuseFailAlloc_2143_, sizeof(void*)*13 + 10, v_printLibDir_2109_);
lean_ctor_set_uint8(v_reuseFailAlloc_2143_, sizeof(void*)*13 + 11, v_useStdin_2110_);
lean_ctor_set_uint8(v_reuseFailAlloc_2143_, sizeof(void*)*13 + 12, v_onlyDeps_2111_);
lean_ctor_set_uint8(v_reuseFailAlloc_2143_, sizeof(void*)*13 + 13, v_onlySrcDeps_2112_);
lean_ctor_set_uint8(v_reuseFailAlloc_2143_, sizeof(void*)*13 + 14, v_depsJson_2113_);
lean_ctor_set_uint32(v_reuseFailAlloc_2143_, sizeof(void*)*13, v_trustLevel_2115_);
lean_ctor_set_uint32(v_reuseFailAlloc_2143_, sizeof(void*)*13 + 4, v_numThreads_2116_);
lean_ctor_set_uint8(v_reuseFailAlloc_2143_, sizeof(void*)*13 + 15, v_jsonOutput_2123_);
lean_ctor_set_uint8(v_reuseFailAlloc_2143_, sizeof(void*)*13 + 16, v_printStats_2125_);
lean_ctor_set_uint8(v_reuseFailAlloc_2143_, sizeof(void*)*13 + 17, v_run_2126_);
v___x_2139_ = v_reuseFailAlloc_2143_;
goto v_reusejp_2138_;
}
v_reusejp_2138_:
{
lean_object* v___x_2141_; 
if (v_isShared_2104_ == 0)
{
lean_ctor_set_tag(v___x_2103_, 0);
lean_ctor_set(v___x_2103_, 0, v___x_2139_);
v___x_2141_ = v___x_2103_;
goto v_reusejp_2140_;
}
else
{
lean_object* v_reuseFailAlloc_2142_; 
v_reuseFailAlloc_2142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2142_, 0, v___x_2139_);
v___x_2141_ = v_reuseFailAlloc_2142_;
goto v_reusejp_2140_;
}
v_reusejp_2140_:
{
return v___x_2141_;
}
}
}
}
}
else
{
lean_object* v___x_2146_; lean_object* v___y_2147_; uint8_t v___y_2148_; 
lean_dec(v___x_2100_);
lean_dec(v___y_2095_);
lean_dec_ref(v_opts_920_);
v___x_2146_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__19));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2146_);
v___y_2147_ = _res.v0;
v___y_2148_ = _res.v1;
}
lean_dec(v___y_2147_);
goto v___jp_1115_;
}
}
else
{
lean_object* v___x_2153_; lean_object* v___y_2154_; uint8_t v___y_2155_; 
lean_dec_ref(v_opts_920_);
v___x_2153_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2153_);
v___y_2154_ = _res.v0;
v___y_2155_ = _res.v1;
}
lean_dec(v___y_2154_);
goto v___jp_2149_;
v___jp_2149_:
{
lean_object* v___x_2150_; lean_object* v___y_2151_; uint8_t v___y_2152_; 
v___x_2150_ = lean_io_error_to_string(v___y_2095_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2150_);
v___y_2151_ = _res.v0;
v___y_2152_ = _res.v1;
}
lean_dec(v___y_2151_);
goto v___jp_1121_;
}
}
}
}
else
{
lean_object* v___x_2156_; lean_object* v___y_2157_; uint8_t v___y_2158_; 
v___x_2156_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__20));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_2156_, v_optArg_x3f_922_);
v___y_2157_ = _res.v0;
v___y_2158_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_2158_ == 0)
{
lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; 
v___x_2159_ = lean_unsigned_to_nat(0u);
v___x_2160_ = lean_string_utf8_byte_size(v___y_2157_);
lean_inc(v___y_2157_);
v___x_2161_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2161_, 0, v___y_2157_);
lean_ctor_set(v___x_2161_, 1, v___x_2159_);
lean_ctor_set(v___x_2161_, 2, v___x_2160_);
v___x_2162_ = lean_string_slice_to_nat(v___x_2161_);
if (lean_obj_tag(v___x_2162_) == 1)
{
lean_object* v_val_2163_; lean_object* v___x_2165_; uint8_t v_isShared_2166_; uint8_t v_isSharedCheck_2207_; 
v_val_2163_ = lean_ctor_get(v___x_2162_, 0);
v_isSharedCheck_2207_ = !lean_is_exclusive(v___x_2162_);
if (v_isSharedCheck_2207_ == 0)
{
v___x_2165_ = v___x_2162_;
v_isShared_2166_ = v_isSharedCheck_2207_;
goto v_resetjp_2164_;
}
else
{
lean_inc(v_val_2163_);
lean_dec(v___x_2162_);
v___x_2165_ = lean_box(0);
v_isShared_2166_ = v_isSharedCheck_2207_;
goto v_resetjp_2164_;
}
v_resetjp_2164_:
{
lean_object* v_leanOpts_2167_; lean_object* v_forwardedArgs_2168_; uint8_t v_component_2169_; uint8_t v_printPrefix_2170_; uint8_t v_printLibDir_2171_; uint8_t v_useStdin_2172_; uint8_t v_onlyDeps_2173_; uint8_t v_onlySrcDeps_2174_; uint8_t v_depsJson_2175_; lean_object* v_opts_2176_; uint32_t v_trustLevel_2177_; uint32_t v_numThreads_2178_; lean_object* v_rootDir_x3f_2179_; lean_object* v_setupFileName_x3f_2180_; lean_object* v_oleanFileName_x3f_2181_; lean_object* v_ileanFileName_x3f_2182_; lean_object* v_cFileName_x3f_2183_; lean_object* v_bcFileName_x3f_2184_; uint8_t v_jsonOutput_2185_; lean_object* v_errorOnKinds_2186_; uint8_t v_printStats_2187_; uint8_t v_run_2188_; lean_object* v_incrSaveFileName_x3f_2189_; lean_object* v_incrLoadFileName_x3f_2190_; lean_object* v_incrHeaderSaveFileName_x3f_2191_; lean_object* v___x_2193_; uint8_t v_isShared_2194_; uint8_t v_isSharedCheck_2206_; 
v_leanOpts_2167_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_2168_ = lean_ctor_get(v_opts_920_, 1);
v_component_2169_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_2170_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_2171_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_2172_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_2173_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_2174_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_2175_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_2176_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_2177_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_2178_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_2179_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_2180_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_2181_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_2182_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_2183_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_2184_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_2185_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_2186_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_2187_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_2188_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_2189_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_2190_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_2191_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_2206_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_2206_ == 0)
{
v___x_2193_ = v_opts_920_;
v_isShared_2194_ = v_isSharedCheck_2206_;
goto v_resetjp_2192_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_2191_);
lean_inc(v_incrLoadFileName_x3f_2190_);
lean_inc(v_incrSaveFileName_x3f_2189_);
lean_inc(v_errorOnKinds_2186_);
lean_inc(v_bcFileName_x3f_2184_);
lean_inc(v_cFileName_x3f_2183_);
lean_inc(v_ileanFileName_x3f_2182_);
lean_inc(v_oleanFileName_x3f_2181_);
lean_inc(v_setupFileName_x3f_2180_);
lean_inc(v_rootDir_x3f_2179_);
lean_inc(v_opts_2176_);
lean_inc(v_forwardedArgs_2168_);
lean_inc(v_leanOpts_2167_);
lean_dec(v_opts_920_);
v___x_2193_ = lean_box(0);
v_isShared_2194_ = v_isSharedCheck_2206_;
goto v_resetjp_2192_;
}
v_resetjp_2192_:
{
lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2201_; 
v___x_2195_ = l___private_Lean_Shell_0__Lean_maxMemory;
v___x_2196_ = l_Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__2(v_leanOpts_2167_, v___x_2195_, v_val_2163_);
v___x_2197_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__21));
v___x_2198_ = lean_string_append(v___x_2197_, v___y_2157_);
lean_dec(v___y_2157_);
v___x_2199_ = lean_array_push(v_forwardedArgs_2168_, v___x_2198_);
if (v_isShared_2194_ == 0)
{
lean_ctor_set(v___x_2193_, 1, v___x_2199_);
lean_ctor_set(v___x_2193_, 0, v___x_2196_);
v___x_2201_ = v___x_2193_;
goto v_reusejp_2200_;
}
else
{
lean_object* v_reuseFailAlloc_2205_; 
v_reuseFailAlloc_2205_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_2205_, 0, v___x_2196_);
lean_ctor_set(v_reuseFailAlloc_2205_, 1, v___x_2199_);
lean_ctor_set(v_reuseFailAlloc_2205_, 2, v_opts_2176_);
lean_ctor_set(v_reuseFailAlloc_2205_, 3, v_rootDir_x3f_2179_);
lean_ctor_set(v_reuseFailAlloc_2205_, 4, v_setupFileName_x3f_2180_);
lean_ctor_set(v_reuseFailAlloc_2205_, 5, v_oleanFileName_x3f_2181_);
lean_ctor_set(v_reuseFailAlloc_2205_, 6, v_ileanFileName_x3f_2182_);
lean_ctor_set(v_reuseFailAlloc_2205_, 7, v_cFileName_x3f_2183_);
lean_ctor_set(v_reuseFailAlloc_2205_, 8, v_bcFileName_x3f_2184_);
lean_ctor_set(v_reuseFailAlloc_2205_, 9, v_errorOnKinds_2186_);
lean_ctor_set(v_reuseFailAlloc_2205_, 10, v_incrSaveFileName_x3f_2189_);
lean_ctor_set(v_reuseFailAlloc_2205_, 11, v_incrLoadFileName_x3f_2190_);
lean_ctor_set(v_reuseFailAlloc_2205_, 12, v_incrHeaderSaveFileName_x3f_2191_);
lean_ctor_set_uint8(v_reuseFailAlloc_2205_, sizeof(void*)*13 + 8, v_component_2169_);
lean_ctor_set_uint8(v_reuseFailAlloc_2205_, sizeof(void*)*13 + 9, v_printPrefix_2170_);
lean_ctor_set_uint8(v_reuseFailAlloc_2205_, sizeof(void*)*13 + 10, v_printLibDir_2171_);
lean_ctor_set_uint8(v_reuseFailAlloc_2205_, sizeof(void*)*13 + 11, v_useStdin_2172_);
lean_ctor_set_uint8(v_reuseFailAlloc_2205_, sizeof(void*)*13 + 12, v_onlyDeps_2173_);
lean_ctor_set_uint8(v_reuseFailAlloc_2205_, sizeof(void*)*13 + 13, v_onlySrcDeps_2174_);
lean_ctor_set_uint8(v_reuseFailAlloc_2205_, sizeof(void*)*13 + 14, v_depsJson_2175_);
lean_ctor_set_uint32(v_reuseFailAlloc_2205_, sizeof(void*)*13, v_trustLevel_2177_);
lean_ctor_set_uint32(v_reuseFailAlloc_2205_, sizeof(void*)*13 + 4, v_numThreads_2178_);
lean_ctor_set_uint8(v_reuseFailAlloc_2205_, sizeof(void*)*13 + 15, v_jsonOutput_2185_);
lean_ctor_set_uint8(v_reuseFailAlloc_2205_, sizeof(void*)*13 + 16, v_printStats_2187_);
lean_ctor_set_uint8(v_reuseFailAlloc_2205_, sizeof(void*)*13 + 17, v_run_2188_);
v___x_2201_ = v_reuseFailAlloc_2205_;
goto v_reusejp_2200_;
}
v_reusejp_2200_:
{
lean_object* v___x_2203_; 
if (v_isShared_2166_ == 0)
{
lean_ctor_set_tag(v___x_2165_, 0);
lean_ctor_set(v___x_2165_, 0, v___x_2201_);
v___x_2203_ = v___x_2165_;
goto v_reusejp_2202_;
}
else
{
lean_object* v_reuseFailAlloc_2204_; 
v_reuseFailAlloc_2204_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2204_, 0, v___x_2201_);
v___x_2203_ = v_reuseFailAlloc_2204_;
goto v_reusejp_2202_;
}
v_reusejp_2202_:
{
return v___x_2203_;
}
}
}
}
}
else
{
lean_object* v___x_2208_; lean_object* v___y_2209_; uint8_t v___y_2210_; 
lean_dec(v___x_2162_);
lean_dec(v___y_2157_);
lean_dec_ref(v_opts_920_);
v___x_2208_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__22));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2208_);
v___y_2209_ = _res.v0;
v___y_2210_ = _res.v1;
}
lean_dec(v___y_2209_);
goto v___jp_978_;
}
}
else
{
lean_object* v___x_2215_; lean_object* v___y_2216_; uint8_t v___y_2217_; 
lean_dec_ref(v_opts_920_);
v___x_2215_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2215_);
v___y_2216_ = _res.v0;
v___y_2217_ = _res.v1;
}
lean_dec(v___y_2216_);
goto v___jp_2211_;
v___jp_2211_:
{
lean_object* v___x_2212_; lean_object* v___y_2213_; uint8_t v___y_2214_; 
v___x_2212_ = lean_io_error_to_string(v___y_2157_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2212_);
v___y_2213_ = _res.v0;
v___y_2214_ = _res.v1;
}
lean_dec(v___y_2213_);
goto v___jp_984_;
}
}
}
}
else
{
lean_object* v___x_2218_; lean_object* v___y_2219_; uint8_t v___y_2220_; 
v___x_2218_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__23));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_2218_, v_optArg_x3f_922_);
v___y_2219_ = _res.v0;
v___y_2220_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_2220_ == 0)
{
lean_object* v_leanOpts_2221_; lean_object* v_forwardedArgs_2222_; uint8_t v_component_2223_; uint8_t v_printPrefix_2224_; uint8_t v_printLibDir_2225_; uint8_t v_useStdin_2226_; uint8_t v_onlyDeps_2227_; uint8_t v_onlySrcDeps_2228_; uint8_t v_depsJson_2229_; lean_object* v_opts_2230_; uint32_t v_trustLevel_2231_; uint32_t v_numThreads_2232_; lean_object* v_setupFileName_x3f_2233_; lean_object* v_oleanFileName_x3f_2234_; lean_object* v_ileanFileName_x3f_2235_; lean_object* v_cFileName_x3f_2236_; lean_object* v_bcFileName_x3f_2237_; uint8_t v_jsonOutput_2238_; lean_object* v_errorOnKinds_2239_; uint8_t v_printStats_2240_; uint8_t v_run_2241_; lean_object* v_incrSaveFileName_x3f_2242_; lean_object* v_incrLoadFileName_x3f_2243_; lean_object* v_incrHeaderSaveFileName_x3f_2244_; lean_object* v___x_2246_; uint8_t v_isShared_2247_; uint8_t v_isSharedCheck_2256_; 
v_leanOpts_2221_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_2222_ = lean_ctor_get(v_opts_920_, 1);
v_component_2223_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_2224_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_2225_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_2226_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_2227_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_2228_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_2229_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_2230_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_2231_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_2232_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_setupFileName_x3f_2233_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_2234_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_2235_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_2236_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_2237_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_2238_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_2239_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_2240_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_2241_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_2242_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_2243_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_2244_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_2256_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_2256_ == 0)
{
lean_object* v_unused_2257_; 
v_unused_2257_ = lean_ctor_get(v_opts_920_, 3);
lean_dec(v_unused_2257_);
v___x_2246_ = v_opts_920_;
v_isShared_2247_ = v_isSharedCheck_2256_;
goto v_resetjp_2245_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_2244_);
lean_inc(v_incrLoadFileName_x3f_2243_);
lean_inc(v_incrSaveFileName_x3f_2242_);
lean_inc(v_errorOnKinds_2239_);
lean_inc(v_bcFileName_x3f_2237_);
lean_inc(v_cFileName_x3f_2236_);
lean_inc(v_ileanFileName_x3f_2235_);
lean_inc(v_oleanFileName_x3f_2234_);
lean_inc(v_setupFileName_x3f_2233_);
lean_inc(v_opts_2230_);
lean_inc(v_forwardedArgs_2222_);
lean_inc(v_leanOpts_2221_);
lean_dec(v_opts_920_);
v___x_2246_ = lean_box(0);
v_isShared_2247_ = v_isSharedCheck_2256_;
goto v_resetjp_2245_;
}
v_resetjp_2245_:
{
lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2253_; 
v___x_2248_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__24));
v___x_2249_ = lean_string_append(v___x_2248_, v___y_2219_);
v___x_2250_ = lean_array_push(v_forwardedArgs_2222_, v___x_2249_);
v___x_2251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2251_, 0, v___y_2219_);
if (v_isShared_2247_ == 0)
{
lean_ctor_set(v___x_2246_, 3, v___x_2251_);
lean_ctor_set(v___x_2246_, 1, v___x_2250_);
v___x_2253_ = v___x_2246_;
goto v_reusejp_2252_;
}
else
{
lean_object* v_reuseFailAlloc_2255_; 
v_reuseFailAlloc_2255_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_2255_, 0, v_leanOpts_2221_);
lean_ctor_set(v_reuseFailAlloc_2255_, 1, v___x_2250_);
lean_ctor_set(v_reuseFailAlloc_2255_, 2, v_opts_2230_);
lean_ctor_set(v_reuseFailAlloc_2255_, 3, v___x_2251_);
lean_ctor_set(v_reuseFailAlloc_2255_, 4, v_setupFileName_x3f_2233_);
lean_ctor_set(v_reuseFailAlloc_2255_, 5, v_oleanFileName_x3f_2234_);
lean_ctor_set(v_reuseFailAlloc_2255_, 6, v_ileanFileName_x3f_2235_);
lean_ctor_set(v_reuseFailAlloc_2255_, 7, v_cFileName_x3f_2236_);
lean_ctor_set(v_reuseFailAlloc_2255_, 8, v_bcFileName_x3f_2237_);
lean_ctor_set(v_reuseFailAlloc_2255_, 9, v_errorOnKinds_2239_);
lean_ctor_set(v_reuseFailAlloc_2255_, 10, v_incrSaveFileName_x3f_2242_);
lean_ctor_set(v_reuseFailAlloc_2255_, 11, v_incrLoadFileName_x3f_2243_);
lean_ctor_set(v_reuseFailAlloc_2255_, 12, v_incrHeaderSaveFileName_x3f_2244_);
lean_ctor_set_uint8(v_reuseFailAlloc_2255_, sizeof(void*)*13 + 8, v_component_2223_);
lean_ctor_set_uint8(v_reuseFailAlloc_2255_, sizeof(void*)*13 + 9, v_printPrefix_2224_);
lean_ctor_set_uint8(v_reuseFailAlloc_2255_, sizeof(void*)*13 + 10, v_printLibDir_2225_);
lean_ctor_set_uint8(v_reuseFailAlloc_2255_, sizeof(void*)*13 + 11, v_useStdin_2226_);
lean_ctor_set_uint8(v_reuseFailAlloc_2255_, sizeof(void*)*13 + 12, v_onlyDeps_2227_);
lean_ctor_set_uint8(v_reuseFailAlloc_2255_, sizeof(void*)*13 + 13, v_onlySrcDeps_2228_);
lean_ctor_set_uint8(v_reuseFailAlloc_2255_, sizeof(void*)*13 + 14, v_depsJson_2229_);
lean_ctor_set_uint32(v_reuseFailAlloc_2255_, sizeof(void*)*13, v_trustLevel_2231_);
lean_ctor_set_uint32(v_reuseFailAlloc_2255_, sizeof(void*)*13 + 4, v_numThreads_2232_);
lean_ctor_set_uint8(v_reuseFailAlloc_2255_, sizeof(void*)*13 + 15, v_jsonOutput_2238_);
lean_ctor_set_uint8(v_reuseFailAlloc_2255_, sizeof(void*)*13 + 16, v_printStats_2240_);
lean_ctor_set_uint8(v_reuseFailAlloc_2255_, sizeof(void*)*13 + 17, v_run_2241_);
v___x_2253_ = v_reuseFailAlloc_2255_;
goto v_reusejp_2252_;
}
v_reusejp_2252_:
{
lean_object* v___x_2254_; 
v___x_2254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2254_, 0, v___x_2253_);
return v___x_2254_;
}
}
}
else
{
lean_object* v___x_2262_; lean_object* v___y_2263_; uint8_t v___y_2264_; 
lean_dec_ref(v_opts_920_);
v___x_2262_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2262_);
v___y_2263_ = _res.v0;
v___y_2264_ = _res.v1;
}
lean_dec(v___y_2263_);
goto v___jp_2258_;
v___jp_2258_:
{
lean_object* v___x_2259_; lean_object* v___y_2260_; uint8_t v___y_2261_; 
v___x_2259_ = lean_io_error_to_string(v___y_2219_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2259_);
v___y_2260_ = _res.v0;
v___y_2261_ = _res.v1;
}
lean_dec(v___y_2260_);
goto v___jp_1128_;
}
}
}
}
else
{
lean_object* v___x_2265_; lean_object* v___y_2266_; uint8_t v___y_2267_; 
v___x_2265_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__25));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_2265_, v_optArg_x3f_922_);
v___y_2266_ = _res.v0;
v___y_2267_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_2267_ == 0)
{
lean_object* v_leanOpts_2268_; lean_object* v_forwardedArgs_2269_; uint8_t v_component_2270_; uint8_t v_printPrefix_2271_; uint8_t v_printLibDir_2272_; uint8_t v_useStdin_2273_; uint8_t v_onlyDeps_2274_; uint8_t v_onlySrcDeps_2275_; uint8_t v_depsJson_2276_; lean_object* v_opts_2277_; uint32_t v_trustLevel_2278_; uint32_t v_numThreads_2279_; lean_object* v_rootDir_x3f_2280_; lean_object* v_setupFileName_x3f_2281_; lean_object* v_oleanFileName_x3f_2282_; lean_object* v_cFileName_x3f_2283_; lean_object* v_bcFileName_x3f_2284_; uint8_t v_jsonOutput_2285_; lean_object* v_errorOnKinds_2286_; uint8_t v_printStats_2287_; uint8_t v_run_2288_; lean_object* v_incrSaveFileName_x3f_2289_; lean_object* v_incrLoadFileName_x3f_2290_; lean_object* v_incrHeaderSaveFileName_x3f_2291_; lean_object* v___x_2293_; uint8_t v_isShared_2294_; uint8_t v_isSharedCheck_2300_; 
v_leanOpts_2268_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_2269_ = lean_ctor_get(v_opts_920_, 1);
v_component_2270_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_2271_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_2272_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_2273_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_2274_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_2275_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_2276_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_2277_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_2278_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_2279_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_2280_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_2281_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_2282_ = lean_ctor_get(v_opts_920_, 5);
v_cFileName_x3f_2283_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_2284_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_2285_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_2286_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_2287_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_2288_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_2289_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_2290_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_2291_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_2300_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_2300_ == 0)
{
lean_object* v_unused_2301_; 
v_unused_2301_ = lean_ctor_get(v_opts_920_, 6);
lean_dec(v_unused_2301_);
v___x_2293_ = v_opts_920_;
v_isShared_2294_ = v_isSharedCheck_2300_;
goto v_resetjp_2292_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_2291_);
lean_inc(v_incrLoadFileName_x3f_2290_);
lean_inc(v_incrSaveFileName_x3f_2289_);
lean_inc(v_errorOnKinds_2286_);
lean_inc(v_bcFileName_x3f_2284_);
lean_inc(v_cFileName_x3f_2283_);
lean_inc(v_oleanFileName_x3f_2282_);
lean_inc(v_setupFileName_x3f_2281_);
lean_inc(v_rootDir_x3f_2280_);
lean_inc(v_opts_2277_);
lean_inc(v_forwardedArgs_2269_);
lean_inc(v_leanOpts_2268_);
lean_dec(v_opts_920_);
v___x_2293_ = lean_box(0);
v_isShared_2294_ = v_isSharedCheck_2300_;
goto v_resetjp_2292_;
}
v_resetjp_2292_:
{
lean_object* v___x_2295_; lean_object* v___x_2297_; 
v___x_2295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2295_, 0, v___y_2266_);
if (v_isShared_2294_ == 0)
{
lean_ctor_set(v___x_2293_, 6, v___x_2295_);
v___x_2297_ = v___x_2293_;
goto v_reusejp_2296_;
}
else
{
lean_object* v_reuseFailAlloc_2299_; 
v_reuseFailAlloc_2299_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_2299_, 0, v_leanOpts_2268_);
lean_ctor_set(v_reuseFailAlloc_2299_, 1, v_forwardedArgs_2269_);
lean_ctor_set(v_reuseFailAlloc_2299_, 2, v_opts_2277_);
lean_ctor_set(v_reuseFailAlloc_2299_, 3, v_rootDir_x3f_2280_);
lean_ctor_set(v_reuseFailAlloc_2299_, 4, v_setupFileName_x3f_2281_);
lean_ctor_set(v_reuseFailAlloc_2299_, 5, v_oleanFileName_x3f_2282_);
lean_ctor_set(v_reuseFailAlloc_2299_, 6, v___x_2295_);
lean_ctor_set(v_reuseFailAlloc_2299_, 7, v_cFileName_x3f_2283_);
lean_ctor_set(v_reuseFailAlloc_2299_, 8, v_bcFileName_x3f_2284_);
lean_ctor_set(v_reuseFailAlloc_2299_, 9, v_errorOnKinds_2286_);
lean_ctor_set(v_reuseFailAlloc_2299_, 10, v_incrSaveFileName_x3f_2289_);
lean_ctor_set(v_reuseFailAlloc_2299_, 11, v_incrLoadFileName_x3f_2290_);
lean_ctor_set(v_reuseFailAlloc_2299_, 12, v_incrHeaderSaveFileName_x3f_2291_);
lean_ctor_set_uint8(v_reuseFailAlloc_2299_, sizeof(void*)*13 + 8, v_component_2270_);
lean_ctor_set_uint8(v_reuseFailAlloc_2299_, sizeof(void*)*13 + 9, v_printPrefix_2271_);
lean_ctor_set_uint8(v_reuseFailAlloc_2299_, sizeof(void*)*13 + 10, v_printLibDir_2272_);
lean_ctor_set_uint8(v_reuseFailAlloc_2299_, sizeof(void*)*13 + 11, v_useStdin_2273_);
lean_ctor_set_uint8(v_reuseFailAlloc_2299_, sizeof(void*)*13 + 12, v_onlyDeps_2274_);
lean_ctor_set_uint8(v_reuseFailAlloc_2299_, sizeof(void*)*13 + 13, v_onlySrcDeps_2275_);
lean_ctor_set_uint8(v_reuseFailAlloc_2299_, sizeof(void*)*13 + 14, v_depsJson_2276_);
lean_ctor_set_uint32(v_reuseFailAlloc_2299_, sizeof(void*)*13, v_trustLevel_2278_);
lean_ctor_set_uint32(v_reuseFailAlloc_2299_, sizeof(void*)*13 + 4, v_numThreads_2279_);
lean_ctor_set_uint8(v_reuseFailAlloc_2299_, sizeof(void*)*13 + 15, v_jsonOutput_2285_);
lean_ctor_set_uint8(v_reuseFailAlloc_2299_, sizeof(void*)*13 + 16, v_printStats_2287_);
lean_ctor_set_uint8(v_reuseFailAlloc_2299_, sizeof(void*)*13 + 17, v_run_2288_);
v___x_2297_ = v_reuseFailAlloc_2299_;
goto v_reusejp_2296_;
}
v_reusejp_2296_:
{
lean_object* v___x_2298_; 
v___x_2298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2298_, 0, v___x_2297_);
return v___x_2298_;
}
}
}
else
{
lean_object* v___x_2306_; lean_object* v___y_2307_; uint8_t v___y_2308_; 
lean_dec_ref(v_opts_920_);
v___x_2306_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2306_);
v___y_2307_ = _res.v0;
v___y_2308_ = _res.v1;
}
lean_dec(v___y_2307_);
goto v___jp_2302_;
v___jp_2302_:
{
lean_object* v___x_2303_; lean_object* v___y_2304_; uint8_t v___y_2305_; 
v___x_2303_ = lean_io_error_to_string(v___y_2266_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2303_);
v___y_2304_ = _res.v0;
v___y_2305_ = _res.v1;
}
lean_dec(v___y_2304_);
goto v___jp_974_;
}
}
}
}
else
{
lean_object* v___x_2309_; lean_object* v___y_2310_; uint8_t v___y_2311_; 
v___x_2309_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__26));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_2309_, v_optArg_x3f_922_);
v___y_2310_ = _res.v0;
v___y_2311_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_2311_ == 0)
{
lean_object* v_leanOpts_2312_; lean_object* v_forwardedArgs_2313_; uint8_t v_component_2314_; uint8_t v_printPrefix_2315_; uint8_t v_printLibDir_2316_; uint8_t v_useStdin_2317_; uint8_t v_onlyDeps_2318_; uint8_t v_onlySrcDeps_2319_; uint8_t v_depsJson_2320_; lean_object* v_opts_2321_; uint32_t v_trustLevel_2322_; uint32_t v_numThreads_2323_; lean_object* v_rootDir_x3f_2324_; lean_object* v_setupFileName_x3f_2325_; lean_object* v_ileanFileName_x3f_2326_; lean_object* v_cFileName_x3f_2327_; lean_object* v_bcFileName_x3f_2328_; uint8_t v_jsonOutput_2329_; lean_object* v_errorOnKinds_2330_; uint8_t v_printStats_2331_; uint8_t v_run_2332_; lean_object* v_incrSaveFileName_x3f_2333_; lean_object* v_incrLoadFileName_x3f_2334_; lean_object* v_incrHeaderSaveFileName_x3f_2335_; lean_object* v___x_2337_; uint8_t v_isShared_2338_; uint8_t v_isSharedCheck_2344_; 
v_leanOpts_2312_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_2313_ = lean_ctor_get(v_opts_920_, 1);
v_component_2314_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_2315_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_2316_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_2317_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_2318_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_2319_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_2320_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_2321_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_2322_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_2323_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_2324_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_2325_ = lean_ctor_get(v_opts_920_, 4);
v_ileanFileName_x3f_2326_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_2327_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_2328_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_2329_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_2330_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_2331_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_2332_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_2333_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_2334_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_2335_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_2344_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_2344_ == 0)
{
lean_object* v_unused_2345_; 
v_unused_2345_ = lean_ctor_get(v_opts_920_, 5);
lean_dec(v_unused_2345_);
v___x_2337_ = v_opts_920_;
v_isShared_2338_ = v_isSharedCheck_2344_;
goto v_resetjp_2336_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_2335_);
lean_inc(v_incrLoadFileName_x3f_2334_);
lean_inc(v_incrSaveFileName_x3f_2333_);
lean_inc(v_errorOnKinds_2330_);
lean_inc(v_bcFileName_x3f_2328_);
lean_inc(v_cFileName_x3f_2327_);
lean_inc(v_ileanFileName_x3f_2326_);
lean_inc(v_setupFileName_x3f_2325_);
lean_inc(v_rootDir_x3f_2324_);
lean_inc(v_opts_2321_);
lean_inc(v_forwardedArgs_2313_);
lean_inc(v_leanOpts_2312_);
lean_dec(v_opts_920_);
v___x_2337_ = lean_box(0);
v_isShared_2338_ = v_isSharedCheck_2344_;
goto v_resetjp_2336_;
}
v_resetjp_2336_:
{
lean_object* v___x_2339_; lean_object* v___x_2341_; 
v___x_2339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2339_, 0, v___y_2310_);
if (v_isShared_2338_ == 0)
{
lean_ctor_set(v___x_2337_, 5, v___x_2339_);
v___x_2341_ = v___x_2337_;
goto v_reusejp_2340_;
}
else
{
lean_object* v_reuseFailAlloc_2343_; 
v_reuseFailAlloc_2343_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_2343_, 0, v_leanOpts_2312_);
lean_ctor_set(v_reuseFailAlloc_2343_, 1, v_forwardedArgs_2313_);
lean_ctor_set(v_reuseFailAlloc_2343_, 2, v_opts_2321_);
lean_ctor_set(v_reuseFailAlloc_2343_, 3, v_rootDir_x3f_2324_);
lean_ctor_set(v_reuseFailAlloc_2343_, 4, v_setupFileName_x3f_2325_);
lean_ctor_set(v_reuseFailAlloc_2343_, 5, v___x_2339_);
lean_ctor_set(v_reuseFailAlloc_2343_, 6, v_ileanFileName_x3f_2326_);
lean_ctor_set(v_reuseFailAlloc_2343_, 7, v_cFileName_x3f_2327_);
lean_ctor_set(v_reuseFailAlloc_2343_, 8, v_bcFileName_x3f_2328_);
lean_ctor_set(v_reuseFailAlloc_2343_, 9, v_errorOnKinds_2330_);
lean_ctor_set(v_reuseFailAlloc_2343_, 10, v_incrSaveFileName_x3f_2333_);
lean_ctor_set(v_reuseFailAlloc_2343_, 11, v_incrLoadFileName_x3f_2334_);
lean_ctor_set(v_reuseFailAlloc_2343_, 12, v_incrHeaderSaveFileName_x3f_2335_);
lean_ctor_set_uint8(v_reuseFailAlloc_2343_, sizeof(void*)*13 + 8, v_component_2314_);
lean_ctor_set_uint8(v_reuseFailAlloc_2343_, sizeof(void*)*13 + 9, v_printPrefix_2315_);
lean_ctor_set_uint8(v_reuseFailAlloc_2343_, sizeof(void*)*13 + 10, v_printLibDir_2316_);
lean_ctor_set_uint8(v_reuseFailAlloc_2343_, sizeof(void*)*13 + 11, v_useStdin_2317_);
lean_ctor_set_uint8(v_reuseFailAlloc_2343_, sizeof(void*)*13 + 12, v_onlyDeps_2318_);
lean_ctor_set_uint8(v_reuseFailAlloc_2343_, sizeof(void*)*13 + 13, v_onlySrcDeps_2319_);
lean_ctor_set_uint8(v_reuseFailAlloc_2343_, sizeof(void*)*13 + 14, v_depsJson_2320_);
lean_ctor_set_uint32(v_reuseFailAlloc_2343_, sizeof(void*)*13, v_trustLevel_2322_);
lean_ctor_set_uint32(v_reuseFailAlloc_2343_, sizeof(void*)*13 + 4, v_numThreads_2323_);
lean_ctor_set_uint8(v_reuseFailAlloc_2343_, sizeof(void*)*13 + 15, v_jsonOutput_2329_);
lean_ctor_set_uint8(v_reuseFailAlloc_2343_, sizeof(void*)*13 + 16, v_printStats_2331_);
lean_ctor_set_uint8(v_reuseFailAlloc_2343_, sizeof(void*)*13 + 17, v_run_2332_);
v___x_2341_ = v_reuseFailAlloc_2343_;
goto v_reusejp_2340_;
}
v_reusejp_2340_:
{
lean_object* v___x_2342_; 
v___x_2342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2342_, 0, v___x_2341_);
return v___x_2342_;
}
}
}
else
{
lean_object* v___x_2350_; lean_object* v___y_2351_; uint8_t v___y_2352_; 
lean_dec_ref(v_opts_920_);
v___x_2350_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2350_);
v___y_2351_ = _res.v0;
v___y_2352_ = _res.v1;
}
lean_dec(v___y_2351_);
goto v___jp_2346_;
v___jp_2346_:
{
lean_object* v___x_2347_; lean_object* v___y_2348_; uint8_t v___y_2349_; 
v___x_2347_ = lean_io_error_to_string(v___y_2310_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2347_);
v___y_2348_ = _res.v0;
v___y_2349_ = _res.v1;
}
lean_dec(v___y_2348_);
goto v___jp_1135_;
}
}
}
}
else
{
lean_object* v_leanOpts_2353_; lean_object* v_forwardedArgs_2354_; uint8_t v_component_2355_; uint8_t v_printPrefix_2356_; uint8_t v_printLibDir_2357_; uint8_t v_useStdin_2358_; uint8_t v_onlyDeps_2359_; uint8_t v_onlySrcDeps_2360_; uint8_t v_depsJson_2361_; lean_object* v_opts_2362_; uint32_t v_trustLevel_2363_; uint32_t v_numThreads_2364_; lean_object* v_rootDir_x3f_2365_; lean_object* v_setupFileName_x3f_2366_; lean_object* v_oleanFileName_x3f_2367_; lean_object* v_ileanFileName_x3f_2368_; lean_object* v_cFileName_x3f_2369_; lean_object* v_bcFileName_x3f_2370_; uint8_t v_jsonOutput_2371_; lean_object* v_errorOnKinds_2372_; uint8_t v_printStats_2373_; lean_object* v_incrSaveFileName_x3f_2374_; lean_object* v_incrLoadFileName_x3f_2375_; lean_object* v_incrHeaderSaveFileName_x3f_2376_; lean_object* v___x_2378_; uint8_t v_isShared_2379_; uint8_t v_isSharedCheck_2386_; 
lean_dec(v_optArg_x3f_922_);
v_leanOpts_2353_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_2354_ = lean_ctor_get(v_opts_920_, 1);
v_component_2355_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_2356_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_2357_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_2358_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_2359_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_2360_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_2361_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_2362_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_2363_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_2364_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_2365_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_2366_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_2367_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_2368_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_2369_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_2370_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_2371_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_2372_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_2373_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_incrSaveFileName_x3f_2374_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_2375_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_2376_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_2386_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_2386_ == 0)
{
v___x_2378_ = v_opts_920_;
v_isShared_2379_ = v_isSharedCheck_2386_;
goto v_resetjp_2377_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_2376_);
lean_inc(v_incrLoadFileName_x3f_2375_);
lean_inc(v_incrSaveFileName_x3f_2374_);
lean_inc(v_errorOnKinds_2372_);
lean_inc(v_bcFileName_x3f_2370_);
lean_inc(v_cFileName_x3f_2369_);
lean_inc(v_ileanFileName_x3f_2368_);
lean_inc(v_oleanFileName_x3f_2367_);
lean_inc(v_setupFileName_x3f_2366_);
lean_inc(v_rootDir_x3f_2365_);
lean_inc(v_opts_2362_);
lean_inc(v_forwardedArgs_2354_);
lean_inc(v_leanOpts_2353_);
lean_dec(v_opts_920_);
v___x_2378_ = lean_box(0);
v_isShared_2379_ = v_isSharedCheck_2386_;
goto v_resetjp_2377_;
}
v_resetjp_2377_:
{
lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2383_; 
v___x_2380_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_2381_ = l_Lean_Option_set___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__1(v_leanOpts_2353_, v___x_2380_, v___x_1188_);
if (v_isShared_2379_ == 0)
{
lean_ctor_set(v___x_2378_, 0, v___x_2381_);
v___x_2383_ = v___x_2378_;
goto v_reusejp_2382_;
}
else
{
lean_object* v_reuseFailAlloc_2385_; 
v_reuseFailAlloc_2385_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_2385_, 0, v___x_2381_);
lean_ctor_set(v_reuseFailAlloc_2385_, 1, v_forwardedArgs_2354_);
lean_ctor_set(v_reuseFailAlloc_2385_, 2, v_opts_2362_);
lean_ctor_set(v_reuseFailAlloc_2385_, 3, v_rootDir_x3f_2365_);
lean_ctor_set(v_reuseFailAlloc_2385_, 4, v_setupFileName_x3f_2366_);
lean_ctor_set(v_reuseFailAlloc_2385_, 5, v_oleanFileName_x3f_2367_);
lean_ctor_set(v_reuseFailAlloc_2385_, 6, v_ileanFileName_x3f_2368_);
lean_ctor_set(v_reuseFailAlloc_2385_, 7, v_cFileName_x3f_2369_);
lean_ctor_set(v_reuseFailAlloc_2385_, 8, v_bcFileName_x3f_2370_);
lean_ctor_set(v_reuseFailAlloc_2385_, 9, v_errorOnKinds_2372_);
lean_ctor_set(v_reuseFailAlloc_2385_, 10, v_incrSaveFileName_x3f_2374_);
lean_ctor_set(v_reuseFailAlloc_2385_, 11, v_incrLoadFileName_x3f_2375_);
lean_ctor_set(v_reuseFailAlloc_2385_, 12, v_incrHeaderSaveFileName_x3f_2376_);
lean_ctor_set_uint8(v_reuseFailAlloc_2385_, sizeof(void*)*13 + 8, v_component_2355_);
lean_ctor_set_uint8(v_reuseFailAlloc_2385_, sizeof(void*)*13 + 9, v_printPrefix_2356_);
lean_ctor_set_uint8(v_reuseFailAlloc_2385_, sizeof(void*)*13 + 10, v_printLibDir_2357_);
lean_ctor_set_uint8(v_reuseFailAlloc_2385_, sizeof(void*)*13 + 11, v_useStdin_2358_);
lean_ctor_set_uint8(v_reuseFailAlloc_2385_, sizeof(void*)*13 + 12, v_onlyDeps_2359_);
lean_ctor_set_uint8(v_reuseFailAlloc_2385_, sizeof(void*)*13 + 13, v_onlySrcDeps_2360_);
lean_ctor_set_uint8(v_reuseFailAlloc_2385_, sizeof(void*)*13 + 14, v_depsJson_2361_);
lean_ctor_set_uint32(v_reuseFailAlloc_2385_, sizeof(void*)*13, v_trustLevel_2363_);
lean_ctor_set_uint32(v_reuseFailAlloc_2385_, sizeof(void*)*13 + 4, v_numThreads_2364_);
lean_ctor_set_uint8(v_reuseFailAlloc_2385_, sizeof(void*)*13 + 15, v_jsonOutput_2371_);
lean_ctor_set_uint8(v_reuseFailAlloc_2385_, sizeof(void*)*13 + 16, v_printStats_2373_);
v___x_2383_ = v_reuseFailAlloc_2385_;
goto v_reusejp_2382_;
}
v_reusejp_2382_:
{
lean_object* v___x_2384_; 
lean_ctor_set_uint8(v___x_2383_, sizeof(void*)*13 + 17, v___x_1190_);
v___x_2384_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2384_, 0, v___x_2383_);
return v___x_2384_;
}
}
}
}
else
{
lean_object* v_leanOpts_2387_; lean_object* v_forwardedArgs_2388_; uint8_t v_component_2389_; uint8_t v_printPrefix_2390_; uint8_t v_printLibDir_2391_; uint8_t v_onlyDeps_2392_; uint8_t v_onlySrcDeps_2393_; uint8_t v_depsJson_2394_; lean_object* v_opts_2395_; uint32_t v_trustLevel_2396_; uint32_t v_numThreads_2397_; lean_object* v_rootDir_x3f_2398_; lean_object* v_setupFileName_x3f_2399_; lean_object* v_oleanFileName_x3f_2400_; lean_object* v_ileanFileName_x3f_2401_; lean_object* v_cFileName_x3f_2402_; lean_object* v_bcFileName_x3f_2403_; uint8_t v_jsonOutput_2404_; lean_object* v_errorOnKinds_2405_; uint8_t v_printStats_2406_; uint8_t v_run_2407_; lean_object* v_incrSaveFileName_x3f_2408_; lean_object* v_incrLoadFileName_x3f_2409_; lean_object* v_incrHeaderSaveFileName_x3f_2410_; lean_object* v___x_2412_; uint8_t v_isShared_2413_; uint8_t v_isSharedCheck_2418_; 
lean_dec(v_optArg_x3f_922_);
v_leanOpts_2387_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_2388_ = lean_ctor_get(v_opts_920_, 1);
v_component_2389_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_2390_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_2391_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_onlyDeps_2392_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_2393_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_2394_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_2395_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_2396_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_2397_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_2398_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_2399_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_2400_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_2401_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_2402_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_2403_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_2404_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_2405_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_2406_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_2407_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_2408_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_2409_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_2410_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_2418_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_2418_ == 0)
{
v___x_2412_ = v_opts_920_;
v_isShared_2413_ = v_isSharedCheck_2418_;
goto v_resetjp_2411_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_2410_);
lean_inc(v_incrLoadFileName_x3f_2409_);
lean_inc(v_incrSaveFileName_x3f_2408_);
lean_inc(v_errorOnKinds_2405_);
lean_inc(v_bcFileName_x3f_2403_);
lean_inc(v_cFileName_x3f_2402_);
lean_inc(v_ileanFileName_x3f_2401_);
lean_inc(v_oleanFileName_x3f_2400_);
lean_inc(v_setupFileName_x3f_2399_);
lean_inc(v_rootDir_x3f_2398_);
lean_inc(v_opts_2395_);
lean_inc(v_forwardedArgs_2388_);
lean_inc(v_leanOpts_2387_);
lean_dec(v_opts_920_);
v___x_2412_ = lean_box(0);
v_isShared_2413_ = v_isSharedCheck_2418_;
goto v_resetjp_2411_;
}
v_resetjp_2411_:
{
lean_object* v___x_2415_; 
if (v_isShared_2413_ == 0)
{
v___x_2415_ = v___x_2412_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2417_; 
v_reuseFailAlloc_2417_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_2417_, 0, v_leanOpts_2387_);
lean_ctor_set(v_reuseFailAlloc_2417_, 1, v_forwardedArgs_2388_);
lean_ctor_set(v_reuseFailAlloc_2417_, 2, v_opts_2395_);
lean_ctor_set(v_reuseFailAlloc_2417_, 3, v_rootDir_x3f_2398_);
lean_ctor_set(v_reuseFailAlloc_2417_, 4, v_setupFileName_x3f_2399_);
lean_ctor_set(v_reuseFailAlloc_2417_, 5, v_oleanFileName_x3f_2400_);
lean_ctor_set(v_reuseFailAlloc_2417_, 6, v_ileanFileName_x3f_2401_);
lean_ctor_set(v_reuseFailAlloc_2417_, 7, v_cFileName_x3f_2402_);
lean_ctor_set(v_reuseFailAlloc_2417_, 8, v_bcFileName_x3f_2403_);
lean_ctor_set(v_reuseFailAlloc_2417_, 9, v_errorOnKinds_2405_);
lean_ctor_set(v_reuseFailAlloc_2417_, 10, v_incrSaveFileName_x3f_2408_);
lean_ctor_set(v_reuseFailAlloc_2417_, 11, v_incrLoadFileName_x3f_2409_);
lean_ctor_set(v_reuseFailAlloc_2417_, 12, v_incrHeaderSaveFileName_x3f_2410_);
lean_ctor_set_uint8(v_reuseFailAlloc_2417_, sizeof(void*)*13 + 8, v_component_2389_);
lean_ctor_set_uint8(v_reuseFailAlloc_2417_, sizeof(void*)*13 + 9, v_printPrefix_2390_);
lean_ctor_set_uint8(v_reuseFailAlloc_2417_, sizeof(void*)*13 + 10, v_printLibDir_2391_);
lean_ctor_set_uint8(v_reuseFailAlloc_2417_, sizeof(void*)*13 + 12, v_onlyDeps_2392_);
lean_ctor_set_uint8(v_reuseFailAlloc_2417_, sizeof(void*)*13 + 13, v_onlySrcDeps_2393_);
lean_ctor_set_uint8(v_reuseFailAlloc_2417_, sizeof(void*)*13 + 14, v_depsJson_2394_);
lean_ctor_set_uint32(v_reuseFailAlloc_2417_, sizeof(void*)*13, v_trustLevel_2396_);
lean_ctor_set_uint32(v_reuseFailAlloc_2417_, sizeof(void*)*13 + 4, v_numThreads_2397_);
lean_ctor_set_uint8(v_reuseFailAlloc_2417_, sizeof(void*)*13 + 15, v_jsonOutput_2404_);
lean_ctor_set_uint8(v_reuseFailAlloc_2417_, sizeof(void*)*13 + 16, v_printStats_2406_);
lean_ctor_set_uint8(v_reuseFailAlloc_2417_, sizeof(void*)*13 + 17, v_run_2407_);
v___x_2415_ = v_reuseFailAlloc_2417_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
lean_object* v___x_2416_; 
lean_ctor_set_uint8(v___x_2415_, sizeof(void*)*13 + 11, v___x_1188_);
v___x_2416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2416_, 0, v___x_2415_);
return v___x_2416_;
}
}
}
}
else
{
lean_object* v___x_2419_; lean_object* v___y_2420_; uint8_t v___y_2421_; 
v___x_2419_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__27));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_2419_, v_optArg_x3f_922_);
v___y_2420_ = _res.v0;
v___y_2421_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_2421_ == 0)
{
lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; 
v___x_2422_ = lean_unsigned_to_nat(0u);
v___x_2423_ = lean_string_utf8_byte_size(v___y_2420_);
lean_inc(v___y_2420_);
v___x_2424_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2424_, 0, v___y_2420_);
lean_ctor_set(v___x_2424_, 1, v___x_2422_);
lean_ctor_set(v___x_2424_, 2, v___x_2423_);
v___x_2425_ = lean_string_slice_to_nat(v___x_2424_);
if (lean_obj_tag(v___x_2425_) == 1)
{
lean_object* v_val_2426_; lean_object* v___x_2428_; uint8_t v_isShared_2429_; uint8_t v_isSharedCheck_2481_; 
v_val_2426_ = lean_ctor_get(v___x_2425_, 0);
v_isSharedCheck_2481_ = !lean_is_exclusive(v___x_2425_);
if (v_isSharedCheck_2481_ == 0)
{
v___x_2428_ = v___x_2425_;
v_isShared_2429_ = v_isSharedCheck_2481_;
goto v_resetjp_2427_;
}
else
{
lean_inc(v_val_2426_);
lean_dec(v___x_2425_);
v___x_2428_ = lean_box(0);
v_isShared_2429_ = v_isSharedCheck_2481_;
goto v_resetjp_2427_;
}
v_resetjp_2427_:
{
lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; uint8_t v___x_2437_; 
v___x_2430_ = lean_unsigned_to_nat(4u);
v___x_2431_ = lean_unsigned_to_nat(2u);
v___x_2432_ = lean_nat_shiftr(v_val_2426_, v___x_2431_);
lean_dec(v_val_2426_);
v___x_2433_ = lean_nat_mul(v___x_2432_, v___x_2430_);
lean_dec(v___x_2432_);
v___x_2434_ = lean_unsigned_to_nat(1024u);
v___x_2435_ = lean_nat_mul(v___x_2433_, v___x_2434_);
lean_dec(v___x_2433_);
v___x_2436_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__28, &l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__28_once, _init_l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__28);
v___x_2437_ = lean_nat_dec_lt(v___x_2435_, v___x_2436_);
if (v___x_2437_ == 0)
{
lean_object* v___x_2438_; lean_object* v___y_2439_; uint8_t v___y_2440_; 
lean_dec(v___x_2435_);
lean_del_object(v___x_2428_);
lean_dec(v___y_2420_);
lean_dec_ref(v_opts_920_);
v___x_2438_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__29));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2438_);
v___y_2439_ = _res.v0;
v___y_2440_ = _res.v1;
}
lean_dec(v___y_2439_);
goto v___jp_961_;
}
else
{
size_t v___x_2441_; lean_object* v___x_2442_; lean_object* v_leanOpts_2443_; lean_object* v_forwardedArgs_2444_; uint8_t v_component_2445_; uint8_t v_printPrefix_2446_; uint8_t v_printLibDir_2447_; uint8_t v_useStdin_2448_; uint8_t v_onlyDeps_2449_; uint8_t v_onlySrcDeps_2450_; uint8_t v_depsJson_2451_; lean_object* v_opts_2452_; uint32_t v_trustLevel_2453_; uint32_t v_numThreads_2454_; lean_object* v_rootDir_x3f_2455_; lean_object* v_setupFileName_x3f_2456_; lean_object* v_oleanFileName_x3f_2457_; lean_object* v_ileanFileName_x3f_2458_; lean_object* v_cFileName_x3f_2459_; lean_object* v_bcFileName_x3f_2460_; uint8_t v_jsonOutput_2461_; lean_object* v_errorOnKinds_2462_; uint8_t v_printStats_2463_; uint8_t v_run_2464_; lean_object* v_incrSaveFileName_x3f_2465_; lean_object* v_incrLoadFileName_x3f_2466_; lean_object* v_incrHeaderSaveFileName_x3f_2467_; lean_object* v___x_2469_; uint8_t v_isShared_2470_; uint8_t v_isSharedCheck_2480_; 
v___x_2441_ = lean_usize_of_nat(v___x_2435_);
lean_dec(v___x_2435_);
v___x_2442_ = lean_internal_set_thread_stack_size(v___x_2441_);
v_leanOpts_2443_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_2444_ = lean_ctor_get(v_opts_920_, 1);
v_component_2445_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_2446_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_2447_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_2448_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_2449_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_2450_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_2451_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_2452_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_2453_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_2454_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_2455_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_2456_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_2457_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_2458_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_2459_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_2460_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_2461_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_2462_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_2463_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_2464_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_2465_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_2466_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_2467_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_2480_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_2480_ == 0)
{
v___x_2469_ = v_opts_920_;
v_isShared_2470_ = v_isSharedCheck_2480_;
goto v_resetjp_2468_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_2467_);
lean_inc(v_incrLoadFileName_x3f_2466_);
lean_inc(v_incrSaveFileName_x3f_2465_);
lean_inc(v_errorOnKinds_2462_);
lean_inc(v_bcFileName_x3f_2460_);
lean_inc(v_cFileName_x3f_2459_);
lean_inc(v_ileanFileName_x3f_2458_);
lean_inc(v_oleanFileName_x3f_2457_);
lean_inc(v_setupFileName_x3f_2456_);
lean_inc(v_rootDir_x3f_2455_);
lean_inc(v_opts_2452_);
lean_inc(v_forwardedArgs_2444_);
lean_inc(v_leanOpts_2443_);
lean_dec(v_opts_920_);
v___x_2469_ = lean_box(0);
v_isShared_2470_ = v_isSharedCheck_2480_;
goto v_resetjp_2468_;
}
v_resetjp_2468_:
{
lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2475_; 
v___x_2471_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__30));
v___x_2472_ = lean_string_append(v___x_2471_, v___y_2420_);
lean_dec(v___y_2420_);
v___x_2473_ = lean_array_push(v_forwardedArgs_2444_, v___x_2472_);
if (v_isShared_2470_ == 0)
{
lean_ctor_set(v___x_2469_, 1, v___x_2473_);
v___x_2475_ = v___x_2469_;
goto v_reusejp_2474_;
}
else
{
lean_object* v_reuseFailAlloc_2479_; 
v_reuseFailAlloc_2479_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_2479_, 0, v_leanOpts_2443_);
lean_ctor_set(v_reuseFailAlloc_2479_, 1, v___x_2473_);
lean_ctor_set(v_reuseFailAlloc_2479_, 2, v_opts_2452_);
lean_ctor_set(v_reuseFailAlloc_2479_, 3, v_rootDir_x3f_2455_);
lean_ctor_set(v_reuseFailAlloc_2479_, 4, v_setupFileName_x3f_2456_);
lean_ctor_set(v_reuseFailAlloc_2479_, 5, v_oleanFileName_x3f_2457_);
lean_ctor_set(v_reuseFailAlloc_2479_, 6, v_ileanFileName_x3f_2458_);
lean_ctor_set(v_reuseFailAlloc_2479_, 7, v_cFileName_x3f_2459_);
lean_ctor_set(v_reuseFailAlloc_2479_, 8, v_bcFileName_x3f_2460_);
lean_ctor_set(v_reuseFailAlloc_2479_, 9, v_errorOnKinds_2462_);
lean_ctor_set(v_reuseFailAlloc_2479_, 10, v_incrSaveFileName_x3f_2465_);
lean_ctor_set(v_reuseFailAlloc_2479_, 11, v_incrLoadFileName_x3f_2466_);
lean_ctor_set(v_reuseFailAlloc_2479_, 12, v_incrHeaderSaveFileName_x3f_2467_);
lean_ctor_set_uint8(v_reuseFailAlloc_2479_, sizeof(void*)*13 + 8, v_component_2445_);
lean_ctor_set_uint8(v_reuseFailAlloc_2479_, sizeof(void*)*13 + 9, v_printPrefix_2446_);
lean_ctor_set_uint8(v_reuseFailAlloc_2479_, sizeof(void*)*13 + 10, v_printLibDir_2447_);
lean_ctor_set_uint8(v_reuseFailAlloc_2479_, sizeof(void*)*13 + 11, v_useStdin_2448_);
lean_ctor_set_uint8(v_reuseFailAlloc_2479_, sizeof(void*)*13 + 12, v_onlyDeps_2449_);
lean_ctor_set_uint8(v_reuseFailAlloc_2479_, sizeof(void*)*13 + 13, v_onlySrcDeps_2450_);
lean_ctor_set_uint8(v_reuseFailAlloc_2479_, sizeof(void*)*13 + 14, v_depsJson_2451_);
lean_ctor_set_uint32(v_reuseFailAlloc_2479_, sizeof(void*)*13, v_trustLevel_2453_);
lean_ctor_set_uint32(v_reuseFailAlloc_2479_, sizeof(void*)*13 + 4, v_numThreads_2454_);
lean_ctor_set_uint8(v_reuseFailAlloc_2479_, sizeof(void*)*13 + 15, v_jsonOutput_2461_);
lean_ctor_set_uint8(v_reuseFailAlloc_2479_, sizeof(void*)*13 + 16, v_printStats_2463_);
lean_ctor_set_uint8(v_reuseFailAlloc_2479_, sizeof(void*)*13 + 17, v_run_2464_);
v___x_2475_ = v_reuseFailAlloc_2479_;
goto v_reusejp_2474_;
}
v_reusejp_2474_:
{
lean_object* v___x_2477_; 
if (v_isShared_2429_ == 0)
{
lean_ctor_set_tag(v___x_2428_, 0);
lean_ctor_set(v___x_2428_, 0, v___x_2475_);
v___x_2477_ = v___x_2428_;
goto v_reusejp_2476_;
}
else
{
lean_object* v_reuseFailAlloc_2478_; 
v_reuseFailAlloc_2478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2478_, 0, v___x_2475_);
v___x_2477_ = v_reuseFailAlloc_2478_;
goto v_reusejp_2476_;
}
v_reusejp_2476_:
{
return v___x_2477_;
}
}
}
}
}
}
else
{
lean_object* v___x_2482_; lean_object* v___y_2483_; uint8_t v___y_2484_; 
lean_dec(v___x_2425_);
lean_dec(v___y_2420_);
lean_dec_ref(v_opts_920_);
v___x_2482_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__31));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2482_);
v___y_2483_ = _res.v0;
v___y_2484_ = _res.v1;
}
lean_dec(v___y_2483_);
goto v___jp_958_;
}
}
else
{
lean_object* v___x_2489_; lean_object* v___y_2490_; uint8_t v___y_2491_; 
lean_dec_ref(v_opts_920_);
v___x_2489_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2489_);
v___y_2490_ = _res.v0;
v___y_2491_ = _res.v1;
}
lean_dec(v___y_2490_);
goto v___jp_2485_;
v___jp_2485_:
{
lean_object* v___x_2486_; lean_object* v___y_2487_; uint8_t v___y_2488_; 
v___x_2486_ = lean_io_error_to_string(v___y_2420_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2486_);
v___y_2487_ = _res.v0;
v___y_2488_ = _res.v1;
}
lean_dec(v___y_2487_);
goto v___jp_967_;
}
}
}
}
else
{
lean_object* v___x_2492_; lean_object* v___y_2493_; uint8_t v___y_2494_; 
v___x_2492_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__32));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_2492_, v_optArg_x3f_922_);
v___y_2493_ = _res.v0;
v___y_2494_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_2494_ == 0)
{
lean_object* v_leanOpts_2495_; lean_object* v_forwardedArgs_2496_; uint8_t v_component_2497_; uint8_t v_printPrefix_2498_; uint8_t v_printLibDir_2499_; uint8_t v_useStdin_2500_; uint8_t v_onlyDeps_2501_; uint8_t v_onlySrcDeps_2502_; uint8_t v_depsJson_2503_; lean_object* v_opts_2504_; uint32_t v_trustLevel_2505_; uint32_t v_numThreads_2506_; lean_object* v_rootDir_x3f_2507_; lean_object* v_setupFileName_x3f_2508_; lean_object* v_oleanFileName_x3f_2509_; lean_object* v_ileanFileName_x3f_2510_; lean_object* v_cFileName_x3f_2511_; uint8_t v_jsonOutput_2512_; lean_object* v_errorOnKinds_2513_; uint8_t v_printStats_2514_; uint8_t v_run_2515_; lean_object* v_incrSaveFileName_x3f_2516_; lean_object* v_incrLoadFileName_x3f_2517_; lean_object* v_incrHeaderSaveFileName_x3f_2518_; lean_object* v___x_2520_; uint8_t v_isShared_2521_; uint8_t v_isSharedCheck_2527_; 
v_leanOpts_2495_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_2496_ = lean_ctor_get(v_opts_920_, 1);
v_component_2497_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_2498_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_2499_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_2500_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_2501_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_2502_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_2503_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_2504_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_2505_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_2506_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_2507_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_2508_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_2509_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_2510_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_2511_ = lean_ctor_get(v_opts_920_, 7);
v_jsonOutput_2512_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_2513_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_2514_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_2515_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_2516_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_2517_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_2518_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_2527_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_2527_ == 0)
{
lean_object* v_unused_2528_; 
v_unused_2528_ = lean_ctor_get(v_opts_920_, 8);
lean_dec(v_unused_2528_);
v___x_2520_ = v_opts_920_;
v_isShared_2521_ = v_isSharedCheck_2527_;
goto v_resetjp_2519_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_2518_);
lean_inc(v_incrLoadFileName_x3f_2517_);
lean_inc(v_incrSaveFileName_x3f_2516_);
lean_inc(v_errorOnKinds_2513_);
lean_inc(v_cFileName_x3f_2511_);
lean_inc(v_ileanFileName_x3f_2510_);
lean_inc(v_oleanFileName_x3f_2509_);
lean_inc(v_setupFileName_x3f_2508_);
lean_inc(v_rootDir_x3f_2507_);
lean_inc(v_opts_2504_);
lean_inc(v_forwardedArgs_2496_);
lean_inc(v_leanOpts_2495_);
lean_dec(v_opts_920_);
v___x_2520_ = lean_box(0);
v_isShared_2521_ = v_isSharedCheck_2527_;
goto v_resetjp_2519_;
}
v_resetjp_2519_:
{
lean_object* v___x_2522_; lean_object* v___x_2524_; 
v___x_2522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2522_, 0, v___y_2493_);
if (v_isShared_2521_ == 0)
{
lean_ctor_set(v___x_2520_, 8, v___x_2522_);
v___x_2524_ = v___x_2520_;
goto v_reusejp_2523_;
}
else
{
lean_object* v_reuseFailAlloc_2526_; 
v_reuseFailAlloc_2526_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_2526_, 0, v_leanOpts_2495_);
lean_ctor_set(v_reuseFailAlloc_2526_, 1, v_forwardedArgs_2496_);
lean_ctor_set(v_reuseFailAlloc_2526_, 2, v_opts_2504_);
lean_ctor_set(v_reuseFailAlloc_2526_, 3, v_rootDir_x3f_2507_);
lean_ctor_set(v_reuseFailAlloc_2526_, 4, v_setupFileName_x3f_2508_);
lean_ctor_set(v_reuseFailAlloc_2526_, 5, v_oleanFileName_x3f_2509_);
lean_ctor_set(v_reuseFailAlloc_2526_, 6, v_ileanFileName_x3f_2510_);
lean_ctor_set(v_reuseFailAlloc_2526_, 7, v_cFileName_x3f_2511_);
lean_ctor_set(v_reuseFailAlloc_2526_, 8, v___x_2522_);
lean_ctor_set(v_reuseFailAlloc_2526_, 9, v_errorOnKinds_2513_);
lean_ctor_set(v_reuseFailAlloc_2526_, 10, v_incrSaveFileName_x3f_2516_);
lean_ctor_set(v_reuseFailAlloc_2526_, 11, v_incrLoadFileName_x3f_2517_);
lean_ctor_set(v_reuseFailAlloc_2526_, 12, v_incrHeaderSaveFileName_x3f_2518_);
lean_ctor_set_uint8(v_reuseFailAlloc_2526_, sizeof(void*)*13 + 8, v_component_2497_);
lean_ctor_set_uint8(v_reuseFailAlloc_2526_, sizeof(void*)*13 + 9, v_printPrefix_2498_);
lean_ctor_set_uint8(v_reuseFailAlloc_2526_, sizeof(void*)*13 + 10, v_printLibDir_2499_);
lean_ctor_set_uint8(v_reuseFailAlloc_2526_, sizeof(void*)*13 + 11, v_useStdin_2500_);
lean_ctor_set_uint8(v_reuseFailAlloc_2526_, sizeof(void*)*13 + 12, v_onlyDeps_2501_);
lean_ctor_set_uint8(v_reuseFailAlloc_2526_, sizeof(void*)*13 + 13, v_onlySrcDeps_2502_);
lean_ctor_set_uint8(v_reuseFailAlloc_2526_, sizeof(void*)*13 + 14, v_depsJson_2503_);
lean_ctor_set_uint32(v_reuseFailAlloc_2526_, sizeof(void*)*13, v_trustLevel_2505_);
lean_ctor_set_uint32(v_reuseFailAlloc_2526_, sizeof(void*)*13 + 4, v_numThreads_2506_);
lean_ctor_set_uint8(v_reuseFailAlloc_2526_, sizeof(void*)*13 + 15, v_jsonOutput_2512_);
lean_ctor_set_uint8(v_reuseFailAlloc_2526_, sizeof(void*)*13 + 16, v_printStats_2514_);
lean_ctor_set_uint8(v_reuseFailAlloc_2526_, sizeof(void*)*13 + 17, v_run_2515_);
v___x_2524_ = v_reuseFailAlloc_2526_;
goto v_reusejp_2523_;
}
v_reusejp_2523_:
{
lean_object* v___x_2525_; 
v___x_2525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2525_, 0, v___x_2524_);
return v___x_2525_;
}
}
}
else
{
lean_object* v___x_2533_; lean_object* v___y_2534_; uint8_t v___y_2535_; 
lean_dec_ref(v_opts_920_);
v___x_2533_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2533_);
v___y_2534_ = _res.v0;
v___y_2535_ = _res.v1;
}
lean_dec(v___y_2534_);
goto v___jp_2529_;
v___jp_2529_:
{
lean_object* v___x_2530_; lean_object* v___y_2531_; uint8_t v___y_2532_; 
v___x_2530_ = lean_io_error_to_string(v___y_2493_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2530_);
v___y_2531_ = _res.v0;
v___y_2532_ = _res.v1;
}
lean_dec(v___y_2531_);
goto v___jp_1142_;
}
}
}
}
else
{
lean_object* v___x_2536_; lean_object* v___y_2537_; uint8_t v___y_2538_; 
v___x_2536_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__33));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_2536_, v_optArg_x3f_922_);
v___y_2537_ = _res.v0;
v___y_2538_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_2538_ == 0)
{
lean_object* v_leanOpts_2539_; lean_object* v_forwardedArgs_2540_; uint8_t v_component_2541_; uint8_t v_printPrefix_2542_; uint8_t v_printLibDir_2543_; uint8_t v_useStdin_2544_; uint8_t v_onlyDeps_2545_; uint8_t v_onlySrcDeps_2546_; uint8_t v_depsJson_2547_; lean_object* v_opts_2548_; uint32_t v_trustLevel_2549_; uint32_t v_numThreads_2550_; lean_object* v_rootDir_x3f_2551_; lean_object* v_setupFileName_x3f_2552_; lean_object* v_oleanFileName_x3f_2553_; lean_object* v_ileanFileName_x3f_2554_; lean_object* v_bcFileName_x3f_2555_; uint8_t v_jsonOutput_2556_; lean_object* v_errorOnKinds_2557_; uint8_t v_printStats_2558_; uint8_t v_run_2559_; lean_object* v_incrSaveFileName_x3f_2560_; lean_object* v_incrLoadFileName_x3f_2561_; lean_object* v_incrHeaderSaveFileName_x3f_2562_; lean_object* v___x_2564_; uint8_t v_isShared_2565_; uint8_t v_isSharedCheck_2571_; 
v_leanOpts_2539_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_2540_ = lean_ctor_get(v_opts_920_, 1);
v_component_2541_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_2542_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_2543_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_2544_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_2545_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_2546_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_2547_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_2548_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_2549_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_numThreads_2550_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13 + 4);
v_rootDir_x3f_2551_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_2552_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_2553_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_2554_ = lean_ctor_get(v_opts_920_, 6);
v_bcFileName_x3f_2555_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_2556_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_2557_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_2558_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_2559_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_2560_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_2561_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_2562_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_2571_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_2571_ == 0)
{
lean_object* v_unused_2572_; 
v_unused_2572_ = lean_ctor_get(v_opts_920_, 7);
lean_dec(v_unused_2572_);
v___x_2564_ = v_opts_920_;
v_isShared_2565_ = v_isSharedCheck_2571_;
goto v_resetjp_2563_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_2562_);
lean_inc(v_incrLoadFileName_x3f_2561_);
lean_inc(v_incrSaveFileName_x3f_2560_);
lean_inc(v_errorOnKinds_2557_);
lean_inc(v_bcFileName_x3f_2555_);
lean_inc(v_ileanFileName_x3f_2554_);
lean_inc(v_oleanFileName_x3f_2553_);
lean_inc(v_setupFileName_x3f_2552_);
lean_inc(v_rootDir_x3f_2551_);
lean_inc(v_opts_2548_);
lean_inc(v_forwardedArgs_2540_);
lean_inc(v_leanOpts_2539_);
lean_dec(v_opts_920_);
v___x_2564_ = lean_box(0);
v_isShared_2565_ = v_isSharedCheck_2571_;
goto v_resetjp_2563_;
}
v_resetjp_2563_:
{
lean_object* v___x_2566_; lean_object* v___x_2568_; 
v___x_2566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2566_, 0, v___y_2537_);
if (v_isShared_2565_ == 0)
{
lean_ctor_set(v___x_2564_, 7, v___x_2566_);
v___x_2568_ = v___x_2564_;
goto v_reusejp_2567_;
}
else
{
lean_object* v_reuseFailAlloc_2570_; 
v_reuseFailAlloc_2570_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_2570_, 0, v_leanOpts_2539_);
lean_ctor_set(v_reuseFailAlloc_2570_, 1, v_forwardedArgs_2540_);
lean_ctor_set(v_reuseFailAlloc_2570_, 2, v_opts_2548_);
lean_ctor_set(v_reuseFailAlloc_2570_, 3, v_rootDir_x3f_2551_);
lean_ctor_set(v_reuseFailAlloc_2570_, 4, v_setupFileName_x3f_2552_);
lean_ctor_set(v_reuseFailAlloc_2570_, 5, v_oleanFileName_x3f_2553_);
lean_ctor_set(v_reuseFailAlloc_2570_, 6, v_ileanFileName_x3f_2554_);
lean_ctor_set(v_reuseFailAlloc_2570_, 7, v___x_2566_);
lean_ctor_set(v_reuseFailAlloc_2570_, 8, v_bcFileName_x3f_2555_);
lean_ctor_set(v_reuseFailAlloc_2570_, 9, v_errorOnKinds_2557_);
lean_ctor_set(v_reuseFailAlloc_2570_, 10, v_incrSaveFileName_x3f_2560_);
lean_ctor_set(v_reuseFailAlloc_2570_, 11, v_incrLoadFileName_x3f_2561_);
lean_ctor_set(v_reuseFailAlloc_2570_, 12, v_incrHeaderSaveFileName_x3f_2562_);
lean_ctor_set_uint8(v_reuseFailAlloc_2570_, sizeof(void*)*13 + 8, v_component_2541_);
lean_ctor_set_uint8(v_reuseFailAlloc_2570_, sizeof(void*)*13 + 9, v_printPrefix_2542_);
lean_ctor_set_uint8(v_reuseFailAlloc_2570_, sizeof(void*)*13 + 10, v_printLibDir_2543_);
lean_ctor_set_uint8(v_reuseFailAlloc_2570_, sizeof(void*)*13 + 11, v_useStdin_2544_);
lean_ctor_set_uint8(v_reuseFailAlloc_2570_, sizeof(void*)*13 + 12, v_onlyDeps_2545_);
lean_ctor_set_uint8(v_reuseFailAlloc_2570_, sizeof(void*)*13 + 13, v_onlySrcDeps_2546_);
lean_ctor_set_uint8(v_reuseFailAlloc_2570_, sizeof(void*)*13 + 14, v_depsJson_2547_);
lean_ctor_set_uint32(v_reuseFailAlloc_2570_, sizeof(void*)*13, v_trustLevel_2549_);
lean_ctor_set_uint32(v_reuseFailAlloc_2570_, sizeof(void*)*13 + 4, v_numThreads_2550_);
lean_ctor_set_uint8(v_reuseFailAlloc_2570_, sizeof(void*)*13 + 15, v_jsonOutput_2556_);
lean_ctor_set_uint8(v_reuseFailAlloc_2570_, sizeof(void*)*13 + 16, v_printStats_2558_);
lean_ctor_set_uint8(v_reuseFailAlloc_2570_, sizeof(void*)*13 + 17, v_run_2559_);
v___x_2568_ = v_reuseFailAlloc_2570_;
goto v_reusejp_2567_;
}
v_reusejp_2567_:
{
lean_object* v___x_2569_; 
v___x_2569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2569_, 0, v___x_2568_);
return v___x_2569_;
}
}
}
else
{
lean_object* v___x_2577_; lean_object* v___y_2578_; uint8_t v___y_2579_; 
lean_dec_ref(v_opts_920_);
v___x_2577_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2577_);
v___y_2578_ = _res.v0;
v___y_2579_ = _res.v1;
}
lean_dec(v___y_2578_);
goto v___jp_2573_;
v___jp_2573_:
{
lean_object* v___x_2574_; lean_object* v___y_2575_; uint8_t v___y_2576_; 
v___x_2574_ = lean_io_error_to_string(v___y_2537_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2574_);
v___y_2575_ = _res.v0;
v___y_2576_ = _res.v1;
}
lean_dec(v___y_2575_);
goto v___jp_954_;
}
}
}
}
else
{
lean_object* v___x_2580_; lean_object* v___y_2581_; uint8_t v___y_2582_; 
lean_dec(v_optArg_x3f_922_);
lean_dec_ref(v_opts_920_);
v___x_2580_ = l___private_Lean_Shell_0__Lean_featuresString;
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(v___x_2580_);
v___y_2581_ = _res.v0;
v___y_2582_ = _res.v1;
}
if (v___y_2582_ == 0)
{
lean_object* v___x_2583_; lean_object* v___x_2584_; 
lean_dec(v___y_2581_);
v___x_2583_ = l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1;
v___x_2584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2584_, 0, v___x_2583_);
return v___x_2584_;
}
else
{
lean_object* v___x_2589_; lean_object* v___y_2590_; uint8_t v___y_2591_; 
v___x_2589_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2589_);
v___y_2590_ = _res.v0;
v___y_2591_ = _res.v1;
}
lean_dec(v___y_2590_);
goto v___jp_2585_;
v___jp_2585_:
{
lean_object* v___x_2586_; lean_object* v___y_2587_; uint8_t v___y_2588_; 
v___x_2586_ = lean_io_error_to_string(v___y_2581_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2586_);
v___y_2587_ = _res.v0;
v___y_2588_ = _res.v1;
}
lean_dec(v___y_2587_);
goto v___jp_1149_;
}
}
}
}
else
{
lean_object* v___y_2592_; uint8_t v___y_2593_; 
lean_dec(v_optArg_x3f_922_);
lean_dec_ref(v_opts_920_);
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_displayHelp(v___x_1176_);
v___y_2592_ = _res.v0;
v___y_2593_ = _res.v1;
}
if (v___y_2593_ == 0)
{
lean_object* v___x_2594_; lean_object* v___x_2595_; 
lean_dec(v___y_2592_);
v___x_2594_ = l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1;
v___x_2595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2595_, 0, v___x_2594_);
return v___x_2595_;
}
else
{
lean_object* v___x_2600_; lean_object* v___y_2601_; uint8_t v___y_2602_; 
v___x_2600_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2600_);
v___y_2601_ = _res.v0;
v___y_2602_ = _res.v1;
}
lean_dec(v___y_2601_);
goto v___jp_2596_;
v___jp_2596_:
{
lean_object* v___x_2597_; lean_object* v___y_2598_; uint8_t v___y_2599_; 
v___x_2597_ = lean_io_error_to_string(v___y_2592_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2597_);
v___y_2598_ = _res.v0;
v___y_2599_ = _res.v1;
}
lean_dec(v___y_2598_);
goto v___jp_947_;
}
}
}
}
else
{
lean_object* v___x_2603_; lean_object* v___y_2604_; uint8_t v___y_2605_; 
lean_dec(v_optArg_x3f_922_);
lean_dec_ref(v_opts_920_);
v___x_2603_ = l_Lean_githash;
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(v___x_2603_);
v___y_2604_ = _res.v0;
v___y_2605_ = _res.v1;
}
if (v___y_2605_ == 0)
{
lean_object* v___x_2606_; lean_object* v___x_2607_; 
lean_dec(v___y_2604_);
v___x_2606_ = l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1;
v___x_2607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2607_, 0, v___x_2606_);
return v___x_2607_;
}
else
{
lean_object* v___x_2612_; lean_object* v___y_2613_; uint8_t v___y_2614_; 
v___x_2612_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2612_);
v___y_2613_ = _res.v0;
v___y_2614_ = _res.v1;
}
lean_dec(v___y_2613_);
goto v___jp_2608_;
v___jp_2608_:
{
lean_object* v___x_2609_; lean_object* v___y_2610_; uint8_t v___y_2611_; 
v___x_2609_ = lean_io_error_to_string(v___y_2604_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2609_);
v___y_2610_ = _res.v0;
v___y_2611_ = _res.v1;
}
lean_dec(v___y_2610_);
goto v___jp_1156_;
}
}
}
}
else
{
lean_object* v___x_2615_; lean_object* v___y_2616_; uint8_t v___y_2617_; 
lean_dec(v_optArg_x3f_922_);
lean_dec_ref(v_opts_920_);
v___x_2615_ = l___private_Lean_Shell_0__Lean_shortVersionString;
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(v___x_2615_);
v___y_2616_ = _res.v0;
v___y_2617_ = _res.v1;
}
if (v___y_2617_ == 0)
{
lean_object* v___x_2618_; lean_object* v___x_2619_; 
lean_dec(v___y_2616_);
v___x_2618_ = l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1;
v___x_2619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2619_, 0, v___x_2618_);
return v___x_2619_;
}
else
{
lean_object* v___x_2624_; lean_object* v___y_2625_; uint8_t v___y_2626_; 
v___x_2624_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2624_);
v___y_2625_ = _res.v0;
v___y_2626_ = _res.v1;
}
lean_dec(v___y_2625_);
goto v___jp_2620_;
v___jp_2620_:
{
lean_object* v___x_2621_; lean_object* v___y_2622_; uint8_t v___y_2623_; 
v___x_2621_ = lean_io_error_to_string(v___y_2616_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2621_);
v___y_2622_ = _res.v0;
v___y_2623_ = _res.v1;
}
lean_dec(v___y_2622_);
goto v___jp_940_;
}
}
}
}
else
{
lean_object* v___x_2627_; lean_object* v___y_2628_; uint8_t v___y_2629_; 
lean_dec(v_optArg_x3f_922_);
lean_dec_ref(v_opts_920_);
v___x_2627_ = l___private_Lean_Shell_0__Lean_versionHeader;
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(v___x_2627_);
v___y_2628_ = _res.v0;
v___y_2629_ = _res.v1;
}
if (v___y_2629_ == 0)
{
lean_object* v___x_2630_; lean_object* v___x_2631_; 
lean_dec(v___y_2628_);
v___x_2630_ = l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1;
v___x_2631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2631_, 0, v___x_2630_);
return v___x_2631_;
}
else
{
lean_object* v___x_2636_; lean_object* v___y_2637_; uint8_t v___y_2638_; 
v___x_2636_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2636_);
v___y_2637_ = _res.v0;
v___y_2638_ = _res.v1;
}
lean_dec(v___y_2637_);
goto v___jp_2632_;
v___jp_2632_:
{
lean_object* v___x_2633_; lean_object* v___y_2634_; uint8_t v___y_2635_; 
v___x_2633_ = lean_io_error_to_string(v___y_2628_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2633_);
v___y_2634_ = _res.v0;
v___y_2635_ = _res.v1;
}
lean_dec(v___y_2634_);
goto v___jp_1163_;
}
}
}
}
else
{
lean_object* v___x_2639_; lean_object* v___y_2640_; uint8_t v___y_2641_; 
v___x_2639_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__34));
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_checkOptArg(v___x_2639_, v_optArg_x3f_922_);
v___y_2640_ = _res.v0;
v___y_2641_ = _res.v1;
}
lean_dec(v_optArg_x3f_922_);
if (v___y_2641_ == 0)
{
lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; 
v___x_2642_ = lean_unsigned_to_nat(0u);
v___x_2643_ = lean_string_utf8_byte_size(v___y_2640_);
lean_inc(v___y_2640_);
v___x_2644_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2644_, 0, v___y_2640_);
lean_ctor_set(v___x_2644_, 1, v___x_2642_);
lean_ctor_set(v___x_2644_, 2, v___x_2643_);
v___x_2645_ = lean_string_slice_to_nat(v___x_2644_);
if (lean_obj_tag(v___x_2645_) == 1)
{
lean_object* v_val_2646_; lean_object* v___x_2648_; uint8_t v_isShared_2649_; uint8_t v_isSharedCheck_2693_; 
v_val_2646_ = lean_ctor_get(v___x_2645_, 0);
v_isSharedCheck_2693_ = !lean_is_exclusive(v___x_2645_);
if (v_isSharedCheck_2693_ == 0)
{
v___x_2648_ = v___x_2645_;
v_isShared_2649_ = v_isSharedCheck_2693_;
goto v_resetjp_2647_;
}
else
{
lean_inc(v_val_2646_);
lean_dec(v___x_2645_);
v___x_2648_ = lean_box(0);
v_isShared_2649_ = v_isSharedCheck_2693_;
goto v_resetjp_2647_;
}
v_resetjp_2647_:
{
lean_object* v___x_2650_; uint8_t v___x_2651_; 
v___x_2650_ = lean_uint64_to_nat(4294967296ULL);
v___x_2651_ = lean_nat_dec_lt(v_val_2646_, v___x_2650_);
lean_dec(v___x_2650_);
if (v___x_2651_ == 0)
{
lean_object* v___x_2652_; lean_object* v___y_2653_; uint8_t v___y_2654_; 
lean_del_object(v___x_2648_);
lean_dec(v_val_2646_);
lean_dec(v___y_2640_);
lean_dec_ref(v_opts_920_);
v___x_2652_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__35));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2652_);
v___y_2653_ = _res.v0;
v___y_2654_ = _res.v1;
}
lean_dec(v___y_2653_);
goto v___jp_927_;
}
else
{
lean_object* v_leanOpts_2655_; lean_object* v_forwardedArgs_2656_; uint8_t v_component_2657_; uint8_t v_printPrefix_2658_; uint8_t v_printLibDir_2659_; uint8_t v_useStdin_2660_; uint8_t v_onlyDeps_2661_; uint8_t v_onlySrcDeps_2662_; uint8_t v_depsJson_2663_; lean_object* v_opts_2664_; uint32_t v_trustLevel_2665_; lean_object* v_rootDir_x3f_2666_; lean_object* v_setupFileName_x3f_2667_; lean_object* v_oleanFileName_x3f_2668_; lean_object* v_ileanFileName_x3f_2669_; lean_object* v_cFileName_x3f_2670_; lean_object* v_bcFileName_x3f_2671_; uint8_t v_jsonOutput_2672_; lean_object* v_errorOnKinds_2673_; uint8_t v_printStats_2674_; uint8_t v_run_2675_; lean_object* v_incrSaveFileName_x3f_2676_; lean_object* v_incrLoadFileName_x3f_2677_; lean_object* v_incrHeaderSaveFileName_x3f_2678_; lean_object* v___x_2680_; uint8_t v_isShared_2681_; uint8_t v_isSharedCheck_2692_; 
v_leanOpts_2655_ = lean_ctor_get(v_opts_920_, 0);
v_forwardedArgs_2656_ = lean_ctor_get(v_opts_920_, 1);
v_component_2657_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 8);
v_printPrefix_2658_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 9);
v_printLibDir_2659_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 10);
v_useStdin_2660_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 11);
v_onlyDeps_2661_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 12);
v_onlySrcDeps_2662_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 13);
v_depsJson_2663_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 14);
v_opts_2664_ = lean_ctor_get(v_opts_920_, 2);
v_trustLevel_2665_ = lean_ctor_get_uint32(v_opts_920_, sizeof(void*)*13);
v_rootDir_x3f_2666_ = lean_ctor_get(v_opts_920_, 3);
v_setupFileName_x3f_2667_ = lean_ctor_get(v_opts_920_, 4);
v_oleanFileName_x3f_2668_ = lean_ctor_get(v_opts_920_, 5);
v_ileanFileName_x3f_2669_ = lean_ctor_get(v_opts_920_, 6);
v_cFileName_x3f_2670_ = lean_ctor_get(v_opts_920_, 7);
v_bcFileName_x3f_2671_ = lean_ctor_get(v_opts_920_, 8);
v_jsonOutput_2672_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 15);
v_errorOnKinds_2673_ = lean_ctor_get(v_opts_920_, 9);
v_printStats_2674_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 16);
v_run_2675_ = lean_ctor_get_uint8(v_opts_920_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_2676_ = lean_ctor_get(v_opts_920_, 10);
v_incrLoadFileName_x3f_2677_ = lean_ctor_get(v_opts_920_, 11);
v_incrHeaderSaveFileName_x3f_2678_ = lean_ctor_get(v_opts_920_, 12);
v_isSharedCheck_2692_ = !lean_is_exclusive(v_opts_920_);
if (v_isSharedCheck_2692_ == 0)
{
v___x_2680_ = v_opts_920_;
v_isShared_2681_ = v_isSharedCheck_2692_;
goto v_resetjp_2679_;
}
else
{
lean_inc(v_incrHeaderSaveFileName_x3f_2678_);
lean_inc(v_incrLoadFileName_x3f_2677_);
lean_inc(v_incrSaveFileName_x3f_2676_);
lean_inc(v_errorOnKinds_2673_);
lean_inc(v_bcFileName_x3f_2671_);
lean_inc(v_cFileName_x3f_2670_);
lean_inc(v_ileanFileName_x3f_2669_);
lean_inc(v_oleanFileName_x3f_2668_);
lean_inc(v_setupFileName_x3f_2667_);
lean_inc(v_rootDir_x3f_2666_);
lean_inc(v_opts_2664_);
lean_inc(v_forwardedArgs_2656_);
lean_inc(v_leanOpts_2655_);
lean_dec(v_opts_920_);
v___x_2680_ = lean_box(0);
v_isShared_2681_ = v_isSharedCheck_2692_;
goto v_resetjp_2679_;
}
v_resetjp_2679_:
{
uint32_t v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2687_; 
v___x_2682_ = lean_uint32_of_nat(v_val_2646_);
lean_dec(v_val_2646_);
v___x_2683_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__36));
v___x_2684_ = lean_string_append(v___x_2683_, v___y_2640_);
lean_dec(v___y_2640_);
v___x_2685_ = lean_array_push(v_forwardedArgs_2656_, v___x_2684_);
if (v_isShared_2681_ == 0)
{
lean_ctor_set(v___x_2680_, 1, v___x_2685_);
v___x_2687_ = v___x_2680_;
goto v_reusejp_2686_;
}
else
{
lean_object* v_reuseFailAlloc_2691_; 
v_reuseFailAlloc_2691_ = lean_alloc_ctor(0, 13, 18);
lean_ctor_set(v_reuseFailAlloc_2691_, 0, v_leanOpts_2655_);
lean_ctor_set(v_reuseFailAlloc_2691_, 1, v___x_2685_);
lean_ctor_set(v_reuseFailAlloc_2691_, 2, v_opts_2664_);
lean_ctor_set(v_reuseFailAlloc_2691_, 3, v_rootDir_x3f_2666_);
lean_ctor_set(v_reuseFailAlloc_2691_, 4, v_setupFileName_x3f_2667_);
lean_ctor_set(v_reuseFailAlloc_2691_, 5, v_oleanFileName_x3f_2668_);
lean_ctor_set(v_reuseFailAlloc_2691_, 6, v_ileanFileName_x3f_2669_);
lean_ctor_set(v_reuseFailAlloc_2691_, 7, v_cFileName_x3f_2670_);
lean_ctor_set(v_reuseFailAlloc_2691_, 8, v_bcFileName_x3f_2671_);
lean_ctor_set(v_reuseFailAlloc_2691_, 9, v_errorOnKinds_2673_);
lean_ctor_set(v_reuseFailAlloc_2691_, 10, v_incrSaveFileName_x3f_2676_);
lean_ctor_set(v_reuseFailAlloc_2691_, 11, v_incrLoadFileName_x3f_2677_);
lean_ctor_set(v_reuseFailAlloc_2691_, 12, v_incrHeaderSaveFileName_x3f_2678_);
lean_ctor_set_uint8(v_reuseFailAlloc_2691_, sizeof(void*)*13 + 8, v_component_2657_);
lean_ctor_set_uint8(v_reuseFailAlloc_2691_, sizeof(void*)*13 + 9, v_printPrefix_2658_);
lean_ctor_set_uint8(v_reuseFailAlloc_2691_, sizeof(void*)*13 + 10, v_printLibDir_2659_);
lean_ctor_set_uint8(v_reuseFailAlloc_2691_, sizeof(void*)*13 + 11, v_useStdin_2660_);
lean_ctor_set_uint8(v_reuseFailAlloc_2691_, sizeof(void*)*13 + 12, v_onlyDeps_2661_);
lean_ctor_set_uint8(v_reuseFailAlloc_2691_, sizeof(void*)*13 + 13, v_onlySrcDeps_2662_);
lean_ctor_set_uint8(v_reuseFailAlloc_2691_, sizeof(void*)*13 + 14, v_depsJson_2663_);
lean_ctor_set_uint32(v_reuseFailAlloc_2691_, sizeof(void*)*13, v_trustLevel_2665_);
lean_ctor_set_uint8(v_reuseFailAlloc_2691_, sizeof(void*)*13 + 15, v_jsonOutput_2672_);
lean_ctor_set_uint8(v_reuseFailAlloc_2691_, sizeof(void*)*13 + 16, v_printStats_2674_);
lean_ctor_set_uint8(v_reuseFailAlloc_2691_, sizeof(void*)*13 + 17, v_run_2675_);
v___x_2687_ = v_reuseFailAlloc_2691_;
goto v_reusejp_2686_;
}
v_reusejp_2686_:
{
lean_object* v___x_2689_; 
lean_ctor_set_uint32(v___x_2687_, sizeof(void*)*13 + 4, v___x_2682_);
if (v_isShared_2649_ == 0)
{
lean_ctor_set_tag(v___x_2648_, 0);
lean_ctor_set(v___x_2648_, 0, v___x_2687_);
v___x_2689_ = v___x_2648_;
goto v_reusejp_2688_;
}
else
{
lean_object* v_reuseFailAlloc_2690_; 
v_reuseFailAlloc_2690_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2690_, 0, v___x_2687_);
v___x_2689_ = v_reuseFailAlloc_2690_;
goto v_reusejp_2688_;
}
v_reusejp_2688_:
{
return v___x_2689_;
}
}
}
}
}
}
else
{
lean_object* v___x_2694_; lean_object* v___y_2695_; uint8_t v___y_2696_; 
lean_dec(v___x_2645_);
lean_dec(v___y_2640_);
lean_dec_ref(v_opts_920_);
v___x_2694_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__37));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2694_);
v___y_2695_ = _res.v0;
v___y_2696_ = _res.v1;
}
lean_dec(v___y_2695_);
goto v___jp_924_;
}
}
else
{
lean_object* v___x_2701_; lean_object* v___y_2702_; uint8_t v___y_2703_; 
lean_dec_ref(v_opts_920_);
v___x_2701_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2701_);
v___y_2702_ = _res.v0;
v___y_2703_ = _res.v1;
}
lean_dec(v___y_2702_);
goto v___jp_2697_;
v___jp_2697_:
{
lean_object* v___x_2698_; lean_object* v___y_2699_; uint8_t v___y_2700_; 
v___x_2698_ = lean_io_error_to_string(v___y_2640_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_2698_);
v___y_2699_ = _res.v0;
v___y_2700_ = _res.v1;
}
lean_dec(v___y_2699_);
goto v___jp_933_;
}
}
}
}
else
{
lean_object* v___x_2704_; lean_object* v___x_2705_; 
lean_dec(v_optArg_x3f_922_);
v___x_2704_ = lean_internal_set_exit_on_panic(v___x_1168_);
v___x_2705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2705_, 0, v_opts_920_);
return v___x_2705_;
}
v___jp_924_:
{
lean_object* v___x_925_; lean_object* v___x_926_; 
v___x_925_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_926_, 0, v___x_925_);
return v___x_926_;
}
v___jp_927_:
{
lean_object* v___x_928_; lean_object* v___x_929_; 
v___x_928_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_929_, 0, v___x_928_);
return v___x_929_;
}
v___jp_930_:
{
lean_object* v___x_931_; lean_object* v___x_932_; 
v___x_931_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_932_, 0, v___x_931_);
return v___x_932_;
}
v___jp_933_:
{
lean_object* v___x_934_; lean_object* v___y_935_; uint8_t v___y_936_; 
v___x_934_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_934_);
v___y_935_ = _res.v0;
v___y_936_ = _res.v1;
}
lean_dec(v___y_935_);
goto v___jp_930_;
}
v___jp_937_:
{
lean_object* v___x_938_; lean_object* v___x_939_; 
v___x_938_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_939_, 0, v___x_938_);
return v___x_939_;
}
v___jp_940_:
{
lean_object* v___x_941_; lean_object* v___y_942_; uint8_t v___y_943_; 
v___x_941_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_941_);
v___y_942_ = _res.v0;
v___y_943_ = _res.v1;
}
lean_dec(v___y_942_);
goto v___jp_937_;
}
v___jp_944_:
{
lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_945_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_946_, 0, v___x_945_);
return v___x_946_;
}
v___jp_947_:
{
lean_object* v___x_948_; lean_object* v___y_949_; uint8_t v___y_950_; 
v___x_948_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_948_);
v___y_949_ = _res.v0;
v___y_950_ = _res.v1;
}
lean_dec(v___y_949_);
goto v___jp_944_;
}
v___jp_951_:
{
lean_object* v___x_952_; lean_object* v___x_953_; 
v___x_952_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_953_, 0, v___x_952_);
return v___x_953_;
}
v___jp_954_:
{
lean_object* v___x_955_; lean_object* v___y_956_; uint8_t v___y_957_; 
v___x_955_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_955_);
v___y_956_ = _res.v0;
v___y_957_ = _res.v1;
}
lean_dec(v___y_956_);
goto v___jp_951_;
}
v___jp_958_:
{
lean_object* v___x_959_; lean_object* v___x_960_; 
v___x_959_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_960_, 0, v___x_959_);
return v___x_960_;
}
v___jp_961_:
{
lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_962_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_963_, 0, v___x_962_);
return v___x_963_;
}
v___jp_964_:
{
lean_object* v___x_965_; lean_object* v___x_966_; 
v___x_965_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_966_, 0, v___x_965_);
return v___x_966_;
}
v___jp_967_:
{
lean_object* v___x_968_; lean_object* v___y_969_; uint8_t v___y_970_; 
v___x_968_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_968_);
v___y_969_ = _res.v0;
v___y_970_ = _res.v1;
}
lean_dec(v___y_969_);
goto v___jp_964_;
}
v___jp_971_:
{
lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_972_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_973_, 0, v___x_972_);
return v___x_973_;
}
v___jp_974_:
{
lean_object* v___x_975_; lean_object* v___y_976_; uint8_t v___y_977_; 
v___x_975_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_975_);
v___y_976_ = _res.v0;
v___y_977_ = _res.v1;
}
lean_dec(v___y_976_);
goto v___jp_971_;
}
v___jp_978_:
{
lean_object* v___x_979_; lean_object* v___x_980_; 
v___x_979_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_980_, 0, v___x_979_);
return v___x_980_;
}
v___jp_981_:
{
lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_982_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_983_, 0, v___x_982_);
return v___x_983_;
}
v___jp_984_:
{
lean_object* v___x_985_; lean_object* v___y_986_; uint8_t v___y_987_; 
v___x_985_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_985_);
v___y_986_ = _res.v0;
v___y_987_ = _res.v1;
}
lean_dec(v___y_986_);
goto v___jp_981_;
}
v___jp_988_:
{
lean_object* v___x_989_; lean_object* v___x_990_; 
v___x_989_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_990_, 0, v___x_989_);
return v___x_990_;
}
v___jp_991_:
{
lean_object* v___x_992_; lean_object* v___x_993_; 
v___x_992_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_993_, 0, v___x_992_);
return v___x_993_;
}
v___jp_994_:
{
lean_object* v___x_995_; lean_object* v___x_996_; 
v___x_995_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_996_, 0, v___x_995_);
return v___x_996_;
}
v___jp_997_:
{
lean_object* v___x_998_; lean_object* v___y_999_; uint8_t v___y_1000_; 
v___x_998_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_998_);
v___y_999_ = _res.v0;
v___y_1000_ = _res.v1;
}
lean_dec(v___y_999_);
goto v___jp_994_;
}
v___jp_1001_:
{
lean_object* v___x_1002_; lean_object* v___x_1003_; 
v___x_1002_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1003_, 0, v___x_1002_);
return v___x_1003_;
}
v___jp_1004_:
{
lean_object* v___x_1005_; lean_object* v___y_1006_; uint8_t v___y_1007_; 
v___x_1005_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1005_);
v___y_1006_ = _res.v0;
v___y_1007_ = _res.v1;
}
lean_dec(v___y_1006_);
goto v___jp_1001_;
}
v___jp_1008_:
{
lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1009_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1009_);
return v___x_1010_;
}
v___jp_1011_:
{
lean_object* v___x_1012_; lean_object* v___y_1013_; uint8_t v___y_1014_; 
v___x_1012_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1012_);
v___y_1013_ = _res.v0;
v___y_1014_ = _res.v1;
}
lean_dec(v___y_1013_);
goto v___jp_1008_;
}
v___jp_1015_:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; 
v___x_1016_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1016_);
return v___x_1017_;
}
v___jp_1018_:
{
lean_object* v___x_1019_; lean_object* v___y_1020_; uint8_t v___y_1021_; 
v___x_1019_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1019_);
v___y_1020_ = _res.v0;
v___y_1021_ = _res.v1;
}
lean_dec(v___y_1020_);
goto v___jp_1015_;
}
v___jp_1022_:
{
lean_object* v___x_1023_; lean_object* v___x_1024_; 
v___x_1023_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
return v___x_1024_;
}
v___jp_1025_:
{
lean_object* v___x_1026_; lean_object* v___y_1027_; uint8_t v___y_1028_; 
v___x_1026_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1026_);
v___y_1027_ = _res.v0;
v___y_1028_ = _res.v1;
}
lean_dec(v___y_1027_);
goto v___jp_1022_;
}
v___jp_1029_:
{
lean_object* v___x_1030_; lean_object* v___x_1031_; 
v___x_1030_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1030_);
return v___x_1031_;
}
v___jp_1032_:
{
lean_object* v___x_1033_; lean_object* v___y_1034_; uint8_t v___y_1035_; 
v___x_1033_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1033_);
v___y_1034_ = _res.v0;
v___y_1035_ = _res.v1;
}
lean_dec(v___y_1034_);
goto v___jp_1029_;
}
v___jp_1036_:
{
lean_object* v___x_1037_; lean_object* v___x_1038_; 
v___x_1037_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1038_, 0, v___x_1037_);
return v___x_1038_;
}
v___jp_1039_:
{
lean_object* v___x_1040_; lean_object* v___y_1041_; uint8_t v___y_1042_; 
v___x_1040_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1040_);
v___y_1041_ = _res.v0;
v___y_1042_ = _res.v1;
}
lean_dec(v___y_1041_);
goto v___jp_1036_;
}
v___jp_1043_:
{
lean_object* v___x_1045_; lean_object* v___y_1046_; uint8_t v___y_1047_; 
v___x_1045_ = lean_io_error_to_string(v___y_1044_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1045_);
v___y_1046_ = _res.v0;
v___y_1047_ = _res.v1;
}
lean_dec(v___y_1046_);
goto v___jp_1039_;
}
v___jp_1048_:
{
uint8_t v___x_1049_; lean_object* v___y_1050_; uint8_t v___y_1051_; 
v___x_1049_ = 1;
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_displayHelp(v___x_1049_);
v___y_1050_ = _res.v0;
v___y_1051_ = _res.v1;
}
if (v___y_1051_ == 0)
{
lean_object* v___x_1052_; lean_object* v___x_1053_; 
lean_dec(v___y_1050_);
v___x_1052_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1053_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1053_, 0, v___x_1052_);
return v___x_1053_;
}
else
{
lean_object* v___x_1054_; lean_object* v___y_1055_; uint8_t v___y_1056_; 
v___x_1054_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__1));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1054_);
v___y_1055_ = _res.v0;
v___y_1056_ = _res.v1;
}
lean_dec(v___y_1055_);
v___y_1044_ = v___y_1050_;
goto v___jp_1043_;
}
}
v___jp_1057_:
{
lean_object* v___x_1058_; lean_object* v___y_1059_; uint8_t v___y_1060_; 
v___x_1058_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1058_);
v___y_1059_ = _res.v0;
v___y_1060_ = _res.v1;
}
lean_dec(v___y_1059_);
goto v___jp_1048_;
}
v___jp_1061_:
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1062_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1062_);
return v___x_1063_;
}
v___jp_1064_:
{
lean_object* v___x_1065_; lean_object* v___y_1066_; uint8_t v___y_1067_; 
v___x_1065_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1065_);
v___y_1066_ = _res.v0;
v___y_1067_ = _res.v1;
}
lean_dec(v___y_1066_);
goto v___jp_1061_;
}
v___jp_1068_:
{
lean_object* v___x_1069_; lean_object* v___x_1070_; 
v___x_1069_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1070_, 0, v___x_1069_);
return v___x_1070_;
}
v___jp_1071_:
{
lean_object* v___x_1072_; lean_object* v___y_1073_; uint8_t v___y_1074_; 
v___x_1072_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1072_);
v___y_1073_ = _res.v0;
v___y_1074_ = _res.v1;
}
lean_dec(v___y_1073_);
goto v___jp_1068_;
}
v___jp_1075_:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; 
v___x_1076_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1077_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1076_);
return v___x_1077_;
}
v___jp_1078_:
{
lean_object* v___x_1079_; lean_object* v___y_1080_; uint8_t v___y_1081_; 
v___x_1079_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1079_);
v___y_1080_ = _res.v0;
v___y_1081_ = _res.v1;
}
lean_dec(v___y_1080_);
goto v___jp_1075_;
}
v___jp_1082_:
{
lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1083_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1084_, 0, v___x_1083_);
return v___x_1084_;
}
v___jp_1085_:
{
lean_object* v___x_1086_; lean_object* v___y_1087_; uint8_t v___y_1088_; 
v___x_1086_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1086_);
v___y_1087_ = _res.v0;
v___y_1088_ = _res.v1;
}
lean_dec(v___y_1087_);
goto v___jp_1082_;
}
v___jp_1089_:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1090_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1091_, 0, v___x_1090_);
return v___x_1091_;
}
v___jp_1092_:
{
lean_object* v___x_1093_; lean_object* v___y_1094_; uint8_t v___y_1095_; 
v___x_1093_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1093_);
v___y_1094_ = _res.v0;
v___y_1095_ = _res.v1;
}
lean_dec(v___y_1094_);
goto v___jp_1089_;
}
v___jp_1096_:
{
lean_object* v___x_1097_; lean_object* v___x_1098_; 
v___x_1097_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1097_);
return v___x_1098_;
}
v___jp_1099_:
{
lean_object* v___x_1100_; lean_object* v___y_1101_; uint8_t v___y_1102_; 
v___x_1100_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1100_);
v___y_1101_ = _res.v0;
v___y_1102_ = _res.v1;
}
lean_dec(v___y_1101_);
goto v___jp_1096_;
}
v___jp_1103_:
{
lean_object* v___x_1105_; lean_object* v___y_1106_; uint8_t v___y_1107_; 
v___x_1105_ = lean_io_error_to_string(v___y_1104_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1105_);
v___y_1106_ = _res.v0;
v___y_1107_ = _res.v1;
}
lean_dec(v___y_1106_);
goto v___jp_1092_;
}
v___jp_1108_:
{
lean_object* v___x_1109_; lean_object* v___x_1110_; 
v___x_1109_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1110_, 0, v___x_1109_);
return v___x_1110_;
}
v___jp_1111_:
{
lean_object* v___x_1112_; lean_object* v___y_1113_; uint8_t v___y_1114_; 
v___x_1112_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1112_);
v___y_1113_ = _res.v0;
v___y_1114_ = _res.v1;
}
lean_dec(v___y_1113_);
goto v___jp_1108_;
}
v___jp_1115_:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; 
v___x_1116_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1117_, 0, v___x_1116_);
return v___x_1117_;
}
v___jp_1118_:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1119_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1120_, 0, v___x_1119_);
return v___x_1120_;
}
v___jp_1121_:
{
lean_object* v___x_1122_; lean_object* v___y_1123_; uint8_t v___y_1124_; 
v___x_1122_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1122_);
v___y_1123_ = _res.v0;
v___y_1124_ = _res.v1;
}
lean_dec(v___y_1123_);
goto v___jp_1118_;
}
v___jp_1125_:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1126_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1127_, 0, v___x_1126_);
return v___x_1127_;
}
v___jp_1128_:
{
lean_object* v___x_1129_; lean_object* v___y_1130_; uint8_t v___y_1131_; 
v___x_1129_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1129_);
v___y_1130_ = _res.v0;
v___y_1131_ = _res.v1;
}
lean_dec(v___y_1130_);
goto v___jp_1125_;
}
v___jp_1132_:
{
lean_object* v___x_1133_; lean_object* v___x_1134_; 
v___x_1133_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1134_, 0, v___x_1133_);
return v___x_1134_;
}
v___jp_1135_:
{
lean_object* v___x_1136_; lean_object* v___y_1137_; uint8_t v___y_1138_; 
v___x_1136_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1136_);
v___y_1137_ = _res.v0;
v___y_1138_ = _res.v1;
}
lean_dec(v___y_1137_);
goto v___jp_1132_;
}
v___jp_1139_:
{
lean_object* v___x_1140_; lean_object* v___x_1141_; 
v___x_1140_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1141_, 0, v___x_1140_);
return v___x_1141_;
}
v___jp_1142_:
{
lean_object* v___x_1143_; lean_object* v___y_1144_; uint8_t v___y_1145_; 
v___x_1143_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1143_);
v___y_1144_ = _res.v0;
v___y_1145_ = _res.v1;
}
lean_dec(v___y_1144_);
goto v___jp_1139_;
}
v___jp_1146_:
{
lean_object* v___x_1147_; lean_object* v___x_1148_; 
v___x_1147_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1147_);
return v___x_1148_;
}
v___jp_1149_:
{
lean_object* v___x_1150_; lean_object* v___y_1151_; uint8_t v___y_1152_; 
v___x_1150_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1150_);
v___y_1151_ = _res.v0;
v___y_1152_ = _res.v1;
}
lean_dec(v___y_1151_);
goto v___jp_1146_;
}
v___jp_1153_:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___x_1154_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
return v___x_1155_;
}
v___jp_1156_:
{
lean_object* v___x_1157_; lean_object* v___y_1158_; uint8_t v___y_1159_; 
v___x_1157_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1157_);
v___y_1158_ = _res.v0;
v___y_1159_ = _res.v1;
}
lean_dec(v___y_1158_);
goto v___jp_1153_;
}
v___jp_1160_:
{
lean_object* v___x_1161_; lean_object* v___x_1162_; 
v___x_1161_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_1162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1162_, 0, v___x_1161_);
return v___x_1162_;
}
v___jp_1163_:
{
lean_object* v___x_1164_; lean_object* v___y_1165_; uint8_t v___y_1166_; 
v___x_1164_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_1164_);
v___y_1165_ = _res.v0;
v___y_1166_ = _res.v1;
}
lean_dec(v___y_1165_);
goto v___jp_1160_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed(lean_object* v_opts_2706_, lean_object* v_opt_2707_, lean_object* v_optArg_x3f_2708_, lean_object* v_a_2709_){
_start:
{
uint32_t v_opt_boxed_2710_; lean_object* v_res_2711_; 
v_opt_boxed_2710_ = lean_unbox_uint32(v_opt_2707_);
lean_dec(v_opt_2707_);
v_res_2711_ = lean_shell_options_process(v_opts_2706_, v_opt_boxed_2710_, v_optArg_x3f_2708_);
return v_res_2711_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_shellMain_writeFileAtomically(lean_object* v_name_2713_, lean_object* v_f_2714_){
_start:
{
lean_object* v___x_2716_; 
v___x_2716_ = lean_uv_os_getpid();
if (lean_ptr_tag(v___x_2716_) == 0)
{
lean_object* v_a_2717_; lean_object* v___x_2718_; uint64_t v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v_a_2725_; uint8_t v___x_2730_; lean_object* v___x_2731_; 
v_a_2717_ = lean_ctor_get(v___x_2716_, 0);
lean_inc(v_a_2717_);
lean_dec_ref_known(v___x_2716_, 1);
v___x_2718_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain_writeFileAtomically___closed__0));
v___x_2719_ = lean_unbox_uint64(v_a_2717_);
lean_dec(v_a_2717_);
v___x_2720_ = lean_uint64_to_nat(v___x_2719_);
v___x_2721_ = l_Nat_reprFast(v___x_2720_);
lean_dec(v___x_2720_);
v___x_2722_ = lean_string_append(v___x_2718_, v___x_2721_);
lean_dec_ref(v___x_2721_);
lean_inc_ref(v_name_2713_);
v___x_2723_ = l_System_FilePath_addExtension(v_name_2713_, v___x_2722_);
lean_dec_ref(v___x_2722_);
v___x_2730_ = 1;
v___x_2731_ = lean_io_prim_handle_mk(v___x_2723_, v___x_2730_);
if (lean_ptr_tag(v___x_2731_) == 0)
{
lean_object* v_a_2732_; lean_object* v___x_2733_; 
v_a_2732_ = lean_ctor_get(v___x_2731_, 0);
lean_inc_n(v_a_2732_, 2);
lean_dec_ref_known(v___x_2731_, 1);
v___x_2733_ = lean_apply_2(v_f_2714_, v_a_2732_, lean_box(0));
if (lean_ptr_tag(v___x_2733_) == 0)
{
lean_object* v___x_2734_; 
lean_dec_ref_known(v___x_2733_, 1);
v___x_2734_ = lean_io_prim_handle_flush(v_a_2732_);
lean_dec(v_a_2732_);
if (lean_ptr_tag(v___x_2734_) == 0)
{
lean_object* v___x_2735_; 
lean_dec_ref_known(v___x_2734_, 1);
v___x_2735_ = lean_io_rename(v___x_2723_, v_name_2713_);
lean_dec_ref(v_name_2713_);
if (lean_ptr_tag(v___x_2735_) == 0)
{
lean_dec_ref(v___x_2723_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2735_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2735_);
lean_dec_ref(v___x_2735_);
return _res;
}
else
{
lean_object* v_a_2736_; 
v_a_2736_ = lean_ctor_get(v___x_2735_, 0);
lean_inc(v_a_2736_);
lean_dec_ref_known(v___x_2735_, 1);
v_a_2725_ = v_a_2736_;
goto v___jp_2724_;
}
}
else
{
lean_object* v_a_2737_; 
lean_dec_ref(v_name_2713_);
v_a_2737_ = lean_ctor_get(v___x_2734_, 0);
lean_inc(v_a_2737_);
lean_dec_ref_known(v___x_2734_, 1);
v_a_2725_ = v_a_2737_;
goto v___jp_2724_;
}
}
else
{
lean_object* v_a_2738_; 
lean_dec(v_a_2732_);
lean_dec_ref(v_name_2713_);
v_a_2738_ = lean_ctor_get(v___x_2733_, 0);
lean_inc(v_a_2738_);
lean_dec_ref_known(v___x_2733_, 1);
v_a_2725_ = v_a_2738_;
goto v___jp_2724_;
}
}
else
{
lean_object* v_a_2739_; 
lean_dec_ref(v_f_2714_);
lean_dec_ref(v_name_2713_);
v_a_2739_ = lean_ctor_get(v___x_2731_, 0);
lean_inc(v_a_2739_);
lean_dec_ref_known(v___x_2731_, 1);
v_a_2725_ = v_a_2739_;
goto v___jp_2724_;
}
v___jp_2724_:
{
uint8_t v___x_2726_; 
v___x_2726_ = l_System_FilePath_pathExists(v___x_2723_);
if (v___x_2726_ == 0)
{
uint8_t v_tag_2727_; 
lean_dec_ref(v___x_2723_);
v_tag_2727_ = 1;
struct lean_results_1 _res = {v_a_2725_, v_tag_2727_};
return _res;
}
else
{
lean_object* v___x_2728_; 
v___x_2728_ = lean_io_remove_file(v___x_2723_);
lean_dec_ref(v___x_2723_);
if (lean_ptr_tag(v___x_2728_) == 0)
{
uint8_t v_tag_2729_; 
lean_dec_ref_known(v___x_2728_, 1);
v_tag_2729_ = 1;
struct lean_results_1 _res = {v_a_2725_, v_tag_2729_};
return _res;
}
else
{
lean_dec(v_a_2725_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2728_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2728_);
lean_dec_ref(v___x_2728_);
return _res;
}
}
}
}
else
{
lean_object* v_a_2740_; uint8_t v_tag_2741_; 
lean_dec_ref(v_f_2714_);
lean_dec_ref(v_name_2713_);
v_a_2740_ = lean_ctor_get(v___x_2716_, 0);
lean_inc(v_a_2740_);
lean_dec_ref_known(v___x_2716_, 1);
v_tag_2741_ = 1;
struct lean_results_1 _res = {v_a_2740_, v_tag_2741_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_shellMain_writeFileAtomically___boxed(lean_object* v_name_2742_, lean_object* v_f_2743_, lean_object* v_a_2744_){
_start:
{
lean_object* v_res_2745_; 
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_shellMain_writeFileAtomically(v_name_2742_, v_f_2743_);
v_res_2745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2745_, 0, _res.v0);
}
return v_res_2745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Shell_0__Lean_shellMain_spec__1(lean_object* v_opts_2746_, lean_object* v_opt_2747_){
_start:
{
lean_object* v_name_2748_; lean_object* v_defValue_2749_; lean_object* v_map_2750_; lean_object* v___x_2751_; 
v_name_2748_ = lean_ctor_get(v_opt_2747_, 0);
v_defValue_2749_ = lean_ctor_get(v_opt_2747_, 1);
v_map_2750_ = lean_ctor_get(v_opts_2746_, 0);
v___x_2751_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2750_, v_name_2748_);
if (!lean_is_scalar(v___x_2751_))
{
lean_object* v_val_2752_; 
v_val_2752_ = lean_ctor_get(v___x_2751_, 0);
lean_inc(v_val_2752_);
lean_dec_ref_known(v___x_2751_, 1);
if (lean_obj_tag(v_val_2752_) == 3)
{
lean_object* v_v_2753_; 
v_v_2753_ = lean_ctor_get(v_val_2752_, 0);
lean_inc(v_v_2753_);
lean_dec_ref_known(v_val_2752_, 1);
return v_v_2753_;
}
else
{
lean_dec(v_val_2752_);
lean_inc(v_defValue_2749_);
return v_defValue_2749_;
}
}
else
{
lean_inc(v_defValue_2749_);
return v_defValue_2749_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Shell_0__Lean_shellMain_spec__1___boxed(lean_object* v_opts_2754_, lean_object* v_opt_2755_){
_start:
{
lean_object* v_res_2756_; 
v_res_2756_ = l_Lean_Option_get___at___00__private_Lean_Shell_0__Lean_shellMain_spec__1(v_opts_2754_, v_opt_2755_);
lean_dec_ref(v_opt_2755_);
lean_dec_ref(v_opts_2754_);
return v_res_2756_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Shell_0__Lean_shellMain_spec__2___redArg(lean_object* v_s_2758_){
_start:
{
lean_object* v___x_2759_; lean_object* v___x_2760_; uint8_t v___x_2761_; 
v___x_2759_ = lean_string_utf8_byte_size(v_s_2758_);
v___x_2760_ = lean_unsigned_to_nat(5u);
v___x_2761_ = lean_nat_dec_le(v___x_2760_, v___x_2759_);
if (v___x_2761_ == 0)
{
lean_object* v___x_2762_; 
lean_dec_ref(v_s_2758_);
v___x_2762_ = lean_box(0);
return v___x_2762_;
}
else
{
lean_object* v___x_2763_; lean_object* v___x_2764_; uint8_t v___x_2765_; 
v___x_2763_ = ((lean_object*)(l_String_dropPrefix_x3f___at___00__private_Lean_Shell_0__Lean_shellMain_spec__2___redArg___closed__0));
v___x_2764_ = lean_unsigned_to_nat(0u);
v___x_2765_ = lean_string_memcmp(v_s_2758_, v___x_2763_, v___x_2764_, v___x_2764_, v___x_2760_);
if (v___x_2765_ == 0)
{
lean_object* v___x_2766_; 
lean_dec_ref(v_s_2758_);
v___x_2766_ = lean_box(0);
return v___x_2766_;
}
else
{
lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; 
lean_inc_ref(v_s_2758_);
v___x_2767_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2767_, 0, v_s_2758_);
lean_ctor_set(v___x_2767_, 1, v___x_2764_);
lean_ctor_set(v___x_2767_, 2, v___x_2759_);
v___x_2768_ = l_String_Slice_pos_x21(v___x_2767_, v___x_2760_);
lean_dec_ref_known(v___x_2767_, 3);
v___x_2769_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2769_, 0, v_s_2758_);
lean_ctor_set(v___x_2769_, 1, v___x_2768_);
lean_ctor_set(v___x_2769_, 2, v___x_2759_);
v___x_2770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2770_, 0, v___x_2769_);
return v___x_2770_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Shell_0__Lean_shellMain_spec__2(lean_object* v_s_2771_, lean_object* v_pat_2772_){
_start:
{
lean_object* v___x_2773_; 
v___x_2773_ = l_String_dropPrefix_x3f___at___00__private_Lean_Shell_0__Lean_shellMain_spec__2___redArg(v_s_2771_);
return v___x_2773_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Shell_0__Lean_shellMain_spec__2___boxed(lean_object* v_s_2774_, lean_object* v_pat_2775_){
_start:
{
lean_object* v_res_2776_; 
v_res_2776_ = l_String_dropPrefix_x3f___at___00__private_Lean_Shell_0__Lean_shellMain_spec__2(v_s_2774_, v_pat_2775_);
lean_dec_ref(v_pat_2775_);
return v_res_2776_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__0(lean_object* v_x_2777_, lean_object* v_x_2778_, lean_object* v_v_2779_){
_start:
{
lean_inc_ref(v_v_2779_);
return v_v_2779_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__0___boxed(lean_object* v_x_2780_, lean_object* v_x_2781_, lean_object* v_v_2782_){
_start:
{
lean_object* v_res_2783_; 
v_res_2783_ = l___private_Lean_Shell_0__Lean_shellMain___lam__0(v_x_2780_, v_x_2781_, v_v_2782_);
lean_dec_ref(v_v_2782_);
lean_dec_ref(v_x_2781_);
lean_dec(v_x_2780_);
return v_res_2783_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_shellMain___lam__1(lean_object* v___x_2787_, lean_object* v_mainModuleName_2788_, lean_object* v_out_2789_, uint8_t v___x_2790_, lean_object* v___x_2791_, lean_object* v_fileName_2792_, lean_object* v___x_2793_, lean_object* v___x_2794_, lean_object* v___x_2795_, lean_object* v___x_2796_, lean_object* v___x_2797_, lean_object* v___x_2798_, lean_object* v___x_2799_, lean_object* v___x_2800_, uint8_t v_run_2801_, uint8_t v___x_2802_, lean_object* v___x_2803_, uint8_t v_printLibDir_2804_){
_start:
{
lean_object* v_a_2807_; lean_object* v___x_2810_; lean_object* v___x_2811_; uint16_t v___y_2813_; lean_object* v___y_2814_; lean_object* v_fileName_2815_; lean_object* v_fileMap_2816_; lean_object* v_currNamespace_2817_; lean_object* v_openDecls_2818_; lean_object* v_initHeartbeats_2819_; lean_object* v_maxHeartbeats_2820_; lean_object* v_quotContext_2821_; lean_object* v_currMacroScope_2822_; lean_object* v_cancelTk_x3f_2823_; lean_object* v_inheritedTraceOptions_2824_; lean_object* v_currRecDepth_2825_; lean_object* v_ref_2826_; uint8_t v_suppressElabErrors_2827_; uint8_t v_checkDeprecated_2828_; uint8_t v_isRecordingDeps_2829_; lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___y_2857_; uint16_t v___y_2858_; uint8_t v___y_2859_; uint16_t v___x_2880_; lean_object* v___x_2881_; lean_object* v_env_2882_; uint8_t v___x_2883_; uint16_t v___x_2884_; uint16_t v___x_2885_; uint16_t v___x_2886_; uint8_t v___x_2887_; 
v___x_2810_ = lean_io_get_num_heartbeats();
v___x_2811_ = lean_st_mk_ref(v___x_2787_);
v___x_2854_ = l_Lean_inheritedTraceOptions;
v___x_2855_ = lean_st_ref_get(v___x_2854_);
v___x_2880_ = l_Lean_OptionFlags_ofOptions(v___x_2803_);
v___x_2881_ = lean_st_ref_get(v___x_2811_);
v_env_2882_ = lean_ctor_get(v___x_2881_, 0);
lean_inc_ref(v_env_2882_);
lean_dec(v___x_2881_);
v___x_2883_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_2882_);
lean_dec_ref(v_env_2882_);
v___x_2884_ = 512;
v___x_2885_ = lean_uint16_land(v___x_2880_, v___x_2884_);
v___x_2886_ = 0;
v___x_2887_ = lean_uint16_dec_eq(v___x_2885_, v___x_2886_);
if (v___x_2887_ == 0)
{
if (v___x_2883_ == 0)
{
v___y_2857_ = v___x_2803_;
v___y_2858_ = v___x_2880_;
v___y_2859_ = v___x_2790_;
goto v___jp_2856_;
}
else
{
lean_dec_ref(v___x_2791_);
lean_inc(v___x_2794_);
v___y_2813_ = v___x_2880_;
v___y_2814_ = v___x_2803_;
v_fileName_2815_ = v_fileName_2792_;
v_fileMap_2816_ = v___x_2793_;
v_currNamespace_2817_ = v___x_2794_;
v_openDecls_2818_ = v___x_2795_;
v_initHeartbeats_2819_ = v___x_2810_;
v_maxHeartbeats_2820_ = v___x_2796_;
v_quotContext_2821_ = v___x_2794_;
v_currMacroScope_2822_ = v___x_2797_;
v_cancelTk_x3f_2823_ = v___x_2798_;
v_inheritedTraceOptions_2824_ = v___x_2855_;
v_currRecDepth_2825_ = v___x_2799_;
v_ref_2826_ = v___x_2800_;
v_suppressElabErrors_2827_ = v_run_2801_;
v_checkDeprecated_2828_ = v___x_2802_;
v_isRecordingDeps_2829_ = v_run_2801_;
goto v___jp_2812_;
}
}
else
{
if (v___x_2883_ == 0)
{
lean_dec_ref(v___x_2791_);
lean_inc(v___x_2794_);
v___y_2813_ = v___x_2880_;
v___y_2814_ = v___x_2803_;
v_fileName_2815_ = v_fileName_2792_;
v_fileMap_2816_ = v___x_2793_;
v_currNamespace_2817_ = v___x_2794_;
v_openDecls_2818_ = v___x_2795_;
v_initHeartbeats_2819_ = v___x_2810_;
v_maxHeartbeats_2820_ = v___x_2796_;
v_quotContext_2821_ = v___x_2794_;
v_currMacroScope_2822_ = v___x_2797_;
v_cancelTk_x3f_2823_ = v___x_2798_;
v_inheritedTraceOptions_2824_ = v___x_2855_;
v_currRecDepth_2825_ = v___x_2799_;
v_ref_2826_ = v___x_2800_;
v_suppressElabErrors_2827_ = v_run_2801_;
v_checkDeprecated_2828_ = v___x_2802_;
v_isRecordingDeps_2829_ = v_run_2801_;
goto v___jp_2812_;
}
else
{
v___y_2857_ = v___x_2803_;
v___y_2858_ = v___x_2880_;
v___y_2859_ = v_printLibDir_2804_;
goto v___jp_2856_;
}
}
v___jp_2806_:
{
lean_object* v___x_2808_; uint8_t v_tag_2809_; 
v___x_2808_ = lean_mk_io_user_error(v_a_2807_);
v_tag_2809_ = 1;
struct lean_results_1 _res = {v___x_2808_, v_tag_2809_};
return _res;
}
v___jp_2812_:
{
lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___y_2834_; uint8_t v___y_2835_; 
v___x_2830_ = l_Lean_maxRecDepth;
v___x_2831_ = l_Lean_Option_get___at___00__private_Lean_Shell_0__Lean_shellMain_spec__1(v___y_2814_, v___x_2830_);
v___x_2832_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_2832_, 0, v_fileName_2815_);
lean_ctor_set(v___x_2832_, 1, v_fileMap_2816_);
lean_ctor_set(v___x_2832_, 2, v___y_2814_);
lean_ctor_set(v___x_2832_, 3, v___x_2831_);
lean_ctor_set(v___x_2832_, 4, v_currNamespace_2817_);
lean_ctor_set(v___x_2832_, 5, v_openDecls_2818_);
lean_ctor_set(v___x_2832_, 6, v_initHeartbeats_2819_);
lean_ctor_set(v___x_2832_, 7, v_maxHeartbeats_2820_);
lean_ctor_set(v___x_2832_, 8, v_quotContext_2821_);
lean_ctor_set(v___x_2832_, 9, v_currMacroScope_2822_);
lean_ctor_set(v___x_2832_, 10, v_cancelTk_x3f_2823_);
lean_ctor_set(v___x_2832_, 11, v_inheritedTraceOptions_2824_);
v___x_2833_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2833_, 0, v___x_2832_);
lean_ctor_set(v___x_2833_, 1, v_currRecDepth_2825_);
lean_ctor_set(v___x_2833_, 2, v_ref_2826_);
lean_ctor_set_uint16(v___x_2833_, sizeof(void*)*3, v___y_2813_);
lean_ctor_set_uint8(v___x_2833_, sizeof(void*)*3 + 2, v_suppressElabErrors_2827_);
lean_ctor_set_uint8(v___x_2833_, sizeof(void*)*3 + 3, v_checkDeprecated_2828_);
lean_ctor_set_uint8(v___x_2833_, sizeof(void*)*3 + 4, v_isRecordingDeps_2829_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_emitC(v_mainModuleName_2788_, v___x_2833_, v___x_2811_);
v___y_2834_ = _res.v0;
v___y_2835_ = _res.v1;
}
lean_dec_ref_known(v___x_2833_, 3);
if (v___y_2835_ == 0)
{
lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; 
v___x_2836_ = lean_st_ref_get(v___x_2811_);
lean_dec(v___x_2811_);
lean_dec(v___x_2836_);
v___x_2837_ = lean_string_to_utf8(v___y_2834_);
v___x_2838_ = lean_io_prim_handle_write(v_out_2789_, v___x_2837_);
lean_dec_ref(v___x_2837_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2838_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2838_);
lean_dec_ref(v___x_2838_);
return _res;
}
else
{
lean_dec(v___x_2811_);
if (lean_obj_tag(v___y_2834_) == 0)
{
lean_object* v_msg_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; uint8_t v_tag_2842_; 
v_msg_2839_ = lean_ctor_get(v___y_2834_, 1);
lean_inc_ref(v_msg_2839_);
lean_dec_ref_known(v___y_2834_, 2);
v___x_2840_ = l_Lean_MessageData_toString(v_msg_2839_);
v___x_2841_ = lean_mk_io_user_error(v___x_2840_);
v_tag_2842_ = 1;
struct lean_results_1 _res = {v___x_2841_, v_tag_2842_};
return _res;
}
else
{
lean_object* v_id_2843_; lean_object* v___y_2844_; uint8_t v___y_2845_; 
v_id_2843_ = lean_ctor_get(v___y_2834_, 0);
lean_inc(v_id_2843_);
lean_dec_ref_known(v___y_2834_, 2);
{
struct lean_results_1 _res = l_Lean_InternalExceptionId_getName(v_id_2843_);
v___y_2844_ = _res.v0;
v___y_2845_ = _res.v1;
}
if (v___y_2845_ == 0)
{
lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; 
lean_dec(v_id_2843_);
v___x_2846_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___lam__1___closed__0));
v___x_2847_ = l_Lean_Name_toString(v___y_2844_, v___x_2790_);
v___x_2848_ = lean_string_append(v___x_2846_, v___x_2847_);
lean_dec_ref(v___x_2847_);
v_a_2807_ = v___x_2848_;
goto v___jp_2806_;
}
else
{
lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; 
lean_dec(v___y_2844_);
v___x_2849_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___lam__1___closed__1));
v___x_2850_ = l_Nat_reprFast(v_id_2843_);
lean_dec(v_id_2843_);
v___x_2851_ = lean_string_append(v___x_2849_, v___x_2850_);
lean_dec_ref(v___x_2850_);
v___x_2852_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___lam__1___closed__2));
v___x_2853_ = lean_string_append(v___x_2851_, v___x_2852_);
v_a_2807_ = v___x_2853_;
goto v___jp_2806_;
}
}
}
}
v___jp_2856_:
{
lean_object* v___x_2860_; lean_object* v_env_2861_; lean_object* v_nextMacroScope_2862_; lean_object* v_ngen_2863_; lean_object* v_auxDeclNGen_2864_; lean_object* v_traceState_2865_; lean_object* v_recordedDeps_2866_; lean_object* v_messages_2867_; lean_object* v_infoState_2868_; lean_object* v_snapshotTasks_2869_; lean_object* v___x_2871_; uint8_t v_isShared_2872_; uint8_t v_isSharedCheck_2878_; 
v___x_2860_ = lean_st_ref_take(v___x_2811_);
v_env_2861_ = lean_ctor_get(v___x_2860_, 0);
v_nextMacroScope_2862_ = lean_ctor_get(v___x_2860_, 1);
v_ngen_2863_ = lean_ctor_get(v___x_2860_, 2);
v_auxDeclNGen_2864_ = lean_ctor_get(v___x_2860_, 3);
v_traceState_2865_ = lean_ctor_get(v___x_2860_, 4);
v_recordedDeps_2866_ = lean_ctor_get(v___x_2860_, 6);
v_messages_2867_ = lean_ctor_get(v___x_2860_, 7);
v_infoState_2868_ = lean_ctor_get(v___x_2860_, 8);
v_snapshotTasks_2869_ = lean_ctor_get(v___x_2860_, 9);
v_isSharedCheck_2878_ = !lean_is_exclusive(v___x_2860_);
if (v_isSharedCheck_2878_ == 0)
{
lean_object* v_unused_2879_; 
v_unused_2879_ = lean_ctor_get(v___x_2860_, 5);
lean_dec(v_unused_2879_);
v___x_2871_ = v___x_2860_;
v_isShared_2872_ = v_isSharedCheck_2878_;
goto v_resetjp_2870_;
}
else
{
lean_inc(v_snapshotTasks_2869_);
lean_inc(v_infoState_2868_);
lean_inc(v_messages_2867_);
lean_inc(v_recordedDeps_2866_);
lean_inc(v_traceState_2865_);
lean_inc(v_auxDeclNGen_2864_);
lean_inc(v_ngen_2863_);
lean_inc(v_nextMacroScope_2862_);
lean_inc(v_env_2861_);
lean_dec(v___x_2860_);
v___x_2871_ = lean_box(0);
v_isShared_2872_ = v_isSharedCheck_2878_;
goto v_resetjp_2870_;
}
v_resetjp_2870_:
{
lean_object* v___x_2873_; lean_object* v___x_2875_; 
v___x_2873_ = l_Lean_Kernel_enableDiag(v_env_2861_, v___y_2859_);
if (v_isShared_2872_ == 0)
{
lean_ctor_set(v___x_2871_, 5, v___x_2791_);
lean_ctor_set(v___x_2871_, 0, v___x_2873_);
v___x_2875_ = v___x_2871_;
goto v_reusejp_2874_;
}
else
{
lean_object* v_reuseFailAlloc_2877_; 
v_reuseFailAlloc_2877_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2877_, 0, v___x_2873_);
lean_ctor_set(v_reuseFailAlloc_2877_, 1, v_nextMacroScope_2862_);
lean_ctor_set(v_reuseFailAlloc_2877_, 2, v_ngen_2863_);
lean_ctor_set(v_reuseFailAlloc_2877_, 3, v_auxDeclNGen_2864_);
lean_ctor_set(v_reuseFailAlloc_2877_, 4, v_traceState_2865_);
lean_ctor_set(v_reuseFailAlloc_2877_, 5, v___x_2791_);
lean_ctor_set(v_reuseFailAlloc_2877_, 6, v_recordedDeps_2866_);
lean_ctor_set(v_reuseFailAlloc_2877_, 7, v_messages_2867_);
lean_ctor_set(v_reuseFailAlloc_2877_, 8, v_infoState_2868_);
lean_ctor_set(v_reuseFailAlloc_2877_, 9, v_snapshotTasks_2869_);
v___x_2875_ = v_reuseFailAlloc_2877_;
goto v_reusejp_2874_;
}
v_reusejp_2874_:
{
lean_object* v___x_2876_; 
v___x_2876_ = lean_st_ref_put(v___x_2811_, v___x_2875_);
lean_inc(v___x_2794_);
v___y_2813_ = v___y_2858_;
v___y_2814_ = v___y_2857_;
v_fileName_2815_ = v_fileName_2792_;
v_fileMap_2816_ = v___x_2793_;
v_currNamespace_2817_ = v___x_2794_;
v_openDecls_2818_ = v___x_2795_;
v_initHeartbeats_2819_ = v___x_2810_;
v_maxHeartbeats_2820_ = v___x_2796_;
v_quotContext_2821_ = v___x_2794_;
v_currMacroScope_2822_ = v___x_2797_;
v_cancelTk_x3f_2823_ = v___x_2798_;
v_inheritedTraceOptions_2824_ = v___x_2855_;
v_currRecDepth_2825_ = v___x_2799_;
v_ref_2826_ = v___x_2800_;
v_suppressElabErrors_2827_ = v_run_2801_;
v_checkDeprecated_2828_ = v___x_2802_;
v_isRecordingDeps_2829_ = v_run_2801_;
goto v___jp_2812_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__1___boxed(lean_object** _args){
lean_object* v___x_2888_ = _args[0];
lean_object* v_mainModuleName_2889_ = _args[1];
lean_object* v_out_2890_ = _args[2];
lean_object* v___x_2891_ = _args[3];
lean_object* v___x_2892_ = _args[4];
lean_object* v_fileName_2893_ = _args[5];
lean_object* v___x_2894_ = _args[6];
lean_object* v___x_2895_ = _args[7];
lean_object* v___x_2896_ = _args[8];
lean_object* v___x_2897_ = _args[9];
lean_object* v___x_2898_ = _args[10];
lean_object* v___x_2899_ = _args[11];
lean_object* v___x_2900_ = _args[12];
lean_object* v___x_2901_ = _args[13];
lean_object* v_run_2902_ = _args[14];
lean_object* v___x_2903_ = _args[15];
lean_object* v___x_2904_ = _args[16];
lean_object* v_printLibDir_2905_ = _args[17];
lean_object* v___y_2906_ = _args[18];
_start:
{
uint8_t v___x_12518__boxed_2907_; uint8_t v_run_boxed_2908_; uint8_t v___x_12528__boxed_2909_; uint8_t v_printLibDir_boxed_2910_; lean_object* v_res_2911_; 
v___x_12518__boxed_2907_ = lean_unbox(v___x_2891_);
v_run_boxed_2908_ = lean_unbox(v_run_2902_);
v___x_12528__boxed_2909_ = lean_unbox(v___x_2903_);
v_printLibDir_boxed_2910_ = lean_unbox(v_printLibDir_2905_);
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_shellMain___lam__1(v___x_2888_, v_mainModuleName_2889_, v_out_2890_, v___x_12518__boxed_2907_, v___x_2892_, v_fileName_2893_, v___x_2894_, v___x_2895_, v___x_2896_, v___x_2897_, v___x_2898_, v___x_2899_, v___x_2900_, v___x_2901_, v_run_boxed_2908_, v___x_12528__boxed_2909_, v___x_2904_, v_printLibDir_boxed_2910_);
v_res_2911_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2911_, 0, _res.v0);
}
lean_dec(v_out_2890_);
return v_res_2911_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__1(void){
_start:
{
lean_object* v___x_2913_; lean_object* v___x_2914_; 
v___x_2913_ = l_Lean_Options_empty;
v___x_2914_ = l_Lean_Core_getMaxHeartbeats(v___x_2913_);
return v___x_2914_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__2(void){
_start:
{
lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; 
v___x_2915_ = lean_unsigned_to_nat(1u);
v___x_2916_ = l_Lean_firstFrontendMacroScope;
v___x_2917_ = lean_nat_add(v___x_2916_, v___x_2915_);
return v___x_2917_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__7(void){
_start:
{
lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; 
v___x_2928_ = lean_unsigned_to_nat(32u);
v___x_2929_ = lean_mk_empty_array_with_capacity(v___x_2928_);
v___x_2930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2930_, 0, v___x_2929_);
return v___x_2930_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__8(void){
_start:
{
lean_object* v___x_2931_; 
v___x_2931_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2931_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__9(void){
_start:
{
lean_object* v___x_2932_; lean_object* v___x_2933_; 
v___x_2932_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__8, &l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__8_once, _init_l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__8);
v___x_2933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2933_, 0, v___x_2932_);
return v___x_2933_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__10(void){
_start:
{
lean_object* v___x_2934_; lean_object* v___x_2935_; 
v___x_2934_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__9, &l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__9_once, _init_l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__9);
v___x_2935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2935_, 0, v___x_2934_);
lean_ctor_set(v___x_2935_, 1, v___x_2934_);
return v___x_2935_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Shell_0__Lean_shellMain___lam__2(lean_object* v___x_2936_, uint8_t v___x_2937_, lean_object* v_val_2938_, lean_object* v_mainModuleName_2939_, lean_object* v_fileName_2940_, uint8_t v_run_2941_, uint8_t v_printLibDir_2942_, lean_object* v___x_2943_, lean_object* v_out_2944_){
_start:
{
lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; uint8_t v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; uint64_t v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; size_t v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___f_2978_; 
v___x_2946_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__0));
v___x_2947_ = l_Lean_instInhabitedFileMap_default;
v___x_2948_ = l_Lean_Options_empty;
v___x_2949_ = lean_box(0);
v___x_2950_ = lean_box(0);
v___x_2951_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__1, &l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__1_once, _init_l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__1);
v___x_2952_ = l_Lean_firstFrontendMacroScope;
v___x_2953_ = lean_box(0);
v___x_2954_ = lean_box(0);
v___x_2955_ = 0;
v___x_2956_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__2, &l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__2_once, _init_l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__2);
v___x_2957_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__5));
v___x_2958_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__6));
v___x_2959_ = 0ULL;
v___x_2960_ = lean_unsigned_to_nat(32u);
v___x_2961_ = lean_mk_empty_array_with_capacity(v___x_2960_);
v___x_2962_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__7, &l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__7_once, _init_l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__7);
v___x_2963_ = ((size_t)5ULL);
lean_inc_n(v___x_2936_, 5);
v___x_2964_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2964_, 0, v___x_2962_);
lean_ctor_set(v___x_2964_, 1, v___x_2961_);
lean_ctor_set(v___x_2964_, 2, v___x_2936_);
lean_ctor_set(v___x_2964_, 3, v___x_2936_);
lean_ctor_set_usize(v___x_2964_, 4, v___x_2963_);
lean_inc_ref_n(v___x_2964_, 3);
v___x_2965_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2965_, 0, v___x_2964_);
lean_ctor_set_uint64(v___x_2965_, sizeof(void*)*1, v___x_2959_);
v___x_2966_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__9, &l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__9_once, _init_l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__9);
v___x_2967_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__10, &l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__10_once, _init_l___private_Lean_Shell_0__Lean_shellMain___lam__2___closed__10);
v___x_2968_ = lean_mk_empty_array_with_capacity(v___x_2936_);
lean_inc_ref_n(v___x_2968_, 4);
v___x_2969_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_2969_, 0, v___x_2968_);
lean_ctor_set(v___x_2969_, 1, v___x_2948_);
lean_ctor_set(v___x_2969_, 2, v___x_2968_);
lean_ctor_set(v___x_2969_, 3, v___x_2936_);
lean_ctor_set(v___x_2969_, 4, v___x_2936_);
lean_ctor_set(v___x_2969_, 5, v___x_2936_);
lean_ctor_set(v___x_2969_, 6, v___x_2968_);
lean_ctor_set(v___x_2969_, 7, v___x_2968_);
v___x_2970_ = l_Lean_NameSet_empty;
v___x_2971_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2971_, 0, v___x_2964_);
lean_ctor_set(v___x_2971_, 1, v___x_2964_);
lean_ctor_set(v___x_2971_, 2, v___x_2970_);
v___x_2972_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2972_, 0, v___x_2966_);
lean_ctor_set(v___x_2972_, 1, v___x_2966_);
lean_ctor_set(v___x_2972_, 2, v___x_2964_);
lean_ctor_set_uint8(v___x_2972_, sizeof(void*)*3, v___x_2937_);
v___x_2973_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2973_, 0, v_val_2938_);
lean_ctor_set(v___x_2973_, 1, v___x_2956_);
lean_ctor_set(v___x_2973_, 2, v___x_2957_);
lean_ctor_set(v___x_2973_, 3, v___x_2958_);
lean_ctor_set(v___x_2973_, 4, v___x_2965_);
lean_ctor_set(v___x_2973_, 5, v___x_2967_);
lean_ctor_set(v___x_2973_, 6, v___x_2969_);
lean_ctor_set(v___x_2973_, 7, v___x_2971_);
lean_ctor_set(v___x_2973_, 8, v___x_2972_);
lean_ctor_set(v___x_2973_, 9, v___x_2968_);
v___x_2974_ = lean_box(v___x_2937_);
v___x_2975_ = lean_box(v_run_2941_);
v___x_2976_ = lean_box(v___x_2955_);
v___x_2977_ = lean_box(v_printLibDir_2942_);
v___f_2978_ = lean_alloc_closure((void*)(l___private_Lean_Shell_0__Lean_shellMain___lam__1___boxed), 19, 18);
lean_closure_set(v___f_2978_, 0, v___x_2973_);
lean_closure_set(v___f_2978_, 1, v_mainModuleName_2939_);
lean_closure_set(v___f_2978_, 2, v_out_2944_);
lean_closure_set(v___f_2978_, 3, v___x_2974_);
lean_closure_set(v___f_2978_, 4, v___x_2967_);
lean_closure_set(v___f_2978_, 5, v_fileName_2940_);
lean_closure_set(v___f_2978_, 6, v___x_2947_);
lean_closure_set(v___f_2978_, 7, v___x_2949_);
lean_closure_set(v___f_2978_, 8, v___x_2950_);
lean_closure_set(v___f_2978_, 9, v___x_2951_);
lean_closure_set(v___f_2978_, 10, v___x_2952_);
lean_closure_set(v___f_2978_, 11, v___x_2953_);
lean_closure_set(v___f_2978_, 12, v___x_2936_);
lean_closure_set(v___f_2978_, 13, v___x_2954_);
lean_closure_set(v___f_2978_, 14, v___x_2975_);
lean_closure_set(v___f_2978_, 15, v___x_2976_);
lean_closure_set(v___f_2978_, 16, v___x_2948_);
lean_closure_set(v___f_2978_, 17, v___x_2977_);
return l_Lean_profileitIOUnsafe___redArg(v___x_2946_, v___x_2943_, v___f_2978_, v___x_2949_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_shellMain___lam__2___boxed(lean_object* v___x_2981_, lean_object* v___x_2982_, lean_object* v_val_2983_, lean_object* v_mainModuleName_2984_, lean_object* v_fileName_2985_, lean_object* v_run_2986_, lean_object* v_printLibDir_2987_, lean_object* v___x_2988_, lean_object* v_out_2989_, lean_object* v___y_2990_){
_start:
{
uint8_t v___x_12731__boxed_2991_; uint8_t v_run_boxed_2992_; uint8_t v_printLibDir_boxed_2993_; lean_object* v_res_2994_; 
v___x_12731__boxed_2991_ = lean_unbox(v___x_2982_);
v_run_boxed_2992_ = lean_unbox(v_run_2986_);
v_printLibDir_boxed_2993_ = lean_unbox(v_printLibDir_2987_);
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_shellMain___lam__2(v___x_2981_, v___x_12731__boxed_2991_, v_val_2983_, v_mainModuleName_2984_, v_fileName_2985_, v_run_boxed_2992_, v_printLibDir_boxed_2993_, v___x_2988_, v_out_2989_);
v_res_2994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2994_, 0, _res.v0);
}
lean_dec_ref(v___x_2988_);
return v_res_2994_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_shellMain_spec__3___redArg(lean_object* v_val_2995_, lean_object* v_a_2996_, lean_object* v_b_2997_){
_start:
{
lean_object* v_str_2998_; lean_object* v_startInclusive_2999_; lean_object* v_endExclusive_3000_; lean_object* v___x_3001_; uint8_t v_decide_3002_; 
v_str_2998_ = lean_ctor_get(v_val_2995_, 0);
v_startInclusive_2999_ = lean_ctor_get(v_val_2995_, 1);
v_endExclusive_3000_ = lean_ctor_get(v_val_2995_, 2);
v___x_3001_ = lean_nat_sub(v_endExclusive_3000_, v_startInclusive_2999_);
v_decide_3002_ = lean_nat_dec_eq(v_a_2996_, v___x_3001_);
lean_dec(v___x_3001_);
if (v_decide_3002_ == 0)
{
lean_object* v___x_3003_; uint32_t v___x_3004_; uint32_t v___x_3005_; uint8_t v___x_3006_; 
v___x_3003_ = lean_nat_add(v_startInclusive_2999_, v_a_2996_);
v___x_3004_ = lean_string_utf8_get_fast(v_str_2998_, v___x_3003_);
v___x_3005_ = 10;
v___x_3006_ = lean_uint32_dec_eq(v___x_3004_, v___x_3005_);
if (v___x_3006_ == 0)
{
lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; 
lean_dec(v_a_2996_);
v___x_3007_ = lean_box(0);
v___x_3008_ = lean_string_utf8_next_fast(v_str_2998_, v___x_3003_);
lean_dec(v___x_3003_);
v___x_3009_ = lean_nat_sub(v___x_3008_, v_startInclusive_2999_);
v_a_2996_ = v___x_3009_;
v_b_2997_ = v___x_3007_;
goto _start;
}
else
{
lean_object* v___x_3011_; 
lean_dec(v___x_3003_);
v___x_3011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3011_, 0, v_a_2996_);
return v___x_3011_;
}
}
else
{
lean_dec(v_a_2996_);
lean_inc(v_b_2997_);
return v_b_2997_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_shellMain_spec__3___redArg___boxed(lean_object* v_val_3012_, lean_object* v_a_3013_, lean_object* v_b_3014_){
_start:
{
lean_object* v_res_3015_; 
v_res_3015_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_shellMain_spec__3___redArg(v_val_3012_, v_a_3013_, v_b_3014_);
lean_dec(v_b_3014_);
lean_dec_ref(v_val_3012_);
return v_res_3015_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00__private_Lean_Shell_0__Lean_shellMain_spec__0(lean_object* v_s_3016_){
_start:
{
uint32_t v___x_3018_; lean_object* v___x_3019_; 
v___x_3018_ = 10;
v___x_3019_ = lean_string_push(v_s_3016_, v___x_3018_);
return l_IO_eprint___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__0(v___x_3019_);
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lean_Shell_0__Lean_shellMain_spec__0___boxed(lean_object* v_s_3022_, lean_object* v_a_3023_){
_start:
{
lean_object* v_res_3024_; 
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lean_Shell_0__Lean_shellMain_spec__0(v_s_3022_);
v_res_3024_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3024_, 0, _res.v0);
}
return v_res_3024_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00__private_Lean_Shell_0__Lean_shellMain_spec__4(lean_object* v_s_3025_){
_start:
{
uint32_t v___x_3027_; lean_object* v___x_3028_; 
v___x_3027_ = 10;
v___x_3028_ = lean_string_push(v_s_3025_, v___x_3027_);
return l_IO_print___at___00IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3_spec__5(v___x_3028_);
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lean_Shell_0__Lean_shellMain_spec__4___boxed(lean_object* v_s_3031_, lean_object* v_a_3032_){
_start:
{
lean_object* v_res_3033_; 
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lean_Shell_0__Lean_shellMain_spec__4(v_s_3031_);
v_res_3033_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3033_, 0, _res.v0);
}
return v_res_3033_;
}
}
static uint8_t _init_l___private_Lean_Shell_0__Lean_shellMain___closed__1(void){
_start:
{
lean_object* v___x_3035_; uint8_t v___x_3036_; 
v___x_3035_ = lean_box(0);
v___x_3036_ = lean_internal_has_address_sanitizer(v___x_3035_);
return v___x_3036_;
}
}
static lean_object* _init_l___private_Lean_Shell_0__Lean_shellMain___closed__2(void){
_start:
{
lean_object* v___x_3037_; lean_object* v___x_3038_; 
v___x_3037_ = lean_box(0);
v___x_3038_ = lean_internal_get_option_overrides(v___x_3037_);
return v___x_3038_;
}
}
LEAN_EXPORT lean_object* lean_shell_main(lean_object* v_args_3049_, lean_object* v_opts_3050_){
_start:
{
lean_object* v_fns_3053_; uint8_t v___y_3060_; uint8_t v_printPrefix_3063_; 
v_printPrefix_3063_ = lean_ctor_get_uint8(v_opts_3050_, sizeof(void*)*13 + 9);
if (v_printPrefix_3063_ == 0)
{
uint8_t v_printLibDir_3064_; 
v_printLibDir_3064_ = lean_ctor_get_uint8(v_opts_3050_, sizeof(void*)*13 + 10);
if (v_printLibDir_3064_ == 0)
{
lean_object* v_leanOpts_3065_; lean_object* v_forwardedArgs_3066_; uint8_t v_component_3067_; uint8_t v_useStdin_3068_; uint8_t v_onlyDeps_3069_; uint8_t v_onlySrcDeps_3070_; uint8_t v_depsJson_3071_; uint32_t v_trustLevel_3072_; lean_object* v_rootDir_x3f_3073_; lean_object* v_setupFileName_x3f_3074_; lean_object* v_oleanFileName_x3f_3075_; lean_object* v_ileanFileName_x3f_3076_; lean_object* v_cFileName_x3f_3077_; lean_object* v_bcFileName_x3f_3078_; uint8_t v_jsonOutput_3079_; lean_object* v_errorOnKinds_3080_; uint8_t v_printStats_3081_; uint8_t v_run_3082_; lean_object* v_incrSaveFileName_x3f_3083_; lean_object* v_incrLoadFileName_x3f_3084_; lean_object* v_incrHeaderSaveFileName_x3f_3085_; lean_object* v___f_3086_; lean_object* v___y_3088_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___y_3107_; lean_object* v___y_3108_; lean_object* v___y_3109_; uint8_t v___x_3133_; lean_object* v___y_3145_; lean_object* v___y_3146_; lean_object* v___y_3147_; lean_object* v___y_3148_; lean_object* v___y_3149_; lean_object* v_mainModuleName_3150_; lean_object* v___y_3183_; lean_object* v___y_3184_; lean_object* v___y_3185_; lean_object* v___y_3186_; lean_object* v_contents_3187_; lean_object* v___y_3223_; lean_object* v___y_3224_; lean_object* v___y_3225_; lean_object* v___y_3226_; lean_object* v_str_3227_; lean_object* v_startInclusive_3228_; lean_object* v_endExclusive_3229_; lean_object* v___y_3230_; lean_object* v___y_3231_; lean_object* v___y_3251_; lean_object* v___y_3252_; lean_object* v___y_3253_; lean_object* v___y_3254_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v_fileName_3306_; lean_object* v___y_3311_; lean_object* v___y_3312_; lean_object* v___y_3325_; uint8_t v___y_3326_; lean_object* v___y_3327_; uint8_t v___y_3330_; lean_object* v_fst_3331_; lean_object* v_snd_3332_; uint8_t v___y_3334_; lean_object* v___x_3357_; lean_object* v_maxMemory_3358_; lean_object* v___x_3359_; uint8_t v___x_3360_; 
v_leanOpts_3065_ = lean_ctor_get(v_opts_3050_, 0);
lean_inc_ref(v_leanOpts_3065_);
v_forwardedArgs_3066_ = lean_ctor_get(v_opts_3050_, 1);
lean_inc_ref(v_forwardedArgs_3066_);
v_component_3067_ = lean_ctor_get_uint8(v_opts_3050_, sizeof(void*)*13 + 8);
v_useStdin_3068_ = lean_ctor_get_uint8(v_opts_3050_, sizeof(void*)*13 + 11);
v_onlyDeps_3069_ = lean_ctor_get_uint8(v_opts_3050_, sizeof(void*)*13 + 12);
v_onlySrcDeps_3070_ = lean_ctor_get_uint8(v_opts_3050_, sizeof(void*)*13 + 13);
v_depsJson_3071_ = lean_ctor_get_uint8(v_opts_3050_, sizeof(void*)*13 + 14);
v_trustLevel_3072_ = lean_ctor_get_uint32(v_opts_3050_, sizeof(void*)*13);
v_rootDir_x3f_3073_ = lean_ctor_get(v_opts_3050_, 3);
lean_inc(v_rootDir_x3f_3073_);
v_setupFileName_x3f_3074_ = lean_ctor_get(v_opts_3050_, 4);
lean_inc(v_setupFileName_x3f_3074_);
v_oleanFileName_x3f_3075_ = lean_ctor_get(v_opts_3050_, 5);
lean_inc(v_oleanFileName_x3f_3075_);
v_ileanFileName_x3f_3076_ = lean_ctor_get(v_opts_3050_, 6);
lean_inc(v_ileanFileName_x3f_3076_);
v_cFileName_x3f_3077_ = lean_ctor_get(v_opts_3050_, 7);
lean_inc(v_cFileName_x3f_3077_);
v_bcFileName_x3f_3078_ = lean_ctor_get(v_opts_3050_, 8);
lean_inc(v_bcFileName_x3f_3078_);
v_jsonOutput_3079_ = lean_ctor_get_uint8(v_opts_3050_, sizeof(void*)*13 + 15);
v_errorOnKinds_3080_ = lean_ctor_get(v_opts_3050_, 9);
lean_inc_ref(v_errorOnKinds_3080_);
v_printStats_3081_ = lean_ctor_get_uint8(v_opts_3050_, sizeof(void*)*13 + 16);
v_run_3082_ = lean_ctor_get_uint8(v_opts_3050_, sizeof(void*)*13 + 17);
v_incrSaveFileName_x3f_3083_ = lean_ctor_get(v_opts_3050_, 10);
lean_inc(v_incrSaveFileName_x3f_3083_);
v_incrLoadFileName_x3f_3084_ = lean_ctor_get(v_opts_3050_, 11);
lean_inc(v_incrLoadFileName_x3f_3084_);
v_incrHeaderSaveFileName_x3f_3085_ = lean_ctor_get(v_opts_3050_, 12);
lean_inc(v_incrHeaderSaveFileName_x3f_3085_);
lean_dec_ref(v_opts_3050_);
v___f_3086_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___closed__0));
v___x_3104_ = lean_obj_once(&l___private_Lean_Shell_0__Lean_shellMain___closed__2, &l___private_Lean_Shell_0__Lean_shellMain___closed__2_once, _init_l___private_Lean_Shell_0__Lean_shellMain___closed__2);
v___x_3105_ = l_Lean_Options_mergeBy(v___f_3086_, v_leanOpts_3065_, v___x_3104_);
v___x_3133_ = 1;
v___x_3357_ = l___private_Lean_Shell_0__Lean_maxMemory;
v_maxMemory_3358_ = l_Lean_Option_get___at___00__private_Lean_Shell_0__Lean_shellMain_spec__1(v___x_3105_, v___x_3357_);
v___x_3359_ = lean_unsigned_to_nat(0u);
v___x_3360_ = lean_nat_dec_eq(v_maxMemory_3358_, v___x_3359_);
if (v___x_3360_ == 0)
{
size_t v___x_3361_; size_t v___x_3362_; size_t v___x_3363_; size_t v___x_3364_; lean_object* v___x_3365_; 
v___x_3361_ = lean_usize_of_nat(v_maxMemory_3358_);
lean_dec(v_maxMemory_3358_);
v___x_3362_ = ((size_t)10ULL);
v___x_3363_ = lean_usize_shift_left(v___x_3361_, v___x_3362_);
v___x_3364_ = lean_usize_shift_left(v___x_3363_, v___x_3362_);
v___x_3365_ = lean_internal_set_max_memory(v___x_3364_);
goto v___jp_3348_;
}
else
{
lean_dec(v_maxMemory_3358_);
goto v___jp_3348_;
}
v___jp_3087_:
{
lean_object* v___x_3089_; uint8_t v___x_3090_; 
v___x_3089_ = lean_display_cumulative_profiling_times();
v___x_3090_ = lean_uint8_once(&l___private_Lean_Shell_0__Lean_shellMain___closed__1, &l___private_Lean_Shell_0__Lean_shellMain___closed__1_once, _init_l___private_Lean_Shell_0__Lean_shellMain___closed__1);
if (v___x_3090_ == 0)
{
if (!lean_is_scalar(v___y_3088_))
{
uint8_t v___x_3092_; 
lean_dec_ref_known(v___y_3088_, 1);
v___x_3092_ = 0;
v___y_3060_ = v___x_3092_;
goto v___jp_3059_;
}
else
{
uint8_t v___x_3091_; 
v___x_3091_ = 1;
v___y_3060_ = v___x_3091_;
goto v___jp_3059_;
}
}
else
{
if (!lean_is_scalar(v___y_3088_))
{
lean_object* v___x_3096_; uint8_t v_isShared_3097_; uint8_t v_isSharedCheck_3102_; 
v_isSharedCheck_3102_ = !lean_is_exclusive(v___y_3088_);
if (v_isSharedCheck_3102_ == 0)
{
lean_object* v_unused_3103_; 
v_unused_3103_ = lean_ctor_get(v___y_3088_, 0);
lean_dec(v_unused_3103_);
v___x_3096_ = v___y_3088_;
v_isShared_3097_ = v_isSharedCheck_3102_;
goto v_resetjp_3095_;
}
else
{
lean_dec(v___y_3088_);
v___x_3096_ = lean_box(0);
v_isShared_3097_ = v_isSharedCheck_3102_;
goto v_resetjp_3095_;
}
v_resetjp_3095_:
{
lean_object* v___x_3098_; lean_object* v___x_3100_; 
v___x_3098_ = l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1;
if (v_isShared_3097_ == 0)
{
lean_ctor_set_tag(v___x_3096_, 0);
lean_ctor_set(v___x_3096_, 0, v___x_3098_);
v___x_3100_ = v___x_3096_;
goto v_reusejp_3099_;
}
else
{
lean_object* v_reuseFailAlloc_3101_; 
v_reuseFailAlloc_3101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3101_, 0, v___x_3098_);
v___x_3100_ = v_reuseFailAlloc_3101_;
goto v_reusejp_3099_;
}
v_reusejp_3099_:
{
return v___x_3100_;
}
}
}
else
{
lean_object* v___x_3093_; lean_object* v___x_3094_; 
v___x_3093_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_3094_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3094_, 0, v___x_3093_);
return v___x_3094_;
}
}
}
v___jp_3106_:
{
if (lean_obj_tag(v_bcFileName_x3f_3078_) == 1)
{
lean_object* v_val_3110_; lean_object* v___x_3111_; 
v_val_3110_ = lean_ctor_get(v_bcFileName_x3f_3078_, 0);
lean_inc(v_val_3110_);
lean_dec_ref_known(v_bcFileName_x3f_3078_, 1);
v___x_3111_ = lean_init_llvm();
if (lean_ptr_tag(v___x_3111_) == 0)
{
lean_object* v___x_3113_; uint8_t v_isShared_3114_; uint8_t v_isSharedCheck_3123_; 
v_isSharedCheck_3123_ = !lean_is_exclusive(v___x_3111_);
if (v_isSharedCheck_3123_ == 0)
{
lean_object* v_unused_3124_; 
v_unused_3124_ = lean_ctor_get(v___x_3111_, 0);
lean_dec(v_unused_3124_);
v___x_3113_ = v___x_3111_;
v_isShared_3114_ = v_isSharedCheck_3123_;
goto v_resetjp_3112_;
}
else
{
lean_dec(v___x_3111_);
v___x_3113_ = lean_box(0);
v_isShared_3114_ = v_isSharedCheck_3123_;
goto v_resetjp_3112_;
}
v_resetjp_3112_:
{
lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; lean_object* v___y_3118_; uint8_t v___y_3119_; 
v___x_3115_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___closed__3));
v___x_3116_ = lean_alloc_closure((void*)(l___private_Lean_Shell_0__Lean_emitLLVM___boxed), 4, 3);
lean_closure_set(v___x_3116_, 0, v___y_3108_);
lean_closure_set(v___x_3116_, 1, v___y_3109_);
lean_closure_set(v___x_3116_, 2, v_val_3110_);
v___x_3117_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitIOUnsafe___redArg(v___x_3115_, v___x_3105_, v___x_3116_, v___x_3117_);
v___y_3118_ = _res.v0;
v___y_3119_ = _res.v1;
}
lean_dec_ref(v___x_3105_);
if (v___y_3119_ == 0)
{
lean_dec(v___y_3118_);
lean_del_object(v___x_3113_);
v___y_3088_ = v___y_3107_;
goto v___jp_3087_;
}
else
{
lean_object* v___x_3121_; 
lean_dec(v___y_3107_);
if (v_isShared_3114_ == 0)
{
lean_ctor_set_tag(v___x_3113_, 1);
lean_ctor_set(v___x_3113_, 0, v___y_3118_);
v___x_3121_ = v___x_3113_;
goto v_reusejp_3120_;
}
else
{
lean_object* v_reuseFailAlloc_3122_; 
v_reuseFailAlloc_3122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3122_, 0, v___y_3118_);
v___x_3121_ = v_reuseFailAlloc_3122_;
goto v_reusejp_3120_;
}
v_reusejp_3120_:
{
return v___x_3121_;
}
}
}
}
else
{
lean_object* v_a_3125_; lean_object* v___x_3127_; uint8_t v_isShared_3128_; uint8_t v_isSharedCheck_3132_; 
lean_dec(v_val_3110_);
lean_dec(v___y_3109_);
lean_dec_ref(v___y_3108_);
lean_dec(v___y_3107_);
lean_dec_ref(v___x_3105_);
v_a_3125_ = lean_ctor_get(v___x_3111_, 0);
v_isSharedCheck_3132_ = !lean_is_exclusive(v___x_3111_);
if (v_isSharedCheck_3132_ == 0)
{
v___x_3127_ = v___x_3111_;
v_isShared_3128_ = v_isSharedCheck_3132_;
goto v_resetjp_3126_;
}
else
{
lean_inc(v_a_3125_);
lean_dec(v___x_3111_);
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
v_reuseFailAlloc_3131_ = lean_alloc_ctor(1, 1, 0);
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
}
else
{
lean_dec(v___y_3109_);
lean_dec_ref(v___y_3108_);
lean_dec_ref(v___x_3105_);
lean_dec(v_bcFileName_x3f_3078_);
v___y_3088_ = v___y_3107_;
goto v___jp_3087_;
}
}
v___jp_3134_:
{
lean_object* v___x_3135_; lean_object* v___y_3136_; uint8_t v___y_3137_; 
v___x_3135_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___closed__4));
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lean_Shell_0__Lean_shellMain_spec__0(v___x_3135_);
v___y_3136_ = _res.v0;
v___y_3137_ = _res.v1;
}
if (v___y_3137_ == 0)
{
lean_object* v___y_3138_; uint8_t v___y_3139_; 
lean_dec(v___y_3136_);
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_displayHelp(v___x_3133_);
v___y_3138_ = _res.v0;
v___y_3139_ = _res.v1;
}
if (v___y_3139_ == 0)
{
lean_object* v___x_3140_; lean_object* v___x_3141_; 
lean_dec(v___y_3138_);
v___x_3140_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_3141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3141_, 0, v___x_3140_);
return v___x_3141_;
}
else
{
lean_object* v___x_3142_; 
v___x_3142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3142_, 0, v___y_3138_);
return v___x_3142_;
}
}
else
{
lean_object* v___x_3143_; 
v___x_3143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3143_, 0, v___y_3136_);
return v___x_3143_;
}
}
v___jp_3144_:
{
lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___y_3153_; uint8_t v___y_3154_; 
v___x_3151_ = lean_unsigned_to_nat(0u);
v___x_3152_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___closed__5));
lean_inc(v_mainModuleName_3150_);
lean_inc_ref(v___x_3105_);
{
struct lean_results_1 _res = l_Lean_Elab_runFrontend(v___y_3148_, v___x_3105_, v___y_3149_, v_mainModuleName_3150_, v_trustLevel_3072_, v_oleanFileName_x3f_3075_, v_ileanFileName_x3f_3076_, v_jsonOutput_3079_, v_errorOnKinds_3080_, v___x_3152_, v_printStats_3081_, v___y_3147_, v_incrSaveFileName_x3f_3083_, v_incrLoadFileName_x3f_3084_, v_incrHeaderSaveFileName_x3f_3085_);
v___y_3153_ = _res.v0;
v___y_3154_ = _res.v1;
}
lean_dec_ref(v_errorOnKinds_3080_);
lean_dec(v_ileanFileName_x3f_3076_);
if (v___y_3154_ == 0)
{
if (lean_obj_tag(v___y_3153_) == 1)
{
if (v_run_3082_ == 0)
{
lean_dec(v___y_3146_);
if (lean_obj_tag(v_cFileName_x3f_3077_) == 1)
{
lean_object* v_val_3155_; lean_object* v_val_3156_; lean_object* v___x_3158_; uint8_t v_isShared_3159_; uint8_t v_isSharedCheck_3169_; 
v_val_3155_ = lean_ctor_get(v___y_3153_, 0);
lean_inc(v_val_3155_);
v_val_3156_ = lean_ctor_get(v_cFileName_x3f_3077_, 0);
v_isSharedCheck_3169_ = !lean_is_exclusive(v_cFileName_x3f_3077_);
if (v_isSharedCheck_3169_ == 0)
{
v___x_3158_ = v_cFileName_x3f_3077_;
v_isShared_3159_ = v_isSharedCheck_3169_;
goto v_resetjp_3157_;
}
else
{
lean_inc(v_val_3156_);
lean_dec(v_cFileName_x3f_3077_);
v___x_3158_ = lean_box(0);
v_isShared_3159_ = v_isSharedCheck_3169_;
goto v_resetjp_3157_;
}
v_resetjp_3157_:
{
lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___f_3163_; lean_object* v___y_3164_; uint8_t v___y_3165_; 
v___x_3160_ = lean_box(v___x_3133_);
v___x_3161_ = lean_box(v_run_3082_);
v___x_3162_ = lean_box(v_printLibDir_3064_);
lean_inc_ref(v___x_3105_);
lean_inc(v_mainModuleName_3150_);
lean_inc(v_val_3155_);
v___f_3163_ = lean_alloc_closure((void*)(l___private_Lean_Shell_0__Lean_shellMain___lam__2___boxed), 10, 8);
lean_closure_set(v___f_3163_, 0, v___x_3151_);
lean_closure_set(v___f_3163_, 1, v___x_3160_);
lean_closure_set(v___f_3163_, 2, v_val_3155_);
lean_closure_set(v___f_3163_, 3, v_mainModuleName_3150_);
lean_closure_set(v___f_3163_, 4, v___y_3145_);
lean_closure_set(v___f_3163_, 5, v___x_3161_);
lean_closure_set(v___f_3163_, 6, v___x_3162_);
lean_closure_set(v___f_3163_, 7, v___x_3105_);
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_shellMain_writeFileAtomically(v_val_3156_, v___f_3163_);
v___y_3164_ = _res.v0;
v___y_3165_ = _res.v1;
}
if (v___y_3165_ == 0)
{
lean_dec(v___y_3164_);
lean_del_object(v___x_3158_);
v___y_3107_ = v___y_3153_;
v___y_3108_ = v_val_3155_;
v___y_3109_ = v_mainModuleName_3150_;
goto v___jp_3106_;
}
else
{
lean_object* v___x_3167_; 
lean_dec(v_val_3155_);
lean_dec_ref_known(v___y_3153_, 1);
lean_dec(v_mainModuleName_3150_);
lean_dec_ref(v___x_3105_);
lean_dec(v_bcFileName_x3f_3078_);
if (v_isShared_3159_ == 0)
{
lean_ctor_set(v___x_3158_, 0, v___y_3164_);
v___x_3167_ = v___x_3158_;
goto v_reusejp_3166_;
}
else
{
lean_object* v_reuseFailAlloc_3168_; 
v_reuseFailAlloc_3168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3168_, 0, v___y_3164_);
v___x_3167_ = v_reuseFailAlloc_3168_;
goto v_reusejp_3166_;
}
v_reusejp_3166_:
{
return v___x_3167_;
}
}
}
}
else
{
lean_object* v_val_3170_; 
lean_dec_ref(v___y_3145_);
lean_dec(v_cFileName_x3f_3077_);
v_val_3170_ = lean_ctor_get(v___y_3153_, 0);
lean_inc(v_val_3170_);
v___y_3107_ = v___y_3153_;
v___y_3108_ = v_val_3170_;
v___y_3109_ = v_mainModuleName_3150_;
goto v___jp_3106_;
}
}
else
{
lean_object* v_val_3171_; lean_object* v___x_3173_; uint8_t v_isShared_3174_; uint8_t v_isSharedCheck_3180_; 
lean_dec(v_mainModuleName_3150_);
lean_dec_ref(v___y_3145_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
v_val_3171_ = lean_ctor_get(v___y_3153_, 0);
v_isSharedCheck_3180_ = !lean_is_exclusive(v___y_3153_);
if (v_isSharedCheck_3180_ == 0)
{
v___x_3173_ = v___y_3153_;
v_isShared_3174_ = v_isSharedCheck_3180_;
goto v_resetjp_3172_;
}
else
{
lean_inc(v_val_3171_);
lean_dec(v___y_3153_);
v___x_3173_ = lean_box(0);
v_isShared_3174_ = v_isSharedCheck_3180_;
goto v_resetjp_3172_;
}
v_resetjp_3172_:
{
uint32_t v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3178_; 
v___x_3175_ = lean_eval_main(v_val_3171_, v___x_3105_, v___y_3146_);
lean_dec(v___y_3146_);
lean_dec_ref(v___x_3105_);
lean_dec(v_val_3171_);
v___x_3176_ = lean_box_uint32(v___x_3175_);
if (v_isShared_3174_ == 0)
{
lean_ctor_set_tag(v___x_3173_, 0);
lean_ctor_set(v___x_3173_, 0, v___x_3176_);
v___x_3178_ = v___x_3173_;
goto v_reusejp_3177_;
}
else
{
lean_object* v_reuseFailAlloc_3179_; 
v_reuseFailAlloc_3179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3179_, 0, v___x_3176_);
v___x_3178_ = v_reuseFailAlloc_3179_;
goto v_reusejp_3177_;
}
v_reusejp_3177_:
{
return v___x_3178_;
}
}
}
}
else
{
lean_dec(v_mainModuleName_3150_);
lean_dec(v___y_3146_);
lean_dec_ref(v___y_3145_);
lean_dec_ref(v___x_3105_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
v___y_3088_ = v___y_3153_;
goto v___jp_3087_;
}
}
else
{
lean_object* v___x_3181_; 
lean_dec(v_mainModuleName_3150_);
lean_dec(v___y_3146_);
lean_dec_ref(v___y_3145_);
lean_dec_ref(v___x_3105_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
v___x_3181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3181_, 0, v___y_3153_);
return v___x_3181_;
}
}
v___jp_3182_:
{
if (!lean_is_scalar(v_setupFileName_x3f_3074_))
{
lean_object* v_val_3210_; lean_object* v___x_3212_; uint8_t v_isShared_3213_; uint8_t v_isSharedCheck_3221_; 
lean_dec(v___y_3185_);
lean_dec(v_rootDir_x3f_3073_);
v_val_3210_ = lean_ctor_get(v_setupFileName_x3f_3074_, 0);
v_isSharedCheck_3221_ = !lean_is_exclusive(v_setupFileName_x3f_3074_);
if (v_isSharedCheck_3221_ == 0)
{
v___x_3212_ = v_setupFileName_x3f_3074_;
v_isShared_3213_ = v_isSharedCheck_3221_;
goto v_resetjp_3211_;
}
else
{
lean_inc(v_val_3210_);
lean_dec(v_setupFileName_x3f_3074_);
v___x_3212_ = lean_box(0);
v_isShared_3213_ = v_isSharedCheck_3221_;
goto v_resetjp_3211_;
}
v_resetjp_3211_:
{
lean_object* v___y_3214_; uint8_t v___y_3215_; 
{
struct lean_results_1 _res = l_Lean_ModuleSetup_load(v_val_3210_);
v___y_3214_ = _res.v0;
v___y_3215_ = _res.v1;
}
lean_dec(v_val_3210_);
if (v___y_3215_ == 0)
{
lean_object* v_name_3216_; lean_object* v___x_3218_; 
v_name_3216_ = lean_ctor_get(v___y_3214_, 0);
lean_inc(v_name_3216_);
if (v_isShared_3213_ == 0)
{
lean_ctor_set(v___x_3212_, 0, v___y_3214_);
v___x_3218_ = v___x_3212_;
goto v_reusejp_3217_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3219_, 0, v___y_3214_);
v___x_3218_ = v_reuseFailAlloc_3219_;
goto v_reusejp_3217_;
}
v_reusejp_3217_:
{
v___y_3145_ = v___y_3183_;
v___y_3146_ = v___y_3184_;
v___y_3147_ = v___x_3218_;
v___y_3148_ = v_contents_3187_;
v___y_3149_ = v___y_3186_;
v_mainModuleName_3150_ = v_name_3216_;
goto v___jp_3144_;
}
}
else
{
lean_object* v___x_3220_; 
lean_del_object(v___x_3212_);
lean_dec_ref(v_contents_3187_);
lean_dec_ref(v___y_3186_);
lean_dec(v___y_3184_);
lean_dec_ref(v___y_3183_);
lean_dec_ref(v___x_3105_);
lean_dec(v_incrHeaderSaveFileName_x3f_3085_);
lean_dec(v_incrLoadFileName_x3f_3084_);
lean_dec(v_incrSaveFileName_x3f_3083_);
lean_dec_ref(v_errorOnKinds_3080_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
lean_dec(v_ileanFileName_x3f_3076_);
lean_dec(v_oleanFileName_x3f_3075_);
v___x_3220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3220_, 0, v___y_3214_);
return v___x_3220_;
}
}
}
else
{
lean_object* v___x_3188_; 
v___x_3188_ = lean_box(0);
if (lean_obj_tag(v___y_3185_) == 1)
{
lean_object* v_val_3189_; lean_object* v___y_3190_; uint8_t v___y_3191_; 
v_val_3189_ = lean_ctor_get(v___y_3185_, 0);
lean_inc(v_val_3189_);
lean_dec_ref_known(v___y_3185_, 1);
{
struct lean_results_1 _res = l_Lean_moduleNameOfFileName(v_val_3189_, v_rootDir_x3f_3073_);
v___y_3190_ = _res.v0;
v___y_3191_ = _res.v1;
}
if (v___y_3191_ == 0)
{
v___y_3145_ = v___y_3183_;
v___y_3146_ = v___y_3184_;
v___y_3147_ = v___x_3188_;
v___y_3148_ = v_contents_3187_;
v___y_3149_ = v___y_3186_;
v_mainModuleName_3150_ = v___y_3190_;
goto v___jp_3144_;
}
else
{
if (!lean_is_scalar(v_oleanFileName_x3f_3075_))
{
lean_object* v___x_3202_; uint8_t v_isShared_3203_; uint8_t v_isSharedCheck_3207_; 
lean_dec_ref(v_contents_3187_);
lean_dec_ref(v___y_3186_);
lean_dec(v___y_3184_);
lean_dec_ref(v___y_3183_);
lean_dec_ref(v___x_3105_);
lean_dec(v_incrHeaderSaveFileName_x3f_3085_);
lean_dec(v_incrLoadFileName_x3f_3084_);
lean_dec(v_incrSaveFileName_x3f_3083_);
lean_dec_ref(v_errorOnKinds_3080_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
lean_dec(v_ileanFileName_x3f_3076_);
v_isSharedCheck_3207_ = !lean_is_exclusive(v_oleanFileName_x3f_3075_);
if (v_isSharedCheck_3207_ == 0)
{
lean_object* v_unused_3208_; 
v_unused_3208_ = lean_ctor_get(v_oleanFileName_x3f_3075_, 0);
lean_dec(v_unused_3208_);
v___x_3202_ = v_oleanFileName_x3f_3075_;
v_isShared_3203_ = v_isSharedCheck_3207_;
goto v_resetjp_3201_;
}
else
{
lean_dec(v_oleanFileName_x3f_3075_);
v___x_3202_ = lean_box(0);
v_isShared_3203_ = v_isSharedCheck_3207_;
goto v_resetjp_3201_;
}
v_resetjp_3201_:
{
lean_object* v___x_3205_; 
if (v_isShared_3203_ == 0)
{
lean_ctor_set(v___x_3202_, 0, v___y_3190_);
v___x_3205_ = v___x_3202_;
goto v_reusejp_3204_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v___y_3190_);
v___x_3205_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3204_;
}
v_reusejp_3204_:
{
return v___x_3205_;
}
}
}
else
{
if (!lean_is_scalar(v_cFileName_x3f_3077_))
{
lean_object* v___x_3194_; uint8_t v_isShared_3195_; uint8_t v_isSharedCheck_3199_; 
lean_dec_ref(v_contents_3187_);
lean_dec_ref(v___y_3186_);
lean_dec(v___y_3184_);
lean_dec_ref(v___y_3183_);
lean_dec_ref(v___x_3105_);
lean_dec(v_incrHeaderSaveFileName_x3f_3085_);
lean_dec(v_incrLoadFileName_x3f_3084_);
lean_dec(v_incrSaveFileName_x3f_3083_);
lean_dec_ref(v_errorOnKinds_3080_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_ileanFileName_x3f_3076_);
v_isSharedCheck_3199_ = !lean_is_exclusive(v_cFileName_x3f_3077_);
if (v_isSharedCheck_3199_ == 0)
{
lean_object* v_unused_3200_; 
v_unused_3200_ = lean_ctor_get(v_cFileName_x3f_3077_, 0);
lean_dec(v_unused_3200_);
v___x_3194_ = v_cFileName_x3f_3077_;
v_isShared_3195_ = v_isSharedCheck_3199_;
goto v_resetjp_3193_;
}
else
{
lean_dec(v_cFileName_x3f_3077_);
v___x_3194_ = lean_box(0);
v_isShared_3195_ = v_isSharedCheck_3199_;
goto v_resetjp_3193_;
}
v_resetjp_3193_:
{
lean_object* v___x_3197_; 
if (v_isShared_3195_ == 0)
{
lean_ctor_set(v___x_3194_, 0, v___y_3190_);
v___x_3197_ = v___x_3194_;
goto v_reusejp_3196_;
}
else
{
lean_object* v_reuseFailAlloc_3198_; 
v_reuseFailAlloc_3198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3198_, 0, v___y_3190_);
v___x_3197_ = v_reuseFailAlloc_3198_;
goto v_reusejp_3196_;
}
v_reusejp_3196_:
{
return v___x_3197_;
}
}
}
else
{
lean_object* v___x_3192_; 
lean_dec(v___y_3190_);
v___x_3192_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___closed__7));
v___y_3145_ = v___y_3183_;
v___y_3146_ = v___y_3184_;
v___y_3147_ = v___x_3188_;
v___y_3148_ = v_contents_3187_;
v___y_3149_ = v___y_3186_;
v_mainModuleName_3150_ = v___x_3192_;
goto v___jp_3144_;
}
}
}
}
else
{
lean_object* v___x_3209_; 
lean_dec(v___y_3185_);
lean_dec(v_rootDir_x3f_3073_);
v___x_3209_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___closed__7));
v___y_3145_ = v___y_3183_;
v___y_3146_ = v___y_3184_;
v___y_3147_ = v___x_3188_;
v___y_3148_ = v_contents_3187_;
v___y_3149_ = v___y_3186_;
v_mainModuleName_3150_ = v___x_3209_;
goto v___jp_3144_;
}
}
}
v___jp_3222_:
{
lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; uint8_t v___x_3238_; 
v___x_3232_ = lean_nat_add(v_startInclusive_3228_, v___y_3231_);
lean_dec(v___y_3231_);
lean_inc(v___x_3232_);
lean_inc_ref(v_str_3227_);
v___x_3233_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3233_, 0, v_str_3227_);
lean_ctor_set(v___x_3233_, 1, v_startInclusive_3228_);
lean_ctor_set(v___x_3233_, 2, v___x_3232_);
v___x_3234_ = l_String_Slice_trimAscii(v___x_3233_);
v___x_3235_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___closed__8));
v___x_3236_ = lean_unsigned_to_nat(5u);
v___x_3237_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3237_, 0, v___x_3235_);
lean_ctor_set(v___x_3237_, 1, v___y_3224_);
lean_ctor_set(v___x_3237_, 2, v___x_3236_);
v___x_3238_ = l_String_Slice_beq(v___x_3234_, v___x_3237_);
lean_dec_ref_known(v___x_3237_, 3);
if (v___x_3238_ == 0)
{
lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___y_3244_; uint8_t v___y_3245_; 
lean_dec(v___x_3232_);
lean_dec_ref(v___y_3230_);
lean_dec(v_endExclusive_3229_);
lean_dec_ref(v_str_3227_);
lean_dec(v___y_3226_);
lean_dec(v___y_3225_);
lean_dec_ref(v___y_3223_);
lean_dec_ref(v___x_3105_);
lean_dec(v_incrHeaderSaveFileName_x3f_3085_);
lean_dec(v_incrLoadFileName_x3f_3084_);
lean_dec(v_incrSaveFileName_x3f_3083_);
lean_dec_ref(v_errorOnKinds_3080_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
lean_dec(v_ileanFileName_x3f_3076_);
lean_dec(v_oleanFileName_x3f_3075_);
lean_dec(v_setupFileName_x3f_3074_);
lean_dec(v_rootDir_x3f_3073_);
v___x_3239_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___closed__9));
v___x_3240_ = l_String_Slice_toString(v___x_3234_);
lean_dec_ref(v___x_3234_);
v___x_3241_ = lean_string_append(v___x_3239_, v___x_3240_);
lean_dec_ref(v___x_3240_);
v___x_3242_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_ShellOptions_process_throwExpectedNumeric___closed__1));
v___x_3243_ = lean_string_append(v___x_3241_, v___x_3242_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lean_Shell_0__Lean_shellMain_spec__0(v___x_3243_);
v___y_3244_ = _res.v0;
v___y_3245_ = _res.v1;
}
if (v___y_3245_ == 0)
{
lean_object* v___x_3246_; lean_object* v___x_3247_; 
lean_dec(v___y_3244_);
v___x_3246_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_3247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3247_, 0, v___x_3246_);
return v___x_3247_;
}
else
{
lean_object* v___x_3248_; 
v___x_3248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3248_, 0, v___y_3244_);
return v___x_3248_;
}
}
else
{
lean_object* v___x_3249_; 
lean_dec_ref(v___x_3234_);
v___x_3249_ = lean_string_utf8_extract_fast(v_str_3227_, v___x_3232_, v_endExclusive_3229_);
lean_dec(v_endExclusive_3229_);
lean_dec(v___x_3232_);
lean_dec_ref(v_str_3227_);
v___y_3183_ = v___y_3223_;
v___y_3184_ = v___y_3225_;
v___y_3185_ = v___y_3226_;
v___y_3186_ = v___y_3230_;
v_contents_3187_ = v___x_3249_;
goto v___jp_3182_;
}
}
v___jp_3250_:
{
if (lean_ptr_tag(v___y_3254_) == 0)
{
lean_object* v_a_3255_; lean_object* v___x_3257_; uint8_t v_isShared_3258_; uint8_t v_isSharedCheck_3294_; 
v_a_3255_ = lean_ctor_get(v___y_3254_, 0);
v_isSharedCheck_3294_ = !lean_is_exclusive(v___y_3254_);
if (v_isSharedCheck_3294_ == 0)
{
v___x_3257_ = v___y_3254_;
v_isShared_3258_ = v_isSharedCheck_3294_;
goto v_resetjp_3256_;
}
else
{
lean_inc(v_a_3255_);
lean_dec(v___y_3254_);
v___x_3257_ = lean_box(0);
v_isShared_3258_ = v_isSharedCheck_3294_;
goto v_resetjp_3256_;
}
v_resetjp_3256_:
{
lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; 
v___x_3259_ = lean_unsigned_to_nat(0u);
v___x_3260_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shortVersionString___closed__0));
v___x_3261_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v_a_3255_, v___x_3259_, v___x_3260_);
lean_dec(v_a_3255_);
if (v_onlyDeps_3069_ == 0)
{
if (v_onlySrcDeps_3070_ == 0)
{
lean_object* v___x_3262_; 
lean_del_object(v___x_3257_);
lean_inc_ref(v___x_3261_);
v___x_3262_ = l_String_dropPrefix_x3f___at___00__private_Lean_Shell_0__Lean_shellMain_spec__2___redArg(v___x_3261_);
if (lean_obj_tag(v___x_3262_) == 1)
{
lean_object* v_val_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; 
lean_dec_ref(v___x_3261_);
v_val_3263_ = lean_ctor_get(v___x_3262_, 0);
lean_inc(v_val_3263_);
lean_dec_ref_known(v___x_3262_, 1);
v___x_3264_ = lean_box(0);
v___x_3265_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_shellMain_spec__3___redArg(v_val_3263_, v___x_3259_, v___x_3264_);
if (!lean_is_scalar(v___x_3265_))
{
lean_object* v_val_3270_; lean_object* v_str_3271_; lean_object* v_startInclusive_3272_; lean_object* v_endExclusive_3273_; 
v_val_3270_ = lean_ctor_get(v___x_3265_, 0);
lean_inc(v_val_3270_);
lean_dec_ref_known(v___x_3265_, 1);
v_str_3271_ = lean_ctor_get(v_val_3263_, 0);
lean_inc_ref(v_str_3271_);
v_startInclusive_3272_ = lean_ctor_get(v_val_3263_, 1);
lean_inc(v_startInclusive_3272_);
v_endExclusive_3273_ = lean_ctor_get(v_val_3263_, 2);
lean_inc(v_endExclusive_3273_);
lean_dec(v_val_3263_);
lean_inc_ref(v___y_3253_);
v___y_3223_ = v___y_3253_;
v___y_3224_ = v___x_3259_;
v___y_3225_ = v___y_3251_;
v___y_3226_ = v___y_3252_;
v_str_3227_ = v_str_3271_;
v_startInclusive_3228_ = v_startInclusive_3272_;
v_endExclusive_3229_ = v_endExclusive_3273_;
v___y_3230_ = v___y_3253_;
v___y_3231_ = v_val_3270_;
goto v___jp_3222_;
}
else
{
lean_object* v_str_3266_; lean_object* v_startInclusive_3267_; lean_object* v_endExclusive_3268_; lean_object* v___x_3269_; 
v_str_3266_ = lean_ctor_get(v_val_3263_, 0);
lean_inc_ref(v_str_3266_);
v_startInclusive_3267_ = lean_ctor_get(v_val_3263_, 1);
lean_inc(v_startInclusive_3267_);
v_endExclusive_3268_ = lean_ctor_get(v_val_3263_, 2);
lean_inc(v_endExclusive_3268_);
lean_dec(v_val_3263_);
v___x_3269_ = lean_nat_sub(v_endExclusive_3268_, v_startInclusive_3267_);
lean_inc_ref(v___y_3253_);
v___y_3223_ = v___y_3253_;
v___y_3224_ = v___x_3259_;
v___y_3225_ = v___y_3251_;
v___y_3226_ = v___y_3252_;
v_str_3227_ = v_str_3266_;
v_startInclusive_3228_ = v_startInclusive_3267_;
v_endExclusive_3229_ = v_endExclusive_3268_;
v___y_3230_ = v___y_3253_;
v___y_3231_ = v___x_3269_;
goto v___jp_3222_;
}
}
else
{
lean_dec(v___x_3262_);
lean_inc_ref(v___y_3253_);
v___y_3183_ = v___y_3253_;
v___y_3184_ = v___y_3251_;
v___y_3185_ = v___y_3252_;
v___y_3186_ = v___y_3253_;
v_contents_3187_ = v___x_3261_;
goto v___jp_3182_;
}
}
else
{
lean_object* v___x_3274_; lean_object* v___y_3275_; uint8_t v___y_3276_; 
lean_dec(v___y_3252_);
lean_dec(v___y_3251_);
lean_dec_ref(v___x_3105_);
lean_dec(v_incrHeaderSaveFileName_x3f_3085_);
lean_dec(v_incrLoadFileName_x3f_3084_);
lean_dec(v_incrSaveFileName_x3f_3083_);
lean_dec_ref(v_errorOnKinds_3080_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
lean_dec(v_ileanFileName_x3f_3076_);
lean_dec(v_oleanFileName_x3f_3075_);
lean_dec(v_setupFileName_x3f_3074_);
lean_dec(v_rootDir_x3f_3073_);
v___x_3274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3274_, 0, v___y_3253_);
{
struct lean_results_1 _res = l_Lean_Elab_printImportSrcs(v___x_3261_, v___x_3274_);
v___y_3275_ = _res.v0;
v___y_3276_ = _res.v1;
}
if (v___y_3276_ == 0)
{
lean_object* v___x_3277_; lean_object* v___x_3279_; 
lean_dec(v___y_3275_);
v___x_3277_ = l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1;
if (v_isShared_3258_ == 0)
{
lean_ctor_set(v___x_3257_, 0, v___x_3277_);
v___x_3279_ = v___x_3257_;
goto v_reusejp_3278_;
}
else
{
lean_object* v_reuseFailAlloc_3280_; 
v_reuseFailAlloc_3280_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3280_, 0, v___x_3277_);
v___x_3279_ = v_reuseFailAlloc_3280_;
goto v_reusejp_3278_;
}
v_reusejp_3278_:
{
return v___x_3279_;
}
}
else
{
lean_object* v___x_3282_; 
if (v_isShared_3258_ == 0)
{
lean_ctor_set_tag(v___x_3257_, 1);
lean_ctor_set(v___x_3257_, 0, v___y_3275_);
v___x_3282_ = v___x_3257_;
goto v_reusejp_3281_;
}
else
{
lean_object* v_reuseFailAlloc_3283_; 
v_reuseFailAlloc_3283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3283_, 0, v___y_3275_);
v___x_3282_ = v_reuseFailAlloc_3283_;
goto v_reusejp_3281_;
}
v_reusejp_3281_:
{
return v___x_3282_;
}
}
}
}
else
{
lean_object* v___x_3284_; lean_object* v___y_3285_; uint8_t v___y_3286_; 
lean_dec(v___y_3252_);
lean_dec(v___y_3251_);
lean_dec_ref(v___x_3105_);
lean_dec(v_incrHeaderSaveFileName_x3f_3085_);
lean_dec(v_incrLoadFileName_x3f_3084_);
lean_dec(v_incrSaveFileName_x3f_3083_);
lean_dec_ref(v_errorOnKinds_3080_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
lean_dec(v_ileanFileName_x3f_3076_);
lean_dec(v_oleanFileName_x3f_3075_);
lean_dec(v_setupFileName_x3f_3074_);
lean_dec(v_rootDir_x3f_3073_);
v___x_3284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3284_, 0, v___y_3253_);
{
struct lean_results_1 _res = l_Lean_Elab_printImports(v___x_3261_, v___x_3284_);
v___y_3285_ = _res.v0;
v___y_3286_ = _res.v1;
}
if (v___y_3286_ == 0)
{
lean_object* v___x_3287_; lean_object* v___x_3289_; 
lean_dec(v___y_3285_);
v___x_3287_ = l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1;
if (v_isShared_3258_ == 0)
{
lean_ctor_set(v___x_3257_, 0, v___x_3287_);
v___x_3289_ = v___x_3257_;
goto v_reusejp_3288_;
}
else
{
lean_object* v_reuseFailAlloc_3290_; 
v_reuseFailAlloc_3290_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3290_, 0, v___x_3287_);
v___x_3289_ = v_reuseFailAlloc_3290_;
goto v_reusejp_3288_;
}
v_reusejp_3288_:
{
return v___x_3289_;
}
}
else
{
lean_object* v___x_3292_; 
if (v_isShared_3258_ == 0)
{
lean_ctor_set_tag(v___x_3257_, 1);
lean_ctor_set(v___x_3257_, 0, v___y_3285_);
v___x_3292_ = v___x_3257_;
goto v_reusejp_3291_;
}
else
{
lean_object* v_reuseFailAlloc_3293_; 
v_reuseFailAlloc_3293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3293_, 0, v___y_3285_);
v___x_3292_ = v_reuseFailAlloc_3293_;
goto v_reusejp_3291_;
}
v_reusejp_3291_:
{
return v___x_3292_;
}
}
}
}
}
else
{
lean_object* v_a_3295_; lean_object* v___x_3297_; uint8_t v_isShared_3298_; uint8_t v_isSharedCheck_3302_; 
lean_dec_ref(v___y_3253_);
lean_dec(v___y_3252_);
lean_dec(v___y_3251_);
lean_dec_ref(v___x_3105_);
lean_dec(v_incrHeaderSaveFileName_x3f_3085_);
lean_dec(v_incrLoadFileName_x3f_3084_);
lean_dec(v_incrSaveFileName_x3f_3083_);
lean_dec_ref(v_errorOnKinds_3080_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
lean_dec(v_ileanFileName_x3f_3076_);
lean_dec(v_oleanFileName_x3f_3075_);
lean_dec(v_setupFileName_x3f_3074_);
lean_dec(v_rootDir_x3f_3073_);
v_a_3295_ = lean_ctor_get(v___y_3254_, 0);
v_isSharedCheck_3302_ = !lean_is_exclusive(v___y_3254_);
if (v_isSharedCheck_3302_ == 0)
{
v___x_3297_ = v___y_3254_;
v_isShared_3298_ = v_isSharedCheck_3302_;
goto v_resetjp_3296_;
}
else
{
lean_inc(v_a_3295_);
lean_dec(v___y_3254_);
v___x_3297_ = lean_box(0);
v_isShared_3298_ = v_isSharedCheck_3302_;
goto v_resetjp_3296_;
}
v_resetjp_3296_:
{
lean_object* v___x_3300_; 
if (v_isShared_3298_ == 0)
{
v___x_3300_ = v___x_3297_;
goto v_reusejp_3299_;
}
else
{
lean_object* v_reuseFailAlloc_3301_; 
v_reuseFailAlloc_3301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3301_, 0, v_a_3295_);
v___x_3300_ = v_reuseFailAlloc_3301_;
goto v_reusejp_3299_;
}
v_reusejp_3299_:
{
return v___x_3300_;
}
}
}
}
v___jp_3303_:
{
if (v_useStdin_3068_ == 0)
{
lean_object* v___x_3307_; 
{
struct lean_results_1 _res = l_IO_FS_readBinFile(v_fileName_3306_);
v___x_3307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3307_, 0, _res.v0);
}
v___y_3251_ = v___y_3304_;
v___y_3252_ = v___y_3305_;
v___y_3253_ = v_fileName_3306_;
v___y_3254_ = v___x_3307_;
goto v___jp_3250_;
}
else
{
lean_object* v___x_3308_; lean_object* v___x_3309_; 
v___x_3308_ = lean_get_stdin();
{
struct lean_results_1 _res = l_IO_FS_Stream_readBinToEnd(v___x_3308_);
v___x_3309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3309_, 0, _res.v0);
}
v___y_3251_ = v___y_3304_;
v___y_3252_ = v___y_3305_;
v___y_3253_ = v_fileName_3306_;
v___y_3254_ = v___x_3309_;
goto v___jp_3250_;
}
}
v___jp_3310_:
{
if (lean_obj_tag(v___y_3312_) == 1)
{
lean_object* v_val_3313_; 
v_val_3313_ = lean_ctor_get(v___y_3312_, 0);
lean_inc(v_val_3313_);
v___y_3304_ = v___y_3311_;
v___y_3305_ = v___y_3312_;
v_fileName_3306_ = v_val_3313_;
goto v___jp_3303_;
}
else
{
if (v_useStdin_3068_ == 0)
{
lean_object* v___x_3314_; lean_object* v___y_3315_; uint8_t v___y_3316_; 
lean_dec(v___y_3312_);
lean_dec(v___y_3311_);
lean_dec_ref(v___x_3105_);
lean_dec(v_incrHeaderSaveFileName_x3f_3085_);
lean_dec(v_incrLoadFileName_x3f_3084_);
lean_dec(v_incrSaveFileName_x3f_3083_);
lean_dec_ref(v_errorOnKinds_3080_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
lean_dec(v_ileanFileName_x3f_3076_);
lean_dec(v_oleanFileName_x3f_3075_);
lean_dec(v_setupFileName_x3f_3074_);
lean_dec(v_rootDir_x3f_3073_);
v___x_3314_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___closed__4));
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lean_Shell_0__Lean_shellMain_spec__0(v___x_3314_);
v___y_3315_ = _res.v0;
v___y_3316_ = _res.v1;
}
if (v___y_3316_ == 0)
{
lean_object* v___y_3317_; uint8_t v___y_3318_; 
lean_dec(v___y_3315_);
{
struct lean_results_1 _res = l___private_Lean_Shell_0__Lean_displayHelp(v___x_3133_);
v___y_3317_ = _res.v0;
v___y_3318_ = _res.v1;
}
if (v___y_3318_ == 0)
{
lean_object* v___x_3319_; lean_object* v___x_3320_; 
lean_dec(v___y_3317_);
v___x_3319_ = l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1;
v___x_3320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3320_, 0, v___x_3319_);
return v___x_3320_;
}
else
{
lean_object* v___x_3321_; 
v___x_3321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3321_, 0, v___y_3317_);
return v___x_3321_;
}
}
else
{
lean_object* v___x_3322_; 
v___x_3322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3322_, 0, v___y_3315_);
return v___x_3322_;
}
}
else
{
lean_object* v___x_3323_; 
v___x_3323_ = ((lean_object*)(l___private_Lean_Shell_0__Lean_shellMain___closed__10));
v___y_3304_ = v___y_3311_;
v___y_3305_ = v___y_3312_;
v_fileName_3306_ = v___x_3323_;
goto v___jp_3303_;
}
}
}
v___jp_3324_:
{
uint8_t v___x_3328_; 
v___x_3328_ = l_List_isEmpty___redArg(v___y_3325_);
if (v___x_3328_ == 0)
{
lean_dec(v___y_3327_);
lean_dec(v___y_3325_);
lean_dec_ref(v___x_3105_);
lean_dec(v_incrHeaderSaveFileName_x3f_3085_);
lean_dec(v_incrLoadFileName_x3f_3084_);
lean_dec(v_incrSaveFileName_x3f_3083_);
lean_dec_ref(v_errorOnKinds_3080_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
lean_dec(v_ileanFileName_x3f_3076_);
lean_dec(v_oleanFileName_x3f_3075_);
lean_dec(v_setupFileName_x3f_3074_);
lean_dec(v_rootDir_x3f_3073_);
goto v___jp_3134_;
}
else
{
if (v___y_3326_ == 0)
{
v___y_3311_ = v___y_3325_;
v___y_3312_ = v___y_3327_;
goto v___jp_3310_;
}
else
{
lean_dec(v___y_3327_);
lean_dec(v___y_3325_);
lean_dec_ref(v___x_3105_);
lean_dec(v_incrHeaderSaveFileName_x3f_3085_);
lean_dec(v_incrLoadFileName_x3f_3084_);
lean_dec(v_incrSaveFileName_x3f_3083_);
lean_dec_ref(v_errorOnKinds_3080_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
lean_dec(v_ileanFileName_x3f_3076_);
lean_dec(v_oleanFileName_x3f_3075_);
lean_dec(v_setupFileName_x3f_3074_);
lean_dec(v_rootDir_x3f_3073_);
goto v___jp_3134_;
}
}
}
v___jp_3329_:
{
if (v_run_3082_ == 0)
{
v___y_3325_ = v_snd_3332_;
v___y_3326_ = v___y_3330_;
v___y_3327_ = v_fst_3331_;
goto v___jp_3324_;
}
else
{
if (v___y_3330_ == 0)
{
v___y_3311_ = v_snd_3332_;
v___y_3312_ = v_fst_3331_;
goto v___jp_3310_;
}
else
{
v___y_3325_ = v_snd_3332_;
v___y_3326_ = v___y_3330_;
v___y_3327_ = v_fst_3331_;
goto v___jp_3324_;
}
}
}
v___jp_3333_:
{
if (!lean_is_scalar(v_args_3049_))
{
lean_object* v_head_3336_; lean_object* v_tail_3337_; lean_object* v___x_3338_; 
v_head_3336_ = lean_ctor_get(v_args_3049_, 0);
lean_inc(v_head_3336_);
v_tail_3337_ = lean_ctor_get(v_args_3049_, 1);
lean_inc(v_tail_3337_);
lean_dec_ref_known(v_args_3049_, 2);
v___x_3338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3338_, 0, v_head_3336_);
v___y_3330_ = v___y_3334_;
v_fst_3331_ = v___x_3338_;
v_snd_3332_ = v_tail_3337_;
goto v___jp_3329_;
}
else
{
lean_object* v___x_3335_; 
v___x_3335_ = lean_box(0);
v___y_3330_ = v___y_3334_;
v_fst_3331_ = v___x_3335_;
v_snd_3332_ = v_args_3049_;
goto v___jp_3329_;
}
}
v___jp_3339_:
{
switch(v_component_3067_)
{
case 0:
{
lean_dec_ref(v_forwardedArgs_3066_);
if (v_onlyDeps_3069_ == 0)
{
v___y_3334_ = v_printLibDir_3064_;
goto v___jp_3333_;
}
else
{
if (v_depsJson_3071_ == 0)
{
v___y_3334_ = v_depsJson_3071_;
goto v___jp_3333_;
}
else
{
lean_dec_ref(v___x_3105_);
lean_dec(v_incrHeaderSaveFileName_x3f_3085_);
lean_dec(v_incrLoadFileName_x3f_3084_);
lean_dec(v_incrSaveFileName_x3f_3083_);
lean_dec_ref(v_errorOnKinds_3080_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
lean_dec(v_ileanFileName_x3f_3076_);
lean_dec(v_oleanFileName_x3f_3075_);
lean_dec(v_setupFileName_x3f_3074_);
lean_dec(v_rootDir_x3f_3073_);
if (v_useStdin_3068_ == 0)
{
lean_object* v___x_3340_; 
v___x_3340_ = lean_array_mk(v_args_3049_);
v_fns_3053_ = v___x_3340_;
goto v___jp_3052_;
}
else
{
lean_object* v___x_3341_; lean_object* v___y_3342_; uint8_t v___y_3343_; 
lean_dec(v_args_3049_);
v___x_3341_ = lean_get_stdin();
{
struct lean_results_1 _res = l_IO_FS_Stream_lines(v___x_3341_);
v___y_3342_ = _res.v0;
v___y_3343_ = _res.v1;
}
if (v___y_3343_ == 0)
{
v_fns_3053_ = v___y_3342_;
goto v___jp_3052_;
}
else
{
lean_object* v___x_3344_; 
v___x_3344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3344_, 0, v___y_3342_);
return v___x_3344_;
}
}
}
}
}
case 1:
{
lean_object* v___x_3345_; lean_object* v___x_3346_; 
lean_dec_ref(v___x_3105_);
lean_dec(v_incrHeaderSaveFileName_x3f_3085_);
lean_dec(v_incrLoadFileName_x3f_3084_);
lean_dec(v_incrSaveFileName_x3f_3083_);
lean_dec_ref(v_errorOnKinds_3080_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
lean_dec(v_ileanFileName_x3f_3076_);
lean_dec(v_oleanFileName_x3f_3075_);
lean_dec(v_setupFileName_x3f_3074_);
lean_dec(v_rootDir_x3f_3073_);
lean_dec(v_args_3049_);
v___x_3345_ = lean_array_to_list(v_forwardedArgs_3066_);
{
struct lean_results_1 _res = l_Lean_Server_Watchdog_watchdogMain(v___x_3345_);
v___x_3346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3346_, 0, _res.v0);
}
return v___x_3346_;
}
case 2:
{
lean_object* v___x_3347_; 
lean_dec(v_incrHeaderSaveFileName_x3f_3085_);
lean_dec(v_incrLoadFileName_x3f_3084_);
lean_dec(v_incrSaveFileName_x3f_3083_);
lean_dec_ref(v_errorOnKinds_3080_);
lean_dec(v_bcFileName_x3f_3078_);
lean_dec(v_cFileName_x3f_3077_);
lean_dec(v_ileanFileName_x3f_3076_);
lean_dec(v_oleanFileName_x3f_3075_);
lean_dec(v_setupFileName_x3f_3074_);
lean_dec(v_rootDir_x3f_3073_);
lean_dec_ref(v_forwardedArgs_3066_);
lean_dec(v_args_3049_);
{
struct lean_results_1 _res = l_Lean_Server_FileWorker_workerMain(v___x_3105_);
v___x_3347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3347_, 0, _res.v0);
}
return v___x_3347_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_3348_:
{
lean_object* v___x_3349_; lean_object* v_timeout_3350_; lean_object* v___x_3351_; uint8_t v___x_3352_; 
v___x_3349_ = l___private_Lean_Shell_0__Lean_timeout;
v_timeout_3350_ = l_Lean_Option_get___at___00__private_Lean_Shell_0__Lean_shellMain_spec__1(v___x_3105_, v___x_3349_);
v___x_3351_ = lean_unsigned_to_nat(0u);
v___x_3352_ = lean_nat_dec_eq(v_timeout_3350_, v___x_3351_);
if (v___x_3352_ == 0)
{
size_t v___x_3353_; size_t v___x_3354_; size_t v___x_3355_; lean_object* v___x_3356_; 
v___x_3353_ = lean_usize_of_nat(v_timeout_3350_);
lean_dec(v_timeout_3350_);
v___x_3354_ = ((size_t)1000ULL);
v___x_3355_ = lean_usize_mul(v___x_3353_, v___x_3354_);
v___x_3356_ = lean_internal_set_max_heartbeat(v___x_3355_);
goto v___jp_3339_;
}
else
{
lean_dec(v_timeout_3350_);
goto v___jp_3339_;
}
}
}
else
{
lean_object* v___y_3366_; uint8_t v___y_3367_; 
lean_dec_ref(v_opts_3050_);
lean_dec(v_args_3049_);
{
struct lean_results_1 _res = l_Lean_getBuildDir();
v___y_3366_ = _res.v0;
v___y_3367_ = _res.v1;
}
if (v___y_3367_ == 0)
{
lean_object* v___y_3368_; uint8_t v___y_3369_; 
{
struct lean_results_1 _res = l_Lean_getLibDir(v___y_3366_);
v___y_3368_ = _res.v0;
v___y_3369_ = _res.v1;
}
if (v___y_3369_ == 0)
{
lean_object* v___y_3370_; uint8_t v___y_3371_; 
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lean_Shell_0__Lean_shellMain_spec__4(v___y_3368_);
v___y_3370_ = _res.v0;
v___y_3371_ = _res.v1;
}
if (v___y_3371_ == 0)
{
lean_object* v___x_3372_; lean_object* v___x_3373_; 
lean_dec(v___y_3370_);
v___x_3372_ = l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1;
v___x_3373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3373_, 0, v___x_3372_);
return v___x_3373_;
}
else
{
lean_object* v___x_3374_; 
v___x_3374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3374_, 0, v___y_3370_);
return v___x_3374_;
}
}
else
{
lean_object* v___x_3375_; 
v___x_3375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3375_, 0, v___y_3368_);
return v___x_3375_;
}
}
else
{
lean_object* v___x_3376_; 
v___x_3376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3376_, 0, v___y_3366_);
return v___x_3376_;
}
}
}
else
{
lean_object* v___y_3377_; uint8_t v___y_3378_; 
lean_dec_ref(v_opts_3050_);
lean_dec(v_args_3049_);
{
struct lean_results_1 _res = l_Lean_getBuildDir();
v___y_3377_ = _res.v0;
v___y_3378_ = _res.v1;
}
if (v___y_3378_ == 0)
{
lean_object* v___y_3379_; uint8_t v___y_3380_; 
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lean_Shell_0__Lean_shellMain_spec__4(v___y_3377_);
v___y_3379_ = _res.v0;
v___y_3380_ = _res.v1;
}
if (v___y_3380_ == 0)
{
lean_object* v___x_3381_; lean_object* v___x_3382_; 
lean_dec(v___y_3379_);
v___x_3381_ = l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1;
v___x_3382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3382_, 0, v___x_3381_);
return v___x_3382_;
}
else
{
lean_object* v___x_3383_; 
v___x_3383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3383_, 0, v___y_3379_);
return v___x_3383_;
}
}
else
{
lean_object* v___x_3384_; 
v___x_3384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3384_, 0, v___y_3377_);
return v___x_3384_;
}
}
v___jp_3052_:
{
lean_object* v___y_3054_; uint8_t v___y_3055_; 
{
struct lean_results_1 _res = l_Lean_printImportsJson(v_fns_3053_);
v___y_3054_ = _res.v0;
v___y_3055_ = _res.v1;
}
if (v___y_3055_ == 0)
{
lean_object* v___x_3056_; lean_object* v___x_3057_; 
lean_dec(v___y_3054_);
v___x_3056_ = l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1;
v___x_3057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3057_, 0, v___x_3056_);
return v___x_3057_;
}
else
{
lean_object* v___x_3058_; 
v___x_3058_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3058_, 0, v___y_3054_);
return v___x_3058_;
}
}
v___jp_3059_:
{
uint32_t v___x_3061_; lean_object* v___x_3062_; 
v___x_3061_ = 2000;
v___x_3062_ = lean_io_exit(v___y_3060_, v___x_3061_);
return v___x_3062_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Shell_0__Lean_shellMain___boxed(lean_object* v_args_3385_, lean_object* v_opts_3386_, lean_object* v_a_3387_){
_start:
{
lean_object* v_res_3388_; 
v_res_3388_ = lean_shell_main(v_args_3385_, v_opts_3386_);
return v_res_3388_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_shellMain_spec__3(lean_object* v_val_3389_, lean_object* v_inst_3390_, lean_object* v_R_3391_, lean_object* v_a_3392_, lean_object* v_b_3393_, lean_object* v_c_3394_){
_start:
{
lean_object* v___x_3395_; 
v___x_3395_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_shellMain_spec__3___redArg(v_val_3389_, v_a_3392_, v_b_3393_);
return v___x_3395_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_shellMain_spec__3___boxed(lean_object* v_val_3396_, lean_object* v_inst_3397_, lean_object* v_R_3398_, lean_object* v_a_3399_, lean_object* v_b_3400_, lean_object* v_c_3401_){
_start:
{
lean_object* v_res_3402_; 
v_res_3402_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Shell_0__Lean_shellMain_spec__3(v_val_3396_, v_inst_3397_, v_R_3398_, v_a_3399_, v_b_3400_, v_c_3401_);
lean_dec(v_b_3400_);
lean_dec_ref(v_val_3396_);
return v_res_3402_;
}
}
lean_object* runtime_initialize_Lean_Elab_Frontend(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_ParseImportsFast(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_Watchdog(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_FileWorker(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_EmitC(uint8_t builtin);
lean_object* runtime_initialize_Init_System_Platform(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lossy(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_Options(uint8_t builtin);
lean_object* runtime_initialize_Std_Async_Process(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Shell(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Frontend(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_ParseImportsFast(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Watchdog(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_FileWorker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_EmitC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lossy(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_Process(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Shell_0__Lean_shortVersionString = _init_l___private_Lean_Shell_0__Lean_shortVersionString();
lean_mark_persistent(l___private_Lean_Shell_0__Lean_shortVersionString);
l___private_Lean_Shell_0__Lean_versionHeader = _init_l___private_Lean_Shell_0__Lean_versionHeader();
lean_mark_persistent(l___private_Lean_Shell_0__Lean_versionHeader);
l___private_Lean_Shell_0__Lean_featuresString = _init_l___private_Lean_Shell_0__Lean_featuresString();
lean_mark_persistent(l___private_Lean_Shell_0__Lean_featuresString);
res = l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1059550402____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Shell_0__Lean_maxMemory = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Shell_0__Lean_maxMemory);
lean_dec_ref(res);
res = l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_2938679178____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Shell_0__Lean_timeout = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Shell_0__Lean_timeout);
lean_dec_ref(res);
res = l___private_Lean_Shell_0__Lean_initFn_00___x40_Lean_Shell_1321479241____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Shell_0__Lean_verbose = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Shell_0__Lean_verbose);
lean_dec_ref(res);
l___private_Lean_Shell_0__Lean_defaultTrustLevel = _init_l___private_Lean_Shell_0__Lean_defaultTrustLevel();
l___private_Lean_Shell_0__Lean_defaultNumThreads = _init_l___private_Lean_Shell_0__Lean_defaultNumThreads();
l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1 = _init_l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1();
lean_mark_persistent(l___private_Lean_Shell_0__Lean_ShellOptions_process_liftIO___redArg___boxed__const__1);
l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1 = _init_l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1();
lean_mark_persistent(l___private_Lean_Shell_0__Lean_ShellOptions_process___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Shell(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Frontend(uint8_t builtin);
lean_object* initialize_Lean_Elab_ParseImportsFast(uint8_t builtin);
lean_object* initialize_Lean_Server_Watchdog(uint8_t builtin);
lean_object* initialize_Lean_Server_FileWorker(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_EmitC(uint8_t builtin);
lean_object* initialize_Init_System_Platform(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lossy(uint8_t builtin);
lean_object* initialize_Lean_Compiler_Options(uint8_t builtin);
lean_object* initialize_Std_Async_Process(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Shell(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Frontend(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_ParseImportsFast(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_Watchdog(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_FileWorker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_EmitC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lossy(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Async_Process(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Shell(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Shell(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Shell(builtin);
}
#ifdef __cplusplus
}
#endif
