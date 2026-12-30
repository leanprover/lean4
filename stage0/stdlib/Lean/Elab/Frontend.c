// Lean compiler output
// Module: Lean.Elab.Frontend
// Imports: import Init.System.Platform public import Lean.Language.Lean public import Lean.Server.References public import Lean.Util.Profiler import Lean.Compiler.Options import Lean.Compiler.InitAttr import Lean.Linter.PersistentLintLog import Lean.Util.ProfilerServer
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
extern lean_object* l_Lean_instInhabitedModuleArtifacts_default;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l_Lean_firstFrontendMacroScope;
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_MessageData_toString(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_string_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_ModuleArtifacts_oleanParts(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_compacted_region_read(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_ModuleArtifacts_irParts(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Parser_parseCommand(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_profileit(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Command_elabCommandTopLevel(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Parser_isTerminalCommand(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
struct lean_results_1 l_IO_FS_readFile(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
struct lean_results_1 l_Lean_Json_parse(lean_object*);
struct lean_results_1 l_Lean_instFromJsonModuleArtifacts_fromJson(lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
uint32_t lean_internal_get_hardware_concurrency(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_io_as_task(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_task_get_own(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_io_getenv(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_string_slice_to_nat(lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_load_dynlib(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_getRegularInitAttrModIdxs(lean_object*);
lean_object* lean_compacted_region_save(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_System_FilePath_extension(lean_object*);
lean_object* l_System_FilePath_withExtension(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_instToJsonModuleArtifacts_toJson(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
struct lean_results_1 l_IO_FS_writeFile(lean_object*, lean_object*);
lean_object* lean_runtime_forget(lean_object*);
lean_object* l_Lean_Language_SnapshotTask_get___redArg(lean_object*);
lean_object* l_IO_CancelToken_set(lean_object*);
lean_object* l_Lean_Language_Lean_processCommands(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Array_toPArray_x27___redArg(lean_object*);
extern lean_object* l_Lean_NameSet_empty;
extern lean_object* l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
lean_object* l_Lean_Language_Lean_instToSnapshotTreeCommandParsedSnapshot_go(lean_object*, lean_object*);
lean_object* l_Lean_Language_SnapshotTree_getAll(lean_object*);
lean_object* l_Lean_MessageLog_append(lean_object*, lean_object*);
struct lean_results_1 l_Lean_runInitAttrsForModules(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Language_Snapshot_transform(lean_object*, lean_object*);
lean_object* l_Lean_Language_SnapshotTask_transformWith___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Linter_recordLints(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_compiler_postponeCompile;
struct lean_results_1 l_Lean_writeModule(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageLog_reportedPlusUnreported(lean_object*);
uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object*);
struct lean_results_1 l_Lean_Parser_parseHeader(lean_object*, lean_object*);
uint8_t l_Lean_MessageLog_hasErrors(lean_object*);
lean_object* l_Lean_Syntax_unsetTrailing(lean_object*);
uint8_t l_Lean_Syntax_eqWithInfo(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_structEq(lean_object*, lean_object*);
lean_object* l_Lean_Language_Lean_truncateToHeader(lean_object*);
lean_object* l_Lean_Language_Lean_pushOpt___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Language_Lean_instToSnapshotTreeCommandParsedSnapshot_go___boxed(lean_object*, lean_object*);
lean_object* lean_enable_initializer_execution();
lean_object* l_Lean_Parser_mkInputContext___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Elab_Command_mkState(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LeanOptions_toOptions(lean_object*);
lean_object* l_Lean_Options_mergeBy(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Elab_HeaderSyntax_isModule(lean_object*);
uint8_t lean_strict_or(uint8_t, uint8_t);
lean_object* l_Lean_Elab_HeaderSyntax_imports(lean_object*, uint8_t);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
extern lean_object* l_Lean_trace_profiler_output;
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Firefox_Profile_export(lean_object*, double, lean_object*, lean_object*);
lean_object* l_Lean_Firefox_instToJsonProfile_toJson(lean_object*);
extern lean_object* l_Lean_trace_profiler_serve;
struct lean_results_1 l_Lean_Firefox_Profile_serve(lean_object*);
lean_object* l_Lean_Server_findModuleRefs(lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Server_ModuleRefs_toLspModuleRefs(lean_object*);
lean_object* l_Lean_Server_collectImports(lean_object*);
lean_object* l_Lean_Server_instToJsonIlean_toJson(lean_object*);
struct lean_results_1 l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Environment_displayStats(lean_object*);
extern lean_object* l_Lean_Linter_codeQualityLogExt;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Language_SnapshotTree_runAndReport(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Language_Lean_waitForFinalCmdState_x3f(lean_object*);
lean_object* l_List_get_x21Internal___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Language_Lean_foldCmdSnaps_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Language_Lean_process(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_async;
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setMainModule(lean_object*, lean_object*);
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
lean_object* l_Lean_Language_SnapshotTask_finished___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Language_Lean_HeaderParsedSnapshot_processedResult(lean_object*);
struct lean_results_1 l_Lean_withImporting___redArg(lean_object*);
extern lean_object* l_Lean_internal_cmdlineSnapshots;
lean_object* l_Lean_restrictMetaIfRequested(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_setCommandState___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setCommandState___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_setCommandState(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setCommandState___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Frontend_runCommandElabM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "unexpected internal error: "};
static const lean_object* l_Lean_Elab_Frontend_runCommandElabM___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Frontend_runCommandElabM___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_runCommandElabM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_runCommandElabM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_runCommandElabM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_runCommandElabM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_elabCommandAtFrontend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_elabCommandAtFrontend___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_updateCmdPos___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_updateCmdPos___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_updateCmdPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_updateCmdPos___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_getParserState___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getParserState___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_getParserState(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getParserState___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_getCommandState___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getCommandState___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_getCommandState(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getCommandState___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_setParserState___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setParserState___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_setParserState(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setParserState___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_setMessages___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setMessages___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_setMessages(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setMessages___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_getInputContext___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getInputContext___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_getInputContext(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getInputContext___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommand___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommand___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Frontend_processCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "parsing"};
static const lean_object* l_Lean_Elab_Frontend_processCommand___closed__0 = (const lean_object*)&l_Lean_Elab_Frontend_processCommand___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_processCommand(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommand___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_processCommands(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommands___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__3(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__0;
static lean_once_cell_t l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__1;
static lean_once_cell_t l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_IO_processCommandsIncrementally___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_IO_processCommandsIncrementally___closed__0 = (const lean_object*)&l_Lean_Elab_IO_processCommandsIncrementally___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_IO_processCommandsIncrementally(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_IO_processCommandsIncrementally___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_IO_processCommands(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_IO_processCommands___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_process___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_process___closed__0 = (const lean_object*)&l_Lean_Elab_process___closed__0_value;
static const lean_ctor_object l_Lean_Elab_process___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_process___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_process___closed__1 = (const lean_object*)&l_Lean_Elab_process___closed__1_value;
static const lean_string_object l_Lean_Elab_process___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "<input>"};
static const lean_object* l_Lean_Elab_process___closed__2 = (const lean_object*)&l_Lean_Elab_process___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_process(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_process___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__4(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*9 + 0, .m_other = 9, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "server"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ir"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sig"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "olean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__6_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8_spec__10(lean_object*);
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Std.Data.DHashMap.Internal.AssocList.Basic"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__0_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DHashMap.Internal.AssocList.get!"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__1 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__1_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "key is not present in hash table"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__2 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__2_value;
static lean_once_cell_t l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__3;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__0 = (const lean_object*)&l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__1;
static lean_once_cell_t l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__2;
static lean_once_cell_t l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions___closed__0 = (const lean_object*)&l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "deps"};
static const lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__0 = (const lean_object*)&l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "failed to parse snapshot deps file "};
static const lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__1 = (const lean_object*)&l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__2 = (const lean_object*)&l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static uint32_t l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__3;
static lean_once_cell_t l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4;
static const lean_string_object l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "LEAN_IMPORT_WORKERS"};
static const lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__5 = (const lean_object*)&l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__6;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_setMainModule(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Frontend_0__Lean_Elab_adoptHeaderSyntax(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_adoptHeaderSyntax___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__3(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__9();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__9___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_snap"};
static const lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__0 = (const lean_object*)&l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 190, 236, 193, 206, 64, 207, 210)}};
static const lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__1 = (const lean_object*)&l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_Elab_runFrontend_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_Elab_runFrontend_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_runFrontend_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_runFrontend_spec__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8_spec__11(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runFrontend___lam__2(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runFrontend___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runFrontend___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, uint32_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runFrontend___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_runFrontend_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_runFrontend_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__7(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__9(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___lam__0___closed__0 = (const lean_object*)&l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___closed__0 = (const lean_object*)&l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Language_Lean_instToSnapshotTreeCommandParsedSnapshot_go___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8___closed__0 = (const lean_object*)&l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___closed__0 = (const lean_object*)&l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2(lean_object*);
static const lean_closure_object l_Lean_Elab_runFrontend___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_runFrontend___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_runFrontend___closed__0 = (const lean_object*)&l_Lean_Elab_runFrontend___closed__0_value;
static const lean_closure_object l_Lean_Elab_runFrontend___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_runFrontend___lam__1___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_runFrontend___closed__1 = (const lean_object*)&l_Lean_Elab_runFrontend___closed__1_value;
static const lean_string_object l_Lean_Elab_runFrontend___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = ".olean serialization"};
static const lean_object* l_Lean_Elab_runFrontend___closed__2 = (const lean_object*)&l_Lean_Elab_runFrontend___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runFrontend(lean_object*, lean_object*, lean_object*, lean_object*, uint32_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_setCommandState___redArg(lean_object* v_commandState_1_, lean_object* v_a_2_){
_start:
{
lean_object* v___x_4_; lean_object* v_parserState_5_; lean_object* v_cmdPos_6_; lean_object* v_commands_7_; lean_object* v___x_9_; uint8_t v_isShared_10_; uint8_t v_isSharedCheck_17_; 
v___x_4_ = lean_st_ref_take(v_a_2_);
v_parserState_5_ = lean_ctor_get(v___x_4_, 1);
v_cmdPos_6_ = lean_ctor_get(v___x_4_, 2);
v_commands_7_ = lean_ctor_get(v___x_4_, 3);
v_isSharedCheck_17_ = !lean_is_exclusive(v___x_4_);
if (v_isSharedCheck_17_ == 0)
{
lean_object* v_unused_18_; 
v_unused_18_ = lean_ctor_get(v___x_4_, 0);
lean_dec(v_unused_18_);
v___x_9_ = v___x_4_;
v_isShared_10_ = v_isSharedCheck_17_;
goto v_resetjp_8_;
}
else
{
lean_inc(v_commands_7_);
lean_inc(v_cmdPos_6_);
lean_inc(v_parserState_5_);
lean_dec(v___x_4_);
v___x_9_ = lean_box(0);
v_isShared_10_ = v_isSharedCheck_17_;
goto v_resetjp_8_;
}
v_resetjp_8_:
{
lean_object* v___x_11_; lean_object* v___x_13_; 
v___x_11_ = lean_box(0);
if (v_isShared_10_ == 0)
{
lean_ctor_set(v___x_9_, 0, v_commandState_1_);
v___x_13_ = v___x_9_;
goto v_reusejp_12_;
}
else
{
lean_object* v_reuseFailAlloc_16_; 
v_reuseFailAlloc_16_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_16_, 0, v_commandState_1_);
lean_ctor_set(v_reuseFailAlloc_16_, 1, v_parserState_5_);
lean_ctor_set(v_reuseFailAlloc_16_, 2, v_cmdPos_6_);
lean_ctor_set(v_reuseFailAlloc_16_, 3, v_commands_7_);
v___x_13_ = v_reuseFailAlloc_16_;
goto v_reusejp_12_;
}
v_reusejp_12_:
{
lean_object* v___x_14_; uint8_t v_tag_15_; 
v___x_14_ = lean_st_ref_put(v_a_2_, v___x_13_);
v_tag_15_ = 0;
struct lean_results_1 _res = {v___x_11_, v_tag_15_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setCommandState___redArg___boxed(lean_object* v_commandState_19_, lean_object* v_a_20_, lean_object* v_a_21_){
_start:
{
lean_object* v_res_22_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_setCommandState___redArg(v_commandState_19_, v_a_20_);
v_res_22_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_22_, 0, _res.v0);
}
lean_dec(v_a_20_);
return v_res_22_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_setCommandState(lean_object* v_commandState_23_, lean_object* v_a_24_, lean_object* v_a_25_){
_start:
{
return l_Lean_Elab_Frontend_setCommandState___redArg(v_commandState_23_, v_a_25_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setCommandState___boxed(lean_object* v_commandState_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_setCommandState(v_commandState_29_, v_a_30_, v_a_31_);
v_res_33_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_33_, 0, _res.v0);
}
lean_dec(v_a_31_);
lean_dec_ref(v_a_30_);
return v_res_33_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_runCommandElabM___redArg(lean_object* v_x_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
lean_object* v___x_39_; lean_object* v_fileName_40_; lean_object* v_fileMap_41_; lean_object* v_commandState_42_; lean_object* v_cmdPos_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; uint8_t v___x_49_; uint8_t v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_39_ = lean_st_ref_get(v_a_37_);
v_fileName_40_ = lean_ctor_get(v_a_36_, 1);
v_fileMap_41_ = lean_ctor_get(v_a_36_, 2);
v_commandState_42_ = lean_ctor_get(v___x_39_, 0);
lean_inc_ref(v_commandState_42_);
v_cmdPos_43_ = lean_ctor_get(v___x_39_, 2);
lean_inc(v_cmdPos_43_);
lean_dec(v___x_39_);
v___x_44_ = lean_unsigned_to_nat(0u);
v___x_45_ = lean_box(0);
v___x_46_ = lean_box(0);
v___x_47_ = l_Lean_firstFrontendMacroScope;
v___x_48_ = lean_box(0);
v___x_49_ = 0;
v___x_50_ = 0;
lean_inc_ref(v_fileMap_41_);
lean_inc_ref(v_fileName_40_);
v___x_51_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_51_, 0, v_fileName_40_);
lean_ctor_set(v___x_51_, 1, v_fileMap_41_);
lean_ctor_set(v___x_51_, 2, v___x_44_);
lean_ctor_set(v___x_51_, 3, v_cmdPos_43_);
lean_ctor_set(v___x_51_, 4, v___x_45_);
lean_ctor_set(v___x_51_, 5, v___x_46_);
lean_ctor_set(v___x_51_, 6, v___x_47_);
lean_ctor_set(v___x_51_, 7, v___x_48_);
lean_ctor_set(v___x_51_, 8, v___x_46_);
lean_ctor_set(v___x_51_, 9, v___x_46_);
lean_ctor_set_uint8(v___x_51_, sizeof(void*)*10, v___x_49_);
lean_ctor_set_uint8(v___x_51_, sizeof(void*)*10 + 1, v___x_50_);
v___x_52_ = lean_st_mk_ref(v_commandState_42_);
lean_inc(v___x_52_);
v___x_53_ = lean_apply_3(v_x_35_, v___x_51_, v___x_52_, lean_box(0));
if (lean_ptr_tag(v___x_53_) == 0)
{
lean_object* v_a_54_; lean_object* v___x_55_; lean_object* v___y_56_; uint8_t v___y_57_; uint8_t v_tag_58_; 
v_a_54_ = lean_ctor_get(v___x_53_, 0);
lean_inc(v_a_54_);
lean_dec_ref_known(v___x_53_, 1);
v___x_55_ = lean_st_ref_get(v___x_52_);
lean_dec(v___x_52_);
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_setCommandState___redArg(v___x_55_, v_a_37_);
v___y_56_ = _res.v0;
v___y_57_ = _res.v1;
}
lean_dec(v___y_56_);
v_tag_58_ = 0;
struct lean_results_1 _res = {v_a_54_, v_tag_58_};
return _res;
}
else
{
lean_object* v_a_59_; lean_object* v___x_61_; uint8_t v_isShared_62_; uint8_t v_isSharedCheck_71_; 
lean_dec(v___x_52_);
v_a_59_ = lean_ctor_get(v___x_53_, 0);
v_isSharedCheck_71_ = !lean_is_exclusive(v___x_53_);
if (v_isSharedCheck_71_ == 0)
{
v___x_61_ = v___x_53_;
v_isShared_62_ = v_isSharedCheck_71_;
goto v_resetjp_60_;
}
else
{
lean_inc(v_a_59_);
lean_dec(v___x_53_);
v___x_61_ = lean_box(0);
v_isShared_62_ = v_isSharedCheck_71_;
goto v_resetjp_60_;
}
v_resetjp_60_:
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_68_; 
v___x_63_ = l_Lean_Exception_toMessageData(v_a_59_);
lean_dec(v_a_59_);
v___x_64_ = l_Lean_MessageData_toString(v___x_63_);
v___x_65_ = ((lean_object*)(l_Lean_Elab_Frontend_runCommandElabM___redArg___closed__0));
v___x_66_ = lean_string_append(v___x_65_, v___x_64_);
lean_dec_ref(v___x_64_);
if (v_isShared_62_ == 0)
{
lean_ctor_set_tag(v___x_61_, 18);
lean_ctor_set(v___x_61_, 0, v___x_66_);
v___x_68_ = v___x_61_;
goto v_reusejp_67_;
}
else
{
lean_object* v_reuseFailAlloc_70_; 
v_reuseFailAlloc_70_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_70_, 0, v___x_66_);
v___x_68_ = v_reuseFailAlloc_70_;
goto v_reusejp_67_;
}
v_reusejp_67_:
{
uint8_t v_tag_69_; 
v_tag_69_ = 1;
struct lean_results_1 _res = {v___x_68_, v_tag_69_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_runCommandElabM___redArg___boxed(lean_object* v_x_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_){
_start:
{
lean_object* v_res_76_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_runCommandElabM___redArg(v_x_72_, v_a_73_, v_a_74_);
v_res_76_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_76_, 0, _res.v0);
}
lean_dec(v_a_74_);
lean_dec_ref(v_a_73_);
return v_res_76_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_runCommandElabM(lean_object* v_00_u03b1_77_, lean_object* v_x_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
lean_object* v___x_82_; lean_object* v_fileName_83_; lean_object* v_fileMap_84_; lean_object* v_commandState_85_; lean_object* v_cmdPos_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; uint8_t v___x_92_; uint8_t v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_82_ = lean_st_ref_get(v_a_80_);
v_fileName_83_ = lean_ctor_get(v_a_79_, 1);
v_fileMap_84_ = lean_ctor_get(v_a_79_, 2);
v_commandState_85_ = lean_ctor_get(v___x_82_, 0);
lean_inc_ref(v_commandState_85_);
v_cmdPos_86_ = lean_ctor_get(v___x_82_, 2);
lean_inc(v_cmdPos_86_);
lean_dec(v___x_82_);
v___x_87_ = lean_unsigned_to_nat(0u);
v___x_88_ = lean_box(0);
v___x_89_ = lean_box(0);
v___x_90_ = l_Lean_firstFrontendMacroScope;
v___x_91_ = lean_box(0);
v___x_92_ = 0;
v___x_93_ = 0;
lean_inc_ref(v_fileMap_84_);
lean_inc_ref(v_fileName_83_);
v___x_94_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_94_, 0, v_fileName_83_);
lean_ctor_set(v___x_94_, 1, v_fileMap_84_);
lean_ctor_set(v___x_94_, 2, v___x_87_);
lean_ctor_set(v___x_94_, 3, v_cmdPos_86_);
lean_ctor_set(v___x_94_, 4, v___x_88_);
lean_ctor_set(v___x_94_, 5, v___x_89_);
lean_ctor_set(v___x_94_, 6, v___x_90_);
lean_ctor_set(v___x_94_, 7, v___x_91_);
lean_ctor_set(v___x_94_, 8, v___x_89_);
lean_ctor_set(v___x_94_, 9, v___x_89_);
lean_ctor_set_uint8(v___x_94_, sizeof(void*)*10, v___x_92_);
lean_ctor_set_uint8(v___x_94_, sizeof(void*)*10 + 1, v___x_93_);
v___x_95_ = lean_st_mk_ref(v_commandState_85_);
lean_inc(v___x_95_);
v___x_96_ = lean_apply_3(v_x_78_, v___x_94_, v___x_95_, lean_box(0));
if (lean_ptr_tag(v___x_96_) == 0)
{
lean_object* v_a_97_; lean_object* v___x_98_; lean_object* v___y_99_; uint8_t v___y_100_; uint8_t v_tag_101_; 
v_a_97_ = lean_ctor_get(v___x_96_, 0);
lean_inc(v_a_97_);
lean_dec_ref_known(v___x_96_, 1);
v___x_98_ = lean_st_ref_get(v___x_95_);
lean_dec(v___x_95_);
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_setCommandState___redArg(v___x_98_, v_a_80_);
v___y_99_ = _res.v0;
v___y_100_ = _res.v1;
}
lean_dec(v___y_99_);
v_tag_101_ = 0;
struct lean_results_1 _res = {v_a_97_, v_tag_101_};
return _res;
}
else
{
lean_object* v_a_102_; lean_object* v___x_104_; uint8_t v_isShared_105_; uint8_t v_isSharedCheck_114_; 
lean_dec(v___x_95_);
v_a_102_ = lean_ctor_get(v___x_96_, 0);
v_isSharedCheck_114_ = !lean_is_exclusive(v___x_96_);
if (v_isSharedCheck_114_ == 0)
{
v___x_104_ = v___x_96_;
v_isShared_105_ = v_isSharedCheck_114_;
goto v_resetjp_103_;
}
else
{
lean_inc(v_a_102_);
lean_dec(v___x_96_);
v___x_104_ = lean_box(0);
v_isShared_105_ = v_isSharedCheck_114_;
goto v_resetjp_103_;
}
v_resetjp_103_:
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_111_; 
v___x_106_ = l_Lean_Exception_toMessageData(v_a_102_);
lean_dec(v_a_102_);
v___x_107_ = l_Lean_MessageData_toString(v___x_106_);
v___x_108_ = ((lean_object*)(l_Lean_Elab_Frontend_runCommandElabM___redArg___closed__0));
v___x_109_ = lean_string_append(v___x_108_, v___x_107_);
lean_dec_ref(v___x_107_);
if (v_isShared_105_ == 0)
{
lean_ctor_set_tag(v___x_104_, 18);
lean_ctor_set(v___x_104_, 0, v___x_109_);
v___x_111_ = v___x_104_;
goto v_reusejp_110_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v___x_109_);
v___x_111_ = v_reuseFailAlloc_113_;
goto v_reusejp_110_;
}
v_reusejp_110_:
{
uint8_t v_tag_112_; 
v_tag_112_ = 1;
struct lean_results_1 _res = {v___x_111_, v_tag_112_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_runCommandElabM___boxed(lean_object* v_00_u03b1_115_, lean_object* v_x_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_){
_start:
{
lean_object* v_res_120_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_runCommandElabM(v_00_u03b1_115_, v_x_116_, v_a_117_, v_a_118_);
v_res_120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_120_, 0, _res.v0);
}
lean_dec(v_a_118_);
lean_dec_ref(v_a_117_);
return v_res_120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_elabCommandAtFrontend(lean_object* v_stx_121_, lean_object* v_a_122_, lean_object* v_a_123_){
_start:
{
lean_object* v___x_125_; lean_object* v_fileName_126_; lean_object* v_fileMap_127_; lean_object* v_commandState_128_; lean_object* v_cmdPos_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; uint8_t v___x_135_; uint8_t v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___y_139_; uint8_t v___y_140_; 
v___x_125_ = lean_st_ref_get(v_a_123_);
v_fileName_126_ = lean_ctor_get(v_a_122_, 1);
v_fileMap_127_ = lean_ctor_get(v_a_122_, 2);
v_commandState_128_ = lean_ctor_get(v___x_125_, 0);
lean_inc_ref(v_commandState_128_);
v_cmdPos_129_ = lean_ctor_get(v___x_125_, 2);
lean_inc(v_cmdPos_129_);
lean_dec(v___x_125_);
v___x_130_ = lean_unsigned_to_nat(0u);
v___x_131_ = lean_box(0);
v___x_132_ = lean_box(0);
v___x_133_ = l_Lean_firstFrontendMacroScope;
v___x_134_ = lean_box(0);
v___x_135_ = 0;
v___x_136_ = 0;
lean_inc_ref(v_fileMap_127_);
lean_inc_ref(v_fileName_126_);
v___x_137_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_137_, 0, v_fileName_126_);
lean_ctor_set(v___x_137_, 1, v_fileMap_127_);
lean_ctor_set(v___x_137_, 2, v___x_130_);
lean_ctor_set(v___x_137_, 3, v_cmdPos_129_);
lean_ctor_set(v___x_137_, 4, v___x_131_);
lean_ctor_set(v___x_137_, 5, v___x_132_);
lean_ctor_set(v___x_137_, 6, v___x_133_);
lean_ctor_set(v___x_137_, 7, v___x_134_);
lean_ctor_set(v___x_137_, 8, v___x_132_);
lean_ctor_set(v___x_137_, 9, v___x_132_);
lean_ctor_set_uint8(v___x_137_, sizeof(void*)*10, v___x_135_);
lean_ctor_set_uint8(v___x_137_, sizeof(void*)*10 + 1, v___x_136_);
v___x_138_ = lean_st_mk_ref(v_commandState_128_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabCommandTopLevel(v_stx_121_, v___x_137_, v___x_138_);
v___y_139_ = _res.v0;
v___y_140_ = _res.v1;
}
lean_dec_ref_known(v___x_137_, 10);
if (v___y_140_ == 0)
{
lean_object* v___x_141_; lean_object* v___y_142_; uint8_t v___y_143_; uint8_t v_tag_144_; 
v___x_141_ = lean_st_ref_get(v___x_138_);
lean_dec(v___x_138_);
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_setCommandState___redArg(v___x_141_, v_a_123_);
v___y_142_ = _res.v0;
v___y_143_ = _res.v1;
}
lean_dec(v___y_142_);
v_tag_144_ = 0;
struct lean_results_1 _res = {v___y_139_, v_tag_144_};
return _res;
}
else
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; uint8_t v_tag_150_; 
lean_dec(v___x_138_);
v___x_145_ = l_Lean_Exception_toMessageData(v___y_139_);
lean_dec(v___y_139_);
v___x_146_ = l_Lean_MessageData_toString(v___x_145_);
v___x_147_ = ((lean_object*)(l_Lean_Elab_Frontend_runCommandElabM___redArg___closed__0));
v___x_148_ = lean_string_append(v___x_147_, v___x_146_);
lean_dec_ref(v___x_146_);
v___x_149_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_149_, 0, v___x_148_);
v_tag_150_ = 1;
struct lean_results_1 _res = {v___x_149_, v_tag_150_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_elabCommandAtFrontend___boxed(lean_object* v_stx_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_){
_start:
{
lean_object* v_res_155_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_elabCommandAtFrontend(v_stx_151_, v_a_152_, v_a_153_);
v_res_155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_155_, 0, _res.v0);
}
lean_dec(v_a_153_);
lean_dec_ref(v_a_152_);
return v_res_155_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_updateCmdPos___redArg(lean_object* v_a_156_){
_start:
{
lean_object* v___x_158_; lean_object* v_parserState_159_; lean_object* v_commandState_160_; lean_object* v_commands_161_; lean_object* v___x_163_; uint8_t v_isShared_164_; uint8_t v_isSharedCheck_172_; 
v___x_158_ = lean_st_ref_take(v_a_156_);
v_parserState_159_ = lean_ctor_get(v___x_158_, 1);
v_commandState_160_ = lean_ctor_get(v___x_158_, 0);
v_commands_161_ = lean_ctor_get(v___x_158_, 3);
v_isSharedCheck_172_ = !lean_is_exclusive(v___x_158_);
if (v_isSharedCheck_172_ == 0)
{
lean_object* v_unused_173_; 
v_unused_173_ = lean_ctor_get(v___x_158_, 2);
lean_dec(v_unused_173_);
v___x_163_ = v___x_158_;
v_isShared_164_ = v_isSharedCheck_172_;
goto v_resetjp_162_;
}
else
{
lean_inc(v_commands_161_);
lean_inc(v_parserState_159_);
lean_inc(v_commandState_160_);
lean_dec(v___x_158_);
v___x_163_ = lean_box(0);
v_isShared_164_ = v_isSharedCheck_172_;
goto v_resetjp_162_;
}
v_resetjp_162_:
{
lean_object* v_pos_165_; lean_object* v___x_166_; lean_object* v___x_168_; 
v_pos_165_ = lean_ctor_get(v_parserState_159_, 0);
lean_inc(v_pos_165_);
v___x_166_ = lean_box(0);
if (v_isShared_164_ == 0)
{
lean_ctor_set(v___x_163_, 2, v_pos_165_);
v___x_168_ = v___x_163_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_171_; 
v_reuseFailAlloc_171_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_171_, 0, v_commandState_160_);
lean_ctor_set(v_reuseFailAlloc_171_, 1, v_parserState_159_);
lean_ctor_set(v_reuseFailAlloc_171_, 2, v_pos_165_);
lean_ctor_set(v_reuseFailAlloc_171_, 3, v_commands_161_);
v___x_168_ = v_reuseFailAlloc_171_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
lean_object* v___x_169_; uint8_t v_tag_170_; 
v___x_169_ = lean_st_ref_put(v_a_156_, v___x_168_);
v_tag_170_ = 0;
struct lean_results_1 _res = {v___x_166_, v_tag_170_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_updateCmdPos___redArg___boxed(lean_object* v_a_174_, lean_object* v_a_175_){
_start:
{
lean_object* v_res_176_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_updateCmdPos___redArg(v_a_174_);
v_res_176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_176_, 0, _res.v0);
}
lean_dec(v_a_174_);
return v_res_176_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_updateCmdPos(lean_object* v_a_177_, lean_object* v_a_178_){
_start:
{
return l_Lean_Elab_Frontend_updateCmdPos___redArg(v_a_178_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_updateCmdPos___boxed(lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_){
_start:
{
lean_object* v_res_185_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_updateCmdPos(v_a_182_, v_a_183_);
v_res_185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_185_, 0, _res.v0);
}
lean_dec(v_a_183_);
lean_dec_ref(v_a_182_);
return v_res_185_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_getParserState___redArg(lean_object* v_a_186_){
_start:
{
lean_object* v___x_188_; lean_object* v_parserState_189_; uint8_t v_tag_190_; 
v___x_188_ = lean_st_ref_get(v_a_186_);
v_parserState_189_ = lean_ctor_get(v___x_188_, 1);
lean_inc_ref(v_parserState_189_);
lean_dec(v___x_188_);
v_tag_190_ = 0;
struct lean_results_1 _res = {v_parserState_189_, v_tag_190_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getParserState___redArg___boxed(lean_object* v_a_191_, lean_object* v_a_192_){
_start:
{
lean_object* v_res_193_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_getParserState___redArg(v_a_191_);
v_res_193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_193_, 0, _res.v0);
}
lean_dec(v_a_191_);
return v_res_193_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_getParserState(lean_object* v_a_194_, lean_object* v_a_195_){
_start:
{
return l_Lean_Elab_Frontend_getParserState___redArg(v_a_195_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getParserState___boxed(lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_){
_start:
{
lean_object* v_res_202_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_getParserState(v_a_199_, v_a_200_);
v_res_202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_202_, 0, _res.v0);
}
lean_dec(v_a_200_);
lean_dec_ref(v_a_199_);
return v_res_202_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_getCommandState___redArg(lean_object* v_a_203_){
_start:
{
lean_object* v___x_205_; lean_object* v_commandState_206_; uint8_t v_tag_207_; 
v___x_205_ = lean_st_ref_get(v_a_203_);
v_commandState_206_ = lean_ctor_get(v___x_205_, 0);
lean_inc_ref(v_commandState_206_);
lean_dec(v___x_205_);
v_tag_207_ = 0;
struct lean_results_1 _res = {v_commandState_206_, v_tag_207_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getCommandState___redArg___boxed(lean_object* v_a_208_, lean_object* v_a_209_){
_start:
{
lean_object* v_res_210_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_getCommandState___redArg(v_a_208_);
v_res_210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_210_, 0, _res.v0);
}
lean_dec(v_a_208_);
return v_res_210_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_getCommandState(lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
return l_Lean_Elab_Frontend_getCommandState___redArg(v_a_212_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getCommandState___boxed(lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_){
_start:
{
lean_object* v_res_219_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_getCommandState(v_a_216_, v_a_217_);
v_res_219_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_219_, 0, _res.v0);
}
lean_dec(v_a_217_);
lean_dec_ref(v_a_216_);
return v_res_219_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_setParserState___redArg(lean_object* v_ps_220_, lean_object* v_a_221_){
_start:
{
lean_object* v___x_223_; lean_object* v_commandState_224_; lean_object* v_cmdPos_225_; lean_object* v_commands_226_; lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_236_; 
v___x_223_ = lean_st_ref_take(v_a_221_);
v_commandState_224_ = lean_ctor_get(v___x_223_, 0);
v_cmdPos_225_ = lean_ctor_get(v___x_223_, 2);
v_commands_226_ = lean_ctor_get(v___x_223_, 3);
v_isSharedCheck_236_ = !lean_is_exclusive(v___x_223_);
if (v_isSharedCheck_236_ == 0)
{
lean_object* v_unused_237_; 
v_unused_237_ = lean_ctor_get(v___x_223_, 1);
lean_dec(v_unused_237_);
v___x_228_ = v___x_223_;
v_isShared_229_ = v_isSharedCheck_236_;
goto v_resetjp_227_;
}
else
{
lean_inc(v_commands_226_);
lean_inc(v_cmdPos_225_);
lean_inc(v_commandState_224_);
lean_dec(v___x_223_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_236_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
lean_object* v___x_230_; lean_object* v___x_232_; 
v___x_230_ = lean_box(0);
if (v_isShared_229_ == 0)
{
lean_ctor_set(v___x_228_, 1, v_ps_220_);
v___x_232_ = v___x_228_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v_commandState_224_);
lean_ctor_set(v_reuseFailAlloc_235_, 1, v_ps_220_);
lean_ctor_set(v_reuseFailAlloc_235_, 2, v_cmdPos_225_);
lean_ctor_set(v_reuseFailAlloc_235_, 3, v_commands_226_);
v___x_232_ = v_reuseFailAlloc_235_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
lean_object* v___x_233_; uint8_t v_tag_234_; 
v___x_233_ = lean_st_ref_put(v_a_221_, v___x_232_);
v_tag_234_ = 0;
struct lean_results_1 _res = {v___x_230_, v_tag_234_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setParserState___redArg___boxed(lean_object* v_ps_238_, lean_object* v_a_239_, lean_object* v_a_240_){
_start:
{
lean_object* v_res_241_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_setParserState___redArg(v_ps_238_, v_a_239_);
v_res_241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_241_, 0, _res.v0);
}
lean_dec(v_a_239_);
return v_res_241_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_setParserState(lean_object* v_ps_242_, lean_object* v_a_243_, lean_object* v_a_244_){
_start:
{
return l_Lean_Elab_Frontend_setParserState___redArg(v_ps_242_, v_a_244_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setParserState___boxed(lean_object* v_ps_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_){
_start:
{
lean_object* v_res_252_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_setParserState(v_ps_248_, v_a_249_, v_a_250_);
v_res_252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_252_, 0, _res.v0);
}
lean_dec(v_a_250_);
lean_dec_ref(v_a_249_);
return v_res_252_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_setMessages___redArg(lean_object* v_msgs_253_, lean_object* v_a_254_){
_start:
{
lean_object* v___x_256_; lean_object* v_commandState_257_; lean_object* v_parserState_258_; lean_object* v_cmdPos_259_; lean_object* v_commands_260_; lean_object* v___x_262_; uint8_t v_isShared_263_; uint8_t v_isSharedCheck_290_; 
v___x_256_ = lean_st_ref_take(v_a_254_);
v_commandState_257_ = lean_ctor_get(v___x_256_, 0);
v_parserState_258_ = lean_ctor_get(v___x_256_, 1);
v_cmdPos_259_ = lean_ctor_get(v___x_256_, 2);
v_commands_260_ = lean_ctor_get(v___x_256_, 3);
v_isSharedCheck_290_ = !lean_is_exclusive(v___x_256_);
if (v_isSharedCheck_290_ == 0)
{
v___x_262_ = v___x_256_;
v_isShared_263_ = v_isSharedCheck_290_;
goto v_resetjp_261_;
}
else
{
lean_inc(v_commands_260_);
lean_inc(v_cmdPos_259_);
lean_inc(v_parserState_258_);
lean_inc(v_commandState_257_);
lean_dec(v___x_256_);
v___x_262_ = lean_box(0);
v_isShared_263_ = v_isSharedCheck_290_;
goto v_resetjp_261_;
}
v_resetjp_261_:
{
lean_object* v_env_264_; lean_object* v_scopes_265_; lean_object* v_usedQuotCtxts_266_; lean_object* v_nextMacroScope_267_; lean_object* v_maxRecDepth_268_; lean_object* v_ngen_269_; lean_object* v_auxDeclNGen_270_; lean_object* v_infoState_271_; lean_object* v_traceState_272_; lean_object* v_snapshotTasks_273_; lean_object* v_prevLinterStates_274_; lean_object* v_codeQualityEntryTasks_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_288_; 
v_env_264_ = lean_ctor_get(v_commandState_257_, 0);
v_scopes_265_ = lean_ctor_get(v_commandState_257_, 2);
v_usedQuotCtxts_266_ = lean_ctor_get(v_commandState_257_, 3);
v_nextMacroScope_267_ = lean_ctor_get(v_commandState_257_, 4);
v_maxRecDepth_268_ = lean_ctor_get(v_commandState_257_, 5);
v_ngen_269_ = lean_ctor_get(v_commandState_257_, 6);
v_auxDeclNGen_270_ = lean_ctor_get(v_commandState_257_, 7);
v_infoState_271_ = lean_ctor_get(v_commandState_257_, 8);
v_traceState_272_ = lean_ctor_get(v_commandState_257_, 9);
v_snapshotTasks_273_ = lean_ctor_get(v_commandState_257_, 10);
v_prevLinterStates_274_ = lean_ctor_get(v_commandState_257_, 11);
v_codeQualityEntryTasks_275_ = lean_ctor_get(v_commandState_257_, 12);
v_isSharedCheck_288_ = !lean_is_exclusive(v_commandState_257_);
if (v_isSharedCheck_288_ == 0)
{
lean_object* v_unused_289_; 
v_unused_289_ = lean_ctor_get(v_commandState_257_, 1);
lean_dec(v_unused_289_);
v___x_277_ = v_commandState_257_;
v_isShared_278_ = v_isSharedCheck_288_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_codeQualityEntryTasks_275_);
lean_inc(v_prevLinterStates_274_);
lean_inc(v_snapshotTasks_273_);
lean_inc(v_traceState_272_);
lean_inc(v_infoState_271_);
lean_inc(v_auxDeclNGen_270_);
lean_inc(v_ngen_269_);
lean_inc(v_maxRecDepth_268_);
lean_inc(v_nextMacroScope_267_);
lean_inc(v_usedQuotCtxts_266_);
lean_inc(v_scopes_265_);
lean_inc(v_env_264_);
lean_dec(v_commandState_257_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_288_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v___x_279_; lean_object* v___x_281_; 
v___x_279_ = lean_box(0);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 1, v_msgs_253_);
v___x_281_ = v___x_277_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v_env_264_);
lean_ctor_set(v_reuseFailAlloc_287_, 1, v_msgs_253_);
lean_ctor_set(v_reuseFailAlloc_287_, 2, v_scopes_265_);
lean_ctor_set(v_reuseFailAlloc_287_, 3, v_usedQuotCtxts_266_);
lean_ctor_set(v_reuseFailAlloc_287_, 4, v_nextMacroScope_267_);
lean_ctor_set(v_reuseFailAlloc_287_, 5, v_maxRecDepth_268_);
lean_ctor_set(v_reuseFailAlloc_287_, 6, v_ngen_269_);
lean_ctor_set(v_reuseFailAlloc_287_, 7, v_auxDeclNGen_270_);
lean_ctor_set(v_reuseFailAlloc_287_, 8, v_infoState_271_);
lean_ctor_set(v_reuseFailAlloc_287_, 9, v_traceState_272_);
lean_ctor_set(v_reuseFailAlloc_287_, 10, v_snapshotTasks_273_);
lean_ctor_set(v_reuseFailAlloc_287_, 11, v_prevLinterStates_274_);
lean_ctor_set(v_reuseFailAlloc_287_, 12, v_codeQualityEntryTasks_275_);
v___x_281_ = v_reuseFailAlloc_287_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
lean_object* v___x_283_; 
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 0, v___x_281_);
v___x_283_ = v___x_262_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v___x_281_);
lean_ctor_set(v_reuseFailAlloc_286_, 1, v_parserState_258_);
lean_ctor_set(v_reuseFailAlloc_286_, 2, v_cmdPos_259_);
lean_ctor_set(v_reuseFailAlloc_286_, 3, v_commands_260_);
v___x_283_ = v_reuseFailAlloc_286_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
lean_object* v___x_284_; uint8_t v_tag_285_; 
v___x_284_ = lean_st_ref_put(v_a_254_, v___x_283_);
v_tag_285_ = 0;
struct lean_results_1 _res = {v___x_279_, v_tag_285_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setMessages___redArg___boxed(lean_object* v_msgs_291_, lean_object* v_a_292_, lean_object* v_a_293_){
_start:
{
lean_object* v_res_294_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_setMessages___redArg(v_msgs_291_, v_a_292_);
v_res_294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_294_, 0, _res.v0);
}
lean_dec(v_a_292_);
return v_res_294_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_setMessages(lean_object* v_msgs_295_, lean_object* v_a_296_, lean_object* v_a_297_){
_start:
{
return l_Lean_Elab_Frontend_setMessages___redArg(v_msgs_295_, v_a_297_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setMessages___boxed(lean_object* v_msgs_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_){
_start:
{
lean_object* v_res_305_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_setMessages(v_msgs_301_, v_a_302_, v_a_303_);
v_res_305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_305_, 0, _res.v0);
}
lean_dec(v_a_303_);
lean_dec_ref(v_a_302_);
return v_res_305_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_getInputContext___redArg(lean_object* v_a_306_){
_start:
{
uint8_t v_tag_308_; 
v_tag_308_ = 0;
lean_inc_ref(v_a_306_);
struct lean_results_1 _res = {v_a_306_, v_tag_308_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getInputContext___redArg___boxed(lean_object* v_a_309_, lean_object* v_a_310_){
_start:
{
lean_object* v_res_311_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_getInputContext___redArg(v_a_309_);
v_res_311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_311_, 0, _res.v0);
}
lean_dec_ref(v_a_309_);
return v_res_311_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_getInputContext(lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
uint8_t v_tag_315_; 
v_tag_315_ = 0;
lean_inc_ref(v_a_312_);
struct lean_results_1 _res = {v_a_312_, v_tag_315_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getInputContext___boxed(lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_){
_start:
{
lean_object* v_res_319_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_getInputContext(v_a_316_, v_a_317_);
v_res_319_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_319_, 0, _res.v0);
}
lean_dec(v_a_317_);
lean_dec_ref(v_a_316_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommand___lam__0(lean_object* v_a_320_, lean_object* v___x_321_, lean_object* v_a_322_, lean_object* v_messages_323_, lean_object* v_x_324_){
_start:
{
lean_object* v___x_325_; 
lean_inc_ref(v_a_320_);
v___x_325_ = l_Lean_Parser_parseCommand(v_a_320_, v___x_321_, v_a_322_, v_messages_323_);
return v___x_325_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommand___lam__0___boxed(lean_object* v_a_326_, lean_object* v___x_327_, lean_object* v_a_328_, lean_object* v_messages_329_, lean_object* v_x_330_){
_start:
{
lean_object* v_res_331_; 
v_res_331_ = l_Lean_Elab_Frontend_processCommand___lam__0(v_a_326_, v___x_327_, v_a_328_, v_messages_329_, v_x_330_);
lean_dec_ref(v_a_326_);
return v_res_331_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_processCommand(lean_object* v_a_333_, lean_object* v_a_334_){
_start:
{
lean_object* v___x_336_; lean_object* v___y_337_; uint8_t v___y_338_; lean_object* v___y_339_; uint8_t v___y_340_; lean_object* v___y_341_; uint8_t v___y_342_; lean_object* v_env_343_; lean_object* v_messages_344_; lean_object* v_scopes_345_; lean_object* v___x_346_; lean_object* v_opts_347_; lean_object* v_currNamespace_348_; lean_object* v_openDecls_349_; lean_object* v___x_350_; lean_object* v___f_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v_snd_355_; lean_object* v_fst_356_; lean_object* v_fst_357_; lean_object* v_snd_358_; lean_object* v___x_359_; lean_object* v_commandState_360_; lean_object* v_parserState_361_; lean_object* v_cmdPos_362_; lean_object* v_commands_363_; lean_object* v___x_365_; uint8_t v_isShared_366_; uint8_t v_isSharedCheck_382_; 
v___x_336_ = l_Lean_Elab_Command_instInhabitedScope_default;
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_updateCmdPos___redArg(v_a_334_);
v___y_337_ = _res.v0;
v___y_338_ = _res.v1;
}
lean_dec(v___y_337_);
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_getCommandState___redArg(v_a_334_);
v___y_339_ = _res.v0;
v___y_340_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_getParserState___redArg(v_a_334_);
v___y_341_ = _res.v0;
v___y_342_ = _res.v1;
}
v_env_343_ = lean_ctor_get(v___y_339_, 0);
lean_inc_ref(v_env_343_);
v_messages_344_ = lean_ctor_get(v___y_339_, 1);
lean_inc_ref(v_messages_344_);
v_scopes_345_ = lean_ctor_get(v___y_339_, 2);
lean_inc(v_scopes_345_);
lean_dec(v___y_339_);
v___x_346_ = l_List_head_x21___redArg(v___x_336_, v_scopes_345_);
lean_dec(v_scopes_345_);
v_opts_347_ = lean_ctor_get(v___x_346_, 1);
lean_inc_ref_n(v_opts_347_, 2);
v_currNamespace_348_ = lean_ctor_get(v___x_346_, 2);
lean_inc(v_currNamespace_348_);
v_openDecls_349_ = lean_ctor_get(v___x_346_, 3);
lean_inc(v_openDecls_349_);
lean_dec(v___x_346_);
v___x_350_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_350_, 0, v_env_343_);
lean_ctor_set(v___x_350_, 1, v_opts_347_);
lean_ctor_set(v___x_350_, 2, v_currNamespace_348_);
lean_ctor_set(v___x_350_, 3, v_openDecls_349_);
lean_inc_ref(v_a_333_);
v___f_351_ = lean_alloc_closure((void*)(l_Lean_Elab_Frontend_processCommand___lam__0___boxed), 5, 4);
lean_closure_set(v___f_351_, 0, v_a_333_);
lean_closure_set(v___f_351_, 1, v___x_350_);
lean_closure_set(v___f_351_, 2, v___y_341_);
lean_closure_set(v___f_351_, 3, v_messages_344_);
v___x_352_ = ((lean_object*)(l_Lean_Elab_Frontend_processCommand___closed__0));
v___x_353_ = lean_box(0);
v___x_354_ = lean_profileit(v___x_352_, v_opts_347_, v___f_351_, v___x_353_);
lean_dec_ref(v_opts_347_);
v_snd_355_ = lean_ctor_get(v___x_354_, 1);
lean_inc(v_snd_355_);
v_fst_356_ = lean_ctor_get(v___x_354_, 0);
lean_inc(v_fst_356_);
lean_dec(v___x_354_);
v_fst_357_ = lean_ctor_get(v_snd_355_, 0);
lean_inc(v_fst_357_);
v_snd_358_ = lean_ctor_get(v_snd_355_, 1);
lean_inc(v_snd_358_);
lean_dec(v_snd_355_);
v___x_359_ = lean_st_ref_take(v_a_334_);
v_commandState_360_ = lean_ctor_get(v___x_359_, 0);
v_parserState_361_ = lean_ctor_get(v___x_359_, 1);
v_cmdPos_362_ = lean_ctor_get(v___x_359_, 2);
v_commands_363_ = lean_ctor_get(v___x_359_, 3);
v_isSharedCheck_382_ = !lean_is_exclusive(v___x_359_);
if (v_isSharedCheck_382_ == 0)
{
v___x_365_ = v___x_359_;
v_isShared_366_ = v_isSharedCheck_382_;
goto v_resetjp_364_;
}
else
{
lean_inc(v_commands_363_);
lean_inc(v_cmdPos_362_);
lean_inc(v_parserState_361_);
lean_inc(v_commandState_360_);
lean_dec(v___x_359_);
v___x_365_ = lean_box(0);
v_isShared_366_ = v_isSharedCheck_382_;
goto v_resetjp_364_;
}
v_resetjp_364_:
{
lean_object* v___x_367_; lean_object* v___x_369_; 
lean_inc(v_fst_356_);
v___x_367_ = lean_array_push(v_commands_363_, v_fst_356_);
if (v_isShared_366_ == 0)
{
lean_ctor_set(v___x_365_, 3, v___x_367_);
v___x_369_ = v___x_365_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v_commandState_360_);
lean_ctor_set(v_reuseFailAlloc_381_, 1, v_parserState_361_);
lean_ctor_set(v_reuseFailAlloc_381_, 2, v_cmdPos_362_);
lean_ctor_set(v_reuseFailAlloc_381_, 3, v___x_367_);
v___x_369_ = v_reuseFailAlloc_381_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
lean_object* v___x_370_; lean_object* v___y_371_; uint8_t v___y_372_; lean_object* v___y_373_; uint8_t v___y_374_; lean_object* v___y_375_; uint8_t v___y_376_; 
v___x_370_ = lean_st_ref_put(v_a_334_, v___x_369_);
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_setParserState___redArg(v_fst_357_, v_a_334_);
v___y_371_ = _res.v0;
v___y_372_ = _res.v1;
}
lean_dec(v___y_371_);
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_setMessages___redArg(v_snd_358_, v_a_334_);
v___y_373_ = _res.v0;
v___y_374_ = _res.v1;
}
lean_dec(v___y_373_);
lean_inc(v_fst_356_);
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_elabCommandAtFrontend(v_fst_356_, v_a_333_, v_a_334_);
v___y_375_ = _res.v0;
v___y_376_ = _res.v1;
}
if (v___y_376_ == 0)
{
uint8_t v___x_377_; uint8_t v_tag_378_; lean_object* v___x_379_; 
lean_dec(v___y_375_);
v___x_377_ = l_Lean_Parser_isTerminalCommand(v_fst_356_);
v_tag_378_ = 0;
v___x_379_ = lean_box(v___x_377_);
struct lean_results_1 _res = {v___x_379_, v_tag_378_};
return _res;
}
else
{
uint8_t v_tag_380_; 
lean_dec(v_fst_356_);
v_tag_380_ = 1;
struct lean_results_1 _res = {v___y_375_, v_tag_380_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommand___boxed(lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_){
_start:
{
lean_object* v_res_386_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_processCommand(v_a_383_, v_a_384_);
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
lean_dec(v_a_384_);
lean_dec_ref(v_a_383_);
return v_res_386_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Frontend_processCommands(lean_object* v_a_387_, lean_object* v_a_388_){
_start:
{
lean_object* v___y_390_; uint8_t v___y_391_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_processCommand(v_a_387_, v_a_388_);
v___y_390_ = _res.v0;
v___y_391_ = _res.v1;
}
if (v___y_391_ == 0)
{
uint8_t v___x_392_; 
v___x_392_ = lean_unbox(v___y_390_);
lean_dec(v___y_390_);
if (v___x_392_ == 0)
{
goto _start;
}
else
{
lean_object* v___x_395_; uint8_t v_tag_396_; 
v___x_395_ = lean_box(0);
v_tag_396_ = 0;
struct lean_results_1 _res = {v___x_395_, v_tag_396_};
return _res;
}
}
else
{
uint8_t v_tag_397_; 
v_tag_397_ = 1;
struct lean_results_1 _res = {v___y_390_, v_tag_397_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommands___boxed(lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_){
_start:
{
lean_object* v_res_401_; 
{
struct lean_results_1 _res = l_Lean_Elab_Frontend_processCommands(v_a_398_, v_a_399_);
v_res_401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_401_, 0, _res.v0);
}
lean_dec(v_a_399_);
lean_dec_ref(v_a_398_);
return v_res_401_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__3(lean_object* v_a_402_){
_start:
{
lean_object* v___x_403_; lean_object* v___x_404_; 
v___x_403_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_404_ = l_Lean_Language_Lean_instToSnapshotTreeCommandParsedSnapshot_go(v_a_402_, v___x_403_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1_spec__1(lean_object* v_as_405_, size_t v_i_406_, size_t v_stop_407_, lean_object* v_b_408_){
_start:
{
lean_object* v___y_410_; uint8_t v___x_414_; 
v___x_414_ = lean_usize_dec_eq(v_i_406_, v_stop_407_);
if (v___x_414_ == 0)
{
lean_object* v___x_415_; 
v___x_415_ = lean_array_uget_borrowed(v_as_405_, v_i_406_);
if (!lean_is_scalar(v___x_415_))
{
lean_object* v_val_416_; lean_object* v___x_417_; 
v_val_416_ = lean_ctor_get(v___x_415_, 0);
lean_inc(v_val_416_);
v___x_417_ = lean_array_push(v_b_408_, v_val_416_);
v___y_410_ = v___x_417_;
goto v___jp_409_;
}
else
{
v___y_410_ = v_b_408_;
goto v___jp_409_;
}
}
else
{
return v_b_408_;
}
v___jp_409_:
{
size_t v___x_411_; size_t v___x_412_; 
v___x_411_ = ((size_t)1ULL);
v___x_412_ = lean_usize_add(v_i_406_, v___x_411_);
v_i_406_ = v___x_412_;
v_b_408_ = v___y_410_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1_spec__1___boxed(lean_object* v_as_418_, lean_object* v_i_419_, lean_object* v_stop_420_, lean_object* v_b_421_){
_start:
{
size_t v_i_boxed_422_; size_t v_stop_boxed_423_; lean_object* v_res_424_; 
v_i_boxed_422_ = lean_unbox_usize(v_i_419_);
lean_dec(v_i_419_);
v_stop_boxed_423_ = lean_unbox_usize(v_stop_420_);
lean_dec(v_stop_420_);
v_res_424_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1_spec__1(v_as_418_, v_i_boxed_422_, v_stop_boxed_423_, v_b_421_);
lean_dec_ref(v_as_418_);
return v_res_424_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1(lean_object* v_as_427_, lean_object* v_start_428_, lean_object* v_stop_429_){
_start:
{
lean_object* v___x_430_; uint8_t v___x_431_; 
v___x_430_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1___closed__0));
v___x_431_ = lean_nat_dec_lt(v_start_428_, v_stop_429_);
if (v___x_431_ == 0)
{
return v___x_430_;
}
else
{
lean_object* v___x_432_; uint8_t v___x_433_; 
v___x_432_ = lean_array_get_size(v_as_427_);
v___x_433_ = lean_nat_dec_le(v_stop_429_, v___x_432_);
if (v___x_433_ == 0)
{
uint8_t v___x_434_; 
v___x_434_ = lean_nat_dec_lt(v_start_428_, v___x_432_);
if (v___x_434_ == 0)
{
return v___x_430_;
}
else
{
size_t v___x_435_; size_t v___x_436_; lean_object* v___x_437_; 
v___x_435_ = lean_usize_of_nat(v_start_428_);
v___x_436_ = lean_usize_of_nat(v___x_432_);
v___x_437_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1_spec__1(v_as_427_, v___x_435_, v___x_436_, v___x_430_);
return v___x_437_;
}
}
else
{
size_t v___x_438_; size_t v___x_439_; lean_object* v___x_440_; 
v___x_438_ = lean_usize_of_nat(v_start_428_);
v___x_439_ = lean_usize_of_nat(v_stop_429_);
v___x_440_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1_spec__1(v_as_427_, v___x_438_, v___x_439_, v___x_430_);
return v___x_440_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1___boxed(lean_object* v_as_441_, lean_object* v_start_442_, lean_object* v_stop_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1(v_as_441_, v_start_442_, v_stop_443_);
lean_dec(v_stop_443_);
lean_dec(v_start_442_);
lean_dec_ref(v_as_441_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__4(size_t v_sz_445_, size_t v_i_446_, lean_object* v_bs_447_){
_start:
{
uint8_t v___x_448_; 
v___x_448_ = lean_usize_dec_lt(v_i_446_, v_sz_445_);
if (v___x_448_ == 0)
{
return v_bs_447_;
}
else
{
lean_object* v_v_449_; lean_object* v_diagnostics_450_; lean_object* v_msgLog_451_; lean_object* v___x_452_; lean_object* v_bs_x27_453_; size_t v___x_454_; size_t v___x_455_; lean_object* v___x_456_; 
v_v_449_ = lean_array_uget_borrowed(v_bs_447_, v_i_446_);
v_diagnostics_450_ = lean_ctor_get(v_v_449_, 1);
v_msgLog_451_ = lean_ctor_get(v_diagnostics_450_, 0);
lean_inc_ref(v_msgLog_451_);
v___x_452_ = lean_unsigned_to_nat(0u);
v_bs_x27_453_ = lean_array_uset(v_bs_447_, v_i_446_, v___x_452_);
v___x_454_ = ((size_t)1ULL);
v___x_455_ = lean_usize_add(v_i_446_, v___x_454_);
v___x_456_ = lean_array_uset(v_bs_x27_453_, v_i_446_, v_msgLog_451_);
v_i_446_ = v___x_455_;
v_bs_447_ = v___x_456_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__4___boxed(lean_object* v_sz_458_, lean_object* v_i_459_, lean_object* v_bs_460_){
_start:
{
size_t v_sz_boxed_461_; size_t v_i_boxed_462_; lean_object* v_res_463_; 
v_sz_boxed_461_ = lean_unbox_usize(v_sz_458_);
lean_dec(v_sz_458_);
v_i_boxed_462_ = lean_unbox_usize(v_i_459_);
lean_dec(v_i_459_);
v_res_463_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__4(v_sz_boxed_461_, v_i_boxed_462_, v_bs_460_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__0(size_t v_sz_464_, size_t v_i_465_, lean_object* v_bs_466_){
_start:
{
uint8_t v___x_467_; 
v___x_467_ = lean_usize_dec_lt(v_i_465_, v_sz_464_);
if (v___x_467_ == 0)
{
return v_bs_466_;
}
else
{
lean_object* v_v_468_; lean_object* v_elabSnap_469_; lean_object* v_infoTreeSnap_470_; lean_object* v___x_471_; lean_object* v_infoTree_x3f_472_; lean_object* v___x_473_; lean_object* v_bs_x27_474_; size_t v___x_475_; size_t v___x_476_; lean_object* v___x_477_; 
v_v_468_ = lean_array_uget_borrowed(v_bs_466_, v_i_465_);
v_elabSnap_469_ = lean_ctor_get(v_v_468_, 3);
v_infoTreeSnap_470_ = lean_ctor_get(v_elabSnap_469_, 3);
lean_inc_ref(v_infoTreeSnap_470_);
v___x_471_ = l_Lean_Language_SnapshotTask_get___redArg(v_infoTreeSnap_470_);
v_infoTree_x3f_472_ = lean_ctor_get(v___x_471_, 2);
lean_inc(v_infoTree_x3f_472_);
lean_dec(v___x_471_);
v___x_473_ = lean_unsigned_to_nat(0u);
v_bs_x27_474_ = lean_array_uset(v_bs_466_, v_i_465_, v___x_473_);
v___x_475_ = ((size_t)1ULL);
v___x_476_ = lean_usize_add(v_i_465_, v___x_475_);
v___x_477_ = lean_array_uset(v_bs_x27_474_, v_i_465_, v_infoTree_x3f_472_);
v_i_465_ = v___x_476_;
v_bs_466_ = v___x_477_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__0___boxed(lean_object* v_sz_479_, lean_object* v_i_480_, lean_object* v_bs_481_){
_start:
{
size_t v_sz_boxed_482_; size_t v_i_boxed_483_; lean_object* v_res_484_; 
v_sz_boxed_482_ = lean_unbox_usize(v_sz_479_);
lean_dec(v_sz_479_);
v_i_boxed_483_ = lean_unbox_usize(v_i_480_);
lean_dec(v_i_480_);
v_res_484_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__0(v_sz_boxed_482_, v_i_boxed_483_, v_bs_481_);
return v_res_484_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__2(size_t v_sz_485_, size_t v_i_486_, lean_object* v_bs_487_){
_start:
{
uint8_t v___x_488_; 
v___x_488_ = lean_usize_dec_lt(v_i_486_, v_sz_485_);
if (v___x_488_ == 0)
{
return v_bs_487_;
}
else
{
lean_object* v_v_489_; lean_object* v_stx_490_; lean_object* v___x_491_; lean_object* v_bs_x27_492_; size_t v___x_493_; size_t v___x_494_; lean_object* v___x_495_; 
v_v_489_ = lean_array_uget_borrowed(v_bs_487_, v_i_486_);
v_stx_490_ = lean_ctor_get(v_v_489_, 1);
lean_inc(v_stx_490_);
v___x_491_ = lean_unsigned_to_nat(0u);
v_bs_x27_492_ = lean_array_uset(v_bs_487_, v_i_486_, v___x_491_);
v___x_493_ = ((size_t)1ULL);
v___x_494_ = lean_usize_add(v_i_486_, v___x_493_);
v___x_495_ = lean_array_uset(v_bs_x27_492_, v_i_486_, v_stx_490_);
v_i_486_ = v___x_494_;
v_bs_487_ = v___x_495_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__2___boxed(lean_object* v_sz_497_, lean_object* v_i_498_, lean_object* v_bs_499_){
_start:
{
size_t v_sz_boxed_500_; size_t v_i_boxed_501_; lean_object* v_res_502_; 
v_sz_boxed_500_ = lean_unbox_usize(v_sz_497_);
lean_dec(v_sz_497_);
v_i_boxed_501_ = lean_unbox_usize(v_i_498_);
lean_dec(v_i_498_);
v_res_502_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__2(v_sz_boxed_500_, v_i_boxed_501_, v_bs_499_);
return v_res_502_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__5(lean_object* v_as_503_, size_t v_i_504_, size_t v_stop_505_, lean_object* v_b_506_){
_start:
{
uint8_t v___x_507_; 
v___x_507_ = lean_usize_dec_eq(v_i_504_, v_stop_505_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; lean_object* v___x_509_; size_t v___x_510_; size_t v___x_511_; 
v___x_508_ = lean_array_uget_borrowed(v_as_503_, v_i_504_);
lean_inc(v___x_508_);
v___x_509_ = l_Lean_MessageLog_append(v_b_506_, v___x_508_);
v___x_510_ = ((size_t)1ULL);
v___x_511_ = lean_usize_add(v_i_504_, v___x_510_);
v_i_504_ = v___x_511_;
v_b_506_ = v___x_509_;
goto _start;
}
else
{
return v_b_506_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__5___boxed(lean_object* v_as_513_, lean_object* v_i_514_, lean_object* v_stop_515_, lean_object* v_b_516_){
_start:
{
size_t v_i_boxed_517_; size_t v_stop_boxed_518_; lean_object* v_res_519_; 
v_i_boxed_517_ = lean_unbox_usize(v_i_514_);
lean_dec(v_i_514_);
v_stop_boxed_518_ = lean_unbox_usize(v_stop_515_);
lean_dec(v_stop_515_);
v_res_519_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__5(v_as_513_, v_i_boxed_517_, v_stop_boxed_518_, v_b_516_);
lean_dec_ref(v_as_513_);
return v_res_519_;
}
}
static lean_object* _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__0(void){
_start:
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; 
v___x_520_ = lean_unsigned_to_nat(32u);
v___x_521_ = lean_mk_empty_array_with_capacity(v___x_520_);
v___x_522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_522_, 0, v___x_521_);
return v___x_522_;
}
}
static lean_object* _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__1(void){
_start:
{
size_t v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_523_ = ((size_t)5ULL);
v___x_524_ = lean_unsigned_to_nat(0u);
v___x_525_ = lean_unsigned_to_nat(32u);
v___x_526_ = lean_mk_empty_array_with_capacity(v___x_525_);
v___x_527_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__0, &l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__0_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__0);
v___x_528_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_528_, 0, v___x_527_);
lean_ctor_set(v___x_528_, 1, v___x_526_);
lean_ctor_set(v___x_528_, 2, v___x_524_);
lean_ctor_set(v___x_528_, 3, v___x_524_);
lean_ctor_set_usize(v___x_528_, 4, v___x_523_);
return v___x_528_;
}
}
static lean_object* _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2(void){
_start:
{
lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; 
v___x_529_ = l_Lean_NameSet_empty;
v___x_530_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__1, &l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__1_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__1);
v___x_531_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_531_, 0, v___x_530_);
lean_ctor_set(v___x_531_, 1, v___x_530_);
lean_ctor_set(v___x_531_, 2, v___x_529_);
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go(lean_object* v_inputCtx_532_, lean_object* v_initialSnap_533_, lean_object* v_t_534_, lean_object* v_commands_535_){
_start:
{
lean_object* v_snap_537_; lean_object* v_parserState_538_; lean_object* v_elabSnap_539_; lean_object* v_nextCmdSnap_x3f_540_; lean_object* v_commands_541_; 
v_snap_537_ = lean_task_get_own(v_t_534_);
v_parserState_538_ = lean_ctor_get(v_snap_537_, 2);
lean_inc_ref(v_parserState_538_);
v_elabSnap_539_ = lean_ctor_get(v_snap_537_, 3);
lean_inc_ref(v_elabSnap_539_);
v_nextCmdSnap_x3f_540_ = lean_ctor_get(v_snap_537_, 4);
lean_inc(v_nextCmdSnap_x3f_540_);
v_commands_541_ = lean_array_push(v_commands_535_, v_snap_537_);
if (lean_obj_tag(v_nextCmdSnap_x3f_540_) == 1)
{
lean_object* v_val_542_; lean_object* v_task_543_; 
lean_dec_ref(v_elabSnap_539_);
lean_dec_ref(v_parserState_538_);
v_val_542_ = lean_ctor_get(v_nextCmdSnap_x3f_540_, 0);
lean_inc(v_val_542_);
lean_dec_ref_known(v_nextCmdSnap_x3f_540_, 1);
v_task_543_ = lean_ctor_get(v_val_542_, 3);
lean_inc_ref(v_task_543_);
lean_dec(v_val_542_);
v_t_534_ = v_task_543_;
v_commands_535_ = v_commands_541_;
goto _start;
}
else
{
lean_object* v___x_545_; lean_object* v___y_547_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; size_t v_sz_603_; size_t v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; uint8_t v___x_607_; 
lean_dec(v_nextCmdSnap_x3f_540_);
v___x_545_ = lean_unsigned_to_nat(0u);
v___x_600_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2, &l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2);
lean_inc_ref(v_initialSnap_533_);
v___x_601_ = l_Lean_Language_toSnapshotTree___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__3(v_initialSnap_533_);
v___x_602_ = l_Lean_Language_SnapshotTree_getAll(v___x_601_);
v_sz_603_ = lean_array_size(v___x_602_);
v___x_604_ = ((size_t)0ULL);
v___x_605_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__4(v_sz_603_, v___x_604_, v___x_602_);
v___x_606_ = lean_array_get_size(v___x_605_);
v___x_607_ = lean_nat_dec_lt(v___x_545_, v___x_606_);
if (v___x_607_ == 0)
{
lean_dec_ref(v___x_605_);
v___y_547_ = v___x_600_;
goto v___jp_546_;
}
else
{
size_t v___x_608_; lean_object* v___x_609_; 
v___x_608_ = lean_usize_of_nat(v___x_606_);
v___x_609_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__5(v___x_605_, v___x_604_, v___x_608_, v___x_600_);
lean_dec_ref(v___x_605_);
v___y_547_ = v___x_609_;
goto v___jp_546_;
}
v___jp_546_:
{
size_t v_sz_548_; lean_object* v_resultSnap_549_; lean_object* v___x_550_; lean_object* v_cmdState_551_; lean_object* v___x_553_; uint8_t v_isShared_554_; uint8_t v_isSharedCheck_597_; 
v_sz_548_ = lean_array_size(v_commands_541_);
v_resultSnap_549_ = lean_ctor_get(v_elabSnap_539_, 2);
lean_inc_ref(v_resultSnap_549_);
lean_dec_ref(v_elabSnap_539_);
v___x_550_ = l_Lean_Language_SnapshotTask_get___redArg(v_resultSnap_549_);
v_cmdState_551_ = lean_ctor_get(v___x_550_, 1);
v_isSharedCheck_597_ = !lean_is_exclusive(v___x_550_);
if (v_isSharedCheck_597_ == 0)
{
lean_object* v_unused_598_; lean_object* v_unused_599_; 
v_unused_598_ = lean_ctor_get(v___x_550_, 2);
lean_dec(v_unused_598_);
v_unused_599_ = lean_ctor_get(v___x_550_, 0);
lean_dec(v_unused_599_);
v___x_553_ = v___x_550_;
v_isShared_554_ = v_isSharedCheck_597_;
goto v_resetjp_552_;
}
else
{
lean_inc(v_cmdState_551_);
lean_dec(v___x_550_);
v___x_553_ = lean_box(0);
v_isShared_554_ = v_isSharedCheck_597_;
goto v_resetjp_552_;
}
v_resetjp_552_:
{
lean_object* v_infoState_555_; lean_object* v_env_556_; lean_object* v_scopes_557_; lean_object* v_usedQuotCtxts_558_; lean_object* v_nextMacroScope_559_; lean_object* v_maxRecDepth_560_; lean_object* v_ngen_561_; lean_object* v_auxDeclNGen_562_; lean_object* v_traceState_563_; lean_object* v_snapshotTasks_564_; lean_object* v_prevLinterStates_565_; lean_object* v_codeQualityEntryTasks_566_; lean_object* v___x_568_; uint8_t v_isShared_569_; uint8_t v_isSharedCheck_595_; 
v_infoState_555_ = lean_ctor_get(v_cmdState_551_, 8);
v_env_556_ = lean_ctor_get(v_cmdState_551_, 0);
v_scopes_557_ = lean_ctor_get(v_cmdState_551_, 2);
v_usedQuotCtxts_558_ = lean_ctor_get(v_cmdState_551_, 3);
v_nextMacroScope_559_ = lean_ctor_get(v_cmdState_551_, 4);
v_maxRecDepth_560_ = lean_ctor_get(v_cmdState_551_, 5);
v_ngen_561_ = lean_ctor_get(v_cmdState_551_, 6);
v_auxDeclNGen_562_ = lean_ctor_get(v_cmdState_551_, 7);
v_traceState_563_ = lean_ctor_get(v_cmdState_551_, 9);
v_snapshotTasks_564_ = lean_ctor_get(v_cmdState_551_, 10);
v_prevLinterStates_565_ = lean_ctor_get(v_cmdState_551_, 11);
v_codeQualityEntryTasks_566_ = lean_ctor_get(v_cmdState_551_, 12);
v_isSharedCheck_595_ = !lean_is_exclusive(v_cmdState_551_);
if (v_isSharedCheck_595_ == 0)
{
lean_object* v_unused_596_; 
v_unused_596_ = lean_ctor_get(v_cmdState_551_, 1);
lean_dec(v_unused_596_);
v___x_568_ = v_cmdState_551_;
v_isShared_569_ = v_isSharedCheck_595_;
goto v_resetjp_567_;
}
else
{
lean_inc(v_codeQualityEntryTasks_566_);
lean_inc(v_prevLinterStates_565_);
lean_inc(v_snapshotTasks_564_);
lean_inc(v_traceState_563_);
lean_inc(v_infoState_555_);
lean_inc(v_auxDeclNGen_562_);
lean_inc(v_ngen_561_);
lean_inc(v_maxRecDepth_560_);
lean_inc(v_nextMacroScope_559_);
lean_inc(v_usedQuotCtxts_558_);
lean_inc(v_scopes_557_);
lean_inc(v_env_556_);
lean_dec(v_cmdState_551_);
v___x_568_ = lean_box(0);
v_isShared_569_ = v_isSharedCheck_595_;
goto v_resetjp_567_;
}
v_resetjp_567_:
{
uint8_t v_enabled_570_; lean_object* v_assignment_571_; lean_object* v_lazyAssignment_572_; lean_object* v___x_574_; uint8_t v_isShared_575_; uint8_t v_isSharedCheck_593_; 
v_enabled_570_ = lean_ctor_get_uint8(v_infoState_555_, sizeof(void*)*3);
v_assignment_571_ = lean_ctor_get(v_infoState_555_, 0);
v_lazyAssignment_572_ = lean_ctor_get(v_infoState_555_, 1);
v_isSharedCheck_593_ = !lean_is_exclusive(v_infoState_555_);
if (v_isSharedCheck_593_ == 0)
{
lean_object* v_unused_594_; 
v_unused_594_ = lean_ctor_get(v_infoState_555_, 2);
lean_dec(v_unused_594_);
v___x_574_ = v_infoState_555_;
v_isShared_575_ = v_isSharedCheck_593_;
goto v_resetjp_573_;
}
else
{
lean_inc(v_lazyAssignment_572_);
lean_inc(v_assignment_571_);
lean_dec(v_infoState_555_);
v___x_574_ = lean_box(0);
v_isShared_575_ = v_isSharedCheck_593_;
goto v_resetjp_573_;
}
v_resetjp_573_:
{
lean_object* v_pos_576_; size_t v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v_trees_581_; lean_object* v___x_583_; 
v_pos_576_ = lean_ctor_get(v_parserState_538_, 0);
lean_inc(v_pos_576_);
v___x_577_ = ((size_t)0ULL);
lean_inc_ref(v_commands_541_);
v___x_578_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__0(v_sz_548_, v___x_577_, v_commands_541_);
v___x_579_ = lean_array_get_size(v___x_578_);
v___x_580_ = l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1(v___x_578_, v___x_545_, v___x_579_);
lean_dec_ref(v___x_578_);
v_trees_581_ = l_Lean_Array_toPArray_x27___redArg(v___x_580_);
lean_dec_ref(v___x_580_);
if (v_isShared_575_ == 0)
{
lean_ctor_set(v___x_574_, 2, v_trees_581_);
v___x_583_ = v___x_574_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v_assignment_571_);
lean_ctor_set(v_reuseFailAlloc_592_, 1, v_lazyAssignment_572_);
lean_ctor_set(v_reuseFailAlloc_592_, 2, v_trees_581_);
lean_ctor_set_uint8(v_reuseFailAlloc_592_, sizeof(void*)*3, v_enabled_570_);
v___x_583_ = v_reuseFailAlloc_592_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
lean_object* v___x_585_; 
if (v_isShared_569_ == 0)
{
lean_ctor_set(v___x_568_, 8, v___x_583_);
lean_ctor_set(v___x_568_, 1, v___y_547_);
v___x_585_ = v___x_568_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v_env_556_);
lean_ctor_set(v_reuseFailAlloc_591_, 1, v___y_547_);
lean_ctor_set(v_reuseFailAlloc_591_, 2, v_scopes_557_);
lean_ctor_set(v_reuseFailAlloc_591_, 3, v_usedQuotCtxts_558_);
lean_ctor_set(v_reuseFailAlloc_591_, 4, v_nextMacroScope_559_);
lean_ctor_set(v_reuseFailAlloc_591_, 5, v_maxRecDepth_560_);
lean_ctor_set(v_reuseFailAlloc_591_, 6, v_ngen_561_);
lean_ctor_set(v_reuseFailAlloc_591_, 7, v_auxDeclNGen_562_);
lean_ctor_set(v_reuseFailAlloc_591_, 8, v___x_583_);
lean_ctor_set(v_reuseFailAlloc_591_, 9, v_traceState_563_);
lean_ctor_set(v_reuseFailAlloc_591_, 10, v_snapshotTasks_564_);
lean_ctor_set(v_reuseFailAlloc_591_, 11, v_prevLinterStates_565_);
lean_ctor_set(v_reuseFailAlloc_591_, 12, v_codeQualityEntryTasks_566_);
v___x_585_ = v_reuseFailAlloc_591_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_589_; 
v___x_586_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__2(v_sz_548_, v___x_577_, v_commands_541_);
v___x_587_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_587_, 0, v___x_585_);
lean_ctor_set(v___x_587_, 1, v_parserState_538_);
lean_ctor_set(v___x_587_, 2, v_pos_576_);
lean_ctor_set(v___x_587_, 3, v___x_586_);
if (v_isShared_554_ == 0)
{
lean_ctor_set(v___x_553_, 2, v_initialSnap_533_);
lean_ctor_set(v___x_553_, 1, v_inputCtx_532_);
lean_ctor_set(v___x_553_, 0, v___x_587_);
v___x_589_ = v___x_553_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v___x_587_);
lean_ctor_set(v_reuseFailAlloc_590_, 1, v_inputCtx_532_);
lean_ctor_set(v_reuseFailAlloc_590_, 2, v_initialSnap_533_);
v___x_589_ = v_reuseFailAlloc_590_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
return v___x_589_;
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___boxed(lean_object* v_inputCtx_610_, lean_object* v_initialSnap_611_, lean_object* v_t_612_, lean_object* v_commands_613_, lean_object* v_a_614_){
_start:
{
lean_object* v_res_615_; 
v_res_615_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go(v_inputCtx_610_, v_initialSnap_611_, v_t_612_, v_commands_613_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_IO_processCommandsIncrementally(lean_object* v_inputCtx_618_, lean_object* v_parserState_619_, lean_object* v_commandState_620_, lean_object* v_old_x3f_621_){
_start:
{
lean_object* v___y_624_; 
if (!lean_is_scalar(v_old_x3f_621_))
{
lean_object* v_val_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_640_; 
v_val_630_ = lean_ctor_get(v_old_x3f_621_, 0);
v_isSharedCheck_640_ = !lean_is_exclusive(v_old_x3f_621_);
if (v_isSharedCheck_640_ == 0)
{
v___x_632_ = v_old_x3f_621_;
v_isShared_633_ = v_isSharedCheck_640_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_val_630_);
lean_dec(v_old_x3f_621_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_640_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
lean_object* v_inputCtx_634_; lean_object* v_initialSnap_635_; lean_object* v___x_636_; lean_object* v___x_638_; 
v_inputCtx_634_ = lean_ctor_get(v_val_630_, 1);
lean_inc_ref(v_inputCtx_634_);
v_initialSnap_635_ = lean_ctor_get(v_val_630_, 2);
lean_inc_ref(v_initialSnap_635_);
lean_dec(v_val_630_);
v___x_636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_636_, 0, v_inputCtx_634_);
lean_ctor_set(v___x_636_, 1, v_initialSnap_635_);
if (v_isShared_633_ == 0)
{
lean_ctor_set(v___x_632_, 0, v___x_636_);
v___x_638_ = v___x_632_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v___x_636_);
v___x_638_ = v_reuseFailAlloc_639_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
v___y_624_ = v___x_638_;
goto v___jp_623_;
}
}
}
else
{
lean_object* v___x_629_; 
v___x_629_ = lean_box(0);
v___y_624_ = v___x_629_;
goto v___jp_623_;
}
v___jp_623_:
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_625_ = l_Lean_Language_Lean_processCommands(v_inputCtx_618_, v_parserState_619_, v_commandState_620_, v___y_624_);
lean_inc_ref(v___x_625_);
v___x_626_ = lean_task_get_own(v___x_625_);
v___x_627_ = ((lean_object*)(l_Lean_Elab_IO_processCommandsIncrementally___closed__0));
v___x_628_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go(v_inputCtx_618_, v___x_626_, v___x_625_, v___x_627_);
return v___x_628_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_IO_processCommandsIncrementally___boxed(lean_object* v_inputCtx_641_, lean_object* v_parserState_642_, lean_object* v_commandState_643_, lean_object* v_old_x3f_644_, lean_object* v_a_645_){
_start:
{
lean_object* v_res_646_; 
v_res_646_ = l_Lean_Elab_IO_processCommandsIncrementally(v_inputCtx_641_, v_parserState_642_, v_commandState_643_, v_old_x3f_644_);
return v_res_646_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_IO_processCommands(lean_object* v_inputCtx_647_, lean_object* v_parserState_648_, lean_object* v_commandState_649_){
_start:
{
lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v_toState_653_; uint8_t v_tag_654_; 
v___x_651_ = lean_box(0);
v___x_652_ = l_Lean_Elab_IO_processCommandsIncrementally(v_inputCtx_647_, v_parserState_648_, v_commandState_649_, v___x_651_);
v_toState_653_ = lean_ctor_get(v___x_652_, 0);
lean_inc_ref(v_toState_653_);
lean_dec_ref(v___x_652_);
v_tag_654_ = 0;
struct lean_results_1 _res = {v_toState_653_, v_tag_654_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_IO_processCommands___boxed(lean_object* v_inputCtx_655_, lean_object* v_parserState_656_, lean_object* v_commandState_657_, lean_object* v_a_658_){
_start:
{
lean_object* v_res_659_; 
{
struct lean_results_1 _res = l_Lean_Elab_IO_processCommands(v_inputCtx_655_, v_parserState_656_, v_commandState_657_);
v_res_659_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_659_, 0, _res.v0);
}
return v_res_659_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_process(lean_object* v_input_667_, lean_object* v_env_668_, lean_object* v_opts_669_, lean_object* v_fileName_670_){
_start:
{
lean_object* v___y_673_; 
if (!lean_is_scalar(v_fileName_670_))
{
lean_object* v_val_688_; 
v_val_688_ = lean_ctor_get(v_fileName_670_, 0);
lean_inc(v_val_688_);
lean_dec_ref_known(v_fileName_670_, 1);
v___y_673_ = v_val_688_;
goto v___jp_672_;
}
else
{
lean_object* v___x_687_; 
v___x_687_ = ((lean_object*)(l_Lean_Elab_process___closed__2));
v___y_673_ = v___x_687_;
goto v___jp_672_;
}
v___jp_672_:
{
uint8_t v___x_674_; lean_object* v___x_675_; lean_object* v_inputCtx_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___y_680_; uint8_t v___y_681_; lean_object* v_commandState_682_; lean_object* v_env_683_; lean_object* v_messages_684_; lean_object* v___x_685_; uint8_t v_tag_686_; 
v___x_674_ = 1;
v___x_675_ = lean_string_utf8_byte_size(v_input_667_);
v_inputCtx_676_ = l_Lean_Parser_mkInputContext___redArg(v_input_667_, v___y_673_, v___x_674_, v___x_675_);
v___x_677_ = ((lean_object*)(l_Lean_Elab_process___closed__1));
v___x_678_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2, &l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2);
v___x_679_ = l_Lean_Elab_Command_mkState(v_env_668_, v___x_678_, v_opts_669_);
{
struct lean_results_1 _res = l_Lean_Elab_IO_processCommands(v_inputCtx_676_, v___x_677_, v___x_679_);
v___y_680_ = _res.v0;
v___y_681_ = _res.v1;
}
v_commandState_682_ = lean_ctor_get(v___y_680_, 0);
lean_inc_ref(v_commandState_682_);
lean_dec(v___y_680_);
v_env_683_ = lean_ctor_get(v_commandState_682_, 0);
lean_inc_ref(v_env_683_);
v_messages_684_ = lean_ctor_get(v_commandState_682_, 1);
lean_inc_ref(v_messages_684_);
lean_dec_ref(v_commandState_682_);
v___x_685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_685_, 0, v_env_683_);
lean_ctor_set(v___x_685_, 1, v_messages_684_);
v_tag_686_ = 0;
struct lean_results_1 _res = {v___x_685_, v_tag_686_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_process___boxed(lean_object* v_input_689_, lean_object* v_env_690_, lean_object* v_opts_691_, lean_object* v_fileName_692_, lean_object* v_a_693_){
_start:
{
lean_object* v_res_694_; 
{
struct lean_results_1 _res = l_Lean_Elab_process(v_input_689_, v_env_690_, v_opts_691_, v_fileName_692_);
v_res_694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_694_, 0, _res.v0);
}
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints_spec__0(lean_object* v_cmdStx_x3f_695_, lean_object* v_as_696_, size_t v_i_697_, size_t v_stop_698_, lean_object* v_b_699_){
_start:
{
lean_object* v___y_701_; uint8_t v___x_705_; 
v___x_705_ = lean_usize_dec_eq(v_i_697_, v_stop_698_);
if (v___x_705_ == 0)
{
lean_object* v___x_706_; lean_object* v_stx_x3f_707_; lean_object* v___x_708_; 
v___x_706_ = lean_array_uget_borrowed(v_as_696_, v_i_697_);
v_stx_x3f_707_ = lean_ctor_get(v___x_706_, 0);
lean_inc(v___x_706_);
v___x_708_ = l_Lean_Language_SnapshotTask_get___redArg(v___x_706_);
if (!lean_is_scalar(v_stx_x3f_707_))
{
lean_object* v___x_710_; 
lean_inc_ref(v_stx_x3f_707_);
v___x_710_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints(v___x_708_, v_stx_x3f_707_, v_b_699_);
v___y_701_ = v___x_710_;
goto v___jp_700_;
}
else
{
lean_object* v___x_709_; 
lean_inc(v_cmdStx_x3f_695_);
v___x_709_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints(v___x_708_, v_cmdStx_x3f_695_, v_b_699_);
v___y_701_ = v___x_709_;
goto v___jp_700_;
}
}
else
{
lean_dec(v_cmdStx_x3f_695_);
return v_b_699_;
}
v___jp_700_:
{
size_t v___x_702_; size_t v___x_703_; 
v___x_702_ = ((size_t)1ULL);
v___x_703_ = lean_usize_add(v_i_697_, v___x_702_);
v_i_697_ = v___x_703_;
v_b_699_ = v___y_701_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints(lean_object* v_t_711_, lean_object* v_cmdStx_x3f_712_, lean_object* v_acc_713_){
_start:
{
lean_object* v_element_714_; lean_object* v_diagnostics_715_; lean_object* v_children_716_; lean_object* v_msgLog_717_; lean_object* v___x_719_; uint8_t v_isShared_720_; uint8_t v_isSharedCheck_731_; 
v_element_714_ = lean_ctor_get(v_t_711_, 0);
v_diagnostics_715_ = lean_ctor_get(v_element_714_, 1);
lean_inc_ref(v_diagnostics_715_);
v_children_716_ = lean_ctor_get(v_t_711_, 1);
lean_inc_ref(v_children_716_);
lean_dec_ref(v_t_711_);
v_msgLog_717_ = lean_ctor_get(v_diagnostics_715_, 0);
v_isSharedCheck_731_ = !lean_is_exclusive(v_diagnostics_715_);
if (v_isSharedCheck_731_ == 0)
{
lean_object* v_unused_732_; 
v_unused_732_ = lean_ctor_get(v_diagnostics_715_, 1);
lean_dec(v_unused_732_);
v___x_719_ = v_diagnostics_715_;
v_isShared_720_ = v_isSharedCheck_731_;
goto v_resetjp_718_;
}
else
{
lean_inc(v_msgLog_717_);
lean_dec(v_diagnostics_715_);
v___x_719_ = lean_box(0);
v_isShared_720_ = v_isSharedCheck_731_;
goto v_resetjp_718_;
}
v_resetjp_718_:
{
lean_object* v___x_722_; 
lean_inc(v_cmdStx_x3f_712_);
if (v_isShared_720_ == 0)
{
lean_ctor_set(v___x_719_, 1, v_msgLog_717_);
lean_ctor_set(v___x_719_, 0, v_cmdStx_x3f_712_);
v___x_722_ = v___x_719_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v_cmdStx_x3f_712_);
lean_ctor_set(v_reuseFailAlloc_730_, 1, v_msgLog_717_);
v___x_722_ = v_reuseFailAlloc_730_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
lean_object* v_acc_723_; lean_object* v___x_724_; lean_object* v___x_725_; uint8_t v___x_726_; 
v_acc_723_ = lean_array_push(v_acc_713_, v___x_722_);
v___x_724_ = lean_unsigned_to_nat(0u);
v___x_725_ = lean_array_get_size(v_children_716_);
v___x_726_ = lean_nat_dec_lt(v___x_724_, v___x_725_);
if (v___x_726_ == 0)
{
lean_dec_ref(v_children_716_);
lean_dec(v_cmdStx_x3f_712_);
return v_acc_723_;
}
else
{
size_t v___x_727_; size_t v___x_728_; lean_object* v___x_729_; 
v___x_727_ = ((size_t)0ULL);
v___x_728_ = lean_usize_of_nat(v___x_725_);
v___x_729_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints_spec__0(v_cmdStx_x3f_712_, v_children_716_, v___x_727_, v___x_728_, v_acc_723_);
lean_dec_ref(v_children_716_);
return v___x_729_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints_spec__0___boxed(lean_object* v_cmdStx_x3f_733_, lean_object* v_as_734_, lean_object* v_i_735_, lean_object* v_stop_736_, lean_object* v_b_737_){
_start:
{
size_t v_i_boxed_738_; size_t v_stop_boxed_739_; lean_object* v_res_740_; 
v_i_boxed_738_ = lean_unbox_usize(v_i_735_);
lean_dec(v_i_735_);
v_stop_boxed_739_ = lean_unbox_usize(v_stop_736_);
lean_dec(v_stop_736_);
v_res_740_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints_spec__0(v_cmdStx_x3f_733_, v_as_734_, v_i_boxed_738_, v_stop_boxed_739_, v_b_737_);
lean_dec_ref(v_as_734_);
return v_res_740_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__3(lean_object* v_filePath_741_, lean_object* v_a_742_){
_start:
{
lean_object* v_lean_x3f_743_; lean_object* v_olean_x3f_744_; lean_object* v_oleanServer_x3f_745_; lean_object* v_ilean_x3f_746_; lean_object* v_irSig_x3f_747_; lean_object* v_ir_x3f_748_; lean_object* v_c_x3f_749_; lean_object* v_bc_x3f_750_; lean_object* v___x_752_; uint8_t v_isShared_753_; uint8_t v_isSharedCheck_758_; 
v_lean_x3f_743_ = lean_ctor_get(v_a_742_, 0);
v_olean_x3f_744_ = lean_ctor_get(v_a_742_, 1);
v_oleanServer_x3f_745_ = lean_ctor_get(v_a_742_, 2);
v_ilean_x3f_746_ = lean_ctor_get(v_a_742_, 4);
v_irSig_x3f_747_ = lean_ctor_get(v_a_742_, 5);
v_ir_x3f_748_ = lean_ctor_get(v_a_742_, 6);
v_c_x3f_749_ = lean_ctor_get(v_a_742_, 7);
v_bc_x3f_750_ = lean_ctor_get(v_a_742_, 8);
v_isSharedCheck_758_ = !lean_is_exclusive(v_a_742_);
if (v_isSharedCheck_758_ == 0)
{
lean_object* v_unused_759_; 
v_unused_759_ = lean_ctor_get(v_a_742_, 3);
lean_dec(v_unused_759_);
v___x_752_ = v_a_742_;
v_isShared_753_ = v_isSharedCheck_758_;
goto v_resetjp_751_;
}
else
{
lean_inc(v_bc_x3f_750_);
lean_inc(v_c_x3f_749_);
lean_inc(v_ir_x3f_748_);
lean_inc(v_irSig_x3f_747_);
lean_inc(v_ilean_x3f_746_);
lean_inc(v_oleanServer_x3f_745_);
lean_inc(v_olean_x3f_744_);
lean_inc(v_lean_x3f_743_);
lean_dec(v_a_742_);
v___x_752_ = lean_box(0);
v_isShared_753_ = v_isSharedCheck_758_;
goto v_resetjp_751_;
}
v_resetjp_751_:
{
lean_object* v___x_754_; lean_object* v___x_756_; 
v___x_754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_754_, 0, v_filePath_741_);
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 3, v___x_754_);
v___x_756_ = v___x_752_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v_lean_x3f_743_);
lean_ctor_set(v_reuseFailAlloc_757_, 1, v_olean_x3f_744_);
lean_ctor_set(v_reuseFailAlloc_757_, 2, v_oleanServer_x3f_745_);
lean_ctor_set(v_reuseFailAlloc_757_, 3, v___x_754_);
lean_ctor_set(v_reuseFailAlloc_757_, 4, v_ilean_x3f_746_);
lean_ctor_set(v_reuseFailAlloc_757_, 5, v_irSig_x3f_747_);
lean_ctor_set(v_reuseFailAlloc_757_, 6, v_ir_x3f_748_);
lean_ctor_set(v_reuseFailAlloc_757_, 7, v_c_x3f_749_);
lean_ctor_set(v_reuseFailAlloc_757_, 8, v_bc_x3f_750_);
v___x_756_ = v_reuseFailAlloc_757_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
return v___x_756_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__1(lean_object* v_filePath_760_, lean_object* v_a_761_){
_start:
{
lean_object* v_lean_x3f_762_; lean_object* v_olean_x3f_763_; lean_object* v_oleanServer_x3f_764_; lean_object* v_oleanPrivate_x3f_765_; lean_object* v_ilean_x3f_766_; lean_object* v_ir_x3f_767_; lean_object* v_c_x3f_768_; lean_object* v_bc_x3f_769_; lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_777_; 
v_lean_x3f_762_ = lean_ctor_get(v_a_761_, 0);
v_olean_x3f_763_ = lean_ctor_get(v_a_761_, 1);
v_oleanServer_x3f_764_ = lean_ctor_get(v_a_761_, 2);
v_oleanPrivate_x3f_765_ = lean_ctor_get(v_a_761_, 3);
v_ilean_x3f_766_ = lean_ctor_get(v_a_761_, 4);
v_ir_x3f_767_ = lean_ctor_get(v_a_761_, 6);
v_c_x3f_768_ = lean_ctor_get(v_a_761_, 7);
v_bc_x3f_769_ = lean_ctor_get(v_a_761_, 8);
v_isSharedCheck_777_ = !lean_is_exclusive(v_a_761_);
if (v_isSharedCheck_777_ == 0)
{
lean_object* v_unused_778_; 
v_unused_778_ = lean_ctor_get(v_a_761_, 5);
lean_dec(v_unused_778_);
v___x_771_ = v_a_761_;
v_isShared_772_ = v_isSharedCheck_777_;
goto v_resetjp_770_;
}
else
{
lean_inc(v_bc_x3f_769_);
lean_inc(v_c_x3f_768_);
lean_inc(v_ir_x3f_767_);
lean_inc(v_ilean_x3f_766_);
lean_inc(v_oleanPrivate_x3f_765_);
lean_inc(v_oleanServer_x3f_764_);
lean_inc(v_olean_x3f_763_);
lean_inc(v_lean_x3f_762_);
lean_dec(v_a_761_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_777_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v___x_773_; lean_object* v___x_775_; 
v___x_773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_773_, 0, v_filePath_760_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 5, v___x_773_);
v___x_775_ = v___x_771_;
goto v_reusejp_774_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v_lean_x3f_762_);
lean_ctor_set(v_reuseFailAlloc_776_, 1, v_olean_x3f_763_);
lean_ctor_set(v_reuseFailAlloc_776_, 2, v_oleanServer_x3f_764_);
lean_ctor_set(v_reuseFailAlloc_776_, 3, v_oleanPrivate_x3f_765_);
lean_ctor_set(v_reuseFailAlloc_776_, 4, v_ilean_x3f_766_);
lean_ctor_set(v_reuseFailAlloc_776_, 5, v___x_773_);
lean_ctor_set(v_reuseFailAlloc_776_, 6, v_ir_x3f_767_);
lean_ctor_set(v_reuseFailAlloc_776_, 7, v_c_x3f_768_);
lean_ctor_set(v_reuseFailAlloc_776_, 8, v_bc_x3f_769_);
v___x_775_ = v_reuseFailAlloc_776_;
goto v_reusejp_774_;
}
v_reusejp_774_:
{
return v___x_775_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__4(lean_object* v_filePath_779_, lean_object* v_a_780_){
_start:
{
lean_object* v_lean_x3f_781_; lean_object* v_olean_x3f_782_; lean_object* v_oleanPrivate_x3f_783_; lean_object* v_ilean_x3f_784_; lean_object* v_irSig_x3f_785_; lean_object* v_ir_x3f_786_; lean_object* v_c_x3f_787_; lean_object* v_bc_x3f_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_796_; 
v_lean_x3f_781_ = lean_ctor_get(v_a_780_, 0);
v_olean_x3f_782_ = lean_ctor_get(v_a_780_, 1);
v_oleanPrivate_x3f_783_ = lean_ctor_get(v_a_780_, 3);
v_ilean_x3f_784_ = lean_ctor_get(v_a_780_, 4);
v_irSig_x3f_785_ = lean_ctor_get(v_a_780_, 5);
v_ir_x3f_786_ = lean_ctor_get(v_a_780_, 6);
v_c_x3f_787_ = lean_ctor_get(v_a_780_, 7);
v_bc_x3f_788_ = lean_ctor_get(v_a_780_, 8);
v_isSharedCheck_796_ = !lean_is_exclusive(v_a_780_);
if (v_isSharedCheck_796_ == 0)
{
lean_object* v_unused_797_; 
v_unused_797_ = lean_ctor_get(v_a_780_, 2);
lean_dec(v_unused_797_);
v___x_790_ = v_a_780_;
v_isShared_791_ = v_isSharedCheck_796_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_bc_x3f_788_);
lean_inc(v_c_x3f_787_);
lean_inc(v_ir_x3f_786_);
lean_inc(v_irSig_x3f_785_);
lean_inc(v_ilean_x3f_784_);
lean_inc(v_oleanPrivate_x3f_783_);
lean_inc(v_olean_x3f_782_);
lean_inc(v_lean_x3f_781_);
lean_dec(v_a_780_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_796_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_792_; lean_object* v___x_794_; 
v___x_792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_792_, 0, v_filePath_779_);
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 2, v___x_792_);
v___x_794_ = v___x_790_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_795_; 
v_reuseFailAlloc_795_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_795_, 0, v_lean_x3f_781_);
lean_ctor_set(v_reuseFailAlloc_795_, 1, v_olean_x3f_782_);
lean_ctor_set(v_reuseFailAlloc_795_, 2, v___x_792_);
lean_ctor_set(v_reuseFailAlloc_795_, 3, v_oleanPrivate_x3f_783_);
lean_ctor_set(v_reuseFailAlloc_795_, 4, v_ilean_x3f_784_);
lean_ctor_set(v_reuseFailAlloc_795_, 5, v_irSig_x3f_785_);
lean_ctor_set(v_reuseFailAlloc_795_, 6, v_ir_x3f_786_);
lean_ctor_set(v_reuseFailAlloc_795_, 7, v_c_x3f_787_);
lean_ctor_set(v_reuseFailAlloc_795_, 8, v_bc_x3f_788_);
v___x_794_ = v_reuseFailAlloc_795_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
return v___x_794_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___redArg(lean_object* v_a_798_, lean_object* v_x_799_){
_start:
{
if (!lean_is_scalar(v_x_799_))
{
lean_object* v_key_801_; lean_object* v_tail_802_; uint8_t v___x_803_; 
v_key_801_ = lean_ctor_get(v_x_799_, 0);
v_tail_802_ = lean_ctor_get(v_x_799_, 2);
v___x_803_ = lean_string_dec_eq(v_key_801_, v_a_798_);
if (v___x_803_ == 0)
{
v_x_799_ = v_tail_802_;
goto _start;
}
else
{
return v___x_803_;
}
}
else
{
uint8_t v___x_800_; 
v___x_800_ = 0;
return v___x_800_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___redArg___boxed(lean_object* v_a_805_, lean_object* v_x_806_){
_start:
{
uint8_t v_res_807_; lean_object* v_r_808_; 
v_res_807_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___redArg(v_a_805_, v_x_806_);
lean_dec(v_x_806_);
lean_dec_ref(v_a_805_);
v_r_808_ = lean_box(v_res_807_);
return v_r_808_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___redArg(lean_object* v_m_809_, lean_object* v_a_810_){
_start:
{
lean_object* v_buckets_811_; lean_object* v___x_812_; uint64_t v___x_813_; uint64_t v___x_814_; uint64_t v___x_815_; uint64_t v_fold_816_; uint64_t v___x_817_; uint64_t v___x_818_; uint64_t v___x_819_; size_t v___x_820_; size_t v___x_821_; size_t v___x_822_; size_t v___x_823_; size_t v___x_824_; lean_object* v___x_825_; uint8_t v___x_826_; 
v_buckets_811_ = lean_ctor_get(v_m_809_, 1);
v___x_812_ = lean_array_get_size(v_buckets_811_);
v___x_813_ = lean_string_hash(v_a_810_);
v___x_814_ = 32ULL;
v___x_815_ = lean_uint64_shift_right(v___x_813_, v___x_814_);
v_fold_816_ = lean_uint64_xor(v___x_813_, v___x_815_);
v___x_817_ = 16ULL;
v___x_818_ = lean_uint64_shift_right(v_fold_816_, v___x_817_);
v___x_819_ = lean_uint64_xor(v_fold_816_, v___x_818_);
v___x_820_ = lean_uint64_to_usize(v___x_819_);
v___x_821_ = lean_usize_of_nat(v___x_812_);
v___x_822_ = ((size_t)1ULL);
v___x_823_ = lean_usize_sub(v___x_821_, v___x_822_);
v___x_824_ = lean_usize_land(v___x_820_, v___x_823_);
v___x_825_ = lean_array_uget_borrowed(v_buckets_811_, v___x_824_);
v___x_826_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___redArg(v_a_810_, v___x_825_);
return v___x_826_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___redArg___boxed(lean_object* v_m_827_, lean_object* v_a_828_){
_start:
{
uint8_t v_res_829_; lean_object* v_r_830_; 
v_res_829_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___redArg(v_m_827_, v_a_828_);
lean_dec_ref(v_a_828_);
lean_dec_ref(v_m_827_);
v_r_830_ = lean_box(v_res_829_);
return v_r_830_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___redArg(lean_object* v_a_831_, lean_object* v_fallback_832_, lean_object* v_x_833_){
_start:
{
if (!lean_is_scalar(v_x_833_))
{
lean_object* v_key_834_; lean_object* v_value_835_; lean_object* v_tail_836_; uint8_t v___x_837_; 
v_key_834_ = lean_ctor_get(v_x_833_, 0);
v_value_835_ = lean_ctor_get(v_x_833_, 1);
v_tail_836_ = lean_ctor_get(v_x_833_, 2);
v___x_837_ = lean_string_dec_eq(v_key_834_, v_a_831_);
if (v___x_837_ == 0)
{
v_x_833_ = v_tail_836_;
goto _start;
}
else
{
lean_inc(v_value_835_);
return v_value_835_;
}
}
else
{
lean_inc(v_fallback_832_);
return v_fallback_832_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___redArg___boxed(lean_object* v_a_839_, lean_object* v_fallback_840_, lean_object* v_x_841_){
_start:
{
lean_object* v_res_842_; 
v_res_842_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___redArg(v_a_839_, v_fallback_840_, v_x_841_);
lean_dec(v_x_841_);
lean_dec(v_fallback_840_);
lean_dec_ref(v_a_839_);
return v_res_842_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___redArg(lean_object* v_m_843_, lean_object* v_a_844_, lean_object* v_fallback_845_){
_start:
{
lean_object* v_buckets_846_; lean_object* v___x_847_; uint64_t v___x_848_; uint64_t v___x_849_; uint64_t v___x_850_; uint64_t v_fold_851_; uint64_t v___x_852_; uint64_t v___x_853_; uint64_t v___x_854_; size_t v___x_855_; size_t v___x_856_; size_t v___x_857_; size_t v___x_858_; size_t v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; 
v_buckets_846_ = lean_ctor_get(v_m_843_, 1);
v___x_847_ = lean_array_get_size(v_buckets_846_);
v___x_848_ = lean_string_hash(v_a_844_);
v___x_849_ = 32ULL;
v___x_850_ = lean_uint64_shift_right(v___x_848_, v___x_849_);
v_fold_851_ = lean_uint64_xor(v___x_848_, v___x_850_);
v___x_852_ = 16ULL;
v___x_853_ = lean_uint64_shift_right(v_fold_851_, v___x_852_);
v___x_854_ = lean_uint64_xor(v_fold_851_, v___x_853_);
v___x_855_ = lean_uint64_to_usize(v___x_854_);
v___x_856_ = lean_usize_of_nat(v___x_847_);
v___x_857_ = ((size_t)1ULL);
v___x_858_ = lean_usize_sub(v___x_856_, v___x_857_);
v___x_859_ = lean_usize_land(v___x_855_, v___x_858_);
v___x_860_ = lean_array_uget_borrowed(v_buckets_846_, v___x_859_);
v___x_861_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___redArg(v_a_844_, v_fallback_845_, v___x_860_);
return v___x_861_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___redArg___boxed(lean_object* v_m_862_, lean_object* v_a_863_, lean_object* v_fallback_864_){
_start:
{
lean_object* v_res_865_; 
v_res_865_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___redArg(v_m_862_, v_a_863_, v_fallback_864_);
lean_dec(v_fallback_864_);
lean_dec_ref(v_a_863_);
lean_dec_ref(v_m_862_);
return v_res_865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__2(lean_object* v_filePath_866_, lean_object* v_a_867_){
_start:
{
lean_object* v_lean_x3f_868_; lean_object* v_olean_x3f_869_; lean_object* v_oleanServer_x3f_870_; lean_object* v_oleanPrivate_x3f_871_; lean_object* v_ilean_x3f_872_; lean_object* v_irSig_x3f_873_; lean_object* v_c_x3f_874_; lean_object* v_bc_x3f_875_; lean_object* v___x_877_; uint8_t v_isShared_878_; uint8_t v_isSharedCheck_883_; 
v_lean_x3f_868_ = lean_ctor_get(v_a_867_, 0);
v_olean_x3f_869_ = lean_ctor_get(v_a_867_, 1);
v_oleanServer_x3f_870_ = lean_ctor_get(v_a_867_, 2);
v_oleanPrivate_x3f_871_ = lean_ctor_get(v_a_867_, 3);
v_ilean_x3f_872_ = lean_ctor_get(v_a_867_, 4);
v_irSig_x3f_873_ = lean_ctor_get(v_a_867_, 5);
v_c_x3f_874_ = lean_ctor_get(v_a_867_, 7);
v_bc_x3f_875_ = lean_ctor_get(v_a_867_, 8);
v_isSharedCheck_883_ = !lean_is_exclusive(v_a_867_);
if (v_isSharedCheck_883_ == 0)
{
lean_object* v_unused_884_; 
v_unused_884_ = lean_ctor_get(v_a_867_, 6);
lean_dec(v_unused_884_);
v___x_877_ = v_a_867_;
v_isShared_878_ = v_isSharedCheck_883_;
goto v_resetjp_876_;
}
else
{
lean_inc(v_bc_x3f_875_);
lean_inc(v_c_x3f_874_);
lean_inc(v_irSig_x3f_873_);
lean_inc(v_ilean_x3f_872_);
lean_inc(v_oleanPrivate_x3f_871_);
lean_inc(v_oleanServer_x3f_870_);
lean_inc(v_olean_x3f_869_);
lean_inc(v_lean_x3f_868_);
lean_dec(v_a_867_);
v___x_877_ = lean_box(0);
v_isShared_878_ = v_isSharedCheck_883_;
goto v_resetjp_876_;
}
v_resetjp_876_:
{
lean_object* v___x_879_; lean_object* v___x_881_; 
v___x_879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_879_, 0, v_filePath_866_);
if (v_isShared_878_ == 0)
{
lean_ctor_set(v___x_877_, 6, v___x_879_);
v___x_881_ = v___x_877_;
goto v_reusejp_880_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v_lean_x3f_868_);
lean_ctor_set(v_reuseFailAlloc_882_, 1, v_olean_x3f_869_);
lean_ctor_set(v_reuseFailAlloc_882_, 2, v_oleanServer_x3f_870_);
lean_ctor_set(v_reuseFailAlloc_882_, 3, v_oleanPrivate_x3f_871_);
lean_ctor_set(v_reuseFailAlloc_882_, 4, v_ilean_x3f_872_);
lean_ctor_set(v_reuseFailAlloc_882_, 5, v_irSig_x3f_873_);
lean_ctor_set(v_reuseFailAlloc_882_, 6, v___x_879_);
lean_ctor_set(v_reuseFailAlloc_882_, 7, v_c_x3f_874_);
lean_ctor_set(v_reuseFailAlloc_882_, 8, v_bc_x3f_875_);
v___x_881_ = v_reuseFailAlloc_882_;
goto v_reusejp_880_;
}
v_reusejp_880_:
{
return v___x_881_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__0(lean_object* v_filePath_885_, lean_object* v_a_886_){
_start:
{
lean_object* v_lean_x3f_887_; lean_object* v_oleanServer_x3f_888_; lean_object* v_oleanPrivate_x3f_889_; lean_object* v_ilean_x3f_890_; lean_object* v_irSig_x3f_891_; lean_object* v_ir_x3f_892_; lean_object* v_c_x3f_893_; lean_object* v_bc_x3f_894_; lean_object* v___x_896_; uint8_t v_isShared_897_; uint8_t v_isSharedCheck_902_; 
v_lean_x3f_887_ = lean_ctor_get(v_a_886_, 0);
v_oleanServer_x3f_888_ = lean_ctor_get(v_a_886_, 2);
v_oleanPrivate_x3f_889_ = lean_ctor_get(v_a_886_, 3);
v_ilean_x3f_890_ = lean_ctor_get(v_a_886_, 4);
v_irSig_x3f_891_ = lean_ctor_get(v_a_886_, 5);
v_ir_x3f_892_ = lean_ctor_get(v_a_886_, 6);
v_c_x3f_893_ = lean_ctor_get(v_a_886_, 7);
v_bc_x3f_894_ = lean_ctor_get(v_a_886_, 8);
v_isSharedCheck_902_ = !lean_is_exclusive(v_a_886_);
if (v_isSharedCheck_902_ == 0)
{
lean_object* v_unused_903_; 
v_unused_903_ = lean_ctor_get(v_a_886_, 1);
lean_dec(v_unused_903_);
v___x_896_ = v_a_886_;
v_isShared_897_ = v_isSharedCheck_902_;
goto v_resetjp_895_;
}
else
{
lean_inc(v_bc_x3f_894_);
lean_inc(v_c_x3f_893_);
lean_inc(v_ir_x3f_892_);
lean_inc(v_irSig_x3f_891_);
lean_inc(v_ilean_x3f_890_);
lean_inc(v_oleanPrivate_x3f_889_);
lean_inc(v_oleanServer_x3f_888_);
lean_inc(v_lean_x3f_887_);
lean_dec(v_a_886_);
v___x_896_ = lean_box(0);
v_isShared_897_ = v_isSharedCheck_902_;
goto v_resetjp_895_;
}
v_resetjp_895_:
{
lean_object* v___x_898_; lean_object* v___x_900_; 
v___x_898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_898_, 0, v_filePath_885_);
if (v_isShared_897_ == 0)
{
lean_ctor_set(v___x_896_, 1, v___x_898_);
v___x_900_ = v___x_896_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_lean_x3f_887_);
lean_ctor_set(v_reuseFailAlloc_901_, 1, v___x_898_);
lean_ctor_set(v_reuseFailAlloc_901_, 2, v_oleanServer_x3f_888_);
lean_ctor_set(v_reuseFailAlloc_901_, 3, v_oleanPrivate_x3f_889_);
lean_ctor_set(v_reuseFailAlloc_901_, 4, v_ilean_x3f_890_);
lean_ctor_set(v_reuseFailAlloc_901_, 5, v_irSig_x3f_891_);
lean_ctor_set(v_reuseFailAlloc_901_, 6, v_ir_x3f_892_);
lean_ctor_set(v_reuseFailAlloc_901_, 7, v_c_x3f_893_);
lean_ctor_set(v_reuseFailAlloc_901_, 8, v_bc_x3f_894_);
v___x_900_ = v_reuseFailAlloc_901_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
return v___x_900_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__4___redArg(lean_object* v_a_904_, lean_object* v_b_905_, lean_object* v_x_906_){
_start:
{
if (!lean_is_scalar(v_x_906_))
{
lean_object* v_key_907_; lean_object* v_value_908_; lean_object* v_tail_909_; lean_object* v___x_911_; uint8_t v_isShared_912_; uint8_t v_isSharedCheck_921_; 
v_key_907_ = lean_ctor_get(v_x_906_, 0);
v_value_908_ = lean_ctor_get(v_x_906_, 1);
v_tail_909_ = lean_ctor_get(v_x_906_, 2);
v_isSharedCheck_921_ = !lean_is_exclusive(v_x_906_);
if (v_isSharedCheck_921_ == 0)
{
v___x_911_ = v_x_906_;
v_isShared_912_ = v_isSharedCheck_921_;
goto v_resetjp_910_;
}
else
{
lean_inc(v_tail_909_);
lean_inc(v_value_908_);
lean_inc(v_key_907_);
lean_dec(v_x_906_);
v___x_911_ = lean_box(0);
v_isShared_912_ = v_isSharedCheck_921_;
goto v_resetjp_910_;
}
v_resetjp_910_:
{
uint8_t v___x_913_; 
v___x_913_ = lean_string_dec_eq(v_key_907_, v_a_904_);
if (v___x_913_ == 0)
{
lean_object* v___x_914_; lean_object* v___x_916_; 
v___x_914_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__4___redArg(v_a_904_, v_b_905_, v_tail_909_);
if (v_isShared_912_ == 0)
{
lean_ctor_set(v___x_911_, 2, v___x_914_);
v___x_916_ = v___x_911_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v_key_907_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v_value_908_);
lean_ctor_set(v_reuseFailAlloc_917_, 2, v___x_914_);
v___x_916_ = v_reuseFailAlloc_917_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
return v___x_916_;
}
}
else
{
lean_object* v___x_919_; 
lean_dec(v_value_908_);
lean_dec(v_key_907_);
if (v_isShared_912_ == 0)
{
lean_ctor_set(v___x_911_, 1, v_b_905_);
lean_ctor_set(v___x_911_, 0, v_a_904_);
v___x_919_ = v___x_911_;
goto v_reusejp_918_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v_a_904_);
lean_ctor_set(v_reuseFailAlloc_920_, 1, v_b_905_);
lean_ctor_set(v_reuseFailAlloc_920_, 2, v_tail_909_);
v___x_919_ = v_reuseFailAlloc_920_;
goto v_reusejp_918_;
}
v_reusejp_918_:
{
return v___x_919_;
}
}
}
}
else
{
lean_dec(v_b_905_);
lean_dec_ref(v_a_904_);
return v_x_906_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4_spec__9___redArg(lean_object* v_x_922_, lean_object* v_x_923_){
_start:
{
if (!lean_is_scalar(v_x_923_))
{
lean_object* v_key_924_; lean_object* v_value_925_; lean_object* v_tail_926_; lean_object* v___x_928_; uint8_t v_isShared_929_; uint8_t v_isSharedCheck_949_; 
v_key_924_ = lean_ctor_get(v_x_923_, 0);
v_value_925_ = lean_ctor_get(v_x_923_, 1);
v_tail_926_ = lean_ctor_get(v_x_923_, 2);
v_isSharedCheck_949_ = !lean_is_exclusive(v_x_923_);
if (v_isSharedCheck_949_ == 0)
{
v___x_928_ = v_x_923_;
v_isShared_929_ = v_isSharedCheck_949_;
goto v_resetjp_927_;
}
else
{
lean_inc(v_tail_926_);
lean_inc(v_value_925_);
lean_inc(v_key_924_);
lean_dec(v_x_923_);
v___x_928_ = lean_box(0);
v_isShared_929_ = v_isSharedCheck_949_;
goto v_resetjp_927_;
}
v_resetjp_927_:
{
lean_object* v___x_930_; uint64_t v___x_931_; uint64_t v___x_932_; uint64_t v___x_933_; uint64_t v_fold_934_; uint64_t v___x_935_; uint64_t v___x_936_; uint64_t v___x_937_; size_t v___x_938_; size_t v___x_939_; size_t v___x_940_; size_t v___x_941_; size_t v___x_942_; lean_object* v___x_943_; lean_object* v___x_945_; 
v___x_930_ = lean_array_get_size(v_x_922_);
v___x_931_ = lean_string_hash(v_key_924_);
v___x_932_ = 32ULL;
v___x_933_ = lean_uint64_shift_right(v___x_931_, v___x_932_);
v_fold_934_ = lean_uint64_xor(v___x_931_, v___x_933_);
v___x_935_ = 16ULL;
v___x_936_ = lean_uint64_shift_right(v_fold_934_, v___x_935_);
v___x_937_ = lean_uint64_xor(v_fold_934_, v___x_936_);
v___x_938_ = lean_uint64_to_usize(v___x_937_);
v___x_939_ = lean_usize_of_nat(v___x_930_);
v___x_940_ = ((size_t)1ULL);
v___x_941_ = lean_usize_sub(v___x_939_, v___x_940_);
v___x_942_ = lean_usize_land(v___x_938_, v___x_941_);
v___x_943_ = lean_array_uget_borrowed(v_x_922_, v___x_942_);
lean_inc(v___x_943_);
if (v_isShared_929_ == 0)
{
lean_ctor_set(v___x_928_, 2, v___x_943_);
v___x_945_ = v___x_928_;
goto v_reusejp_944_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v_key_924_);
lean_ctor_set(v_reuseFailAlloc_948_, 1, v_value_925_);
lean_ctor_set(v_reuseFailAlloc_948_, 2, v___x_943_);
v___x_945_ = v_reuseFailAlloc_948_;
goto v_reusejp_944_;
}
v_reusejp_944_:
{
lean_object* v___x_946_; 
v___x_946_ = lean_array_uset(v_x_922_, v___x_942_, v___x_945_);
v_x_922_ = v___x_946_;
v_x_923_ = v_tail_926_;
goto _start;
}
}
}
else
{
return v_x_922_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4___redArg(lean_object* v_i_950_, lean_object* v_source_951_, lean_object* v_target_952_){
_start:
{
lean_object* v___x_953_; uint8_t v___x_954_; 
v___x_953_ = lean_array_get_size(v_source_951_);
v___x_954_ = lean_nat_dec_lt(v_i_950_, v___x_953_);
if (v___x_954_ == 0)
{
lean_dec_ref(v_source_951_);
lean_dec(v_i_950_);
return v_target_952_;
}
else
{
lean_object* v_xs_955_; lean_object* v_es_956_; lean_object* v___x_957_; lean_object* v_source_958_; lean_object* v_target_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
v_xs_955_ = lean_ensure_exclusive_array(v_source_951_);
v_es_956_ = lean_array_fget_borrowed(v_xs_955_, v_i_950_);
v___x_957_ = lean_box(0);
v_source_958_ = lean_array_fset_exclusive_no_dec(v_xs_955_, v_i_950_, v___x_957_);
v_target_959_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4_spec__9___redArg(v_target_952_, v_es_956_);
v___x_960_ = lean_unsigned_to_nat(1u);
v___x_961_ = lean_nat_add(v_i_950_, v___x_960_);
lean_dec(v_i_950_);
v_i_950_ = v___x_961_;
v_source_951_ = v_source_958_;
v_target_952_ = v_target_959_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3___redArg(lean_object* v_data_963_){
_start:
{
lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v_nbuckets_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_964_ = lean_array_get_size(v_data_963_);
v___x_965_ = lean_unsigned_to_nat(2u);
v_nbuckets_966_ = lean_nat_mul(v___x_964_, v___x_965_);
v___x_967_ = lean_unsigned_to_nat(0u);
v___x_968_ = lean_box(0);
v___x_969_ = lean_mk_array(v_nbuckets_966_, v___x_968_);
v___x_970_ = lean_array_propagate_mark(v_data_963_, v___x_969_);
v___x_971_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4___redArg(v___x_967_, v_data_963_, v___x_970_);
return v___x_971_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1___redArg(lean_object* v_m_972_, lean_object* v_a_973_, lean_object* v_b_974_){
_start:
{
lean_object* v_size_975_; lean_object* v_buckets_976_; lean_object* v___x_978_; uint8_t v_isShared_979_; uint8_t v_isSharedCheck_1019_; 
v_size_975_ = lean_ctor_get(v_m_972_, 0);
v_buckets_976_ = lean_ctor_get(v_m_972_, 1);
v_isSharedCheck_1019_ = !lean_is_exclusive(v_m_972_);
if (v_isSharedCheck_1019_ == 0)
{
v___x_978_ = v_m_972_;
v_isShared_979_ = v_isSharedCheck_1019_;
goto v_resetjp_977_;
}
else
{
lean_inc(v_buckets_976_);
lean_inc(v_size_975_);
lean_dec(v_m_972_);
v___x_978_ = lean_box(0);
v_isShared_979_ = v_isSharedCheck_1019_;
goto v_resetjp_977_;
}
v_resetjp_977_:
{
lean_object* v___x_980_; uint64_t v___x_981_; uint64_t v___x_982_; uint64_t v___x_983_; uint64_t v_fold_984_; uint64_t v___x_985_; uint64_t v___x_986_; uint64_t v___x_987_; size_t v___x_988_; size_t v___x_989_; size_t v___x_990_; size_t v___x_991_; size_t v___x_992_; lean_object* v_bkt_993_; uint8_t v___x_994_; 
v___x_980_ = lean_array_get_size(v_buckets_976_);
v___x_981_ = lean_string_hash(v_a_973_);
v___x_982_ = 32ULL;
v___x_983_ = lean_uint64_shift_right(v___x_981_, v___x_982_);
v_fold_984_ = lean_uint64_xor(v___x_981_, v___x_983_);
v___x_985_ = 16ULL;
v___x_986_ = lean_uint64_shift_right(v_fold_984_, v___x_985_);
v___x_987_ = lean_uint64_xor(v_fold_984_, v___x_986_);
v___x_988_ = lean_uint64_to_usize(v___x_987_);
v___x_989_ = lean_usize_of_nat(v___x_980_);
v___x_990_ = ((size_t)1ULL);
v___x_991_ = lean_usize_sub(v___x_989_, v___x_990_);
v___x_992_ = lean_usize_land(v___x_988_, v___x_991_);
v_bkt_993_ = lean_array_uget_borrowed(v_buckets_976_, v___x_992_);
v___x_994_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___redArg(v_a_973_, v_bkt_993_);
if (v___x_994_ == 0)
{
lean_object* v___x_995_; lean_object* v_size_x27_996_; lean_object* v___x_997_; lean_object* v_buckets_x27_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; uint8_t v___x_1004_; 
v___x_995_ = lean_unsigned_to_nat(1u);
v_size_x27_996_ = lean_nat_add(v_size_975_, v___x_995_);
lean_dec(v_size_975_);
lean_inc(v_bkt_993_);
v___x_997_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_997_, 0, v_a_973_);
lean_ctor_set(v___x_997_, 1, v_b_974_);
lean_ctor_set(v___x_997_, 2, v_bkt_993_);
v_buckets_x27_998_ = lean_array_uset(v_buckets_976_, v___x_992_, v___x_997_);
v___x_999_ = lean_unsigned_to_nat(4u);
v___x_1000_ = lean_nat_mul(v_size_x27_996_, v___x_999_);
v___x_1001_ = lean_unsigned_to_nat(3u);
v___x_1002_ = lean_nat_div(v___x_1000_, v___x_1001_);
lean_dec(v___x_1000_);
v___x_1003_ = lean_array_get_size(v_buckets_x27_998_);
v___x_1004_ = lean_nat_dec_le(v___x_1002_, v___x_1003_);
lean_dec(v___x_1002_);
if (v___x_1004_ == 0)
{
lean_object* v_val_1005_; lean_object* v___x_1007_; 
v_val_1005_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3___redArg(v_buckets_x27_998_);
if (v_isShared_979_ == 0)
{
lean_ctor_set(v___x_978_, 1, v_val_1005_);
lean_ctor_set(v___x_978_, 0, v_size_x27_996_);
v___x_1007_ = v___x_978_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v_size_x27_996_);
lean_ctor_set(v_reuseFailAlloc_1008_, 1, v_val_1005_);
v___x_1007_ = v_reuseFailAlloc_1008_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
return v___x_1007_;
}
}
else
{
lean_object* v___x_1010_; 
if (v_isShared_979_ == 0)
{
lean_ctor_set(v___x_978_, 1, v_buckets_x27_998_);
lean_ctor_set(v___x_978_, 0, v_size_x27_996_);
v___x_1010_ = v___x_978_;
goto v_reusejp_1009_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v_size_x27_996_);
lean_ctor_set(v_reuseFailAlloc_1011_, 1, v_buckets_x27_998_);
v___x_1010_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1009_;
}
v_reusejp_1009_:
{
return v___x_1010_;
}
}
}
else
{
lean_object* v___x_1012_; lean_object* v_buckets_x27_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1017_; 
lean_inc(v_bkt_993_);
v___x_1012_ = lean_box(0);
v_buckets_x27_1013_ = lean_array_uset(v_buckets_976_, v___x_992_, v___x_1012_);
v___x_1014_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__4___redArg(v_a_973_, v_b_974_, v_bkt_993_);
v___x_1015_ = lean_array_uset(v_buckets_x27_1013_, v___x_992_, v___x_1014_);
if (v_isShared_979_ == 0)
{
lean_ctor_set(v___x_978_, 1, v___x_1015_);
v___x_1017_ = v___x_978_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v_size_975_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v___x_1015_);
v___x_1017_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
return v___x_1017_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3(lean_object* v_as_1028_, size_t v_sz_1029_, size_t v_i_1030_, lean_object* v_b_1031_){
_start:
{
uint8_t v___x_1032_; 
v___x_1032_ = lean_usize_dec_lt(v_i_1030_, v_sz_1029_);
if (v___x_1032_ == 0)
{
return v_b_1031_;
}
else
{
lean_object* v_fst_1033_; lean_object* v_snd_1034_; lean_object* v___x_1036_; uint8_t v_isShared_1037_; uint8_t v_isSharedCheck_1084_; 
v_fst_1033_ = lean_ctor_get(v_b_1031_, 0);
v_snd_1034_ = lean_ctor_get(v_b_1031_, 1);
v_isSharedCheck_1084_ = !lean_is_exclusive(v_b_1031_);
if (v_isSharedCheck_1084_ == 0)
{
v___x_1036_ = v_b_1031_;
v_isShared_1037_ = v_isSharedCheck_1084_;
goto v_resetjp_1035_;
}
else
{
lean_inc(v_snd_1034_);
lean_inc(v_fst_1033_);
lean_dec(v_b_1031_);
v___x_1036_ = lean_box(0);
v_isShared_1037_ = v_isSharedCheck_1084_;
goto v_resetjp_1035_;
}
v_resetjp_1035_:
{
lean_object* v___y_1039_; lean_object* v___y_1040_; lean_object* v_order_1041_; lean_object* v_fst_1053_; lean_object* v_snd_1054_; lean_object* v_a_1057_; lean_object* v_filePath_1058_; lean_object* v___f_1059_; lean_object* v___x_1060_; 
v_a_1057_ = lean_array_uget_borrowed(v_as_1028_, v_i_1030_);
v_filePath_1058_ = lean_ctor_get(v_a_1057_, 0);
lean_inc_ref_n(v_filePath_1058_, 2);
v___f_1059_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__0), 2, 1);
lean_closure_set(v___f_1059_, 0, v_filePath_1058_);
v___x_1060_ = l_System_FilePath_extension(v_filePath_1058_);
if (lean_obj_tag(v___x_1060_) == 1)
{
lean_object* v_val_1061_; lean_object* v___x_1062_; uint8_t v___x_1063_; 
v_val_1061_ = lean_ctor_get(v___x_1060_, 0);
lean_inc(v_val_1061_);
lean_dec_ref_known(v___x_1060_, 1);
v___x_1062_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__1));
v___x_1063_ = lean_string_dec_eq(v_val_1061_, v___x_1062_);
if (v___x_1063_ == 0)
{
lean_object* v___x_1064_; uint8_t v___x_1065_; 
v___x_1064_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__2));
v___x_1065_ = lean_string_dec_eq(v_val_1061_, v___x_1064_);
if (v___x_1065_ == 0)
{
lean_object* v___x_1066_; uint8_t v___x_1067_; 
v___x_1066_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__3));
v___x_1067_ = lean_string_dec_eq(v_val_1061_, v___x_1066_);
if (v___x_1067_ == 0)
{
lean_object* v___x_1068_; uint8_t v___x_1069_; 
v___x_1068_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__4));
v___x_1069_ = lean_string_dec_eq(v_val_1061_, v___x_1068_);
lean_dec(v_val_1061_);
if (v___x_1069_ == 0)
{
lean_inc_ref(v_filePath_1058_);
v_fst_1053_ = v_filePath_1058_;
v_snd_1054_ = v___f_1059_;
goto v___jp_1052_;
}
else
{
lean_object* v___f_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; 
lean_dec_ref(v___f_1059_);
lean_inc_ref_n(v_filePath_1058_, 2);
v___f_1070_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__1), 2, 1);
lean_closure_set(v___f_1070_, 0, v_filePath_1058_);
v___x_1071_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__5));
v___x_1072_ = l_System_FilePath_withExtension(v_filePath_1058_, v___x_1071_);
v___x_1073_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__6));
v___x_1074_ = l_System_FilePath_withExtension(v___x_1072_, v___x_1073_);
v_fst_1053_ = v___x_1074_;
v_snd_1054_ = v___f_1070_;
goto v___jp_1052_;
}
}
else
{
lean_object* v___f_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; 
lean_dec(v_val_1061_);
lean_dec_ref(v___f_1059_);
lean_inc_ref_n(v_filePath_1058_, 2);
v___f_1075_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__2), 2, 1);
lean_closure_set(v___f_1075_, 0, v_filePath_1058_);
v___x_1076_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__6));
v___x_1077_ = l_System_FilePath_withExtension(v_filePath_1058_, v___x_1076_);
v_fst_1053_ = v___x_1077_;
v_snd_1054_ = v___f_1075_;
goto v___jp_1052_;
}
}
else
{
lean_object* v___f_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; 
lean_dec(v_val_1061_);
lean_dec_ref(v___f_1059_);
lean_inc_ref_n(v_filePath_1058_, 2);
v___f_1078_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__3), 2, 1);
lean_closure_set(v___f_1078_, 0, v_filePath_1058_);
v___x_1079_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__5));
v___x_1080_ = l_System_FilePath_withExtension(v_filePath_1058_, v___x_1079_);
v_fst_1053_ = v___x_1080_;
v_snd_1054_ = v___f_1078_;
goto v___jp_1052_;
}
}
else
{
lean_object* v___f_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; 
lean_dec(v_val_1061_);
lean_dec_ref(v___f_1059_);
lean_inc_ref_n(v_filePath_1058_, 2);
v___f_1081_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__4), 2, 1);
lean_closure_set(v___f_1081_, 0, v_filePath_1058_);
v___x_1082_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__5));
v___x_1083_ = l_System_FilePath_withExtension(v_filePath_1058_, v___x_1082_);
v_fst_1053_ = v___x_1083_;
v_snd_1054_ = v___f_1081_;
goto v___jp_1052_;
}
}
else
{
lean_dec(v___x_1060_);
lean_inc_ref(v_filePath_1058_);
v_fst_1053_ = v_filePath_1058_;
v_snd_1054_ = v___f_1059_;
goto v___jp_1052_;
}
v___jp_1038_:
{
lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1047_; 
v___x_1042_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__0));
v___x_1043_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___redArg(v_snd_1034_, v___y_1040_, v___x_1042_);
v___x_1044_ = lean_apply_1(v___y_1039_, v___x_1043_);
v___x_1045_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1___redArg(v_snd_1034_, v___y_1040_, v___x_1044_);
if (v_isShared_1037_ == 0)
{
lean_ctor_set(v___x_1036_, 1, v___x_1045_);
lean_ctor_set(v___x_1036_, 0, v_order_1041_);
v___x_1047_ = v___x_1036_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1051_; 
v_reuseFailAlloc_1051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1051_, 0, v_order_1041_);
lean_ctor_set(v_reuseFailAlloc_1051_, 1, v___x_1045_);
v___x_1047_ = v_reuseFailAlloc_1051_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
size_t v___x_1048_; size_t v___x_1049_; 
v___x_1048_ = ((size_t)1ULL);
v___x_1049_ = lean_usize_add(v_i_1030_, v___x_1048_);
v_i_1030_ = v___x_1049_;
v_b_1031_ = v___x_1047_;
goto _start;
}
}
v___jp_1052_:
{
uint8_t v___x_1055_; 
v___x_1055_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___redArg(v_snd_1034_, v_fst_1053_);
if (v___x_1055_ == 0)
{
lean_object* v___x_1056_; 
lean_inc_ref(v_fst_1053_);
v___x_1056_ = lean_array_push(v_fst_1033_, v_fst_1053_);
v___y_1039_ = v_snd_1054_;
v___y_1040_ = v_fst_1053_;
v_order_1041_ = v___x_1056_;
goto v___jp_1038_;
}
else
{
v___y_1039_ = v_snd_1054_;
v___y_1040_ = v_fst_1053_;
v_order_1041_ = v_fst_1033_;
goto v___jp_1038_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___boxed(lean_object* v_as_1085_, lean_object* v_sz_1086_, lean_object* v_i_1087_, lean_object* v_b_1088_){
_start:
{
size_t v_sz_boxed_1089_; size_t v_i_boxed_1090_; lean_object* v_res_1091_; 
v_sz_boxed_1089_ = lean_unbox_usize(v_sz_1086_);
lean_dec(v_sz_1086_);
v_i_boxed_1090_ = lean_unbox_usize(v_i_1087_);
lean_dec(v_i_1087_);
v_res_1091_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3(v_as_1085_, v_sz_boxed_1089_, v_i_boxed_1090_, v_b_1088_);
lean_dec_ref(v_as_1085_);
return v_res_1091_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8_spec__10(lean_object* v_msg_1092_){
_start:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1093_ = l_Lean_instInhabitedModuleArtifacts_default;
v___x_1094_ = lean_panic_fn_borrowed(v___x_1093_, v_msg_1092_);
return v___x_1094_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__3(void){
_start:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; 
v___x_1098_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__2));
v___x_1099_ = lean_unsigned_to_nat(11u);
v___x_1100_ = lean_unsigned_to_nat(163u);
v___x_1101_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__1));
v___x_1102_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__0));
v___x_1103_ = l_mkPanicMessageWithDecl(v___x_1102_, v___x_1101_, v___x_1100_, v___x_1099_, v___x_1098_);
return v___x_1103_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8(lean_object* v_a_1104_, lean_object* v_x_1105_){
_start:
{
if (!lean_is_scalar(v_x_1105_))
{
lean_object* v_key_1108_; lean_object* v_value_1109_; lean_object* v_tail_1110_; uint8_t v___x_1111_; 
v_key_1108_ = lean_ctor_get(v_x_1105_, 0);
v_value_1109_ = lean_ctor_get(v_x_1105_, 1);
v_tail_1110_ = lean_ctor_get(v_x_1105_, 2);
v___x_1111_ = lean_string_dec_eq(v_key_1108_, v_a_1104_);
if (v___x_1111_ == 0)
{
v_x_1105_ = v_tail_1110_;
goto _start;
}
else
{
lean_inc(v_value_1109_);
return v_value_1109_;
}
}
else
{
lean_object* v___x_1106_; lean_object* v___x_1107_; 
v___x_1106_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__3);
v___x_1107_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8_spec__10(v___x_1106_);
return v___x_1107_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___boxed(lean_object* v_a_1113_, lean_object* v_x_1114_){
_start:
{
lean_object* v_res_1115_; 
v_res_1115_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8(v_a_1113_, v_x_1114_);
lean_dec(v_x_1114_);
lean_dec_ref(v_a_1113_);
return v_res_1115_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4(lean_object* v_m_1116_, lean_object* v_a_1117_){
_start:
{
lean_object* v_buckets_1118_; lean_object* v___x_1119_; uint64_t v___x_1120_; uint64_t v___x_1121_; uint64_t v___x_1122_; uint64_t v_fold_1123_; uint64_t v___x_1124_; uint64_t v___x_1125_; uint64_t v___x_1126_; size_t v___x_1127_; size_t v___x_1128_; size_t v___x_1129_; size_t v___x_1130_; size_t v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
v_buckets_1118_ = lean_ctor_get(v_m_1116_, 1);
v___x_1119_ = lean_array_get_size(v_buckets_1118_);
v___x_1120_ = lean_string_hash(v_a_1117_);
v___x_1121_ = 32ULL;
v___x_1122_ = lean_uint64_shift_right(v___x_1120_, v___x_1121_);
v_fold_1123_ = lean_uint64_xor(v___x_1120_, v___x_1122_);
v___x_1124_ = 16ULL;
v___x_1125_ = lean_uint64_shift_right(v_fold_1123_, v___x_1124_);
v___x_1126_ = lean_uint64_xor(v_fold_1123_, v___x_1125_);
v___x_1127_ = lean_uint64_to_usize(v___x_1126_);
v___x_1128_ = lean_usize_of_nat(v___x_1119_);
v___x_1129_ = ((size_t)1ULL);
v___x_1130_ = lean_usize_sub(v___x_1128_, v___x_1129_);
v___x_1131_ = lean_usize_land(v___x_1127_, v___x_1130_);
v___x_1132_ = lean_array_uget_borrowed(v_buckets_1118_, v___x_1131_);
v___x_1133_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8(v_a_1117_, v___x_1132_);
return v___x_1133_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4___boxed(lean_object* v_m_1134_, lean_object* v_a_1135_){
_start:
{
lean_object* v_res_1136_; 
v_res_1136_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4(v_m_1134_, v_a_1135_);
lean_dec_ref(v_a_1135_);
lean_dec_ref(v_m_1134_);
return v_res_1136_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__5(lean_object* v___x_1137_, size_t v_sz_1138_, size_t v_i_1139_, lean_object* v_bs_1140_){
_start:
{
uint8_t v___x_1141_; 
v___x_1141_ = lean_usize_dec_lt(v_i_1139_, v_sz_1138_);
if (v___x_1141_ == 0)
{
return v_bs_1140_;
}
else
{
lean_object* v_v_1142_; lean_object* v___x_1143_; lean_object* v_bs_x27_1144_; lean_object* v___x_1145_; size_t v___x_1146_; size_t v___x_1147_; lean_object* v___x_1148_; 
v_v_1142_ = lean_array_uget(v_bs_1140_, v_i_1139_);
v___x_1143_ = lean_unsigned_to_nat(0u);
v_bs_x27_1144_ = lean_array_uset(v_bs_1140_, v_i_1139_, v___x_1143_);
v___x_1145_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4(v___x_1137_, v_v_1142_);
lean_dec(v_v_1142_);
v___x_1146_ = ((size_t)1ULL);
v___x_1147_ = lean_usize_add(v_i_1139_, v___x_1146_);
v___x_1148_ = lean_array_uset(v_bs_x27_1144_, v_i_1139_, v___x_1145_);
v_i_1139_ = v___x_1147_;
v_bs_1140_ = v___x_1148_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__5___boxed(lean_object* v___x_1150_, lean_object* v_sz_1151_, lean_object* v_i_1152_, lean_object* v_bs_1153_){
_start:
{
size_t v_sz_boxed_1154_; size_t v_i_boxed_1155_; lean_object* v_res_1156_; 
v_sz_boxed_1154_ = lean_unbox_usize(v_sz_1151_);
lean_dec(v_sz_1151_);
v_i_boxed_1155_ = lean_unbox_usize(v_i_1152_);
lean_dec(v_i_1152_);
v_res_1156_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__5(v___x_1150_, v_sz_boxed_1154_, v_i_boxed_1155_, v_bs_1153_);
lean_dec_ref(v___x_1150_);
return v_res_1156_;
}
}
static lean_object* _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__1(void){
_start:
{
lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; 
v___x_1159_ = lean_box(0);
v___x_1160_ = lean_unsigned_to_nat(16u);
v___x_1161_ = lean_mk_array(v___x_1160_, v___x_1159_);
return v___x_1161_;
}
}
static lean_object* _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__2(void){
_start:
{
lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v_byBase_1164_; 
v___x_1162_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__1, &l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__1_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__1);
v___x_1163_ = lean_unsigned_to_nat(0u);
v_byBase_1164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_byBase_1164_, 0, v___x_1163_);
lean_ctor_set(v_byBase_1164_, 1, v___x_1162_);
return v_byBase_1164_;
}
}
static lean_object* _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__3(void){
_start:
{
lean_object* v_byBase_1165_; lean_object* v_order_1166_; lean_object* v___x_1167_; 
v_byBase_1165_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__2, &l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__2_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__2);
v_order_1166_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__0));
v___x_1167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1167_, 0, v_order_1166_);
lean_ctor_set(v___x_1167_, 1, v_byBase_1165_);
return v___x_1167_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts(lean_object* v_regions_1168_){
_start:
{
lean_object* v___x_1169_; size_t v_sz_1170_; size_t v___x_1171_; lean_object* v___x_1172_; lean_object* v_fst_1173_; lean_object* v_snd_1174_; size_t v_sz_1175_; lean_object* v___x_1176_; 
v___x_1169_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__3, &l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__3_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__3);
v_sz_1170_ = lean_array_size(v_regions_1168_);
v___x_1171_ = ((size_t)0ULL);
v___x_1172_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3(v_regions_1168_, v_sz_1170_, v___x_1171_, v___x_1169_);
v_fst_1173_ = lean_ctor_get(v___x_1172_, 0);
lean_inc(v_fst_1173_);
v_snd_1174_ = lean_ctor_get(v___x_1172_, 1);
lean_inc(v_snd_1174_);
lean_dec_ref(v___x_1172_);
v_sz_1175_ = lean_array_size(v_fst_1173_);
v___x_1176_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__5(v_snd_1174_, v_sz_1175_, v___x_1171_, v_fst_1173_);
lean_dec(v_snd_1174_);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___boxed(lean_object* v_regions_1177_){
_start:
{
lean_object* v_res_1178_; 
v_res_1178_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts(v_regions_1177_);
lean_dec_ref(v_regions_1177_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0(lean_object* v_00_u03b2_1179_, lean_object* v_m_1180_, lean_object* v_a_1181_, lean_object* v_fallback_1182_){
_start:
{
lean_object* v___x_1183_; 
v___x_1183_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___redArg(v_m_1180_, v_a_1181_, v_fallback_1182_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___boxed(lean_object* v_00_u03b2_1184_, lean_object* v_m_1185_, lean_object* v_a_1186_, lean_object* v_fallback_1187_){
_start:
{
lean_object* v_res_1188_; 
v_res_1188_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0(v_00_u03b2_1184_, v_m_1185_, v_a_1186_, v_fallback_1187_);
lean_dec(v_fallback_1187_);
lean_dec_ref(v_a_1186_);
lean_dec_ref(v_m_1185_);
return v_res_1188_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1(lean_object* v_00_u03b2_1189_, lean_object* v_m_1190_, lean_object* v_a_1191_, lean_object* v_b_1192_){
_start:
{
lean_object* v___x_1193_; 
v___x_1193_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1___redArg(v_m_1190_, v_a_1191_, v_b_1192_);
return v___x_1193_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2(lean_object* v_00_u03b2_1194_, lean_object* v_m_1195_, lean_object* v_a_1196_){
_start:
{
uint8_t v___x_1197_; 
v___x_1197_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___redArg(v_m_1195_, v_a_1196_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___boxed(lean_object* v_00_u03b2_1198_, lean_object* v_m_1199_, lean_object* v_a_1200_){
_start:
{
uint8_t v_res_1201_; lean_object* v_r_1202_; 
v_res_1201_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2(v_00_u03b2_1198_, v_m_1199_, v_a_1200_);
lean_dec_ref(v_a_1200_);
lean_dec_ref(v_m_1199_);
v_r_1202_ = lean_box(v_res_1201_);
return v_r_1202_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0(lean_object* v_00_u03b2_1203_, lean_object* v_a_1204_, lean_object* v_fallback_1205_, lean_object* v_x_1206_){
_start:
{
lean_object* v___x_1207_; 
v___x_1207_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___redArg(v_a_1204_, v_fallback_1205_, v_x_1206_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1208_, lean_object* v_a_1209_, lean_object* v_fallback_1210_, lean_object* v_x_1211_){
_start:
{
lean_object* v_res_1212_; 
v_res_1212_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0(v_00_u03b2_1208_, v_a_1209_, v_fallback_1210_, v_x_1211_);
lean_dec(v_x_1211_);
lean_dec(v_fallback_1210_);
lean_dec_ref(v_a_1209_);
return v_res_1212_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2(lean_object* v_00_u03b2_1213_, lean_object* v_a_1214_, lean_object* v_x_1215_){
_start:
{
uint8_t v___x_1216_; 
v___x_1216_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___redArg(v_a_1214_, v_x_1215_);
return v___x_1216_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1217_, lean_object* v_a_1218_, lean_object* v_x_1219_){
_start:
{
uint8_t v_res_1220_; lean_object* v_r_1221_; 
v_res_1220_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2(v_00_u03b2_1217_, v_a_1218_, v_x_1219_);
lean_dec(v_x_1219_);
lean_dec_ref(v_a_1218_);
v_r_1221_ = lean_box(v_res_1220_);
return v_r_1221_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3(lean_object* v_00_u03b2_1222_, lean_object* v_data_1223_){
_start:
{
lean_object* v___x_1224_; 
v___x_1224_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3___redArg(v_data_1223_);
return v___x_1224_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__4(lean_object* v_00_u03b2_1225_, lean_object* v_a_1226_, lean_object* v_b_1227_, lean_object* v_x_1228_){
_start:
{
lean_object* v___x_1229_; 
v___x_1229_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__4___redArg(v_a_1226_, v_b_1227_, v_x_1228_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_1230_, lean_object* v_i_1231_, lean_object* v_source_1232_, lean_object* v_target_1233_){
_start:
{
lean_object* v___x_1234_; 
v___x_1234_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4___redArg(v_i_1231_, v_source_1232_, v_target_1233_);
return v___x_1234_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4_spec__9(lean_object* v_00_u03b2_1235_, lean_object* v_x_1236_, lean_object* v_x_1237_){
_start:
{
lean_object* v___x_1238_; 
v___x_1238_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4_spec__9___redArg(v_x_1236_, v_x_1237_);
return v___x_1238_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions_spec__0(lean_object* v_as_1239_, size_t v_sz_1240_, size_t v_i_1241_, lean_object* v_b_1242_){
_start:
{
uint8_t v___x_1244_; 
v___x_1244_ = lean_usize_dec_lt(v_i_1241_, v_sz_1240_);
if (v___x_1244_ == 0)
{
uint8_t v_tag_1245_; 
v_tag_1245_ = 0;
struct lean_results_1 _res = {v_b_1242_, v_tag_1245_};
return _res;
}
else
{
lean_object* v_a_1246_; lean_object* v___x_1247_; 
v_a_1246_ = lean_array_uget_borrowed(v_as_1239_, v_i_1241_);
v___x_1247_ = lean_compacted_region_read(v_a_1246_, v_b_1242_);
if (lean_ptr_tag(v___x_1247_) == 0)
{
lean_object* v_a_1248_; lean_object* v_snd_1249_; lean_object* v___x_1250_; size_t v___x_1251_; size_t v___x_1252_; 
v_a_1248_ = lean_ctor_get(v___x_1247_, 0);
lean_inc(v_a_1248_);
lean_dec_ref_known(v___x_1247_, 1);
v_snd_1249_ = lean_ctor_get(v_a_1248_, 1);
lean_inc(v_snd_1249_);
lean_dec(v_a_1248_);
v___x_1250_ = lean_array_push(v_b_1242_, v_snd_1249_);
v___x_1251_ = ((size_t)1ULL);
v___x_1252_ = lean_usize_add(v_i_1241_, v___x_1251_);
v_i_1241_ = v___x_1252_;
v_b_1242_ = v___x_1250_;
goto _start;
}
else
{
lean_object* v_a_1255_; uint8_t v_tag_1256_; 
lean_dec_ref(v_b_1242_);
v_a_1255_ = lean_ctor_get(v___x_1247_, 0);
lean_inc(v_a_1255_);
lean_dec_ref_known(v___x_1247_, 1);
v_tag_1256_ = 1;
struct lean_results_1 _res = {v_a_1255_, v_tag_1256_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions_spec__0___boxed(lean_object* v_as_1257_, lean_object* v_sz_1258_, lean_object* v_i_1259_, lean_object* v_b_1260_, lean_object* v___y_1261_){
_start:
{
size_t v_sz_boxed_1262_; size_t v_i_boxed_1263_; lean_object* v_res_1264_; 
v_sz_boxed_1262_ = lean_unbox_usize(v_sz_1258_);
lean_dec(v_sz_1258_);
v_i_boxed_1263_ = lean_unbox_usize(v_i_1259_);
lean_dec(v_i_1259_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions_spec__0(v_as_1257_, v_sz_boxed_1262_, v_i_boxed_1263_, v_b_1260_);
v_res_1264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1264_, 0, _res.v0);
}
lean_dec_ref(v_as_1257_);
return v_res_1264_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions(lean_object* v_arts_1267_){
_start:
{
lean_object* v_oleanRegions_1269_; lean_object* v___x_1270_; size_t v_sz_1271_; size_t v___x_1272_; lean_object* v___y_1273_; uint8_t v___y_1274_; 
v_oleanRegions_1269_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions___closed__0));
lean_inc_ref(v_arts_1267_);
v___x_1270_ = l_Lean_ModuleArtifacts_oleanParts(v_arts_1267_);
v_sz_1271_ = lean_array_size(v___x_1270_);
v___x_1272_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions_spec__0(v___x_1270_, v_sz_1271_, v___x_1272_, v_oleanRegions_1269_);
v___y_1273_ = _res.v0;
v___y_1274_ = _res.v1;
}
lean_dec_ref(v___x_1270_);
if (v___y_1274_ == 0)
{
lean_object* v___x_1275_; size_t v_sz_1276_; lean_object* v___y_1277_; uint8_t v___y_1278_; 
v___x_1275_ = l_Lean_ModuleArtifacts_irParts(v_arts_1267_);
v_sz_1276_ = lean_array_size(v___x_1275_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions_spec__0(v___x_1275_, v_sz_1276_, v___x_1272_, v_oleanRegions_1269_);
v___y_1277_ = _res.v0;
v___y_1278_ = _res.v1;
}
lean_dec_ref(v___x_1275_);
if (v___y_1278_ == 0)
{
lean_object* v___x_1279_; uint8_t v_tag_1280_; 
v___x_1279_ = l_Array_append___redArg(v___y_1273_, v___y_1277_);
lean_dec(v___y_1277_);
v_tag_1280_ = 0;
struct lean_results_1 _res = {v___x_1279_, v_tag_1280_};
return _res;
}
else
{
lean_dec(v___y_1273_);
struct lean_results_1 _res = {v___y_1277_, v___y_1278_};
return _res;
}
}
else
{
lean_dec_ref(v_arts_1267_);
struct lean_results_1 _res = {v___y_1273_, v___y_1274_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions___boxed(lean_object* v_arts_1281_, lean_object* v_a_1282_){
_start:
{
lean_object* v_res_1283_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions(v_arts_1281_);
v_res_1283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1283_, 0, _res.v0);
}
return v_res_1283_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___redArg(lean_object* v_e_1284_){
_start:
{
if (lean_ptr_tag(v_e_1284_) == 0)
{
lean_object* v_a_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; uint8_t v_tag_1289_; 
v_a_1286_ = lean_ctor_get(v_e_1284_, 0);
lean_inc(v_a_1286_);
lean_dec_ref_known(v_e_1284_, 1);
v___x_1287_ = lean_io_error_to_string(v_a_1286_);
v___x_1288_ = lean_mk_io_user_error(v___x_1287_);
v_tag_1289_ = 1;
struct lean_results_1 _res = {v___x_1288_, v_tag_1289_};
return _res;
}
else
{
lean_object* v_a_1290_; uint8_t v_tag_1291_; 
v_a_1290_ = lean_ctor_get(v_e_1284_, 0);
lean_inc(v_a_1290_);
lean_dec_ref_known(v_e_1284_, 1);
v_tag_1291_ = 0;
struct lean_results_1 _res = {v_a_1290_, v_tag_1291_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___redArg___boxed(lean_object* v_e_1292_, lean_object* v_a_1293_){
_start:
{
lean_object* v_res_1294_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___redArg(v_e_1292_);
v_res_1294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1294_, 0, _res.v0);
}
return v_res_1294_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0(lean_object* v_00_u03b1_1295_, lean_object* v_e_1296_){
_start:
{
return l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___redArg(v_e_1296_);
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___boxed(lean_object* v_00_u03b1_1300_, lean_object* v_e_1301_, lean_object* v_a_1302_){
_start:
{
lean_object* v_res_1303_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0(v_00_u03b1_1300_, v_e_1301_);
v_res_1303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1303_, 0, _res.v0);
}
return v_res_1303_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___redArg(lean_object* v_a_1304_, lean_object* v___y_1305_, lean_object* v_a_1306_){
_start:
{
lean_object* v_fst_1308_; lean_object* v_snd_1309_; lean_object* v___x_1311_; uint8_t v_isShared_1312_; uint8_t v_isSharedCheck_1331_; 
v_fst_1308_ = lean_ctor_get(v_a_1306_, 0);
v_snd_1309_ = lean_ctor_get(v_a_1306_, 1);
v_isSharedCheck_1331_ = !lean_is_exclusive(v_a_1306_);
if (v_isSharedCheck_1331_ == 0)
{
v___x_1311_ = v_a_1306_;
v_isShared_1312_ = v_isSharedCheck_1331_;
goto v_resetjp_1310_;
}
else
{
lean_inc(v_snd_1309_);
lean_inc(v_fst_1308_);
lean_dec(v_a_1306_);
v___x_1311_ = lean_box(0);
v_isShared_1312_ = v_isSharedCheck_1331_;
goto v_resetjp_1310_;
}
v_resetjp_1310_:
{
lean_object* v___x_1313_; uint8_t v___x_1314_; 
v___x_1313_ = lean_array_get_size(v_a_1304_);
v___x_1314_ = lean_nat_dec_lt(v_snd_1309_, v___x_1313_);
if (v___x_1314_ == 0)
{
lean_object* v___x_1316_; 
if (v_isShared_1312_ == 0)
{
v___x_1316_ = v___x_1311_;
goto v_reusejp_1315_;
}
else
{
lean_object* v_reuseFailAlloc_1318_; 
v_reuseFailAlloc_1318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1318_, 0, v_fst_1308_);
lean_ctor_set(v_reuseFailAlloc_1318_, 1, v_snd_1309_);
v___x_1316_ = v_reuseFailAlloc_1318_;
goto v_reusejp_1315_;
}
v_reusejp_1315_:
{
uint8_t v_tag_1317_; 
v_tag_1317_ = 0;
struct lean_results_1 _res = {v___x_1316_, v_tag_1317_};
return _res;
}
}
else
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___y_1321_; uint8_t v___y_1322_; 
v___x_1319_ = l_Lean_instInhabitedModuleArtifacts_default;
v___x_1320_ = lean_array_get_borrowed(v___x_1319_, v_a_1304_, v_snd_1309_);
lean_inc(v___x_1320_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions(v___x_1320_);
v___y_1321_ = _res.v0;
v___y_1322_ = _res.v1;
}
if (v___y_1322_ == 0)
{
lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1326_; 
v___x_1323_ = l_Array_append___redArg(v_fst_1308_, v___y_1321_);
lean_dec(v___y_1321_);
v___x_1324_ = lean_nat_add(v_snd_1309_, v___y_1305_);
lean_dec(v_snd_1309_);
if (v_isShared_1312_ == 0)
{
lean_ctor_set(v___x_1311_, 1, v___x_1324_);
lean_ctor_set(v___x_1311_, 0, v___x_1323_);
v___x_1326_ = v___x_1311_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v___x_1323_);
lean_ctor_set(v_reuseFailAlloc_1329_, 1, v___x_1324_);
v___x_1326_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
v_a_1306_ = v___x_1326_;
goto _start;
}
}
else
{
uint8_t v_tag_1330_; 
lean_del_object(v___x_1311_);
lean_dec(v_snd_1309_);
lean_dec(v_fst_1308_);
v_tag_1330_ = 1;
struct lean_results_1 _res = {v___y_1321_, v_tag_1330_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___redArg___boxed(lean_object* v_a_1332_, lean_object* v___y_1333_, lean_object* v_a_1334_, lean_object* v___y_1335_){
_start:
{
lean_object* v_res_1336_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___redArg(v_a_1332_, v___y_1333_, v_a_1334_);
v_res_1336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1336_, 0, _res.v0);
}
lean_dec(v___y_1333_);
lean_dec_ref(v_a_1332_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___lam__0(lean_object* v_a_1337_, lean_object* v___y_1338_, lean_object* v___x_1339_){
_start:
{
lean_object* v___y_1341_; uint8_t v___y_1342_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___redArg(v_a_1337_, v___y_1338_, v___x_1339_);
v___y_1341_ = _res.v0;
v___y_1342_ = _res.v1;
}
if (v___y_1342_ == 0)
{
lean_object* v_fst_1343_; lean_object* v___x_1344_; 
v_fst_1343_ = lean_ctor_get(v___y_1341_, 0);
lean_inc(v_fst_1343_);
lean_dec(v___y_1341_);
v___x_1344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1344_, 0, v_fst_1343_);
return v___x_1344_;
}
else
{
lean_object* v___x_1345_; 
v___x_1345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1345_, 0, v___y_1341_);
return v___x_1345_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___lam__0___boxed(lean_object* v_a_1346_, lean_object* v___y_1347_, lean_object* v___x_1348_, lean_object* v___y_1349_){
_start:
{
lean_object* v_res_1350_; 
v_res_1350_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___lam__0(v_a_1346_, v___y_1347_, v___x_1348_);
lean_dec(v___y_1347_);
lean_dec_ref(v_a_1346_);
return v_res_1350_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg(lean_object* v_upperBound_1351_, lean_object* v_a_1352_, lean_object* v___y_1353_, lean_object* v_a_1354_, lean_object* v_b_1355_){
_start:
{
uint8_t v___x_1357_; 
v___x_1357_ = lean_nat_dec_lt(v_a_1354_, v_upperBound_1351_);
if (v___x_1357_ == 0)
{
uint8_t v_tag_1358_; 
lean_dec(v_a_1354_);
lean_dec(v___y_1353_);
lean_dec_ref(v_a_1352_);
v_tag_1358_ = 0;
struct lean_results_1 _res = {v_b_1355_, v_tag_1358_};
return _res;
}
else
{
lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___f_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; 
v___x_1359_ = lean_unsigned_to_nat(0u);
v___x_1360_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions___closed__0));
lean_inc(v_a_1354_);
v___x_1361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1361_, 0, v___x_1360_);
lean_ctor_set(v___x_1361_, 1, v_a_1354_);
lean_inc(v___y_1353_);
lean_inc_ref(v_a_1352_);
v___f_1362_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1362_, 0, v_a_1352_);
lean_closure_set(v___f_1362_, 1, v___y_1353_);
lean_closure_set(v___f_1362_, 2, v___x_1361_);
v___x_1363_ = lean_io_as_task(v___f_1362_, v___x_1359_);
v___x_1364_ = lean_array_push(v_b_1355_, v___x_1363_);
v___x_1365_ = lean_unsigned_to_nat(1u);
v___x_1366_ = lean_nat_add(v_a_1354_, v___x_1365_);
lean_dec(v_a_1354_);
v_a_1354_ = v___x_1366_;
v_b_1355_ = v___x_1364_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___boxed(lean_object* v_upperBound_1369_, lean_object* v_a_1370_, lean_object* v___y_1371_, lean_object* v_a_1372_, lean_object* v_b_1373_, lean_object* v___y_1374_){
_start:
{
lean_object* v_res_1375_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg(v_upperBound_1369_, v_a_1370_, v___y_1371_, v_a_1372_, v_b_1373_);
v_res_1375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1375_, 0, _res.v0);
}
lean_dec(v_upperBound_1369_);
return v_res_1375_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__2(lean_object* v_as_1376_, size_t v_sz_1377_, size_t v_i_1378_, lean_object* v_b_1379_){
_start:
{
uint8_t v___x_1381_; 
v___x_1381_ = lean_usize_dec_lt(v_i_1378_, v_sz_1377_);
if (v___x_1381_ == 0)
{
uint8_t v_tag_1382_; 
v_tag_1382_ = 0;
struct lean_results_1 _res = {v_b_1379_, v_tag_1382_};
return _res;
}
else
{
lean_object* v_a_1383_; lean_object* v___x_1384_; lean_object* v___y_1385_; uint8_t v___y_1386_; 
v_a_1383_ = lean_array_uget_borrowed(v_as_1376_, v_i_1378_);
lean_inc(v_a_1383_);
v___x_1384_ = lean_task_get_own(v_a_1383_);
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___redArg(v___x_1384_);
v___y_1385_ = _res.v0;
v___y_1386_ = _res.v1;
}
if (v___y_1386_ == 0)
{
lean_object* v___x_1387_; size_t v___x_1388_; size_t v___x_1389_; 
v___x_1387_ = l_Array_append___redArg(v_b_1379_, v___y_1385_);
lean_dec(v___y_1385_);
v___x_1388_ = ((size_t)1ULL);
v___x_1389_ = lean_usize_add(v_i_1378_, v___x_1388_);
v_i_1378_ = v___x_1389_;
v_b_1379_ = v___x_1387_;
goto _start;
}
else
{
lean_dec_ref(v_b_1379_);
struct lean_results_1 _res = {v___y_1385_, v___y_1386_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__2___boxed(lean_object* v_as_1392_, lean_object* v_sz_1393_, lean_object* v_i_1394_, lean_object* v_b_1395_, lean_object* v___y_1396_){
_start:
{
size_t v_sz_boxed_1397_; size_t v_i_boxed_1398_; lean_object* v_res_1399_; 
v_sz_boxed_1397_ = lean_unbox_usize(v_sz_1393_);
lean_dec(v_sz_1393_);
v_i_boxed_1398_ = lean_unbox_usize(v_i_1394_);
lean_dec(v_i_1394_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__2(v_as_1392_, v_sz_boxed_1397_, v_i_boxed_1398_, v_b_1395_);
v_res_1399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1399_, 0, _res.v0);
}
lean_dec_ref(v_as_1392_);
return v_res_1399_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1_spec__1(size_t v_sz_1400_, size_t v_i_1401_, lean_object* v_bs_1402_){
_start:
{
uint8_t v___x_1403_; 
v___x_1403_ = lean_usize_dec_lt(v_i_1401_, v_sz_1400_);
if (v___x_1403_ == 0)
{
uint8_t v_tag_1404_; 
v_tag_1404_ = 1;
struct lean_results_1 _res = {v_bs_1402_, v_tag_1404_};
return _res;
}
else
{
lean_object* v_v_1405_; lean_object* v___y_1406_; uint8_t v___y_1407_; 
v_v_1405_ = lean_array_uget_borrowed(v_bs_1402_, v_i_1401_);
{
struct lean_results_1 _res = l_Lean_instFromJsonModuleArtifacts_fromJson(v_v_1405_);
v___y_1406_ = _res.v0;
v___y_1407_ = _res.v1;
}
if (v___y_1407_ == 0)
{
uint8_t v_tag_1408_; 
lean_dec_ref(v_bs_1402_);
v_tag_1408_ = 0;
struct lean_results_1 _res = {v___y_1406_, v_tag_1408_};
return _res;
}
else
{
lean_object* v___x_1409_; lean_object* v_bs_x27_1410_; size_t v___x_1411_; size_t v___x_1412_; lean_object* v___x_1413_; 
v___x_1409_ = lean_unsigned_to_nat(0u);
v_bs_x27_1410_ = lean_array_uset(v_bs_1402_, v_i_1401_, v___x_1409_);
v___x_1411_ = ((size_t)1ULL);
v___x_1412_ = lean_usize_add(v_i_1401_, v___x_1411_);
v___x_1413_ = lean_array_uset(v_bs_x27_1410_, v_i_1401_, v___y_1406_);
v_i_1401_ = v___x_1412_;
v_bs_1402_ = v___x_1413_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1_spec__1___boxed(lean_object* v_sz_1416_, lean_object* v_i_1417_, lean_object* v_bs_1418_){
_start:
{
size_t v_sz_boxed_1419_; size_t v_i_boxed_1420_; lean_object* v_res_1421_; 
v_sz_boxed_1419_ = lean_unbox_usize(v_sz_1416_);
lean_dec(v_sz_1416_);
v_i_boxed_1420_ = lean_unbox_usize(v_i_1417_);
lean_dec(v_i_1417_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1_spec__1(v_sz_boxed_1419_, v_i_boxed_1420_, v_bs_1418_);
v_res_1421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1421_, 0, _res.v0);
}
return v_res_1421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1(lean_object* v_x_1424_){
_start:
{
if (lean_obj_tag(v_x_1424_) == 4)
{
lean_object* v_elems_1425_; size_t v_sz_1426_; size_t v___x_1427_; 
v_elems_1425_ = lean_ctor_get(v_x_1424_, 0);
lean_inc_ref(v_elems_1425_);
lean_dec_ref_known(v_x_1424_, 1);
v_sz_1426_ = lean_array_size(v_elems_1425_);
v___x_1427_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1_spec__1(v_sz_1426_, v___x_1427_, v_elems_1425_);
}
else
{
lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; uint8_t v_tag_1436_; 
v___x_1430_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__0));
v___x_1431_ = lean_unsigned_to_nat(80u);
v___x_1432_ = l_Lean_Json_pretty(v_x_1424_, v___x_1431_);
v___x_1433_ = lean_string_append(v___x_1430_, v___x_1432_);
lean_dec_ref(v___x_1432_);
v___x_1434_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__1));
v___x_1435_ = lean_string_append(v___x_1433_, v___x_1434_);
v_tag_1436_ = 0;
struct lean_results_1 _res = {v___x_1435_, v_tag_1436_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___boxed(lean_object* v_x_1437_){
_start:
{
lean_object* v_res_1438_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1(v_x_1437_);
v_res_1438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1438_, 0, _res.v0);
}
return v_res_1438_;
}
}
static uint32_t _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__3(void){
_start:
{
lean_object* v___x_1442_; uint32_t v___x_1443_; 
v___x_1442_ = lean_box(0);
v___x_1443_ = lean_internal_get_hardware_concurrency(v___x_1442_);
return v___x_1443_;
}
}
static lean_object* _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4(void){
_start:
{
uint32_t v___x_1444_; lean_object* v___x_1445_; 
v___x_1444_ = lean_uint32_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__3, &l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__3_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__3);
v___x_1445_ = lean_uint32_to_nat(v___x_1444_);
return v___x_1445_;
}
}
static uint8_t _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__6(void){
_start:
{
lean_object* v___x_1447_; lean_object* v___x_1448_; uint8_t v___x_1449_; 
v___x_1447_ = lean_unsigned_to_nat(4u);
v___x_1448_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4, &l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4);
v___x_1449_ = lean_nat_dec_le(v___x_1448_, v___x_1447_);
return v___x_1449_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot(lean_object* v_fname_1450_){
_start:
{
lean_object* v___x_1452_; lean_object* v_depsFile_1453_; lean_object* v___y_1454_; uint8_t v___y_1455_; 
v___x_1452_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__0));
lean_inc_ref(v_fname_1450_);
v_depsFile_1453_ = l_System_FilePath_addExtension(v_fname_1450_, v___x_1452_);
{
struct lean_results_1 _res = l_IO_FS_readFile(v_depsFile_1453_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
if (v___y_1455_ == 0)
{
lean_object* v_a_1457_; lean_object* v___y_1465_; uint8_t v___y_1466_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v___y_1454_);
v___y_1465_ = _res.v0;
v___y_1466_ = _res.v1;
}
if (v___y_1466_ == 0)
{
lean_dec_ref(v_fname_1450_);
v_a_1457_ = v___y_1465_;
goto v___jp_1456_;
}
else
{
lean_object* v___y_1467_; uint8_t v___y_1468_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1(v___y_1465_);
v___y_1467_ = _res.v0;
v___y_1468_ = _res.v1;
}
if (v___y_1468_ == 0)
{
lean_dec_ref(v_fname_1450_);
v_a_1457_ = v___y_1467_;
goto v___jp_1456_;
}
else
{
lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___y_1472_; lean_object* v___y_1493_; lean_object* v___y_1494_; lean_object* v___y_1497_; uint8_t v___x_1507_; 
lean_dec_ref(v_depsFile_1453_);
v___x_1469_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4, &l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4);
v___x_1470_ = lean_unsigned_to_nat(4u);
v___x_1507_ = lean_uint8_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__6, &l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__6_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__6);
if (v___x_1507_ == 0)
{
v___y_1497_ = v___x_1470_;
goto v___jp_1496_;
}
else
{
v___y_1497_ = v___x_1469_;
goto v___jp_1496_;
}
v___jp_1471_:
{
lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___y_1475_; uint8_t v___y_1476_; 
v___x_1473_ = lean_mk_empty_array_with_capacity(v___y_1472_);
v___x_1474_ = lean_unsigned_to_nat(0u);
lean_inc(v___y_1467_);
lean_inc(v___y_1472_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg(v___y_1472_, v___y_1467_, v___y_1472_, v___x_1474_, v___x_1473_);
v___y_1475_ = _res.v0;
v___y_1476_ = _res.v1;
}
lean_dec(v___y_1472_);
if (v___y_1476_ == 0)
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; size_t v_sz_1480_; size_t v___x_1481_; lean_object* v___y_1482_; uint8_t v___y_1483_; 
v___x_1477_ = lean_array_get_size(v___y_1467_);
lean_dec(v___y_1467_);
v___x_1478_ = lean_nat_mul(v___x_1477_, v___x_1470_);
v___x_1479_ = lean_mk_empty_array_with_capacity(v___x_1478_);
lean_dec(v___x_1478_);
v_sz_1480_ = lean_array_size(v___y_1475_);
v___x_1481_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__2(v___y_1475_, v_sz_1480_, v___x_1481_, v___x_1479_);
v___y_1482_ = _res.v0;
v___y_1483_ = _res.v1;
}
lean_dec(v___y_1475_);
if (v___y_1483_ == 0)
{
lean_object* v___x_1484_; 
v___x_1484_ = lean_compacted_region_read(v_fname_1450_, v___y_1482_);
lean_dec(v___y_1482_);
lean_dec_ref(v_fname_1450_);
if (lean_ptr_tag(v___x_1484_) == 0)
{
lean_object* v_a_1485_; lean_object* v_fst_1486_; uint8_t v_tag_1487_; 
v_a_1485_ = lean_ctor_get(v___x_1484_, 0);
lean_inc(v_a_1485_);
lean_dec_ref_known(v___x_1484_, 1);
v_fst_1486_ = lean_ctor_get(v_a_1485_, 0);
lean_inc(v_fst_1486_);
lean_dec(v_a_1485_);
v_tag_1487_ = 0;
struct lean_results_1 _res = {v_fst_1486_, v_tag_1487_};
return _res;
}
else
{
lean_object* v_a_1488_; uint8_t v_tag_1489_; 
v_a_1488_ = lean_ctor_get(v___x_1484_, 0);
lean_inc(v_a_1488_);
lean_dec_ref_known(v___x_1484_, 1);
v_tag_1489_ = 1;
struct lean_results_1 _res = {v_a_1488_, v_tag_1489_};
return _res;
}
}
else
{
uint8_t v_tag_1490_; 
lean_dec_ref(v_fname_1450_);
v_tag_1490_ = 1;
struct lean_results_1 _res = {v___y_1482_, v_tag_1490_};
return _res;
}
}
else
{
uint8_t v_tag_1491_; 
lean_dec(v___y_1467_);
lean_dec_ref(v_fname_1450_);
v_tag_1491_ = 1;
struct lean_results_1 _res = {v___y_1475_, v_tag_1491_};
return _res;
}
}
v___jp_1492_:
{
uint8_t v___x_1495_; 
v___x_1495_ = lean_nat_dec_le(v___y_1493_, v___y_1494_);
if (v___x_1495_ == 0)
{
lean_dec(v___y_1494_);
v___y_1472_ = v___y_1493_;
goto v___jp_1471_;
}
else
{
lean_dec(v___y_1493_);
v___y_1472_ = v___y_1494_;
goto v___jp_1471_;
}
}
v___jp_1496_:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; 
v___x_1498_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__5));
v___x_1499_ = lean_io_getenv(v___x_1498_);
v___x_1500_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v___x_1499_))
{
lean_object* v_val_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; 
v_val_1501_ = lean_ctor_get(v___x_1499_, 0);
lean_inc(v_val_1501_);
lean_dec_ref_known(v___x_1499_, 1);
v___x_1502_ = lean_unsigned_to_nat(0u);
v___x_1503_ = lean_string_utf8_byte_size(v_val_1501_);
v___x_1504_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1504_, 0, v_val_1501_);
lean_ctor_set(v___x_1504_, 1, v___x_1502_);
lean_ctor_set(v___x_1504_, 2, v___x_1503_);
v___x_1505_ = lean_string_slice_to_nat(v___x_1504_);
if (!lean_is_scalar(v___x_1505_))
{
lean_object* v_val_1506_; 
lean_dec(v___y_1497_);
v_val_1506_ = lean_ctor_get(v___x_1505_, 0);
lean_inc(v_val_1506_);
lean_dec_ref_known(v___x_1505_, 1);
v___y_1493_ = v___x_1500_;
v___y_1494_ = v_val_1506_;
goto v___jp_1492_;
}
else
{
v___y_1493_ = v___x_1500_;
v___y_1494_ = v___y_1497_;
goto v___jp_1492_;
}
}
else
{
v___y_1493_ = v___x_1500_;
v___y_1494_ = v___y_1497_;
goto v___jp_1492_;
}
}
}
}
v___jp_1456_:
{
lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; uint8_t v_tag_1464_; 
v___x_1458_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__1));
v___x_1459_ = lean_string_append(v___x_1458_, v_depsFile_1453_);
lean_dec_ref(v_depsFile_1453_);
v___x_1460_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__2));
v___x_1461_ = lean_string_append(v___x_1459_, v___x_1460_);
v___x_1462_ = lean_string_append(v___x_1461_, v_a_1457_);
lean_dec_ref(v_a_1457_);
v___x_1463_ = lean_mk_io_user_error(v___x_1462_);
v_tag_1464_ = 1;
struct lean_results_1 _res = {v___x_1463_, v_tag_1464_};
return _res;
}
}
else
{
uint8_t v_tag_1508_; 
lean_dec_ref(v_depsFile_1453_);
lean_dec_ref(v_fname_1450_);
v_tag_1508_ = 1;
struct lean_results_1 _res = {v___y_1454_, v_tag_1508_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___boxed(lean_object* v_fname_1509_, lean_object* v_a_1510_){
_start:
{
lean_object* v_res_1511_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot(v_fname_1509_);
v_res_1511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1511_, 0, _res.v0);
}
return v_res_1511_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3(lean_object* v_a_1512_, lean_object* v___y_1513_, lean_object* v_inst_1514_, lean_object* v_a_1515_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___redArg(v_a_1512_, v___y_1513_, v_a_1515_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___boxed(lean_object* v_a_1519_, lean_object* v___y_1520_, lean_object* v_inst_1521_, lean_object* v_a_1522_, lean_object* v___y_1523_){
_start:
{
lean_object* v_res_1524_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3(v_a_1519_, v___y_1520_, v_inst_1521_, v_a_1522_);
v_res_1524_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1524_, 0, _res.v0);
}
lean_dec(v___y_1520_);
lean_dec_ref(v_a_1519_);
return v_res_1524_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4(lean_object* v_upperBound_1525_, lean_object* v_a_1526_, lean_object* v___y_1527_, lean_object* v_inst_1528_, lean_object* v_R_1529_, lean_object* v_a_1530_, lean_object* v_b_1531_, lean_object* v_c_1532_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg(v_upperBound_1525_, v_a_1526_, v___y_1527_, v_a_1530_, v_b_1531_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___boxed(lean_object* v_upperBound_1536_, lean_object* v_a_1537_, lean_object* v___y_1538_, lean_object* v_inst_1539_, lean_object* v_R_1540_, lean_object* v_a_1541_, lean_object* v_b_1542_, lean_object* v_c_1543_, lean_object* v___y_1544_){
_start:
{
lean_object* v_res_1545_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4(v_upperBound_1536_, v_a_1537_, v___y_1538_, v_inst_1539_, v_R_1540_, v_a_1541_, v_b_1542_, v_c_1543_);
v_res_1545_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1545_, 0, _res.v0);
}
lean_dec(v_upperBound_1536_);
return v_res_1545_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave_spec__0(lean_object* v_as_1546_, size_t v_sz_1547_, size_t v_i_1548_, lean_object* v_b_1549_){
_start:
{
uint8_t v___x_1551_; 
v___x_1551_ = lean_usize_dec_lt(v_i_1548_, v_sz_1547_);
if (v___x_1551_ == 0)
{
return v_b_1549_;
}
else
{
lean_object* v_a_1552_; lean_object* v_cancelTk_x3f_1553_; lean_object* v___x_1554_; 
v_a_1552_ = lean_array_uget_borrowed(v_as_1546_, v_i_1548_);
v_cancelTk_x3f_1553_ = lean_ctor_get(v_a_1552_, 2);
v___x_1554_ = lean_box(0);
if (lean_obj_tag(v_cancelTk_x3f_1553_) == 1)
{
lean_object* v_val_1561_; lean_object* v___x_1562_; 
v_val_1561_ = lean_ctor_get(v_cancelTk_x3f_1553_, 0);
v___x_1562_ = l_IO_CancelToken_set(v_val_1561_);
goto v___jp_1555_;
}
else
{
goto v___jp_1555_;
}
v___jp_1555_:
{
lean_object* v___x_1556_; lean_object* v___x_1557_; size_t v___x_1558_; size_t v___x_1559_; 
lean_inc(v_a_1552_);
v___x_1556_ = l_Lean_Language_SnapshotTask_get___redArg(v_a_1552_);
v___x_1557_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave(v___x_1556_);
lean_dec(v___x_1556_);
v___x_1558_ = ((size_t)1ULL);
v___x_1559_ = lean_usize_add(v_i_1548_, v___x_1558_);
v_i_1548_ = v___x_1559_;
v_b_1549_ = v___x_1554_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave(lean_object* v_s_1563_){
_start:
{
lean_object* v_children_1565_; lean_object* v___x_1566_; size_t v_sz_1567_; size_t v___x_1568_; lean_object* v___x_1569_; 
v_children_1565_ = lean_ctor_get(v_s_1563_, 1);
v___x_1566_ = lean_box(0);
v_sz_1567_ = lean_array_size(v_children_1565_);
v___x_1568_ = ((size_t)0ULL);
v___x_1569_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave_spec__0(v_children_1565_, v_sz_1567_, v___x_1568_, v___x_1566_);
return v___x_1566_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave___boxed(lean_object* v_s_1570_, lean_object* v_a_1571_){
_start:
{
lean_object* v_res_1572_; 
v_res_1572_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave(v_s_1570_);
lean_dec_ref(v_s_1570_);
return v_res_1572_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave_spec__0___boxed(lean_object* v_as_1573_, lean_object* v_sz_1574_, lean_object* v_i_1575_, lean_object* v_b_1576_, lean_object* v___y_1577_){
_start:
{
size_t v_sz_boxed_1578_; size_t v_i_boxed_1579_; lean_object* v_res_1580_; 
v_sz_boxed_1578_ = lean_unbox_usize(v_sz_1574_);
lean_dec(v_sz_1574_);
v_i_boxed_1579_ = lean_unbox_usize(v_i_1575_);
lean_dec(v_i_1575_);
v_res_1580_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave_spec__0(v_as_1573_, v_sz_boxed_1578_, v_i_boxed_1579_, v_b_1576_);
lean_dec_ref(v_as_1573_);
return v_res_1580_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_setMainModule(lean_object* v_snap_1581_, lean_object* v_m_1582_){
_start:
{
lean_object* v_result_x3f_1583_; 
v_result_x3f_1583_ = lean_ctor_get(v_snap_1581_, 4);
lean_inc(v_result_x3f_1583_);
if (lean_obj_tag(v_result_x3f_1583_) == 1)
{
lean_object* v_val_1584_; lean_object* v___x_1586_; uint8_t v_isShared_1587_; uint8_t v_isSharedCheck_1684_; 
v_val_1584_ = lean_ctor_get(v_result_x3f_1583_, 0);
v_isSharedCheck_1684_ = !lean_is_exclusive(v_result_x3f_1583_);
if (v_isSharedCheck_1684_ == 0)
{
v___x_1586_ = v_result_x3f_1583_;
v_isShared_1587_ = v_isSharedCheck_1684_;
goto v_resetjp_1585_;
}
else
{
lean_inc(v_val_1584_);
lean_dec(v_result_x3f_1583_);
v___x_1586_ = lean_box(0);
v_isShared_1587_ = v_isSharedCheck_1684_;
goto v_resetjp_1585_;
}
v_resetjp_1585_:
{
lean_object* v_toSnapshot_1588_; lean_object* v_metaSnap_1589_; lean_object* v_ictx_1590_; lean_object* v_stx_1591_; lean_object* v_parserState_1592_; lean_object* v_processedSnap_1593_; lean_object* v___x_1595_; uint8_t v_isShared_1596_; uint8_t v_isSharedCheck_1683_; 
v_toSnapshot_1588_ = lean_ctor_get(v_snap_1581_, 0);
v_metaSnap_1589_ = lean_ctor_get(v_snap_1581_, 1);
v_ictx_1590_ = lean_ctor_get(v_snap_1581_, 2);
v_stx_1591_ = lean_ctor_get(v_snap_1581_, 3);
v_parserState_1592_ = lean_ctor_get(v_val_1584_, 0);
v_processedSnap_1593_ = lean_ctor_get(v_val_1584_, 1);
v_isSharedCheck_1683_ = !lean_is_exclusive(v_val_1584_);
if (v_isSharedCheck_1683_ == 0)
{
v___x_1595_ = v_val_1584_;
v_isShared_1596_ = v_isSharedCheck_1683_;
goto v_resetjp_1594_;
}
else
{
lean_inc(v_processedSnap_1593_);
lean_inc(v_parserState_1592_);
lean_dec(v_val_1584_);
v___x_1595_ = lean_box(0);
v_isShared_1596_ = v_isSharedCheck_1683_;
goto v_resetjp_1594_;
}
v_resetjp_1594_:
{
lean_object* v_processed_1597_; lean_object* v_result_x3f_1598_; 
v_processed_1597_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_1593_);
v_result_x3f_1598_ = lean_ctor_get(v_processed_1597_, 2);
lean_inc(v_result_x3f_1598_);
if (lean_obj_tag(v_result_x3f_1598_) == 1)
{
lean_object* v_val_1599_; lean_object* v___x_1601_; uint8_t v_isShared_1602_; uint8_t v_isSharedCheck_1682_; 
v_val_1599_ = lean_ctor_get(v_result_x3f_1598_, 0);
v_isSharedCheck_1682_ = !lean_is_exclusive(v_result_x3f_1598_);
if (v_isSharedCheck_1682_ == 0)
{
v___x_1601_ = v_result_x3f_1598_;
v_isShared_1602_ = v_isSharedCheck_1682_;
goto v_resetjp_1600_;
}
else
{
lean_inc(v_val_1599_);
lean_dec(v_result_x3f_1598_);
v___x_1601_ = lean_box(0);
v_isShared_1602_ = v_isSharedCheck_1682_;
goto v_resetjp_1600_;
}
v_resetjp_1600_:
{
lean_object* v_cmdState_1603_; lean_object* v_toSnapshot_1604_; lean_object* v_metaSnap_1605_; lean_object* v___x_1607_; uint8_t v_isShared_1608_; uint8_t v_isSharedCheck_1680_; 
v_cmdState_1603_ = lean_ctor_get(v_val_1599_, 0);
lean_inc_ref(v_cmdState_1603_);
v_toSnapshot_1604_ = lean_ctor_get(v_processed_1597_, 0);
v_metaSnap_1605_ = lean_ctor_get(v_processed_1597_, 1);
v_isSharedCheck_1680_ = !lean_is_exclusive(v_processed_1597_);
if (v_isSharedCheck_1680_ == 0)
{
lean_object* v_unused_1681_; 
v_unused_1681_ = lean_ctor_get(v_processed_1597_, 2);
lean_dec(v_unused_1681_);
v___x_1607_ = v_processed_1597_;
v_isShared_1608_ = v_isSharedCheck_1680_;
goto v_resetjp_1606_;
}
else
{
lean_inc(v_metaSnap_1605_);
lean_inc(v_toSnapshot_1604_);
lean_dec(v_processed_1597_);
v___x_1607_ = lean_box(0);
v_isShared_1608_ = v_isSharedCheck_1680_;
goto v_resetjp_1606_;
}
v_resetjp_1606_:
{
lean_object* v_firstCmdSnap_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1678_; 
v_firstCmdSnap_1609_ = lean_ctor_get(v_val_1599_, 1);
v_isSharedCheck_1678_ = !lean_is_exclusive(v_val_1599_);
if (v_isSharedCheck_1678_ == 0)
{
lean_object* v_unused_1679_; 
v_unused_1679_ = lean_ctor_get(v_val_1599_, 0);
lean_dec(v_unused_1679_);
v___x_1611_ = v_val_1599_;
v_isShared_1612_ = v_isSharedCheck_1678_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_firstCmdSnap_1609_);
lean_dec(v_val_1599_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1678_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v_env_1613_; lean_object* v_messages_1614_; lean_object* v_scopes_1615_; lean_object* v_usedQuotCtxts_1616_; lean_object* v_nextMacroScope_1617_; lean_object* v_maxRecDepth_1618_; lean_object* v_ngen_1619_; lean_object* v_auxDeclNGen_1620_; lean_object* v_infoState_1621_; lean_object* v_traceState_1622_; lean_object* v_snapshotTasks_1623_; lean_object* v_prevLinterStates_1624_; lean_object* v_codeQualityEntryTasks_1625_; lean_object* v___x_1627_; uint8_t v_isShared_1628_; uint8_t v_isSharedCheck_1677_; 
v_env_1613_ = lean_ctor_get(v_cmdState_1603_, 0);
v_messages_1614_ = lean_ctor_get(v_cmdState_1603_, 1);
v_scopes_1615_ = lean_ctor_get(v_cmdState_1603_, 2);
v_usedQuotCtxts_1616_ = lean_ctor_get(v_cmdState_1603_, 3);
v_nextMacroScope_1617_ = lean_ctor_get(v_cmdState_1603_, 4);
v_maxRecDepth_1618_ = lean_ctor_get(v_cmdState_1603_, 5);
v_ngen_1619_ = lean_ctor_get(v_cmdState_1603_, 6);
v_auxDeclNGen_1620_ = lean_ctor_get(v_cmdState_1603_, 7);
v_infoState_1621_ = lean_ctor_get(v_cmdState_1603_, 8);
v_traceState_1622_ = lean_ctor_get(v_cmdState_1603_, 9);
v_snapshotTasks_1623_ = lean_ctor_get(v_cmdState_1603_, 10);
v_prevLinterStates_1624_ = lean_ctor_get(v_cmdState_1603_, 11);
v_codeQualityEntryTasks_1625_ = lean_ctor_get(v_cmdState_1603_, 12);
v_isSharedCheck_1677_ = !lean_is_exclusive(v_cmdState_1603_);
if (v_isSharedCheck_1677_ == 0)
{
v___x_1627_ = v_cmdState_1603_;
v_isShared_1628_ = v_isSharedCheck_1677_;
goto v_resetjp_1626_;
}
else
{
lean_inc(v_codeQualityEntryTasks_1625_);
lean_inc(v_prevLinterStates_1624_);
lean_inc(v_snapshotTasks_1623_);
lean_inc(v_traceState_1622_);
lean_inc(v_infoState_1621_);
lean_inc(v_auxDeclNGen_1620_);
lean_inc(v_ngen_1619_);
lean_inc(v_maxRecDepth_1618_);
lean_inc(v_nextMacroScope_1617_);
lean_inc(v_usedQuotCtxts_1616_);
lean_inc(v_scopes_1615_);
lean_inc(v_messages_1614_);
lean_inc(v_env_1613_);
lean_dec(v_cmdState_1603_);
v___x_1627_ = lean_box(0);
v_isShared_1628_ = v_isSharedCheck_1677_;
goto v_resetjp_1626_;
}
v_resetjp_1626_:
{
lean_object* v___x_1629_; lean_object* v_mainModule_1630_; uint8_t v___x_1631_; 
v___x_1629_ = l_Lean_Environment_header(v_env_1613_);
v_mainModule_1630_ = lean_ctor_get(v___x_1629_, 0);
lean_inc(v_mainModule_1630_);
lean_dec_ref(v___x_1629_);
v___x_1631_ = lean_name_eq(v_mainModule_1630_, v_m_1582_);
lean_dec(v_mainModule_1630_);
if (v___x_1631_ == 0)
{
lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1671_; 
lean_inc(v_stx_1591_);
lean_inc_ref(v_ictx_1590_);
lean_inc_ref(v_metaSnap_1589_);
lean_inc_ref(v_toSnapshot_1588_);
v_isSharedCheck_1671_ = !lean_is_exclusive(v_snap_1581_);
if (v_isSharedCheck_1671_ == 0)
{
lean_object* v_unused_1672_; lean_object* v_unused_1673_; lean_object* v_unused_1674_; lean_object* v_unused_1675_; lean_object* v_unused_1676_; 
v_unused_1672_ = lean_ctor_get(v_snap_1581_, 4);
lean_dec(v_unused_1672_);
v_unused_1673_ = lean_ctor_get(v_snap_1581_, 3);
lean_dec(v_unused_1673_);
v_unused_1674_ = lean_ctor_get(v_snap_1581_, 2);
lean_dec(v_unused_1674_);
v_unused_1675_ = lean_ctor_get(v_snap_1581_, 1);
lean_dec(v_unused_1675_);
v_unused_1676_ = lean_ctor_get(v_snap_1581_, 0);
lean_dec(v_unused_1676_);
v___x_1633_ = v_snap_1581_;
v_isShared_1634_ = v_isSharedCheck_1671_;
goto v_resetjp_1632_;
}
else
{
lean_dec(v_snap_1581_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1671_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v_idx_1635_; lean_object* v_parentIdxs_1636_; lean_object* v___x_1638_; uint8_t v_isShared_1639_; uint8_t v_isSharedCheck_1669_; 
v_idx_1635_ = lean_ctor_get(v_auxDeclNGen_1620_, 1);
v_parentIdxs_1636_ = lean_ctor_get(v_auxDeclNGen_1620_, 2);
v_isSharedCheck_1669_ = !lean_is_exclusive(v_auxDeclNGen_1620_);
if (v_isSharedCheck_1669_ == 0)
{
lean_object* v_unused_1670_; 
v_unused_1670_ = lean_ctor_get(v_auxDeclNGen_1620_, 0);
lean_dec(v_unused_1670_);
v___x_1638_ = v_auxDeclNGen_1620_;
v_isShared_1639_ = v_isSharedCheck_1669_;
goto v_resetjp_1637_;
}
else
{
lean_inc(v_parentIdxs_1636_);
lean_inc(v_idx_1635_);
lean_dec(v_auxDeclNGen_1620_);
v___x_1638_ = lean_box(0);
v_isShared_1639_ = v_isSharedCheck_1669_;
goto v_resetjp_1637_;
}
v_resetjp_1637_:
{
lean_object* v_newEnv_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1644_; 
v_newEnv_1640_ = l_Lean_Environment_setMainModule(v_env_1613_, v_m_1582_);
v___x_1641_ = lean_box(0);
v___x_1642_ = l_Lean_mkPrivateName(v_newEnv_1640_, v___x_1641_);
if (v_isShared_1639_ == 0)
{
lean_ctor_set(v___x_1638_, 0, v___x_1642_);
v___x_1644_ = v___x_1638_;
goto v_reusejp_1643_;
}
else
{
lean_object* v_reuseFailAlloc_1668_; 
v_reuseFailAlloc_1668_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1668_, 0, v___x_1642_);
lean_ctor_set(v_reuseFailAlloc_1668_, 1, v_idx_1635_);
lean_ctor_set(v_reuseFailAlloc_1668_, 2, v_parentIdxs_1636_);
v___x_1644_ = v_reuseFailAlloc_1668_;
goto v_reusejp_1643_;
}
v_reusejp_1643_:
{
lean_object* v_newCmdState_1646_; 
if (v_isShared_1628_ == 0)
{
lean_ctor_set(v___x_1627_, 7, v___x_1644_);
lean_ctor_set(v___x_1627_, 0, v_newEnv_1640_);
v_newCmdState_1646_ = v___x_1627_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1667_; 
v_reuseFailAlloc_1667_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_1667_, 0, v_newEnv_1640_);
lean_ctor_set(v_reuseFailAlloc_1667_, 1, v_messages_1614_);
lean_ctor_set(v_reuseFailAlloc_1667_, 2, v_scopes_1615_);
lean_ctor_set(v_reuseFailAlloc_1667_, 3, v_usedQuotCtxts_1616_);
lean_ctor_set(v_reuseFailAlloc_1667_, 4, v_nextMacroScope_1617_);
lean_ctor_set(v_reuseFailAlloc_1667_, 5, v_maxRecDepth_1618_);
lean_ctor_set(v_reuseFailAlloc_1667_, 6, v_ngen_1619_);
lean_ctor_set(v_reuseFailAlloc_1667_, 7, v___x_1644_);
lean_ctor_set(v_reuseFailAlloc_1667_, 8, v_infoState_1621_);
lean_ctor_set(v_reuseFailAlloc_1667_, 9, v_traceState_1622_);
lean_ctor_set(v_reuseFailAlloc_1667_, 10, v_snapshotTasks_1623_);
lean_ctor_set(v_reuseFailAlloc_1667_, 11, v_prevLinterStates_1624_);
lean_ctor_set(v_reuseFailAlloc_1667_, 12, v_codeQualityEntryTasks_1625_);
v_newCmdState_1646_ = v_reuseFailAlloc_1667_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
lean_object* v___x_1648_; 
if (v_isShared_1612_ == 0)
{
lean_ctor_set(v___x_1611_, 0, v_newCmdState_1646_);
v___x_1648_ = v___x_1611_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v_newCmdState_1646_);
lean_ctor_set(v_reuseFailAlloc_1666_, 1, v_firstCmdSnap_1609_);
v___x_1648_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
lean_object* v___x_1650_; 
if (v_isShared_1602_ == 0)
{
lean_ctor_set(v___x_1601_, 0, v___x_1648_);
v___x_1650_ = v___x_1601_;
goto v_reusejp_1649_;
}
else
{
lean_object* v_reuseFailAlloc_1665_; 
v_reuseFailAlloc_1665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1665_, 0, v___x_1648_);
v___x_1650_ = v_reuseFailAlloc_1665_;
goto v_reusejp_1649_;
}
v_reusejp_1649_:
{
lean_object* v_newProcessed_1652_; 
if (v_isShared_1608_ == 0)
{
lean_ctor_set(v___x_1607_, 2, v___x_1650_);
v_newProcessed_1652_ = v___x_1607_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1664_; 
v_reuseFailAlloc_1664_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1664_, 0, v_toSnapshot_1604_);
lean_ctor_set(v_reuseFailAlloc_1664_, 1, v_metaSnap_1605_);
lean_ctor_set(v_reuseFailAlloc_1664_, 2, v___x_1650_);
v_newProcessed_1652_ = v_reuseFailAlloc_1664_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1656_; 
v___x_1653_ = lean_box(0);
v___x_1654_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_1653_, v_newProcessed_1652_);
if (v_isShared_1596_ == 0)
{
lean_ctor_set(v___x_1595_, 1, v___x_1654_);
v___x_1656_ = v___x_1595_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v_parserState_1592_);
lean_ctor_set(v_reuseFailAlloc_1663_, 1, v___x_1654_);
v___x_1656_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
lean_object* v___x_1658_; 
if (v_isShared_1587_ == 0)
{
lean_ctor_set(v___x_1586_, 0, v___x_1656_);
v___x_1658_ = v___x_1586_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v___x_1656_);
v___x_1658_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
lean_object* v___x_1660_; 
if (v_isShared_1634_ == 0)
{
lean_ctor_set(v___x_1633_, 4, v___x_1658_);
v___x_1660_ = v___x_1633_;
goto v_reusejp_1659_;
}
else
{
lean_object* v_reuseFailAlloc_1661_; 
v_reuseFailAlloc_1661_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1661_, 0, v_toSnapshot_1588_);
lean_ctor_set(v_reuseFailAlloc_1661_, 1, v_metaSnap_1589_);
lean_ctor_set(v_reuseFailAlloc_1661_, 2, v_ictx_1590_);
lean_ctor_set(v_reuseFailAlloc_1661_, 3, v_stx_1591_);
lean_ctor_set(v_reuseFailAlloc_1661_, 4, v___x_1658_);
v___x_1660_ = v_reuseFailAlloc_1661_;
goto v_reusejp_1659_;
}
v_reusejp_1659_:
{
return v___x_1660_;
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
}
else
{
lean_del_object(v___x_1627_);
lean_dec_ref(v_codeQualityEntryTasks_1625_);
lean_dec(v_prevLinterStates_1624_);
lean_dec_ref(v_snapshotTasks_1623_);
lean_dec_ref(v_traceState_1622_);
lean_dec_ref(v_infoState_1621_);
lean_dec_ref(v_auxDeclNGen_1620_);
lean_dec_ref(v_ngen_1619_);
lean_dec(v_maxRecDepth_1618_);
lean_dec(v_nextMacroScope_1617_);
lean_dec(v_usedQuotCtxts_1616_);
lean_dec(v_scopes_1615_);
lean_dec_ref(v_messages_1614_);
lean_dec_ref(v_env_1613_);
lean_del_object(v___x_1611_);
lean_dec_ref(v_firstCmdSnap_1609_);
lean_del_object(v___x_1607_);
lean_dec_ref(v_metaSnap_1605_);
lean_dec_ref(v_toSnapshot_1604_);
lean_del_object(v___x_1601_);
lean_del_object(v___x_1595_);
lean_dec_ref(v_parserState_1592_);
lean_del_object(v___x_1586_);
lean_dec(v_m_1582_);
return v_snap_1581_;
}
}
}
}
}
}
else
{
lean_dec(v_result_x3f_1598_);
lean_dec(v_processed_1597_);
lean_del_object(v___x_1595_);
lean_dec_ref(v_parserState_1592_);
lean_del_object(v___x_1586_);
lean_dec(v_m_1582_);
return v_snap_1581_;
}
}
}
}
else
{
lean_dec(v_result_x3f_1583_);
lean_dec(v_m_1582_);
return v_snap_1581_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Frontend_0__Lean_Elab_adoptHeaderSyntax(lean_object* v_snap_1685_, lean_object* v_inputCtx_1686_){
_start:
{
lean_object* v_result_x3f_1688_; 
v_result_x3f_1688_ = lean_ctor_get(v_snap_1685_, 4);
if (lean_obj_tag(v_result_x3f_1688_) == 1)
{
lean_object* v_val_1689_; lean_object* v_toSnapshot_1690_; lean_object* v_metaSnap_1691_; lean_object* v_ictx_1692_; lean_object* v_stx_1693_; lean_object* v_processedSnap_1694_; lean_object* v_processed_1695_; lean_object* v_result_x3f_1696_; 
v_val_1689_ = lean_ctor_get(v_result_x3f_1688_, 0);
v_toSnapshot_1690_ = lean_ctor_get(v_snap_1685_, 0);
v_metaSnap_1691_ = lean_ctor_get(v_snap_1685_, 1);
v_ictx_1692_ = lean_ctor_get(v_snap_1685_, 2);
v_stx_1693_ = lean_ctor_get(v_snap_1685_, 3);
v_processedSnap_1694_ = lean_ctor_get(v_val_1689_, 1);
lean_inc_ref(v_processedSnap_1694_);
v_processed_1695_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_1694_);
v_result_x3f_1696_ = lean_ctor_get(v_processed_1695_, 2);
if (!lean_is_scalar(v_result_x3f_1696_))
{
lean_object* v_toSnapshot_1698_; lean_object* v_diagnostics_1699_; lean_object* v_msgLog_1700_; lean_object* v___x_1701_; uint8_t v___x_1702_; 
v_toSnapshot_1698_ = lean_ctor_get(v_processed_1695_, 0);
lean_inc_ref(v_toSnapshot_1698_);
lean_dec(v_processed_1695_);
v_diagnostics_1699_ = lean_ctor_get(v_toSnapshot_1698_, 1);
lean_inc_ref(v_diagnostics_1699_);
lean_dec_ref(v_toSnapshot_1698_);
v_msgLog_1700_ = lean_ctor_get(v_diagnostics_1699_, 0);
lean_inc_ref(v_msgLog_1700_);
lean_dec_ref(v_diagnostics_1699_);
v___x_1701_ = l_Lean_MessageLog_reportedPlusUnreported(v_msgLog_1700_);
v___x_1702_ = l_Lean_PersistentArray_isEmpty___redArg(v___x_1701_);
lean_dec_ref(v___x_1701_);
if (v___x_1702_ == 0)
{
uint8_t v_tag_1703_; 
lean_dec_ref(v_inputCtx_1686_);
v_tag_1703_ = 0;
struct lean_results_1 _res = {v_snap_1685_, v_tag_1703_};
return _res;
}
else
{
lean_object* v___x_1704_; lean_object* v___y_1705_; uint8_t v___y_1706_; 
v___x_1704_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Parser_parseHeader(v_inputCtx_1686_, v___x_1704_);
v___y_1705_ = _res.v0;
v___y_1706_ = _res.v1;
}
if (v___y_1706_ == 0)
{
lean_object* v_snd_1707_; lean_object* v_fst_1708_; lean_object* v_snd_1709_; uint8_t v___x_1710_; 
v_snd_1707_ = lean_ctor_get(v___y_1705_, 1);
lean_inc(v_snd_1707_);
v_fst_1708_ = lean_ctor_get(v___y_1705_, 0);
lean_inc(v_fst_1708_);
lean_dec(v___y_1705_);
v_snd_1709_ = lean_ctor_get(v_snd_1707_, 1);
lean_inc(v_snd_1709_);
lean_dec(v_snd_1707_);
v___x_1710_ = l_Lean_MessageLog_hasErrors(v_snd_1709_);
lean_dec(v_snd_1709_);
if (v___x_1710_ == 0)
{
lean_object* v___x_1711_; lean_object* v___x_1712_; uint8_t v___x_1713_; 
v___x_1711_ = l_Lean_Syntax_unsetTrailing(v_fst_1708_);
lean_inc(v_stx_1693_);
v___x_1712_ = l_Lean_Syntax_unsetTrailing(v_stx_1693_);
lean_inc(v___x_1711_);
v___x_1713_ = l_Lean_Syntax_eqWithInfo(v___x_1711_, v___x_1712_);
if (v___x_1713_ == 0)
{
uint8_t v___x_1714_; 
v___x_1714_ = l_Lean_Syntax_structEq(v___x_1711_, v_stx_1693_);
if (v___x_1714_ == 0)
{
uint8_t v_tag_1715_; 
lean_dec(v___x_1711_);
v_tag_1715_ = 0;
struct lean_results_1 _res = {v_snap_1685_, v_tag_1715_};
return _res;
}
else
{
lean_object* v___x_1717_; uint8_t v_isShared_1718_; uint8_t v_isSharedCheck_1724_; 
lean_inc_ref(v_ictx_1692_);
lean_inc_ref(v_metaSnap_1691_);
lean_inc_ref(v_toSnapshot_1690_);
lean_inc_ref(v_result_x3f_1688_);
v_isSharedCheck_1724_ = !lean_is_exclusive(v_snap_1685_);
if (v_isSharedCheck_1724_ == 0)
{
lean_object* v_unused_1725_; lean_object* v_unused_1726_; lean_object* v_unused_1727_; lean_object* v_unused_1728_; lean_object* v_unused_1729_; 
v_unused_1725_ = lean_ctor_get(v_snap_1685_, 4);
lean_dec(v_unused_1725_);
v_unused_1726_ = lean_ctor_get(v_snap_1685_, 3);
lean_dec(v_unused_1726_);
v_unused_1727_ = lean_ctor_get(v_snap_1685_, 2);
lean_dec(v_unused_1727_);
v_unused_1728_ = lean_ctor_get(v_snap_1685_, 1);
lean_dec(v_unused_1728_);
v_unused_1729_ = lean_ctor_get(v_snap_1685_, 0);
lean_dec(v_unused_1729_);
v___x_1717_ = v_snap_1685_;
v_isShared_1718_ = v_isSharedCheck_1724_;
goto v_resetjp_1716_;
}
else
{
lean_dec(v_snap_1685_);
v___x_1717_ = lean_box(0);
v_isShared_1718_ = v_isSharedCheck_1724_;
goto v_resetjp_1716_;
}
v_resetjp_1716_:
{
lean_object* v___x_1720_; 
if (v_isShared_1718_ == 0)
{
lean_ctor_set(v___x_1717_, 3, v___x_1711_);
v___x_1720_ = v___x_1717_;
goto v_reusejp_1719_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v_toSnapshot_1690_);
lean_ctor_set(v_reuseFailAlloc_1723_, 1, v_metaSnap_1691_);
lean_ctor_set(v_reuseFailAlloc_1723_, 2, v_ictx_1692_);
lean_ctor_set(v_reuseFailAlloc_1723_, 3, v___x_1711_);
lean_ctor_set(v_reuseFailAlloc_1723_, 4, v_result_x3f_1688_);
v___x_1720_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1719_;
}
v_reusejp_1719_:
{
lean_object* v___x_1721_; uint8_t v_tag_1722_; 
v___x_1721_ = l_Lean_Language_Lean_truncateToHeader(v___x_1720_);
v_tag_1722_ = 0;
struct lean_results_1 _res = {v___x_1721_, v_tag_1722_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1730_; 
lean_dec(v___x_1711_);
v_tag_1730_ = 0;
struct lean_results_1 _res = {v_snap_1685_, v_tag_1730_};
return _res;
}
}
else
{
uint8_t v_tag_1731_; 
lean_dec(v_fst_1708_);
v_tag_1731_ = 0;
struct lean_results_1 _res = {v_snap_1685_, v_tag_1731_};
return _res;
}
}
else
{
uint8_t v_tag_1732_; 
lean_dec_ref(v_snap_1685_);
v_tag_1732_ = 1;
struct lean_results_1 _res = {v___y_1705_, v_tag_1732_};
return _res;
}
}
}
else
{
uint8_t v_tag_1697_; 
lean_dec(v_processed_1695_);
lean_dec_ref(v_inputCtx_1686_);
v_tag_1697_ = 0;
struct lean_results_1 _res = {v_snap_1685_, v_tag_1697_};
return _res;
}
}
else
{
uint8_t v_tag_1733_; 
lean_dec_ref(v_inputCtx_1686_);
v_tag_1733_ = 0;
struct lean_results_1 _res = {v_snap_1685_, v_tag_1733_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_adoptHeaderSyntax___boxed(lean_object* v_snap_1734_, lean_object* v_inputCtx_1735_, lean_object* v_a_1736_){
_start:
{
lean_object* v_res_1737_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Frontend_0__Lean_Elab_adoptHeaderSyntax(v_snap_1734_, v_inputCtx_1735_);
v_res_1737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1737_, 0, _res.v0);
}
return v_res_1737_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__3(lean_object* v_incrFile_1738_){
_start:
{
return l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot(v_incrFile_1738_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__3___boxed(lean_object* v_incrFile_1742_, lean_object* v_a_1743_){
_start:
{
lean_object* v_res_1744_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__3(v_incrFile_1742_);
v_res_1744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1744_, 0, _res.v0);
}
return v_res_1744_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__6(lean_object* v_opts_1745_, lean_object* v_incr_1746_, lean_object* v_res_1747_){
_start:
{
lean_object* v_cmdState_1749_; lean_object* v_env_1750_; lean_object* v_initModIdxs_1751_; 
v_cmdState_1749_ = lean_ctor_get(v_res_1747_, 0);
v_env_1750_ = lean_ctor_get(v_cmdState_1749_, 0);
v_initModIdxs_1751_ = lean_ctor_get(v_incr_1746_, 1);
return l_Lean_runInitAttrsForModules(v_env_1750_, v_initModIdxs_1751_, v_opts_1745_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__6___boxed(lean_object* v_opts_1754_, lean_object* v_incr_1755_, lean_object* v_res_1756_, lean_object* v_a_1757_){
_start:
{
lean_object* v_res_1758_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__6(v_opts_1754_, v_incr_1755_, v_res_1756_);
v_res_1758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1758_, 0, _res.v0);
}
lean_dec_ref(v_res_1756_);
lean_dec_ref(v_incr_1755_);
lean_dec_ref(v_opts_1754_);
return v_res_1758_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__9(){
_start:
{
lean_object* v___x_1760_; 
v___x_1760_ = lean_enable_initializer_execution();
return v___x_1760_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__9___boxed(lean_object* v_a_1761_){
_start:
{
lean_object* v_res_1762_; 
v_res_1762_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__9();
return v_res_1762_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12(lean_object* v_env_1766_, lean_object* v_incrFile_1767_, lean_object* v_toSave_1768_){
_start:
{
lean_object* v___x_1770_; lean_object* v_regions_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; uint8_t v___x_1774_; lean_object* v___x_1775_; 
v___x_1770_ = l_Lean_Environment_header(v_env_1766_);
v_regions_1771_ = lean_ctor_get(v___x_1770_, 2);
lean_inc_ref(v_regions_1771_);
lean_dec_ref(v___x_1770_);
v___x_1772_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__1));
v___x_1773_ = lean_box(0);
v___x_1774_ = 1;
v___x_1775_ = lean_compacted_region_save(v_incrFile_1767_, v___x_1772_, v_toSave_1768_, v_regions_1771_, v___x_1773_, v___x_1774_);
lean_dec_ref(v_regions_1771_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1775_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1775_);
lean_dec_ref(v___x_1775_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___boxed(lean_object* v_env_1776_, lean_object* v_incrFile_1777_, lean_object* v_toSave_1778_, lean_object* v_a_1779_){
_start:
{
lean_object* v_res_1780_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12(v_env_1776_, v_incrFile_1777_, v_toSave_1778_);
v_res_1780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1780_, 0, _res.v0);
}
lean_dec_ref(v_toSave_1778_);
lean_dec_ref(v_incrFile_1777_);
lean_dec_ref(v_env_1776_);
return v_res_1780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_Elab_runFrontend_spec__4(lean_object* v_opts_1781_, lean_object* v_opt_1782_){
_start:
{
lean_object* v_name_1783_; lean_object* v_map_1784_; lean_object* v___x_1785_; 
v_name_1783_ = lean_ctor_get(v_opt_1782_, 0);
v_map_1784_ = lean_ctor_get(v_opts_1781_, 0);
v___x_1785_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1784_, v_name_1783_);
if (!lean_is_scalar(v___x_1785_))
{
lean_object* v_val_1787_; lean_object* v___x_1789_; uint8_t v_isShared_1790_; uint8_t v_isSharedCheck_1796_; 
v_val_1787_ = lean_ctor_get(v___x_1785_, 0);
v_isSharedCheck_1796_ = !lean_is_exclusive(v___x_1785_);
if (v_isSharedCheck_1796_ == 0)
{
v___x_1789_ = v___x_1785_;
v_isShared_1790_ = v_isSharedCheck_1796_;
goto v_resetjp_1788_;
}
else
{
lean_inc(v_val_1787_);
lean_dec(v___x_1785_);
v___x_1789_ = lean_box(0);
v_isShared_1790_ = v_isSharedCheck_1796_;
goto v_resetjp_1788_;
}
v_resetjp_1788_:
{
if (lean_obj_tag(v_val_1787_) == 0)
{
lean_object* v_v_1791_; lean_object* v___x_1793_; 
v_v_1791_ = lean_ctor_get(v_val_1787_, 0);
lean_inc_ref(v_v_1791_);
lean_dec_ref_known(v_val_1787_, 1);
if (v_isShared_1790_ == 0)
{
lean_ctor_set(v___x_1789_, 0, v_v_1791_);
v___x_1793_ = v___x_1789_;
goto v_reusejp_1792_;
}
else
{
lean_object* v_reuseFailAlloc_1794_; 
v_reuseFailAlloc_1794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1794_, 0, v_v_1791_);
v___x_1793_ = v_reuseFailAlloc_1794_;
goto v_reusejp_1792_;
}
v_reusejp_1792_:
{
return v___x_1793_;
}
}
else
{
lean_object* v___x_1795_; 
lean_del_object(v___x_1789_);
lean_dec(v_val_1787_);
v___x_1795_ = lean_box(0);
return v___x_1795_;
}
}
}
else
{
lean_object* v___x_1786_; 
v___x_1786_ = lean_box(0);
return v___x_1786_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_Elab_runFrontend_spec__4___boxed(lean_object* v_opts_1797_, lean_object* v_opt_1798_){
_start:
{
lean_object* v_res_1799_; 
v_res_1799_ = l_Lean_Option_get_x3f___at___00Lean_Elab_runFrontend_spec__4(v_opts_1797_, v_opt_1798_);
lean_dec_ref(v_opt_1798_);
lean_dec_ref(v_opts_1797_);
return v_res_1799_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_runFrontend_spec__6(lean_object* v_opts_1800_, lean_object* v_opt_1801_){
_start:
{
lean_object* v_name_1802_; lean_object* v_defValue_1803_; lean_object* v_map_1804_; lean_object* v___x_1805_; 
v_name_1802_ = lean_ctor_get(v_opt_1801_, 0);
v_defValue_1803_ = lean_ctor_get(v_opt_1801_, 1);
v_map_1804_ = lean_ctor_get(v_opts_1800_, 0);
v___x_1805_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1804_, v_name_1802_);
if (!lean_is_scalar(v___x_1805_))
{
lean_object* v_val_1807_; 
v_val_1807_ = lean_ctor_get(v___x_1805_, 0);
lean_inc(v_val_1807_);
lean_dec_ref_known(v___x_1805_, 1);
if (lean_obj_tag(v_val_1807_) == 1)
{
uint8_t v_v_1808_; 
v_v_1808_ = lean_ctor_get_uint8(v_val_1807_, 0);
lean_dec_ref_known(v_val_1807_, 0);
return v_v_1808_;
}
else
{
uint8_t v___x_1809_; 
lean_dec(v_val_1807_);
v___x_1809_ = lean_unbox(v_defValue_1803_);
return v___x_1809_;
}
}
else
{
uint8_t v___x_1806_; 
v___x_1806_ = lean_unbox(v_defValue_1803_);
return v___x_1806_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_runFrontend_spec__6___boxed(lean_object* v_opts_1810_, lean_object* v_opt_1811_){
_start:
{
uint8_t v_res_1812_; lean_object* v_r_1813_; 
v_res_1812_ = l_Lean_Option_get___at___00Lean_Elab_runFrontend_spec__6(v_opts_1810_, v_opt_1811_);
lean_dec_ref(v_opt_1811_);
lean_dec_ref(v_opts_1810_);
v_r_1813_ = lean_box(v_res_1812_);
return v_r_1813_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__0(lean_object* v_x1_1814_, lean_object* v_x2_1815_){
_start:
{
lean_object* v_elabSnap_1816_; lean_object* v_resultSnap_1817_; lean_object* v___x_1818_; lean_object* v_codeQualityEntryTasks_1819_; lean_object* v___x_1820_; 
v_elabSnap_1816_ = lean_ctor_get(v_x2_1815_, 3);
lean_inc_ref(v_elabSnap_1816_);
lean_dec_ref(v_x2_1815_);
v_resultSnap_1817_ = lean_ctor_get(v_elabSnap_1816_, 2);
lean_inc_ref(v_resultSnap_1817_);
lean_dec_ref(v_elabSnap_1816_);
v___x_1818_ = l_Lean_Language_SnapshotTask_get___redArg(v_resultSnap_1817_);
v_codeQualityEntryTasks_1819_ = lean_ctor_get(v___x_1818_, 2);
lean_inc_ref(v_codeQualityEntryTasks_1819_);
lean_dec(v___x_1818_);
v___x_1820_ = l_Array_append___redArg(v_x1_1814_, v_codeQualityEntryTasks_1819_);
lean_dec_ref(v_codeQualityEntryTasks_1819_);
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__1(lean_object* v_x_1821_, lean_object* v_x_1822_, lean_object* v_hOpt_1823_){
_start:
{
lean_inc_ref(v_hOpt_1823_);
return v_hOpt_1823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__1___boxed(lean_object* v_x_1824_, lean_object* v_x_1825_, lean_object* v_hOpt_1826_){
_start:
{
lean_object* v_res_1827_; 
v_res_1827_ = l_Lean_Elab_runFrontend___lam__1(v_x_1824_, v_x_1825_, v_hOpt_1826_);
lean_dec_ref(v_hOpt_1826_);
lean_dec_ref(v_x_1825_);
lean_dec(v_x_1824_);
return v_res_1827_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8_spec__11(size_t v_sz_1828_, size_t v_i_1829_, lean_object* v_bs_1830_){
_start:
{
uint8_t v___x_1831_; 
v___x_1831_ = lean_usize_dec_lt(v_i_1829_, v_sz_1828_);
if (v___x_1831_ == 0)
{
return v_bs_1830_;
}
else
{
lean_object* v_v_1832_; lean_object* v___x_1833_; lean_object* v_bs_x27_1834_; lean_object* v___x_1835_; size_t v___x_1836_; size_t v___x_1837_; lean_object* v___x_1838_; 
v_v_1832_ = lean_array_uget(v_bs_1830_, v_i_1829_);
v___x_1833_ = lean_unsigned_to_nat(0u);
v_bs_x27_1834_ = lean_array_uset(v_bs_1830_, v_i_1829_, v___x_1833_);
v___x_1835_ = l_Lean_instToJsonModuleArtifacts_toJson(v_v_1832_);
v___x_1836_ = ((size_t)1ULL);
v___x_1837_ = lean_usize_add(v_i_1829_, v___x_1836_);
v___x_1838_ = lean_array_uset(v_bs_x27_1834_, v_i_1829_, v___x_1835_);
v_i_1829_ = v___x_1837_;
v_bs_1830_ = v___x_1838_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8_spec__11___boxed(lean_object* v_sz_1840_, lean_object* v_i_1841_, lean_object* v_bs_1842_){
_start:
{
size_t v_sz_boxed_1843_; size_t v_i_boxed_1844_; lean_object* v_res_1845_; 
v_sz_boxed_1843_ = lean_unbox_usize(v_sz_1840_);
lean_dec(v_sz_1840_);
v_i_boxed_1844_ = lean_unbox_usize(v_i_1841_);
lean_dec(v_i_1841_);
v_res_1845_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8_spec__11(v_sz_boxed_1843_, v_i_boxed_1844_, v_bs_1842_);
return v_res_1845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8(lean_object* v_a_1846_){
_start:
{
size_t v_sz_1847_; size_t v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; 
v_sz_1847_ = lean_array_size(v_a_1846_);
v___x_1848_ = ((size_t)0ULL);
v___x_1849_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8_spec__11(v_sz_1847_, v___x_1848_, v_a_1846_);
v___x_1850_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1850_, 0, v___x_1849_);
return v___x_1850_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runFrontend___lam__2(lean_object* v_a_1851_, uint8_t v___x_1852_, lean_object* v_incrFile_1853_, lean_object* v_snapToSave_1854_){
_start:
{
lean_object* v___x_1856_; lean_object* v_regions_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; 
v___x_1856_ = l_Lean_Environment_header(v_a_1851_);
v_regions_1857_ = lean_ctor_get(v___x_1856_, 2);
lean_inc_ref(v_regions_1857_);
lean_dec_ref(v___x_1856_);
v___x_1858_ = l_Lean_getRegularInitAttrModIdxs(v_a_1851_);
v___x_1859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1859_, 0, v_snapToSave_1854_);
lean_ctor_set(v___x_1859_, 1, v___x_1858_);
v___x_1860_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__1));
v___x_1861_ = lean_box(0);
v___x_1862_ = lean_compacted_region_save(v_incrFile_1853_, v___x_1860_, v___x_1859_, v_regions_1857_, v___x_1861_, v___x_1852_);
lean_dec_ref_known(v___x_1859_, 2);
if (lean_ptr_tag(v___x_1862_) == 0)
{
lean_object* v_a_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___y_1869_; uint8_t v___y_1870_; 
v_a_1863_ = lean_ctor_get(v___x_1862_, 0);
lean_inc(v_a_1863_);
lean_dec_ref_known(v___x_1862_, 1);
v___x_1864_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts(v_regions_1857_);
lean_dec_ref(v_regions_1857_);
v___x_1865_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__0));
v___x_1866_ = l_System_FilePath_addExtension(v_incrFile_1853_, v___x_1865_);
v___x_1867_ = l_Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8(v___x_1864_);
v___x_1868_ = l_Lean_Json_compress(v___x_1867_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___x_1866_, v___x_1868_);
v___y_1869_ = _res.v0;
v___y_1870_ = _res.v1;
}
lean_dec_ref(v___x_1868_);
lean_dec_ref(v___x_1866_);
if (v___y_1870_ == 0)
{
lean_object* v___x_1871_; uint8_t v_tag_1872_; 
lean_dec(v___y_1869_);
v___x_1871_ = lean_runtime_forget(v_a_1863_);
v_tag_1872_ = 0;
struct lean_results_1 _res = {v___x_1871_, v_tag_1872_};
return _res;
}
else
{
lean_dec(v_a_1863_);
struct lean_results_1 _res = {v___y_1869_, v___y_1870_};
return _res;
}
}
else
{
lean_object* v_a_1873_; uint8_t v_tag_1874_; 
lean_dec_ref(v_regions_1857_);
lean_dec_ref(v_incrFile_1853_);
v_a_1873_ = lean_ctor_get(v___x_1862_, 0);
lean_inc(v_a_1873_);
lean_dec_ref_known(v___x_1862_, 1);
v_tag_1874_ = 1;
struct lean_results_1 _res = {v_a_1873_, v_tag_1874_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__2___boxed(lean_object* v_a_1875_, lean_object* v___x_1876_, lean_object* v_incrFile_1877_, lean_object* v_snapToSave_1878_, lean_object* v___y_1879_){
_start:
{
uint8_t v___x_6350__boxed_1880_; lean_object* v_res_1881_; 
v___x_6350__boxed_1880_ = lean_unbox(v___x_1876_);
{
struct lean_results_1 _res = l_Lean_Elab_runFrontend___lam__2(v_a_1875_, v___x_6350__boxed_1880_, v_incrFile_1877_, v_snapToSave_1878_);
v_res_1881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1881_, 0, _res.v0);
}
lean_dec_ref(v_a_1875_);
return v_res_1881_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runFrontend___lam__3(lean_object* v_fileMap_1882_, lean_object* v_a_1883_, lean_object* v___x_1884_, lean_object* v_opts_1885_, lean_object* v_val_1886_, uint8_t v___x_1887_, uint8_t v_a_1888_){
_start:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; uint8_t v___x_1892_; 
v___x_1890_ = l_Lean_Linter_recordLints(v_fileMap_1882_, v_a_1883_, v___x_1884_);
v___x_1891_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_1892_ = l_Lean_Option_get___at___00Lean_Elab_runFrontend_spec__6(v_opts_1885_, v___x_1891_);
if (v___x_1892_ == 0)
{
return l_Lean_writeModule(v___x_1890_, v_val_1886_, v___x_1887_);
}
else
{
return l_Lean_writeModule(v___x_1890_, v_val_1886_, v_a_1888_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__3___boxed(lean_object* v_fileMap_1897_, lean_object* v_a_1898_, lean_object* v___x_1899_, lean_object* v_opts_1900_, lean_object* v_val_1901_, lean_object* v___x_1902_, lean_object* v_a_1903_, lean_object* v___y_1904_){
_start:
{
uint8_t v___x_6402__boxed_1905_; uint8_t v_a_6403__boxed_1906_; lean_object* v_res_1907_; 
v___x_6402__boxed_1905_ = lean_unbox(v___x_1902_);
v_a_6403__boxed_1906_ = lean_unbox(v_a_1903_);
{
struct lean_results_1 _res = l_Lean_Elab_runFrontend___lam__3(v_fileMap_1897_, v_a_1898_, v___x_1899_, v_opts_1900_, v_val_1901_, v___x_6402__boxed_1905_, v_a_6403__boxed_1906_);
v_res_1907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1907_, 0, _res.v0);
}
lean_dec_ref(v_opts_1900_);
lean_dec_ref(v___x_1899_);
lean_dec_ref(v_fileMap_1897_);
return v_res_1907_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__1(lean_object* v_as_1908_, size_t v_i_1909_, size_t v_stop_1910_, lean_object* v_b_1911_){
_start:
{
uint8_t v___x_1913_; 
v___x_1913_ = lean_usize_dec_eq(v_i_1909_, v_stop_1910_);
if (v___x_1913_ == 0)
{
lean_object* v___x_1914_; lean_object* v___x_1915_; 
v___x_1914_ = lean_array_uget_borrowed(v_as_1908_, v_i_1909_);
lean_inc(v___x_1914_);
v___x_1915_ = lean_load_dynlib(v___x_1914_);
if (lean_ptr_tag(v___x_1915_) == 0)
{
lean_object* v_a_1916_; size_t v___x_1917_; size_t v___x_1918_; 
v_a_1916_ = lean_ctor_get(v___x_1915_, 0);
lean_inc(v_a_1916_);
lean_dec_ref_known(v___x_1915_, 1);
v___x_1917_ = ((size_t)1ULL);
v___x_1918_ = lean_usize_add(v_i_1909_, v___x_1917_);
v_i_1909_ = v___x_1918_;
v_b_1911_ = v_a_1916_;
goto _start;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1915_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1915_);
lean_dec_ref(v___x_1915_);
return _res;
}
}
else
{
uint8_t v_tag_1921_; 
v_tag_1921_ = 0;
struct lean_results_1 _res = {v_b_1911_, v_tag_1921_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__1___boxed(lean_object* v_as_1922_, lean_object* v_i_1923_, lean_object* v_stop_1924_, lean_object* v_b_1925_, lean_object* v___y_1926_){
_start:
{
size_t v_i_boxed_1927_; size_t v_stop_boxed_1928_; lean_object* v_res_1929_; 
v_i_boxed_1927_ = lean_unbox_usize(v_i_1923_);
lean_dec(v_i_1923_);
v_stop_boxed_1928_ = lean_unbox_usize(v_stop_1924_);
lean_dec(v_stop_1924_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__1(v_as_1922_, v_i_boxed_1927_, v_stop_boxed_1928_, v_b_1925_);
v_res_1929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1929_, 0, _res.v0);
}
lean_dec_ref(v_as_1922_);
return v_res_1929_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runFrontend___lam__4(lean_object* v_setup_x3f_1930_, lean_object* v___f_1931_, lean_object* v___x_1932_, lean_object* v_plugins_1933_, uint32_t v_trustLevel_1934_, uint8_t v___x_1935_, lean_object* v_mainModuleName_1936_, lean_object* v_stx_1937_, lean_object* v___y_1938_){
_start:
{
lean_object* v___y_1941_; uint8_t v___y_1942_; lean_object* v___y_1943_; lean_object* v___y_1944_; lean_object* v___y_1945_; lean_object* v___y_1946_; lean_object* v___y_1947_; 
if (lean_obj_tag(v_setup_x3f_1930_) == 1)
{
lean_object* v_val_1954_; lean_object* v_name_1955_; lean_object* v_package_x3f_1956_; uint8_t v_isModule_1957_; lean_object* v_imports_x3f_1958_; lean_object* v_importArts_1959_; lean_object* v_dynlibs_1960_; lean_object* v_plugins_1961_; lean_object* v_options_1962_; lean_object* v___x_1968_; lean_object* v___x_1969_; uint8_t v___x_1970_; 
lean_dec(v_mainModuleName_1936_);
v_val_1954_ = lean_ctor_get(v_setup_x3f_1930_, 0);
lean_inc(v_val_1954_);
lean_dec_ref_known(v_setup_x3f_1930_, 1);
v_name_1955_ = lean_ctor_get(v_val_1954_, 0);
lean_inc(v_name_1955_);
v_package_x3f_1956_ = lean_ctor_get(v_val_1954_, 1);
lean_inc(v_package_x3f_1956_);
v_isModule_1957_ = lean_ctor_get_uint8(v_val_1954_, sizeof(void*)*7);
v_imports_x3f_1958_ = lean_ctor_get(v_val_1954_, 2);
lean_inc(v_imports_x3f_1958_);
v_importArts_1959_ = lean_ctor_get(v_val_1954_, 3);
lean_inc(v_importArts_1959_);
v_dynlibs_1960_ = lean_ctor_get(v_val_1954_, 4);
lean_inc_ref(v_dynlibs_1960_);
v_plugins_1961_ = lean_ctor_get(v_val_1954_, 5);
lean_inc_ref(v_plugins_1961_);
v_options_1962_ = lean_ctor_get(v_val_1954_, 6);
lean_inc(v_options_1962_);
lean_dec(v_val_1954_);
v___x_1968_ = lean_unsigned_to_nat(0u);
v___x_1969_ = lean_array_get_size(v_dynlibs_1960_);
v___x_1970_ = lean_nat_dec_lt(v___x_1968_, v___x_1969_);
if (v___x_1970_ == 0)
{
lean_dec_ref(v_dynlibs_1960_);
goto v___jp_1963_;
}
else
{
lean_object* v___x_1971_; size_t v___x_1972_; size_t v___x_1973_; lean_object* v___y_1974_; uint8_t v___y_1975_; 
v___x_1971_ = lean_box(0);
v___x_1972_ = ((size_t)0ULL);
v___x_1973_ = lean_usize_of_nat(v___x_1969_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__1(v_dynlibs_1960_, v___x_1972_, v___x_1973_, v___x_1971_);
v___y_1974_ = _res.v0;
v___y_1975_ = _res.v1;
}
lean_dec_ref(v_dynlibs_1960_);
if (v___y_1975_ == 0)
{
lean_dec(v___y_1974_);
goto v___jp_1963_;
}
else
{
uint8_t v_tag_1976_; 
lean_dec(v_options_1962_);
lean_dec_ref(v_plugins_1961_);
lean_dec(v_importArts_1959_);
lean_dec(v_imports_x3f_1958_);
lean_dec(v_package_x3f_1956_);
lean_dec(v_name_1955_);
lean_dec(v_stx_1937_);
lean_dec_ref(v_plugins_1933_);
lean_dec_ref(v___x_1932_);
lean_dec_ref(v___f_1931_);
v_tag_1976_ = 1;
struct lean_results_1 _res = {v___y_1974_, v_tag_1976_};
return _res;
}
}
v___jp_1963_:
{
uint8_t v___x_1964_; uint8_t v___x_1965_; 
v___x_1964_ = l_Lean_Elab_HeaderSyntax_isModule(v_stx_1937_);
v___x_1965_ = lean_strict_or(v_isModule_1957_, v___x_1964_);
if (!lean_is_scalar(v_imports_x3f_1958_))
{
lean_object* v_val_1967_; 
lean_dec(v_stx_1937_);
v_val_1967_ = lean_ctor_get(v_imports_x3f_1958_, 0);
lean_inc(v_val_1967_);
lean_dec_ref_known(v_imports_x3f_1958_, 1);
v___y_1941_ = v_importArts_1959_;
v___y_1942_ = v___x_1965_;
v___y_1943_ = v_options_1962_;
v___y_1944_ = v_plugins_1961_;
v___y_1945_ = v_package_x3f_1956_;
v___y_1946_ = v_name_1955_;
v___y_1947_ = v_val_1967_;
goto v___jp_1940_;
}
else
{
lean_object* v___x_1966_; 
v___x_1966_ = l_Lean_Elab_HeaderSyntax_imports(v_stx_1937_, v___x_1935_);
v___y_1941_ = v_importArts_1959_;
v___y_1942_ = v___x_1965_;
v___y_1943_ = v_options_1962_;
v___y_1944_ = v_plugins_1961_;
v___y_1945_ = v_package_x3f_1956_;
v___y_1946_ = v_name_1955_;
v___y_1947_ = v___x_1966_;
goto v___jp_1940_;
}
}
}
else
{
lean_object* v___x_1977_; uint8_t v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; uint8_t v_tag_1983_; 
lean_dec_ref(v___f_1931_);
lean_dec(v_setup_x3f_1930_);
v___x_1977_ = lean_box(0);
v___x_1978_ = l_Lean_Elab_HeaderSyntax_isModule(v_stx_1937_);
v___x_1979_ = l_Lean_Elab_HeaderSyntax_imports(v_stx_1937_, v___x_1935_);
v___x_1980_ = lean_box(1);
v___x_1981_ = lean_alloc_ctor(0, 6, 5);
lean_ctor_set(v___x_1981_, 0, v_mainModuleName_1936_);
lean_ctor_set(v___x_1981_, 1, v___x_1977_);
lean_ctor_set(v___x_1981_, 2, v___x_1979_);
lean_ctor_set(v___x_1981_, 3, v___x_1932_);
lean_ctor_set(v___x_1981_, 4, v___x_1980_);
lean_ctor_set(v___x_1981_, 5, v_plugins_1933_);
lean_ctor_set_uint8(v___x_1981_, sizeof(void*)*6 + 4, v___x_1978_);
lean_ctor_set_uint32(v___x_1981_, sizeof(void*)*6, v_trustLevel_1934_);
v___x_1982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1982_, 0, v___x_1981_);
v_tag_1983_ = 0;
struct lean_results_1 _res = {v___x_1982_, v_tag_1983_};
return _res;
}
v___jp_1940_:
{
lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; uint8_t v_tag_1953_; 
v___x_1948_ = l_Lean_LeanOptions_toOptions(v___y_1943_);
v___x_1949_ = l_Lean_Options_mergeBy(v___f_1931_, v___x_1932_, v___x_1948_);
v___x_1950_ = l_Array_append___redArg(v_plugins_1933_, v___y_1944_);
lean_dec_ref(v___y_1944_);
v___x_1951_ = lean_alloc_ctor(0, 6, 5);
lean_ctor_set(v___x_1951_, 0, v___y_1946_);
lean_ctor_set(v___x_1951_, 1, v___y_1945_);
lean_ctor_set(v___x_1951_, 2, v___y_1947_);
lean_ctor_set(v___x_1951_, 3, v___x_1949_);
lean_ctor_set(v___x_1951_, 4, v___y_1941_);
lean_ctor_set(v___x_1951_, 5, v___x_1950_);
lean_ctor_set_uint8(v___x_1951_, sizeof(void*)*6 + 4, v___y_1942_);
lean_ctor_set_uint32(v___x_1951_, sizeof(void*)*6, v_trustLevel_1934_);
v___x_1952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1952_, 0, v___x_1951_);
v_tag_1953_ = 0;
struct lean_results_1 _res = {v___x_1952_, v_tag_1953_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__4___boxed(lean_object* v_setup_x3f_1984_, lean_object* v___f_1985_, lean_object* v___x_1986_, lean_object* v_plugins_1987_, lean_object* v_trustLevel_1988_, lean_object* v___x_1989_, lean_object* v_mainModuleName_1990_, lean_object* v_stx_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_){
_start:
{
uint32_t v_trustLevel_boxed_1994_; uint8_t v___x_6463__boxed_1995_; lean_object* v_res_1996_; 
v_trustLevel_boxed_1994_ = lean_unbox_uint32(v_trustLevel_1988_);
lean_dec(v_trustLevel_1988_);
v___x_6463__boxed_1995_ = lean_unbox(v___x_1989_);
{
struct lean_results_1 _res = l_Lean_Elab_runFrontend___lam__4(v_setup_x3f_1984_, v___f_1985_, v___x_1986_, v_plugins_1987_, v_trustLevel_boxed_1994_, v___x_6463__boxed_1995_, v_mainModuleName_1990_, v_stx_1991_, v___y_1992_);
v_res_1996_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1996_, 0, _res.v0);
}
lean_dec_ref(v___y_1992_);
return v_res_1996_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runFrontend___lam__5(lean_object* v_val_1997_, lean_object* v_initModIdxs_1998_, lean_object* v___x_1999_){
_start:
{
lean_object* v_cmdState_2001_; lean_object* v_env_2002_; 
v_cmdState_2001_ = lean_ctor_get(v_val_1997_, 0);
v_env_2002_ = lean_ctor_get(v_cmdState_2001_, 0);
return l_Lean_runInitAttrsForModules(v_env_2002_, v_initModIdxs_1998_, v___x_1999_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__5___boxed(lean_object* v_val_2005_, lean_object* v_initModIdxs_2006_, lean_object* v___x_2007_, lean_object* v___y_2008_){
_start:
{
lean_object* v_res_2009_; 
{
struct lean_results_1 _res = l_Lean_Elab_runFrontend___lam__5(v_val_2005_, v_initModIdxs_2006_, v___x_2007_);
v_res_2009_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2009_, 0, _res.v0);
}
lean_dec_ref(v___x_2007_);
lean_dec_ref(v_initModIdxs_2006_);
lean_dec_ref(v_val_2005_);
return v_res_2009_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_runFrontend_spec__5(size_t v_sz_2010_, size_t v_i_2011_, lean_object* v_bs_2012_){
_start:
{
uint8_t v___x_2013_; 
v___x_2013_ = lean_usize_dec_lt(v_i_2011_, v_sz_2010_);
if (v___x_2013_ == 0)
{
return v_bs_2012_;
}
else
{
lean_object* v_v_2014_; lean_object* v_traces_2015_; lean_object* v___x_2016_; lean_object* v_bs_x27_2017_; size_t v___x_2018_; size_t v___x_2019_; lean_object* v___x_2020_; 
v_v_2014_ = lean_array_uget_borrowed(v_bs_2012_, v_i_2011_);
v_traces_2015_ = lean_ctor_get(v_v_2014_, 3);
lean_inc_ref(v_traces_2015_);
v___x_2016_ = lean_unsigned_to_nat(0u);
v_bs_x27_2017_ = lean_array_uset(v_bs_2012_, v_i_2011_, v___x_2016_);
v___x_2018_ = ((size_t)1ULL);
v___x_2019_ = lean_usize_add(v_i_2011_, v___x_2018_);
v___x_2020_ = lean_array_uset(v_bs_x27_2017_, v_i_2011_, v_traces_2015_);
v_i_2011_ = v___x_2019_;
v_bs_2012_ = v___x_2020_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_runFrontend_spec__5___boxed(lean_object* v_sz_2022_, lean_object* v_i_2023_, lean_object* v_bs_2024_){
_start:
{
size_t v_sz_boxed_2025_; size_t v_i_boxed_2026_; lean_object* v_res_2027_; 
v_sz_boxed_2025_ = lean_unbox_usize(v_sz_2022_);
lean_dec(v_sz_2022_);
v_i_boxed_2026_ = lean_unbox_usize(v_i_2023_);
lean_dec(v_i_2023_);
v_res_2027_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_runFrontend_spec__5(v_sz_boxed_2025_, v_i_boxed_2026_, v_bs_2024_);
return v_res_2027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__7(lean_object* v_as_2028_, size_t v_i_2029_, size_t v_stop_2030_, lean_object* v_b_2031_){
_start:
{
lean_object* v___y_2033_; uint8_t v___x_2037_; 
v___x_2037_ = lean_usize_dec_eq(v_i_2029_, v_stop_2030_);
if (v___x_2037_ == 0)
{
lean_object* v___x_2038_; lean_object* v_infoTree_x3f_2039_; 
v___x_2038_ = lean_array_uget_borrowed(v_as_2028_, v_i_2029_);
v_infoTree_x3f_2039_ = lean_ctor_get(v___x_2038_, 2);
if (lean_obj_tag(v_infoTree_x3f_2039_) == 1)
{
lean_object* v_val_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; 
v_val_2040_ = lean_ctor_get(v_infoTree_x3f_2039_, 0);
v___x_2041_ = lean_unsigned_to_nat(1u);
v___x_2042_ = lean_mk_empty_array_with_capacity(v___x_2041_);
lean_inc(v_val_2040_);
v___x_2043_ = lean_array_push(v___x_2042_, v_val_2040_);
v___x_2044_ = l_Array_append___redArg(v_b_2031_, v___x_2043_);
lean_dec_ref(v___x_2043_);
v___y_2033_ = v___x_2044_;
goto v___jp_2032_;
}
else
{
lean_object* v___x_2045_; lean_object* v___x_2046_; 
v___x_2045_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1___closed__0));
v___x_2046_ = l_Array_append___redArg(v_b_2031_, v___x_2045_);
v___y_2033_ = v___x_2046_;
goto v___jp_2032_;
}
}
else
{
return v_b_2031_;
}
v___jp_2032_:
{
size_t v___x_2034_; size_t v___x_2035_; 
v___x_2034_ = ((size_t)1ULL);
v___x_2035_ = lean_usize_add(v_i_2029_, v___x_2034_);
v_i_2029_ = v___x_2035_;
v_b_2031_ = v___y_2033_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__7___boxed(lean_object* v_as_2047_, lean_object* v_i_2048_, lean_object* v_stop_2049_, lean_object* v_b_2050_){
_start:
{
size_t v_i_boxed_2051_; size_t v_stop_boxed_2052_; lean_object* v_res_2053_; 
v_i_boxed_2051_ = lean_unbox_usize(v_i_2048_);
lean_dec(v_i_2048_);
v_stop_boxed_2052_ = lean_unbox_usize(v_stop_2049_);
lean_dec(v_stop_2049_);
v_res_2053_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__7(v_as_2047_, v_i_boxed_2051_, v_stop_boxed_2052_, v_b_2050_);
lean_dec_ref(v_as_2047_);
return v_res_2053_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__9(lean_object* v_as_2054_, size_t v_i_2055_, size_t v_stop_2056_, lean_object* v_b_2057_){
_start:
{
uint8_t v___x_2058_; 
v___x_2058_ = lean_usize_dec_eq(v_i_2055_, v_stop_2056_);
if (v___x_2058_ == 0)
{
lean_object* v___x_2059_; uint8_t v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; size_t v___x_2063_; size_t v___x_2064_; 
v___x_2059_ = lean_array_uget_borrowed(v_as_2054_, v_i_2055_);
v___x_2060_ = 2;
v___x_2061_ = lean_box(v___x_2060_);
lean_inc(v___x_2059_);
v___x_2062_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_2059_, v___x_2061_, v_b_2057_);
v___x_2063_ = ((size_t)1ULL);
v___x_2064_ = lean_usize_add(v_i_2055_, v___x_2063_);
v_i_2055_ = v___x_2064_;
v_b_2057_ = v___x_2062_;
goto _start;
}
else
{
return v_b_2057_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__9___boxed(lean_object* v_as_2066_, lean_object* v_i_2067_, lean_object* v_stop_2068_, lean_object* v_b_2069_){
_start:
{
size_t v_i_boxed_2070_; size_t v_stop_boxed_2071_; lean_object* v_res_2072_; 
v_i_boxed_2070_ = lean_unbox_usize(v_i_2067_);
lean_dec(v_i_2067_);
v_stop_boxed_2071_ = lean_unbox_usize(v_stop_2068_);
lean_dec(v_stop_2068_);
v_res_2072_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__9(v_as_2066_, v_i_boxed_2070_, v_stop_boxed_2071_, v_b_2069_);
lean_dec_ref(v_as_2066_);
return v_res_2072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3(lean_object* v_o_2076_, lean_object* v_k_2077_, uint8_t v_v_2078_){
_start:
{
lean_object* v_map_2079_; uint8_t v_hasTrace_2080_; lean_object* v___x_2082_; uint8_t v_isShared_2083_; uint8_t v_isSharedCheck_2094_; 
v_map_2079_ = lean_ctor_get(v_o_2076_, 0);
v_hasTrace_2080_ = lean_ctor_get_uint8(v_o_2076_, sizeof(void*)*1);
v_isSharedCheck_2094_ = !lean_is_exclusive(v_o_2076_);
if (v_isSharedCheck_2094_ == 0)
{
v___x_2082_ = v_o_2076_;
v_isShared_2083_ = v_isSharedCheck_2094_;
goto v_resetjp_2081_;
}
else
{
lean_inc(v_map_2079_);
lean_dec(v_o_2076_);
v___x_2082_ = lean_box(0);
v_isShared_2083_ = v_isSharedCheck_2094_;
goto v_resetjp_2081_;
}
v_resetjp_2081_:
{
lean_object* v___x_2084_; lean_object* v___x_2085_; 
v___x_2084_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2084_, 0, v_v_2078_);
lean_inc(v_k_2077_);
v___x_2085_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_2077_, v___x_2084_, v_map_2079_);
if (v_hasTrace_2080_ == 0)
{
lean_object* v___x_2086_; uint8_t v___x_2087_; lean_object* v___x_2089_; 
v___x_2086_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3___closed__1));
v___x_2087_ = l_Lean_Name_isPrefixOf(v___x_2086_, v_k_2077_);
lean_dec(v_k_2077_);
if (v_isShared_2083_ == 0)
{
lean_ctor_set(v___x_2082_, 0, v___x_2085_);
v___x_2089_ = v___x_2082_;
goto v_reusejp_2088_;
}
else
{
lean_object* v_reuseFailAlloc_2090_; 
v_reuseFailAlloc_2090_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2090_, 0, v___x_2085_);
v___x_2089_ = v_reuseFailAlloc_2090_;
goto v_reusejp_2088_;
}
v_reusejp_2088_:
{
lean_ctor_set_uint8(v___x_2089_, sizeof(void*)*1, v___x_2087_);
return v___x_2089_;
}
}
else
{
lean_object* v___x_2092_; 
lean_dec(v_k_2077_);
if (v_isShared_2083_ == 0)
{
lean_ctor_set(v___x_2082_, 0, v___x_2085_);
v___x_2092_ = v___x_2082_;
goto v_reusejp_2091_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v___x_2085_);
lean_ctor_set_uint8(v_reuseFailAlloc_2093_, sizeof(void*)*1, v_hasTrace_2080_);
v___x_2092_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2091_;
}
v_reusejp_2091_:
{
return v___x_2092_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3___boxed(lean_object* v_o_2095_, lean_object* v_k_2096_, lean_object* v_v_2097_){
_start:
{
uint8_t v_v_boxed_2098_; lean_object* v_res_2099_; 
v_v_boxed_2098_ = lean_unbox(v_v_2097_);
v_res_2099_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3(v_o_2095_, v_k_2096_, v_v_boxed_2098_);
return v_res_2099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0(lean_object* v_opts_2100_, lean_object* v_opt_2101_, uint8_t v_val_2102_){
_start:
{
lean_object* v_name_2103_; lean_object* v___x_2104_; 
v_name_2103_ = lean_ctor_get(v_opt_2101_, 0);
lean_inc(v_name_2103_);
lean_dec_ref(v_opt_2101_);
v___x_2104_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3(v_opts_2100_, v_name_2103_, v_val_2102_);
return v___x_2104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0___boxed(lean_object* v_opts_2105_, lean_object* v_opt_2106_, lean_object* v_val_2107_){
_start:
{
uint8_t v_val_boxed_2108_; lean_object* v_res_2109_; 
v_val_boxed_2108_ = lean_unbox(v_val_2107_);
v_res_2109_ = l_Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0(v_opts_2105_, v_opt_2106_, v_val_boxed_2108_);
return v_res_2109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0(lean_object* v_opts_2110_, lean_object* v_opt_2111_, uint8_t v_val_2112_){
_start:
{
lean_object* v_name_2113_; lean_object* v_map_2114_; uint8_t v___x_2115_; 
v_name_2113_ = lean_ctor_get(v_opt_2111_, 0);
v_map_2114_ = lean_ctor_get(v_opts_2110_, 0);
v___x_2115_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_name_2113_, v_map_2114_);
if (v___x_2115_ == 0)
{
lean_object* v___x_2116_; 
v___x_2116_ = l_Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0(v_opts_2110_, v_opt_2111_, v_val_2112_);
return v___x_2116_;
}
else
{
lean_dec_ref(v_opt_2111_);
return v_opts_2110_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0___boxed(lean_object* v_opts_2117_, lean_object* v_opt_2118_, lean_object* v_val_2119_){
_start:
{
uint8_t v_val_boxed_2120_; lean_object* v_res_2121_; 
v_val_boxed_2120_ = lean_unbox(v_val_2119_);
v_res_2121_ = l_Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0(v_opts_2117_, v_opt_2118_, v_val_boxed_2120_);
return v_res_2121_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3___lam__0(lean_object* v_a_2122_, lean_object* v_ps_2123_){
_start:
{
lean_object* v_importedEntries_2124_; lean_object* v_state_2125_; lean_object* v___x_2127_; uint8_t v_isShared_2128_; uint8_t v_isSharedCheck_2134_; 
v_importedEntries_2124_ = lean_ctor_get(v_ps_2123_, 0);
v_state_2125_ = lean_ctor_get(v_ps_2123_, 1);
v_isSharedCheck_2134_ = !lean_is_exclusive(v_ps_2123_);
if (v_isSharedCheck_2134_ == 0)
{
v___x_2127_ = v_ps_2123_;
v_isShared_2128_ = v_isSharedCheck_2134_;
goto v_resetjp_2126_;
}
else
{
lean_inc(v_state_2125_);
lean_inc(v_importedEntries_2124_);
lean_dec(v_ps_2123_);
v___x_2127_ = lean_box(0);
v_isShared_2128_ = v_isSharedCheck_2134_;
goto v_resetjp_2126_;
}
v_resetjp_2126_:
{
lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2132_; 
v___x_2129_ = lean_task_get_own(v_a_2122_);
v___x_2130_ = l_Array_append___redArg(v_state_2125_, v___x_2129_);
lean_dec(v___x_2129_);
if (v_isShared_2128_ == 0)
{
lean_ctor_set(v___x_2127_, 1, v___x_2130_);
v___x_2132_ = v___x_2127_;
goto v_reusejp_2131_;
}
else
{
lean_object* v_reuseFailAlloc_2133_; 
v_reuseFailAlloc_2133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2133_, 0, v_importedEntries_2124_);
lean_ctor_set(v_reuseFailAlloc_2133_, 1, v___x_2130_);
v___x_2132_ = v_reuseFailAlloc_2133_;
goto v_reusejp_2131_;
}
v_reusejp_2131_:
{
return v___x_2132_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3(lean_object* v_as_2135_, size_t v_sz_2136_, size_t v_i_2137_, lean_object* v_b_2138_){
_start:
{
lean_object* v_a_2141_; uint8_t v___x_2146_; 
v___x_2146_ = lean_usize_dec_lt(v_i_2137_, v_sz_2136_);
if (v___x_2146_ == 0)
{
uint8_t v_tag_2147_; 
v_tag_2147_ = 0;
struct lean_results_1 _res = {v_b_2138_, v_tag_2147_};
return _res;
}
else
{
lean_object* v___x_2148_; lean_object* v_toEnvExtension_2149_; lean_object* v_asyncMode_2150_; uint8_t v_logWrites_2151_; lean_object* v_a_2152_; lean_object* v___f_2153_; lean_object* v___x_2154_; 
v___x_2148_ = l_Lean_Linter_codeQualityLogExt;
v_toEnvExtension_2149_ = lean_ctor_get(v___x_2148_, 0);
v_asyncMode_2150_ = lean_ctor_get(v_toEnvExtension_2149_, 2);
v_logWrites_2151_ = lean_ctor_get_uint8(v_toEnvExtension_2149_, sizeof(void*)*6);
v_a_2152_ = lean_array_uget_borrowed(v_as_2135_, v_i_2137_);
lean_inc(v_a_2152_);
v___f_2153_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3___lam__0), 2, 1);
lean_closure_set(v___f_2153_, 0, v_a_2152_);
v___x_2154_ = lean_box(0);
if (v_logWrites_2151_ == 0)
{
lean_object* v___x_2155_; 
lean_inc_ref(v_toEnvExtension_2149_);
v___x_2155_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2149_, v_b_2138_, v___f_2153_, v_asyncMode_2150_, v___x_2154_, v___x_2146_);
v_a_2141_ = v___x_2155_;
goto v___jp_2140_;
}
else
{
lean_object* v___x_2156_; lean_object* v___x_2157_; 
lean_inc_ref_n(v_toEnvExtension_2149_, 2);
v___x_2156_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2149_, v_b_2138_);
lean_dec_ref(v_b_2138_);
v___x_2157_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2149_, v___x_2156_, v___f_2153_, v_asyncMode_2150_, v___x_2154_, v___x_2146_);
v_a_2141_ = v___x_2157_;
goto v___jp_2140_;
}
}
v___jp_2140_:
{
size_t v___x_2142_; size_t v___x_2143_; 
v___x_2142_ = ((size_t)1ULL);
v___x_2143_ = lean_usize_add(v_i_2137_, v___x_2142_);
v_i_2137_ = v___x_2143_;
v_b_2138_ = v_a_2141_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3___boxed(lean_object* v_as_2158_, lean_object* v_sz_2159_, lean_object* v_i_2160_, lean_object* v_b_2161_, lean_object* v___y_2162_){
_start:
{
size_t v_sz_boxed_2163_; size_t v_i_boxed_2164_; lean_object* v_res_2165_; 
v_sz_boxed_2163_ = lean_unbox_usize(v_sz_2159_);
lean_dec(v_sz_2159_);
v_i_boxed_2164_ = lean_unbox_usize(v_i_2160_);
lean_dec(v_i_2160_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3(v_as_2158_, v_sz_boxed_2163_, v_i_boxed_2164_, v_b_2161_);
v_res_2165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2165_, 0, _res.v0);
}
lean_dec_ref(v_as_2158_);
return v_res_2165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___lam__0(lean_object* v_s_2168_, lean_object* v___y_2169_){
_start:
{
lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; 
v___x_2170_ = l_Lean_Language_Snapshot_transform(v_s_2168_, v___y_2169_);
v___x_2171_ = ((lean_object*)(l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___lam__0___closed__0));
v___x_2172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2172_, 0, v___x_2170_);
lean_ctor_set(v___x_2172_, 1, v___x_2171_);
return v___x_2172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___lam__0___boxed(lean_object* v_s_2173_, lean_object* v___y_2174_){
_start:
{
lean_object* v_res_2175_; 
v_res_2175_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___lam__0(v_s_2173_, v___y_2174_);
lean_dec_ref(v___y_2174_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3(lean_object* v_t_2177_, lean_object* v_a_2178_){
_start:
{
lean_object* v___f_2179_; lean_object* v___x_2180_; 
v___f_2179_ = ((lean_object*)(l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___closed__0));
v___x_2180_ = l_Lean_Language_SnapshotTask_transformWith___redArg(v_t_2177_, v___f_2179_, v_a_2178_);
return v___x_2180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___boxed(lean_object* v_t_2181_, lean_object* v_a_2182_){
_start:
{
lean_object* v_res_2183_; 
v_res_2183_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3(v_t_2181_, v_a_2182_);
lean_dec_ref(v_a_2182_);
return v_res_2183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8(lean_object* v_t_2185_, lean_object* v_a_2186_){
_start:
{
lean_object* v___x_2187_; lean_object* v___x_2188_; 
v___x_2187_ = ((lean_object*)(l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8___closed__0));
v___x_2188_ = l_Lean_Language_SnapshotTask_transformWith___redArg(v_t_2185_, v___x_2187_, v_a_2186_);
return v___x_2188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8___boxed(lean_object* v_t_2189_, lean_object* v_a_2190_){
_start:
{
lean_object* v_res_2191_; 
v_res_2191_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8(v_t_2189_, v_a_2190_);
lean_dec_ref(v_a_2190_);
return v_res_2191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___lam__0(lean_object* v_s_2192_, lean_object* v___y_2193_){
_start:
{
lean_object* v_toSnapshot_2194_; lean_object* v_metaSnap_2195_; lean_object* v_result_x3f_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___y_2200_; 
v_toSnapshot_2194_ = lean_ctor_get(v_s_2192_, 0);
lean_inc_ref(v_toSnapshot_2194_);
v_metaSnap_2195_ = lean_ctor_get(v_s_2192_, 1);
lean_inc_ref(v_metaSnap_2195_);
v_result_x3f_2196_ = lean_ctor_get(v_s_2192_, 2);
lean_inc(v_result_x3f_2196_);
lean_dec_ref(v_s_2192_);
v___x_2197_ = l_Lean_Language_Snapshot_transform(v_toSnapshot_2194_, v___y_2193_);
v___x_2198_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3(v_metaSnap_2195_, v___y_2193_);
if (!lean_is_scalar(v_result_x3f_2196_))
{
lean_object* v_val_2207_; lean_object* v___x_2209_; uint8_t v_isShared_2210_; uint8_t v_isSharedCheck_2216_; 
v_val_2207_ = lean_ctor_get(v_result_x3f_2196_, 0);
v_isSharedCheck_2216_ = !lean_is_exclusive(v_result_x3f_2196_);
if (v_isSharedCheck_2216_ == 0)
{
v___x_2209_ = v_result_x3f_2196_;
v_isShared_2210_ = v_isSharedCheck_2216_;
goto v_resetjp_2208_;
}
else
{
lean_inc(v_val_2207_);
lean_dec(v_result_x3f_2196_);
v___x_2209_ = lean_box(0);
v_isShared_2210_ = v_isSharedCheck_2216_;
goto v_resetjp_2208_;
}
v_resetjp_2208_:
{
lean_object* v_firstCmdSnap_2211_; lean_object* v___x_2212_; lean_object* v___x_2214_; 
v_firstCmdSnap_2211_ = lean_ctor_get(v_val_2207_, 1);
lean_inc_ref(v_firstCmdSnap_2211_);
lean_dec(v_val_2207_);
v___x_2212_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8(v_firstCmdSnap_2211_, v___y_2193_);
if (v_isShared_2210_ == 0)
{
lean_ctor_set(v___x_2209_, 0, v___x_2212_);
v___x_2214_ = v___x_2209_;
goto v_reusejp_2213_;
}
else
{
lean_object* v_reuseFailAlloc_2215_; 
v_reuseFailAlloc_2215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2215_, 0, v___x_2212_);
v___x_2214_ = v_reuseFailAlloc_2215_;
goto v_reusejp_2213_;
}
v_reusejp_2213_:
{
v___y_2200_ = v___x_2214_;
goto v___jp_2199_;
}
}
}
else
{
lean_object* v___x_2206_; 
v___x_2206_ = lean_box(0);
v___y_2200_ = v___x_2206_;
goto v___jp_2199_;
}
v___jp_2199_:
{
lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; 
v___x_2201_ = lean_unsigned_to_nat(1u);
v___x_2202_ = lean_mk_empty_array_with_capacity(v___x_2201_);
v___x_2203_ = lean_array_push(v___x_2202_, v___x_2198_);
v___x_2204_ = l_Lean_Language_Lean_pushOpt___redArg(v___y_2200_, v___x_2203_);
v___x_2205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2205_, 0, v___x_2197_);
lean_ctor_set(v___x_2205_, 1, v___x_2204_);
return v___x_2205_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___lam__0___boxed(lean_object* v_s_2217_, lean_object* v___y_2218_){
_start:
{
lean_object* v_res_2219_; 
v_res_2219_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___lam__0(v_s_2217_, v___y_2218_);
lean_dec_ref(v___y_2218_);
return v_res_2219_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4(lean_object* v_t_2221_, lean_object* v_a_2222_){
_start:
{
lean_object* v___f_2223_; lean_object* v___x_2224_; 
v___f_2223_ = ((lean_object*)(l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___closed__0));
v___x_2224_ = l_Lean_Language_SnapshotTask_transformWith___redArg(v_t_2221_, v___f_2223_, v_a_2222_);
return v___x_2224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___boxed(lean_object* v_t_2225_, lean_object* v_a_2226_){
_start:
{
lean_object* v_res_2227_; 
v_res_2227_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4(v_t_2225_, v_a_2226_);
lean_dec_ref(v_a_2226_);
return v_res_2227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2(lean_object* v_a_2228_){
_start:
{
lean_object* v_toSnapshot_2229_; lean_object* v_metaSnap_2230_; lean_object* v_result_x3f_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___y_2236_; 
v_toSnapshot_2229_ = lean_ctor_get(v_a_2228_, 0);
lean_inc_ref(v_toSnapshot_2229_);
v_metaSnap_2230_ = lean_ctor_get(v_a_2228_, 1);
lean_inc_ref(v_metaSnap_2230_);
v_result_x3f_2231_ = lean_ctor_get(v_a_2228_, 4);
lean_inc(v_result_x3f_2231_);
lean_dec_ref(v_a_2228_);
v___x_2232_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_2233_ = l_Lean_Language_Snapshot_transform(v_toSnapshot_2229_, v___x_2232_);
v___x_2234_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3(v_metaSnap_2230_, v___x_2232_);
if (!lean_is_scalar(v_result_x3f_2231_))
{
lean_object* v_val_2243_; lean_object* v___x_2245_; uint8_t v_isShared_2246_; uint8_t v_isSharedCheck_2252_; 
v_val_2243_ = lean_ctor_get(v_result_x3f_2231_, 0);
v_isSharedCheck_2252_ = !lean_is_exclusive(v_result_x3f_2231_);
if (v_isSharedCheck_2252_ == 0)
{
v___x_2245_ = v_result_x3f_2231_;
v_isShared_2246_ = v_isSharedCheck_2252_;
goto v_resetjp_2244_;
}
else
{
lean_inc(v_val_2243_);
lean_dec(v_result_x3f_2231_);
v___x_2245_ = lean_box(0);
v_isShared_2246_ = v_isSharedCheck_2252_;
goto v_resetjp_2244_;
}
v_resetjp_2244_:
{
lean_object* v_processedSnap_2247_; lean_object* v___x_2248_; lean_object* v___x_2250_; 
v_processedSnap_2247_ = lean_ctor_get(v_val_2243_, 1);
lean_inc_ref(v_processedSnap_2247_);
lean_dec(v_val_2243_);
v___x_2248_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4(v_processedSnap_2247_, v___x_2232_);
if (v_isShared_2246_ == 0)
{
lean_ctor_set(v___x_2245_, 0, v___x_2248_);
v___x_2250_ = v___x_2245_;
goto v_reusejp_2249_;
}
else
{
lean_object* v_reuseFailAlloc_2251_; 
v_reuseFailAlloc_2251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2251_, 0, v___x_2248_);
v___x_2250_ = v_reuseFailAlloc_2251_;
goto v_reusejp_2249_;
}
v_reusejp_2249_:
{
v___y_2236_ = v___x_2250_;
goto v___jp_2235_;
}
}
}
else
{
lean_object* v___x_2242_; 
v___x_2242_ = lean_box(0);
v___y_2236_ = v___x_2242_;
goto v___jp_2235_;
}
v___jp_2235_:
{
lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; 
v___x_2237_ = lean_unsigned_to_nat(1u);
v___x_2238_ = lean_mk_empty_array_with_capacity(v___x_2237_);
v___x_2239_ = lean_array_push(v___x_2238_, v___x_2234_);
v___x_2240_ = l_Lean_Language_Lean_pushOpt___redArg(v___y_2236_, v___x_2239_);
v___x_2241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2241_, 0, v___x_2233_);
lean_ctor_set(v___x_2241_, 1, v___x_2240_);
return v___x_2241_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runFrontend(lean_object* v_input_2256_, lean_object* v_opts_2257_, lean_object* v_fileName_2258_, lean_object* v_mainModuleName_2259_, uint32_t v_trustLevel_2260_, lean_object* v_oleanFileName_x3f_2261_, lean_object* v_ileanFileName_x3f_2262_, uint8_t v_jsonOutput_2263_, lean_object* v_errorOnKinds_2264_, lean_object* v_plugins_2265_, uint8_t v_printStats_2266_, lean_object* v_setup_x3f_2267_, lean_object* v_incrSaveFileName_x3f_2268_, lean_object* v_incrLoadFileName_x3f_2269_, lean_object* v_incrHeaderSaveFileName_x3f_2270_){
_start:
{
lean_object* v___y_2273_; lean_object* v___y_2274_; lean_object* v___f_2278_; lean_object* v___f_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; double v___x_2282_; double v___x_2283_; double v___x_2284_; uint8_t v___y_2286_; lean_object* v___y_2287_; size_t v___y_2288_; lean_object* v___y_2289_; lean_object* v___y_2290_; lean_object* v___y_2321_; uint8_t v___y_2322_; lean_object* v___y_2323_; lean_object* v___y_2324_; size_t v___y_2325_; lean_object* v___y_2326_; lean_object* v___y_2327_; uint8_t v___y_2328_; lean_object* v___y_2329_; lean_object* v___y_2330_; lean_object* v___y_2356_; uint8_t v___y_2357_; lean_object* v___y_2358_; lean_object* v___y_2359_; size_t v___y_2360_; lean_object* v___y_2361_; lean_object* v___y_2362_; uint8_t v___y_2363_; lean_object* v___y_2364_; lean_object* v___y_2373_; uint8_t v___y_2374_; lean_object* v___y_2375_; uint8_t v___y_2376_; lean_object* v___y_2377_; lean_object* v___y_2378_; uint8_t v___y_2379_; lean_object* v___y_2380_; lean_object* v___y_2381_; size_t v___y_2382_; lean_object* v___y_2383_; lean_object* v___y_2384_; uint8_t v___y_2385_; lean_object* v___y_2386_; lean_object* v___y_2403_; uint8_t v___y_2404_; lean_object* v___y_2405_; uint8_t v___y_2406_; lean_object* v___y_2407_; lean_object* v___y_2408_; uint8_t v___y_2409_; lean_object* v___y_2410_; lean_object* v___y_2411_; size_t v___y_2412_; lean_object* v___y_2413_; uint8_t v___y_2414_; lean_object* v___y_2415_; lean_object* v___y_2416_; lean_object* v___y_2421_; lean_object* v___y_2422_; uint8_t v___y_2423_; lean_object* v___y_2424_; uint8_t v___y_2425_; lean_object* v___y_2426_; lean_object* v___y_2427_; uint8_t v___y_2428_; lean_object* v___y_2429_; size_t v___y_2430_; lean_object* v___y_2431_; lean_object* v___y_2432_; uint8_t v___y_2433_; lean_object* v___y_2434_; lean_object* v___y_2441_; uint8_t v___y_2442_; uint8_t v___y_2443_; lean_object* v___y_2444_; uint8_t v___y_2445_; lean_object* v___y_2446_; lean_object* v___y_2447_; lean_object* v___y_2448_; uint8_t v___y_2449_; lean_object* v___y_2450_; lean_object* v___y_2451_; lean_object* v___y_2452_; uint8_t v___y_2466_; lean_object* v___y_2467_; uint8_t v___y_2468_; lean_object* v___y_2469_; lean_object* v___y_2470_; lean_object* v___y_2471_; lean_object* v___y_2472_; lean_object* v___y_2473_; uint8_t v___y_2493_; uint8_t v___y_2494_; lean_object* v___y_2495_; lean_object* v___y_2496_; lean_object* v___y_2497_; lean_object* v_a_2498_; uint8_t v___y_2509_; uint8_t v___y_2510_; lean_object* v___y_2511_; lean_object* v___y_2512_; lean_object* v___y_2513_; lean_object* v_a_2514_; uint8_t v___y_2517_; lean_object* v___y_2518_; lean_object* v___y_2519_; uint8_t v___y_2520_; lean_object* v___x_2552_; 
v___f_2278_ = ((lean_object*)(l_Lean_Elab_runFrontend___closed__0));
v___f_2279_ = ((lean_object*)(l_Lean_Elab_runFrontend___closed__1));
v___x_2280_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2281_ = lean_io_mono_nanos_now();
v___x_2282_ = lean_float_of_nat(v___x_2281_);
lean_dec(v___x_2281_);
v___x_2283_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2284_ = lean_float_div(v___x_2282_, v___x_2283_);
v___x_2552_ = l_Lean_restrictMetaIfRequested(v_opts_2257_);
if (lean_obj_tag(v_setup_x3f_2267_) == 1)
{
lean_object* v_val_2553_; lean_object* v_options_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; 
v_val_2553_ = lean_ctor_get(v_setup_x3f_2267_, 0);
v_options_2554_ = lean_ctor_get(v_val_2553_, 6);
lean_inc(v_options_2554_);
v___x_2555_ = l_Lean_LeanOptions_toOptions(v_options_2554_);
v___x_2556_ = l_Lean_restrictMetaIfRequested(v___x_2555_);
lean_dec_ref(v___x_2555_);
goto v___jp_2546_;
}
else
{
goto v___jp_2546_;
}
v___jp_2272_:
{
lean_object* v___x_2275_; lean_object* v___x_2276_; uint8_t v_tag_2277_; 
v___x_2275_ = lean_runtime_forget(v___y_2274_);
v___x_2276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2276_, 0, v___y_2273_);
v_tag_2277_ = 0;
struct lean_results_1 _res = {v___x_2276_, v_tag_2277_};
return _res;
}
v___jp_2285_:
{
lean_object* v___x_2291_; lean_object* v___x_2292_; 
v___x_2291_ = l_Lean_trace_profiler_output;
v___x_2292_ = l_Lean_Option_get_x3f___at___00Lean_Elab_runFrontend_spec__4(v___y_2290_, v___x_2291_);
if (lean_obj_tag(v___x_2292_) == 1)
{
lean_object* v_val_2293_; lean_object* v___x_2294_; size_t v_sz_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___y_2298_; uint8_t v___y_2299_; 
v_val_2293_ = lean_ctor_get(v___x_2292_, 0);
lean_inc(v_val_2293_);
lean_dec_ref_known(v___x_2292_, 1);
lean_inc_ref(v___y_2289_);
v___x_2294_ = l_Lean_Language_SnapshotTree_getAll(v___y_2289_);
v_sz_2295_ = lean_array_size(v___x_2294_);
v___x_2296_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_runFrontend_spec__5(v_sz_2295_, v___y_2288_, v___x_2294_);
v___x_2297_ = l_Lean_Name_toString(v_mainModuleName_2259_, v___y_2286_);
{
struct lean_results_1 _res = l_Lean_Firefox_Profile_export(v___x_2297_, v___x_2284_, v___x_2296_, v___y_2290_);
v___y_2298_ = _res.v0;
v___y_2299_ = _res.v1;
}
lean_dec_ref(v___y_2290_);
lean_dec_ref(v___x_2296_);
if (v___y_2299_ == 0)
{
lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___y_2302_; uint8_t v___y_2303_; 
v___x_2300_ = l_Lean_Firefox_instToJsonProfile_toJson(v___y_2298_);
v___x_2301_ = l_Lean_Json_compress(v___x_2300_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_val_2293_, v___x_2301_);
v___y_2302_ = _res.v0;
v___y_2303_ = _res.v1;
}
lean_dec_ref(v___x_2301_);
lean_dec(v_val_2293_);
if (v___y_2303_ == 0)
{
lean_dec(v___y_2302_);
v___y_2273_ = v___y_2287_;
v___y_2274_ = v___y_2289_;
goto v___jp_2272_;
}
else
{
uint8_t v_tag_2304_; 
lean_dec_ref(v___y_2289_);
lean_dec_ref(v___y_2287_);
v_tag_2304_ = 1;
struct lean_results_1 _res = {v___y_2302_, v_tag_2304_};
return _res;
}
}
else
{
uint8_t v_tag_2305_; 
lean_dec(v_val_2293_);
lean_dec_ref(v___y_2289_);
lean_dec_ref(v___y_2287_);
v_tag_2305_ = 1;
struct lean_results_1 _res = {v___y_2298_, v_tag_2305_};
return _res;
}
}
else
{
lean_object* v___x_2306_; uint8_t v___x_2307_; 
lean_dec(v___x_2292_);
v___x_2306_ = l_Lean_trace_profiler_serve;
v___x_2307_ = l_Lean_Option_get___at___00Lean_Elab_runFrontend_spec__6(v___y_2290_, v___x_2306_);
if (v___x_2307_ == 0)
{
lean_dec_ref(v___y_2290_);
lean_dec(v_mainModuleName_2259_);
v___y_2273_ = v___y_2287_;
v___y_2274_ = v___y_2289_;
goto v___jp_2272_;
}
else
{
lean_object* v___x_2308_; size_t v_sz_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___y_2312_; uint8_t v___y_2313_; 
lean_inc_ref(v___y_2289_);
v___x_2308_ = l_Lean_Language_SnapshotTree_getAll(v___y_2289_);
v_sz_2309_ = lean_array_size(v___x_2308_);
v___x_2310_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_runFrontend_spec__5(v_sz_2309_, v___y_2288_, v___x_2308_);
v___x_2311_ = l_Lean_Name_toString(v_mainModuleName_2259_, v___y_2286_);
{
struct lean_results_1 _res = l_Lean_Firefox_Profile_export(v___x_2311_, v___x_2284_, v___x_2310_, v___y_2290_);
v___y_2312_ = _res.v0;
v___y_2313_ = _res.v1;
}
lean_dec_ref(v___y_2290_);
lean_dec_ref(v___x_2310_);
if (v___y_2313_ == 0)
{
lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___y_2316_; uint8_t v___y_2317_; 
v___x_2314_ = l_Lean_Firefox_instToJsonProfile_toJson(v___y_2312_);
v___x_2315_ = l_Lean_Json_compress(v___x_2314_);
{
struct lean_results_1 _res = l_Lean_Firefox_Profile_serve(v___x_2315_);
v___y_2316_ = _res.v0;
v___y_2317_ = _res.v1;
}
if (v___y_2317_ == 0)
{
lean_dec(v___y_2316_);
v___y_2273_ = v___y_2287_;
v___y_2274_ = v___y_2289_;
goto v___jp_2272_;
}
else
{
uint8_t v_tag_2318_; 
lean_dec_ref(v___y_2289_);
lean_dec_ref(v___y_2287_);
v_tag_2318_ = 1;
struct lean_results_1 _res = {v___y_2316_, v_tag_2318_};
return _res;
}
}
else
{
uint8_t v_tag_2319_; 
lean_dec_ref(v___y_2289_);
lean_dec_ref(v___y_2287_);
v_tag_2319_ = 1;
struct lean_results_1 _res = {v___y_2312_, v_tag_2319_};
return _res;
}
}
}
}
v___jp_2320_:
{
lean_object* v_fileMap_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v_fst_2334_; lean_object* v_snd_2335_; lean_object* v_stx_2336_; lean_object* v___x_2338_; uint8_t v_isShared_2339_; uint8_t v_isSharedCheck_2350_; 
v_fileMap_2331_ = lean_ctor_get(v___y_2324_, 2);
lean_inc_ref(v_fileMap_2331_);
lean_dec_ref(v___y_2324_);
v___x_2332_ = l_Lean_Server_findModuleRefs(v_fileMap_2331_, v___y_2330_, v___y_2328_, v___y_2328_);
lean_dec_ref(v___y_2330_);
v___x_2333_ = l_Lean_Server_ModuleRefs_toLspModuleRefs(v___x_2332_);
v_fst_2334_ = lean_ctor_get(v___x_2333_, 0);
lean_inc(v_fst_2334_);
v_snd_2335_ = lean_ctor_get(v___x_2333_, 1);
lean_inc(v_snd_2335_);
lean_dec_ref(v___x_2333_);
v_stx_2336_ = lean_ctor_get(v___y_2321_, 3);
v_isSharedCheck_2350_ = !lean_is_exclusive(v___y_2321_);
if (v_isSharedCheck_2350_ == 0)
{
lean_object* v_unused_2351_; lean_object* v_unused_2352_; lean_object* v_unused_2353_; lean_object* v_unused_2354_; 
v_unused_2351_ = lean_ctor_get(v___y_2321_, 4);
lean_dec(v_unused_2351_);
v_unused_2352_ = lean_ctor_get(v___y_2321_, 2);
lean_dec(v_unused_2352_);
v_unused_2353_ = lean_ctor_get(v___y_2321_, 1);
lean_dec(v_unused_2353_);
v_unused_2354_ = lean_ctor_get(v___y_2321_, 0);
lean_dec(v_unused_2354_);
v___x_2338_ = v___y_2321_;
v_isShared_2339_ = v_isSharedCheck_2350_;
goto v_resetjp_2337_;
}
else
{
lean_inc(v_stx_2336_);
lean_dec(v___y_2321_);
v___x_2338_ = lean_box(0);
v_isShared_2339_ = v_isSharedCheck_2350_;
goto v_resetjp_2337_;
}
v_resetjp_2337_:
{
lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2343_; 
v___x_2340_ = lean_unsigned_to_nat(6u);
v___x_2341_ = l_Lean_Server_collectImports(v_stx_2336_);
lean_inc(v_mainModuleName_2259_);
if (v_isShared_2339_ == 0)
{
lean_ctor_set(v___x_2338_, 4, v_snd_2335_);
lean_ctor_set(v___x_2338_, 3, v_fst_2334_);
lean_ctor_set(v___x_2338_, 2, v___x_2341_);
lean_ctor_set(v___x_2338_, 1, v_mainModuleName_2259_);
lean_ctor_set(v___x_2338_, 0, v___x_2340_);
v___x_2343_ = v___x_2338_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2349_; 
v_reuseFailAlloc_2349_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2349_, 0, v___x_2340_);
lean_ctor_set(v_reuseFailAlloc_2349_, 1, v_mainModuleName_2259_);
lean_ctor_set(v_reuseFailAlloc_2349_, 2, v___x_2341_);
lean_ctor_set(v_reuseFailAlloc_2349_, 3, v_fst_2334_);
lean_ctor_set(v_reuseFailAlloc_2349_, 4, v_snd_2335_);
v___x_2343_ = v_reuseFailAlloc_2349_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___y_2346_; uint8_t v___y_2347_; 
v___x_2344_ = l_Lean_Server_instToJsonIlean_toJson(v___x_2343_);
v___x_2345_ = l_Lean_Json_compress(v___x_2344_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___y_2327_, v___x_2345_);
v___y_2346_ = _res.v0;
v___y_2347_ = _res.v1;
}
lean_dec_ref(v___x_2345_);
if (v___y_2347_ == 0)
{
lean_dec(v___y_2346_);
v___y_2286_ = v___y_2322_;
v___y_2287_ = v___y_2323_;
v___y_2288_ = v___y_2325_;
v___y_2289_ = v___y_2326_;
v___y_2290_ = v___y_2329_;
goto v___jp_2285_;
}
else
{
uint8_t v_tag_2348_; 
lean_dec_ref(v___y_2329_);
lean_dec_ref(v___y_2326_);
lean_dec_ref(v___y_2323_);
lean_dec(v_mainModuleName_2259_);
v_tag_2348_ = 1;
struct lean_results_1 _res = {v___y_2346_, v_tag_2348_};
return _res;
}
}
}
}
v___jp_2355_:
{
if (lean_obj_tag(v_ileanFileName_x3f_2262_) == 1)
{
lean_object* v_val_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; uint8_t v___x_2369_; 
v_val_2365_ = lean_ctor_get(v_ileanFileName_x3f_2262_, 0);
lean_inc_ref(v___y_2361_);
v___x_2366_ = l_Lean_Language_SnapshotTree_getAll(v___y_2361_);
v___x_2367_ = lean_mk_empty_array_with_capacity(v___y_2362_);
v___x_2368_ = lean_array_get_size(v___x_2366_);
v___x_2369_ = lean_nat_dec_lt(v___y_2362_, v___x_2368_);
lean_dec(v___y_2362_);
if (v___x_2369_ == 0)
{
lean_dec_ref(v___x_2366_);
v___y_2321_ = v___y_2356_;
v___y_2322_ = v___y_2357_;
v___y_2323_ = v___y_2359_;
v___y_2324_ = v___y_2358_;
v___y_2325_ = v___y_2360_;
v___y_2326_ = v___y_2361_;
v___y_2327_ = v_val_2365_;
v___y_2328_ = v___y_2363_;
v___y_2329_ = v___y_2364_;
v___y_2330_ = v___x_2367_;
goto v___jp_2320_;
}
else
{
size_t v___x_2370_; lean_object* v___x_2371_; 
v___x_2370_ = lean_usize_of_nat(v___x_2368_);
v___x_2371_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__7(v___x_2366_, v___y_2360_, v___x_2370_, v___x_2367_);
lean_dec_ref(v___x_2366_);
v___y_2321_ = v___y_2356_;
v___y_2322_ = v___y_2357_;
v___y_2323_ = v___y_2359_;
v___y_2324_ = v___y_2358_;
v___y_2325_ = v___y_2360_;
v___y_2326_ = v___y_2361_;
v___y_2327_ = v_val_2365_;
v___y_2328_ = v___y_2363_;
v___y_2329_ = v___y_2364_;
v___y_2330_ = v___x_2371_;
goto v___jp_2320_;
}
}
else
{
lean_dec(v___y_2362_);
lean_dec_ref(v___y_2358_);
lean_dec_ref(v___y_2356_);
v___y_2286_ = v___y_2357_;
v___y_2287_ = v___y_2359_;
v___y_2288_ = v___y_2360_;
v___y_2289_ = v___y_2361_;
v___y_2290_ = v___y_2364_;
goto v___jp_2285_;
}
}
v___jp_2372_:
{
if (v___y_2385_ == 0)
{
if (lean_obj_tag(v_oleanFileName_x3f_2261_) == 1)
{
lean_object* v_val_2387_; lean_object* v_fileMap_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___f_2395_; lean_object* v___x_2396_; lean_object* v___y_2397_; uint8_t v___y_2398_; 
v_val_2387_ = lean_ctor_get(v_oleanFileName_x3f_2261_, 0);
lean_inc(v_val_2387_);
lean_dec_ref_known(v_oleanFileName_x3f_2261_, 1);
v_fileMap_2388_ = lean_ctor_get(v___y_2381_, 2);
v___x_2389_ = ((lean_object*)(l_Lean_Elab_runFrontend___closed__2));
v___x_2390_ = lean_box(0);
v___x_2391_ = lean_mk_empty_array_with_capacity(v___y_2384_);
lean_inc_ref(v___y_2383_);
v___x_2392_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints(v___y_2383_, v___x_2390_, v___x_2391_);
v___x_2393_ = lean_box(v___y_2374_);
v___x_2394_ = lean_box(v___y_2376_);
lean_inc_ref(v_fileMap_2388_);
v___f_2395_ = lean_alloc_closure((void*)(l_Lean_Elab_runFrontend___lam__3___boxed), 8, 7);
lean_closure_set(v___f_2395_, 0, v_fileMap_2388_);
lean_closure_set(v___f_2395_, 1, v___y_2375_);
lean_closure_set(v___f_2395_, 2, v___x_2392_);
lean_closure_set(v___f_2395_, 3, v___y_2373_);
lean_closure_set(v___f_2395_, 4, v_val_2387_);
lean_closure_set(v___f_2395_, 5, v___x_2393_);
lean_closure_set(v___f_2395_, 6, v___x_2394_);
v___x_2396_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitIOUnsafe___redArg(v___x_2389_, v___y_2377_, v___f_2395_, v___x_2396_);
v___y_2397_ = _res.v0;
v___y_2398_ = _res.v1;
}
lean_dec_ref(v___y_2377_);
if (v___y_2398_ == 0)
{
lean_dec(v___y_2397_);
v___y_2356_ = v___y_2378_;
v___y_2357_ = v___y_2379_;
v___y_2358_ = v___y_2381_;
v___y_2359_ = v___y_2380_;
v___y_2360_ = v___y_2382_;
v___y_2361_ = v___y_2383_;
v___y_2362_ = v___y_2384_;
v___y_2363_ = v___y_2385_;
v___y_2364_ = v___y_2386_;
goto v___jp_2355_;
}
else
{
uint8_t v_tag_2399_; 
lean_dec_ref(v___y_2386_);
lean_dec(v___y_2384_);
lean_dec_ref(v___y_2383_);
lean_dec_ref(v___y_2381_);
lean_dec_ref(v___y_2380_);
lean_dec_ref(v___y_2378_);
lean_dec(v_mainModuleName_2259_);
v_tag_2399_ = 1;
struct lean_results_1 _res = {v___y_2397_, v_tag_2399_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2377_);
lean_dec_ref(v___y_2375_);
lean_dec_ref(v___y_2373_);
lean_dec(v_oleanFileName_x3f_2261_);
v___y_2356_ = v___y_2378_;
v___y_2357_ = v___y_2379_;
v___y_2358_ = v___y_2381_;
v___y_2359_ = v___y_2380_;
v___y_2360_ = v___y_2382_;
v___y_2361_ = v___y_2383_;
v___y_2362_ = v___y_2384_;
v___y_2363_ = v___y_2385_;
v___y_2364_ = v___y_2386_;
goto v___jp_2355_;
}
}
else
{
lean_object* v___x_2400_; uint8_t v_tag_2401_; 
lean_dec_ref(v___y_2386_);
lean_dec(v___y_2384_);
lean_dec_ref(v___y_2383_);
lean_dec_ref(v___y_2381_);
lean_dec_ref(v___y_2380_);
lean_dec_ref(v___y_2378_);
lean_dec_ref(v___y_2377_);
lean_dec_ref(v___y_2375_);
lean_dec_ref(v___y_2373_);
lean_dec(v_oleanFileName_x3f_2261_);
lean_dec(v_mainModuleName_2259_);
v___x_2400_ = lean_box(0);
v_tag_2401_ = 0;
struct lean_results_1 _res = {v___x_2400_, v_tag_2401_};
return _res;
}
}
v___jp_2402_:
{
if (v_printStats_2266_ == 0)
{
v___y_2373_ = v___y_2403_;
v___y_2374_ = v___y_2404_;
v___y_2375_ = v___y_2405_;
v___y_2376_ = v___y_2406_;
v___y_2377_ = v___y_2407_;
v___y_2378_ = v___y_2408_;
v___y_2379_ = v___y_2409_;
v___y_2380_ = v___y_2411_;
v___y_2381_ = v___y_2410_;
v___y_2382_ = v___y_2412_;
v___y_2383_ = v___y_2413_;
v___y_2384_ = v___y_2415_;
v___y_2385_ = v___y_2414_;
v___y_2386_ = v___y_2416_;
goto v___jp_2372_;
}
else
{
lean_object* v___y_2417_; uint8_t v___y_2418_; 
{
struct lean_results_1 _res = l_Lean_Environment_displayStats(v___y_2411_);
v___y_2417_ = _res.v0;
v___y_2418_ = _res.v1;
}
if (v___y_2418_ == 0)
{
lean_dec(v___y_2417_);
v___y_2373_ = v___y_2403_;
v___y_2374_ = v___y_2404_;
v___y_2375_ = v___y_2405_;
v___y_2376_ = v___y_2406_;
v___y_2377_ = v___y_2407_;
v___y_2378_ = v___y_2408_;
v___y_2379_ = v___y_2409_;
v___y_2380_ = v___y_2411_;
v___y_2381_ = v___y_2410_;
v___y_2382_ = v___y_2412_;
v___y_2383_ = v___y_2413_;
v___y_2384_ = v___y_2415_;
v___y_2385_ = v___y_2414_;
v___y_2386_ = v___y_2416_;
goto v___jp_2372_;
}
else
{
uint8_t v_tag_2419_; 
lean_dec_ref(v___y_2416_);
lean_dec(v___y_2415_);
lean_dec_ref(v___y_2413_);
lean_dec_ref(v___y_2411_);
lean_dec_ref(v___y_2410_);
lean_dec_ref(v___y_2408_);
lean_dec_ref(v___y_2407_);
lean_dec_ref(v___y_2405_);
lean_dec_ref(v___y_2403_);
lean_dec(v_oleanFileName_x3f_2261_);
lean_dec(v_mainModuleName_2259_);
v_tag_2419_ = 1;
struct lean_results_1 _res = {v___y_2417_, v_tag_2419_};
return _res;
}
}
}
v___jp_2420_:
{
if (lean_obj_tag(v_incrHeaderSaveFileName_x3f_2270_) == 1)
{
lean_object* v_val_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; 
v_val_2435_ = lean_ctor_get(v_incrHeaderSaveFileName_x3f_2270_, 0);
lean_inc(v_val_2435_);
lean_dec_ref_known(v_incrHeaderSaveFileName_x3f_2270_, 1);
lean_inc_ref(v___y_2427_);
v___x_2436_ = l_Lean_Language_Lean_truncateToHeader(v___y_2427_);
v___x_2437_ = lean_apply_3(v___y_2422_, v_val_2435_, v___x_2436_, lean_box(0));
if (lean_ptr_tag(v___x_2437_) == 0)
{
lean_dec_ref_known(v___x_2437_, 1);
lean_inc_ref(v___y_2424_);
v___y_2403_ = v___y_2421_;
v___y_2404_ = v___y_2423_;
v___y_2405_ = v___y_2424_;
v___y_2406_ = v___y_2425_;
v___y_2407_ = v___y_2426_;
v___y_2408_ = v___y_2427_;
v___y_2409_ = v___y_2428_;
v___y_2410_ = v___y_2429_;
v___y_2411_ = v___y_2424_;
v___y_2412_ = v___y_2430_;
v___y_2413_ = v___y_2431_;
v___y_2414_ = v___y_2433_;
v___y_2415_ = v___y_2432_;
v___y_2416_ = v___y_2434_;
goto v___jp_2402_;
}
else
{
lean_object* v_a_2438_; uint8_t v_tag_2439_; 
lean_dec_ref(v___y_2434_);
lean_dec(v___y_2432_);
lean_dec_ref(v___y_2431_);
lean_dec_ref(v___y_2429_);
lean_dec_ref(v___y_2427_);
lean_dec_ref(v___y_2426_);
lean_dec_ref(v___y_2424_);
lean_dec_ref(v___y_2421_);
lean_dec(v_oleanFileName_x3f_2261_);
lean_dec(v_mainModuleName_2259_);
v_a_2438_ = lean_ctor_get(v___x_2437_, 0);
lean_inc(v_a_2438_);
lean_dec_ref_known(v___x_2437_, 1);
v_tag_2439_ = 1;
struct lean_results_1 _res = {v_a_2438_, v_tag_2439_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2422_);
lean_dec(v_incrHeaderSaveFileName_x3f_2270_);
lean_inc_ref(v___y_2424_);
v___y_2403_ = v___y_2421_;
v___y_2404_ = v___y_2423_;
v___y_2405_ = v___y_2424_;
v___y_2406_ = v___y_2425_;
v___y_2407_ = v___y_2426_;
v___y_2408_ = v___y_2427_;
v___y_2409_ = v___y_2428_;
v___y_2410_ = v___y_2429_;
v___y_2411_ = v___y_2424_;
v___y_2412_ = v___y_2430_;
v___y_2413_ = v___y_2431_;
v___y_2414_ = v___y_2433_;
v___y_2415_ = v___y_2432_;
v___y_2416_ = v___y_2434_;
goto v___jp_2402_;
}
}
v___jp_2440_:
{
size_t v_sz_2453_; size_t v___x_2454_; lean_object* v___y_2455_; uint8_t v___y_2456_; 
v_sz_2453_ = lean_array_size(v___y_2452_);
v___x_2454_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3(v___y_2452_, v_sz_2453_, v___x_2454_, v___y_2447_);
v___y_2455_ = _res.v0;
v___y_2456_ = _res.v1;
}
lean_dec_ref(v___y_2452_);
if (v___y_2456_ == 0)
{
lean_object* v___x_2457_; lean_object* v___f_2458_; 
v___x_2457_ = lean_box(v___y_2442_);
lean_inc(v___y_2455_);
v___f_2458_ = lean_alloc_closure((void*)(l_Lean_Elab_runFrontend___lam__2___boxed), 5, 2);
lean_closure_set(v___f_2458_, 0, v___y_2455_);
lean_closure_set(v___f_2458_, 1, v___x_2457_);
if (lean_obj_tag(v_incrSaveFileName_x3f_2268_) == 1)
{
lean_object* v_val_2459_; lean_object* v___x_2460_; lean_object* v___y_2461_; uint8_t v___y_2462_; 
v_val_2459_ = lean_ctor_get(v_incrSaveFileName_x3f_2268_, 0);
lean_inc(v_val_2459_);
lean_dec_ref_known(v_incrSaveFileName_x3f_2268_, 1);
v___x_2460_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave(v___y_2448_);
lean_inc_ref(v___y_2444_);
{
struct lean_results_1 _res = l_Lean_Elab_runFrontend___lam__2(v___y_2455_, v___y_2442_, v_val_2459_, v___y_2444_);
v___y_2461_ = _res.v0;
v___y_2462_ = _res.v1;
}
if (v___y_2462_ == 0)
{
lean_dec(v___y_2461_);
lean_inc_ref(v___y_2441_);
v___y_2421_ = v___y_2441_;
v___y_2422_ = v___f_2458_;
v___y_2423_ = v___y_2442_;
v___y_2424_ = v___y_2455_;
v___y_2425_ = v___y_2443_;
v___y_2426_ = v___y_2441_;
v___y_2427_ = v___y_2444_;
v___y_2428_ = v___y_2445_;
v___y_2429_ = v___y_2446_;
v___y_2430_ = v___x_2454_;
v___y_2431_ = v___y_2448_;
v___y_2432_ = v___y_2450_;
v___y_2433_ = v___y_2449_;
v___y_2434_ = v___y_2451_;
goto v___jp_2420_;
}
else
{
uint8_t v_tag_2463_; 
lean_dec_ref(v___f_2458_);
lean_dec(v___y_2455_);
lean_dec_ref(v___y_2451_);
lean_dec(v___y_2450_);
lean_dec_ref(v___y_2448_);
lean_dec_ref(v___y_2446_);
lean_dec_ref(v___y_2444_);
lean_dec_ref(v___y_2441_);
lean_dec(v_incrHeaderSaveFileName_x3f_2270_);
lean_dec(v_oleanFileName_x3f_2261_);
lean_dec(v_mainModuleName_2259_);
v_tag_2463_ = 1;
struct lean_results_1 _res = {v___y_2461_, v_tag_2463_};
return _res;
}
}
else
{
lean_dec(v_incrSaveFileName_x3f_2268_);
lean_inc_ref(v___y_2441_);
v___y_2421_ = v___y_2441_;
v___y_2422_ = v___f_2458_;
v___y_2423_ = v___y_2442_;
v___y_2424_ = v___y_2455_;
v___y_2425_ = v___y_2443_;
v___y_2426_ = v___y_2441_;
v___y_2427_ = v___y_2444_;
v___y_2428_ = v___y_2445_;
v___y_2429_ = v___y_2446_;
v___y_2430_ = v___x_2454_;
v___y_2431_ = v___y_2448_;
v___y_2432_ = v___y_2450_;
v___y_2433_ = v___y_2449_;
v___y_2434_ = v___y_2451_;
goto v___jp_2420_;
}
}
else
{
uint8_t v_tag_2464_; 
lean_dec_ref(v___y_2451_);
lean_dec(v___y_2450_);
lean_dec_ref(v___y_2448_);
lean_dec_ref(v___y_2446_);
lean_dec_ref(v___y_2444_);
lean_dec_ref(v___y_2441_);
lean_dec(v_incrHeaderSaveFileName_x3f_2270_);
lean_dec(v_incrSaveFileName_x3f_2268_);
lean_dec(v_oleanFileName_x3f_2261_);
lean_dec(v_mainModuleName_2259_);
v_tag_2464_ = 1;
struct lean_results_1 _res = {v___y_2455_, v_tag_2464_};
return _res;
}
}
v___jp_2465_:
{
lean_object* v___y_2474_; uint8_t v___y_2475_; 
{
struct lean_results_1 _res = l_Lean_Language_SnapshotTree_runAndReport(v___y_2470_, v___y_2472_, v_jsonOutput_2263_, v___y_2473_);
v___y_2474_ = _res.v0;
v___y_2475_ = _res.v1;
}
lean_dec(v___y_2473_);
if (v___y_2475_ == 0)
{
lean_object* v___x_2476_; 
lean_inc_ref(v___y_2467_);
v___x_2476_ = l_Lean_Language_Lean_waitForFinalCmdState_x3f(v___y_2467_);
if (lean_obj_tag(v___x_2476_) == 1)
{
lean_object* v_val_2477_; lean_object* v_env_2478_; lean_object* v_scopes_2479_; lean_object* v___x_2480_; lean_object* v_opts_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; 
v_val_2477_ = lean_ctor_get(v___x_2476_, 0);
lean_inc(v_val_2477_);
lean_dec_ref_known(v___x_2476_, 1);
v_env_2478_ = lean_ctor_get(v_val_2477_, 0);
lean_inc_ref(v_env_2478_);
v_scopes_2479_ = lean_ctor_get(v_val_2477_, 2);
lean_inc(v_scopes_2479_);
lean_dec(v_val_2477_);
lean_inc(v___y_2471_);
v___x_2480_ = l_List_get_x21Internal___redArg(v___x_2280_, v_scopes_2479_, v___y_2471_);
lean_dec(v_scopes_2479_);
v_opts_2481_ = lean_ctor_get(v___x_2480_, 1);
lean_inc_ref(v_opts_2481_);
lean_dec(v___x_2480_);
v___x_2482_ = lean_mk_empty_array_with_capacity(v___y_2471_);
lean_inc_ref(v___x_2482_);
lean_inc_ref(v___y_2467_);
v___x_2483_ = l_Lean_Language_Lean_foldCmdSnaps_x3f___redArg(v___y_2467_, v___x_2482_, v___f_2278_);
if (!lean_is_scalar(v___x_2483_))
{
lean_object* v_val_2486_; uint8_t v___x_2487_; uint8_t v___x_2488_; 
lean_dec_ref(v___x_2482_);
v_val_2486_ = lean_ctor_get(v___x_2483_, 0);
lean_inc(v_val_2486_);
lean_dec_ref_known(v___x_2483_, 1);
v___x_2487_ = lean_unbox(v___y_2474_);
v___x_2488_ = lean_unbox(v___y_2474_);
lean_dec(v___y_2474_);
v___y_2441_ = v_opts_2481_;
v___y_2442_ = v___y_2466_;
v___y_2443_ = v___x_2487_;
v___y_2444_ = v___y_2467_;
v___y_2445_ = v___y_2468_;
v___y_2446_ = v___y_2469_;
v___y_2447_ = v_env_2478_;
v___y_2448_ = v___y_2470_;
v___y_2449_ = v___x_2488_;
v___y_2450_ = v___y_2471_;
v___y_2451_ = v___y_2472_;
v___y_2452_ = v_val_2486_;
goto v___jp_2440_;
}
else
{
uint8_t v___x_2484_; uint8_t v___x_2485_; 
v___x_2484_ = lean_unbox(v___y_2474_);
v___x_2485_ = lean_unbox(v___y_2474_);
lean_dec(v___y_2474_);
v___y_2441_ = v_opts_2481_;
v___y_2442_ = v___y_2466_;
v___y_2443_ = v___x_2484_;
v___y_2444_ = v___y_2467_;
v___y_2445_ = v___y_2468_;
v___y_2446_ = v___y_2469_;
v___y_2447_ = v_env_2478_;
v___y_2448_ = v___y_2470_;
v___y_2449_ = v___x_2485_;
v___y_2450_ = v___y_2471_;
v___y_2451_ = v___y_2472_;
v___y_2452_ = v___x_2482_;
goto v___jp_2440_;
}
}
else
{
lean_object* v___x_2489_; uint8_t v_tag_2490_; 
lean_dec(v___x_2476_);
lean_dec(v___y_2474_);
lean_dec_ref(v___y_2472_);
lean_dec(v___y_2471_);
lean_dec_ref(v___y_2470_);
lean_dec_ref(v___y_2469_);
lean_dec_ref(v___y_2467_);
lean_dec(v_incrHeaderSaveFileName_x3f_2270_);
lean_dec(v_incrSaveFileName_x3f_2268_);
lean_dec(v_oleanFileName_x3f_2261_);
lean_dec(v_mainModuleName_2259_);
v___x_2489_ = lean_box(0);
v_tag_2490_ = 0;
struct lean_results_1 _res = {v___x_2489_, v_tag_2490_};
return _res;
}
}
else
{
uint8_t v_tag_2491_; 
lean_dec_ref(v___y_2472_);
lean_dec(v___y_2471_);
lean_dec_ref(v___y_2470_);
lean_dec_ref(v___y_2469_);
lean_dec_ref(v___y_2467_);
lean_dec(v_incrHeaderSaveFileName_x3f_2270_);
lean_dec(v_incrSaveFileName_x3f_2268_);
lean_dec(v_oleanFileName_x3f_2261_);
lean_dec(v_mainModuleName_2259_);
v_tag_2491_ = 1;
struct lean_results_1 _res = {v___y_2474_, v_tag_2491_};
return _res;
}
}
v___jp_2492_:
{
lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; uint8_t v___x_2504_; 
v___x_2499_ = l_Lean_Language_Lean_process(v___y_2496_, v_a_2498_, v___y_2495_);
lean_inc_ref(v___x_2499_);
v___x_2500_ = l_Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2(v___x_2499_);
v___x_2501_ = lean_box(1);
v___x_2502_ = lean_unsigned_to_nat(0u);
v___x_2503_ = lean_array_get_size(v_errorOnKinds_2264_);
v___x_2504_ = lean_nat_dec_lt(v___x_2502_, v___x_2503_);
if (v___x_2504_ == 0)
{
v___y_2466_ = v___y_2493_;
v___y_2467_ = v___x_2499_;
v___y_2468_ = v___y_2494_;
v___y_2469_ = v___y_2495_;
v___y_2470_ = v___x_2500_;
v___y_2471_ = v___x_2502_;
v___y_2472_ = v___y_2497_;
v___y_2473_ = v___x_2501_;
goto v___jp_2465_;
}
else
{
size_t v___x_2505_; size_t v___x_2506_; lean_object* v___x_2507_; 
v___x_2505_ = ((size_t)0ULL);
v___x_2506_ = lean_usize_of_nat(v___x_2503_);
v___x_2507_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__9(v_errorOnKinds_2264_, v___x_2505_, v___x_2506_, v___x_2501_);
v___y_2466_ = v___y_2493_;
v___y_2467_ = v___x_2499_;
v___y_2468_ = v___y_2494_;
v___y_2469_ = v___y_2495_;
v___y_2470_ = v___x_2500_;
v___y_2471_ = v___x_2502_;
v___y_2472_ = v___y_2497_;
v___y_2473_ = v___x_2507_;
goto v___jp_2465_;
}
}
v___jp_2508_:
{
lean_object* v___x_2515_; 
v___x_2515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2515_, 0, v_a_2514_);
v___y_2493_ = v___y_2509_;
v___y_2494_ = v___y_2510_;
v___y_2495_ = v___y_2511_;
v___y_2496_ = v___y_2512_;
v___y_2497_ = v___y_2513_;
v_a_2498_ = v___x_2515_;
goto v___jp_2492_;
}
v___jp_2516_:
{
lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___f_2526_; 
lean_inc_ref(v___y_2519_);
v___x_2521_ = l_Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0(v_opts_2257_, v___y_2519_, v___y_2520_);
v___x_2522_ = l_Lean_Elab_async;
v___x_2523_ = l_Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0(v___x_2521_, v___x_2522_, v___y_2517_);
v___x_2524_ = lean_box_uint32(v_trustLevel_2260_);
v___x_2525_ = lean_box(v___y_2517_);
lean_inc(v_mainModuleName_2259_);
lean_inc_ref(v___x_2523_);
v___f_2526_ = lean_alloc_closure((void*)(l_Lean_Elab_runFrontend___lam__4___boxed), 10, 7);
lean_closure_set(v___f_2526_, 0, v_setup_x3f_2267_);
lean_closure_set(v___f_2526_, 1, v___f_2279_);
lean_closure_set(v___f_2526_, 2, v___x_2523_);
lean_closure_set(v___f_2526_, 3, v_plugins_2265_);
lean_closure_set(v___f_2526_, 4, v___x_2524_);
lean_closure_set(v___f_2526_, 5, v___x_2525_);
lean_closure_set(v___f_2526_, 6, v_mainModuleName_2259_);
if (!lean_is_scalar(v_incrLoadFileName_x3f_2269_))
{
lean_object* v_val_2528_; lean_object* v___y_2529_; uint8_t v___y_2530_; 
v_val_2528_ = lean_ctor_get(v_incrLoadFileName_x3f_2269_, 0);
lean_inc(v_val_2528_);
lean_dec_ref_known(v_incrLoadFileName_x3f_2269_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot(v_val_2528_);
v___y_2529_ = _res.v0;
v___y_2530_ = _res.v1;
}
if (v___y_2530_ == 0)
{
lean_object* v_snap_2531_; lean_object* v_initModIdxs_2532_; lean_object* v___x_2533_; lean_object* v___y_2534_; uint8_t v___y_2535_; 
v_snap_2531_ = lean_ctor_get(v___y_2529_, 0);
lean_inc_ref(v_snap_2531_);
v_initModIdxs_2532_ = lean_ctor_get(v___y_2529_, 1);
lean_inc_ref(v_initModIdxs_2532_);
lean_dec(v___y_2529_);
lean_inc(v_mainModuleName_2259_);
v___x_2533_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_setMainModule(v_snap_2531_, v_mainModuleName_2259_);
lean_inc_ref(v___y_2518_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Frontend_0__Lean_Elab_adoptHeaderSyntax(v___x_2533_, v___y_2518_);
v___y_2534_ = _res.v0;
v___y_2535_ = _res.v1;
}
if (v___y_2535_ == 0)
{
lean_object* v___x_2536_; lean_object* v___x_2537_; 
lean_inc(v___y_2534_);
v___x_2536_ = l_Lean_Language_Lean_HeaderParsedSnapshot_processedResult(v___y_2534_);
v___x_2537_ = l_Lean_Language_SnapshotTask_get___redArg(v___x_2536_);
if (lean_obj_tag(v___x_2537_) == 1)
{
lean_object* v_val_2538_; lean_object* v___f_2539_; lean_object* v___y_2540_; uint8_t v___y_2541_; 
v_val_2538_ = lean_ctor_get(v___x_2537_, 0);
lean_inc(v_val_2538_);
lean_dec_ref_known(v___x_2537_, 1);
lean_inc_ref(v___x_2523_);
v___f_2539_ = lean_alloc_closure((void*)(l_Lean_Elab_runFrontend___lam__5___boxed), 4, 3);
lean_closure_set(v___f_2539_, 0, v_val_2538_);
lean_closure_set(v___f_2539_, 1, v_initModIdxs_2532_);
lean_closure_set(v___f_2539_, 2, v___x_2523_);
{
struct lean_results_1 _res = l_Lean_withImporting___redArg(v___f_2539_);
v___y_2540_ = _res.v0;
v___y_2541_ = _res.v1;
}
if (v___y_2541_ == 0)
{
lean_object* v___x_2542_; 
lean_dec(v___y_2540_);
v___x_2542_ = lean_enable_initializer_execution();
v___y_2509_ = v___y_2517_;
v___y_2510_ = v___y_2517_;
v___y_2511_ = v___y_2518_;
v___y_2512_ = v___f_2526_;
v___y_2513_ = v___x_2523_;
v_a_2514_ = v___y_2534_;
goto v___jp_2508_;
}
else
{
uint8_t v_tag_2543_; 
lean_dec(v___y_2534_);
lean_dec_ref(v___f_2526_);
lean_dec_ref(v___x_2523_);
lean_dec_ref(v___y_2518_);
lean_dec(v_incrHeaderSaveFileName_x3f_2270_);
lean_dec(v_incrSaveFileName_x3f_2268_);
lean_dec(v_oleanFileName_x3f_2261_);
lean_dec(v_mainModuleName_2259_);
v_tag_2543_ = 1;
struct lean_results_1 _res = {v___y_2540_, v_tag_2543_};
return _res;
}
}
else
{
lean_dec(v___x_2537_);
lean_dec_ref(v_initModIdxs_2532_);
v___y_2509_ = v___y_2517_;
v___y_2510_ = v___y_2517_;
v___y_2511_ = v___y_2518_;
v___y_2512_ = v___f_2526_;
v___y_2513_ = v___x_2523_;
v_a_2514_ = v___y_2534_;
goto v___jp_2508_;
}
}
else
{
uint8_t v_tag_2544_; 
lean_dec_ref(v_initModIdxs_2532_);
lean_dec_ref(v___f_2526_);
lean_dec_ref(v___x_2523_);
lean_dec_ref(v___y_2518_);
lean_dec(v_incrHeaderSaveFileName_x3f_2270_);
lean_dec(v_incrSaveFileName_x3f_2268_);
lean_dec(v_oleanFileName_x3f_2261_);
lean_dec(v_mainModuleName_2259_);
v_tag_2544_ = 1;
struct lean_results_1 _res = {v___y_2534_, v_tag_2544_};
return _res;
}
}
else
{
uint8_t v_tag_2545_; 
lean_dec_ref(v___f_2526_);
lean_dec_ref(v___x_2523_);
lean_dec_ref(v___y_2518_);
lean_dec(v_incrHeaderSaveFileName_x3f_2270_);
lean_dec(v_incrSaveFileName_x3f_2268_);
lean_dec(v_oleanFileName_x3f_2261_);
lean_dec(v_mainModuleName_2259_);
v_tag_2545_ = 1;
struct lean_results_1 _res = {v___y_2529_, v_tag_2545_};
return _res;
}
}
else
{
lean_object* v___x_2527_; 
v___x_2527_ = lean_box(0);
v___y_2493_ = v___y_2517_;
v___y_2494_ = v___y_2517_;
v___y_2495_ = v___y_2518_;
v___y_2496_ = v___f_2526_;
v___y_2497_ = v___x_2523_;
v_a_2498_ = v___x_2527_;
goto v___jp_2492_;
}
}
v___jp_2546_:
{
uint8_t v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; 
v___x_2547_ = 1;
v___x_2548_ = lean_string_utf8_byte_size(v_input_2256_);
v___x_2549_ = l_Lean_Parser_mkInputContext___redArg(v_input_2256_, v_fileName_2258_, v___x_2547_, v___x_2548_);
v___x_2550_ = l_Lean_internal_cmdlineSnapshots;
if (!lean_is_scalar(v_incrSaveFileName_x3f_2268_))
{
uint8_t v___x_2551_; 
v___x_2551_ = 0;
v___y_2517_ = v___x_2547_;
v___y_2518_ = v___x_2549_;
v___y_2519_ = v___x_2550_;
v___y_2520_ = v___x_2551_;
goto v___jp_2516_;
}
else
{
v___y_2517_ = v___x_2547_;
v___y_2518_ = v___x_2549_;
v___y_2519_ = v___x_2550_;
v___y_2520_ = v___x_2547_;
goto v___jp_2516_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___boxed(lean_object* v_input_2557_, lean_object* v_opts_2558_, lean_object* v_fileName_2559_, lean_object* v_mainModuleName_2560_, lean_object* v_trustLevel_2561_, lean_object* v_oleanFileName_x3f_2562_, lean_object* v_ileanFileName_x3f_2563_, lean_object* v_jsonOutput_2564_, lean_object* v_errorOnKinds_2565_, lean_object* v_plugins_2566_, lean_object* v_printStats_2567_, lean_object* v_setup_x3f_2568_, lean_object* v_incrSaveFileName_x3f_2569_, lean_object* v_incrLoadFileName_x3f_2570_, lean_object* v_incrHeaderSaveFileName_x3f_2571_, lean_object* v_a_2572_){
_start:
{
uint32_t v_trustLevel_boxed_2573_; uint8_t v_jsonOutput_boxed_2574_; uint8_t v_printStats_boxed_2575_; lean_object* v_res_2576_; 
v_trustLevel_boxed_2573_ = lean_unbox_uint32(v_trustLevel_2561_);
lean_dec(v_trustLevel_2561_);
v_jsonOutput_boxed_2574_ = lean_unbox(v_jsonOutput_2564_);
v_printStats_boxed_2575_ = lean_unbox(v_printStats_2567_);
{
struct lean_results_1 _res = l_Lean_Elab_runFrontend(v_input_2557_, v_opts_2558_, v_fileName_2559_, v_mainModuleName_2560_, v_trustLevel_boxed_2573_, v_oleanFileName_x3f_2562_, v_ileanFileName_x3f_2563_, v_jsonOutput_boxed_2574_, v_errorOnKinds_2565_, v_plugins_2566_, v_printStats_boxed_2575_, v_setup_x3f_2568_, v_incrSaveFileName_x3f_2569_, v_incrLoadFileName_x3f_2570_, v_incrHeaderSaveFileName_x3f_2571_);
v_res_2576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2576_, 0, _res.v0);
}
lean_dec_ref(v_errorOnKinds_2565_);
lean_dec(v_ileanFileName_x3f_2563_);
return v_res_2576_;
}
}
lean_object* runtime_initialize_Init_System_Platform(uint8_t builtin);
lean_object* runtime_initialize_Lean_Language_Lean(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_References(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_Profiler(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_Options(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_InitAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_PersistentLintLog(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_ProfilerServer(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Frontend(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Language_Lean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_References(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_Profiler(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_InitAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_PersistentLintLog(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_ProfilerServer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Frontend(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_Platform(uint8_t builtin);
lean_object* initialize_Lean_Language_Lean(uint8_t builtin);
lean_object* initialize_Lean_Server_References(uint8_t builtin);
lean_object* initialize_Lean_Util_Profiler(uint8_t builtin);
lean_object* initialize_Lean_Compiler_Options(uint8_t builtin);
lean_object* initialize_Lean_Compiler_InitAttr(uint8_t builtin);
lean_object* initialize_Lean_Linter_PersistentLintLog(uint8_t builtin);
lean_object* initialize_Lean_Util_ProfilerServer(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Frontend(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Language_Lean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_References(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_Profiler(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_InitAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_PersistentLintLog(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_ProfilerServer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Frontend(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Frontend(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Frontend(builtin);
}
#ifdef __cplusplus
}
#endif
